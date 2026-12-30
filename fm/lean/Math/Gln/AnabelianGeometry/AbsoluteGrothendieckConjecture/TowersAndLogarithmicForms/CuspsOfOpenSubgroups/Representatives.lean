import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.Transfer

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]

theorem relIndex_cyc_pos (V : Subgroup F) [Finite (F ⧸ V)] (g : F) : 0 < V.relIndex (Cyc g) := by
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Nat.pos_of_ne_zero (mt (Subgroup.relIndex_eq_zero_of_le_right le_top)
    (by rw [Subgroup.relIndex_top_right]; exact Subgroup.FiniteIndex.index_ne_zero))

theorem cyc_pow_relIndex_eq_cyc_inf (V : Subgroup F) [Finite (F ⧸ V)] (hV : IsOpen (V : Set F)) (g : F) :
    Cyc (g ^ V.relIndex (Cyc g)) = Cyc g ⊓ V := by
  have hm := minimalPeriod_smul_coset_eq_relIndex_cyc V hV g 1
  simp only [inv_one, one_mul, mul_one] at hm
  apply AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂.cyc_pow_eq_cyc_inf hV (relIndex_cyc_pos V g)
  · have := (isPeriodicPt_smul_coset_iff_conj_pow_mem V g 1 _).1 (Function.isPeriodicPt_minimalPeriod _ _)
    simpa [hm] using this
  · intro k hk hk2 hmem
    rw [← hm] at hk2
    apply Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.pos_iff_ne_zero.1 hk) hk2
    rw [isPeriodicPt_smul_coset_iff_conj_pow_mem]; simpa using hmem

variable {n : ℕ} (V : Subgroup F) [Finite (F ⧸ V)] (x : Fin n → F)

abbrev subgroupCusps : Type := Σ c : Fin n, zpowersCosetOrbits V (x c)

def subgroupCuspConjugator (i : subgroupCusps V x) : F := cosetOrbitRepresentativeInv i.2

theorem existsUnique_subgroupCusp_doubleCoset (hV : IsOpen (V : Set F)) (c0 : Fin n) (t0 : F) :
    ∃! i : subgroupCusps V x, i.1 = c0 ∧ ∃ v ∈ V, ∃ s ∈ Cyc (x c0), t0 = v * subgroupCuspConjugator V x i * s := by
  let q0 : zpowersCosetOrbits V (x c0) := Quotient.mk _ ((t0⁻¹ : F) : F ⧸ V)
  refine ⟨⟨c0, q0⟩, ⟨rfl, ?_⟩, ?_⟩
  · have hq : (orbitRel (Subgroup.zpowers (x c0)) (F ⧸ V)) q0.out ((t0⁻¹ : F) : F ⧸ V) :=
      Quotient.mk_out (s := orbitRel (Subgroup.zpowers (x c0)) (F ⧸ V)) _
    obtain ⟨z, hz⟩ := hq
    have e1 : ((q0.out.out : F) : F ⧸ V) = q0.out := QuotientGroup.out_eq' _
    rw [← e1] at hz
    have hz2 : (((z : F) * t0⁻¹ : F) : F ⧸ V) = ((q0.out.out : F) : F ⧸ V) := by
      exact hz
    rw [QuotientGroup.eq] at hz2
    replace hz := hz2
    refine ⟨t0 * (z : F)⁻¹ * q0.out.out, ?_, (z : F), ?_, ?_⟩
    · have e : t0 * (z : F)⁻¹ * q0.out.out = ((z : F) * t0⁻¹)⁻¹ * q0.out.out := by group
      rw [e]; exact hz
    · exact Subgroup.le_topologicalClosure _ z.2
    · simp [subgroupCuspConjugator, cosetOrbitRepresentativeInv, mul_assoc]
  · rintro ⟨c, q⟩ ⟨hc, v, hv, s, hs, ht⟩
    subst hc
    congr 1
    simp only [subgroupCuspConjugator, cosetOrbitRepresentativeInv] at ht
    set a := q.out.out with ha
    have e1 : ((a : F) : F ⧸ V) = q.out := QuotientGroup.out_eq' _
    have e2 : ((t0⁻¹ : F) : F ⧸ V) = ((s⁻¹ * a : F) : F ⧸ V) := by
      rw [QuotientGroup.eq, ht]
      have := V.inv_mem hv
      simpa [mul_assoc] using this
    obtain ⟨k, hk⟩ := exists_zpow_inv_mul_conj_mem_of_mem_cyc (x c) V hV ((Cyc (x c)).inv_mem hs) a
    have e3 : ((s⁻¹ * a : F) : F ⧸ V) = (x c) ^ k • ((a : F) : F ⧸ V) := by
      rw [MulAction.Quotient.smul_coe, QuotientGroup.eq]
      have := V.inv_mem hk
      simpa [mul_assoc] using this
    show q = q0
    conv_lhs => rw [← Quotient.out_eq q]
    apply Quotient.sound
    show (orbitRel (Subgroup.zpowers (x c)) (F ⧸ V)) q.out ((t0⁻¹ : F) : F ⧸ V)
    rw [e2, e3, e1]
    refine ⟨⟨(x c) ^ (-k), Subgroup.zpow_mem_zpowers _ _⟩, ?_⟩
    show (x c ^ (-k)) • (x c ^ k • q.out) = q.out
    rw [smul_smul, ← zpow_add]; simp

def subgroupCuspGenerator (i : subgroupCusps V x) : F :=
  (subgroupCuspConjugator V x i * x i.1 * (subgroupCuspConjugator V x i)⁻¹) ^ V.relIndex (Cyc (subgroupCuspConjugator V x i * x i.1 * (subgroupCuspConjugator V x i)⁻¹))

theorem sum_isHom_subgroupCuspGenerator_eq_zero {g : ℕ} {α β : Fin g → F} (hV : IsOpen (V : Set F)) (hM : MarkSys p α β x)
    {l : F → ℤ_[p]} (hl : IsHom p V l) : ∑ i : subgroupCusps V x, l (subgroupCuspGenerator V x i) = 0 := by
  haveI : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let T := MonoidHom.transfer (isHomToMultiplicative p hl)
  have h1 := congrArg T hM.2.2.1
  simp only [rel, map_mul, map_list_prod, List.map_ofFn, map_one] at h1
  rw [List.prod_ofFn, List.prod_ofFn] at h1
  have hc : ∀ i, (T ∘ fun i => α i * β i * (α i)⁻¹ * (β i)⁻¹) i = 1 := fun i => by
    simp only [Function.comp, map_mul, map_inv]
    rw [mul_right_comm (T (α i)), mul_inv_cancel_right, mul_inv_cancel]
  simp only [hc, Finset.prod_const_one, one_mul] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  rw [toAdd_prod, toAdd_one] at h2
  rw [Fintype.sum_sigma]
  rw [← h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Function.comp_apply, transfer_apply_formula_orbits p V hV hl (x c)]
  rfl

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CP
