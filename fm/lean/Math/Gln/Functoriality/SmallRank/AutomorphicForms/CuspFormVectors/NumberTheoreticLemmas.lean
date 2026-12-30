import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.OpenKernel
open NumberField IsDedekindDomain Filter Polynomial Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.CuspFormVectorClauses
abbrev P (F : Type) [Field F] := HeightOneSpectrum (𝓞 F)
variable {F : Type} [Field F] [NumberField F]

theorem eventually_not_mem_of_under_eq (y : 𝓞 (AlgebraicClosure F)) (hy : y ≠ 0) :
    ∀ᶠ v : P F in cofinite, ∀ Q : Ideal (𝓞 (AlgebraicClosure F)), Q.under (𝓞 F) = v.asIdeal → y ∉ Q := by
  have h : (Ideal.span {y}).comap (algebraMap (𝓞 F) _) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hy (Ideal.subset_span rfl) (Algebra.IsIntegral.isIntegral y)
  filter_upwards [(Ideal.finite_factors h).compl_mem_cofinite] with v hv Q hQ c
  refine hv (Ideal.dvd_iff_le.2 ?_)
  rw [← hQ]
  exact Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 c)

theorem unr_ae {N : ℕ} (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (hc : Continuous ρ) :
    ∀ᶠ v : P F in cofinite, ∀ Q : Ideal (𝓞 (AlgebraicClosure F)), Q.under (𝓞 F) = v.asIdeal →
      ∀ s : Gal(AlgebraicClosure F/F), (∀ x, s • x - x ∈ Q) → ρ s = 1 := by
  obtain ⟨E, hE, h1⟩ := (ArtinSatoTate.openKer F _ N ρ).1.1 hc
  have : Finite (Gal(AlgebraicClosure F/F) ⧸ E.fixingSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ E.fixingSubgroup_isOpen
  have alg : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  have key : ∀ c : Gal(AlgebraicClosure F/F) ⧸ E.fixingSubgroup, ∀ᶠ v : P F in cofinite,
      ∀ Q : Ideal (𝓞 (AlgebraicClosure F)), Q.under (𝓞 F) = v.asIdeal →
      ∀ s : Gal(AlgebraicClosure F/F), (s : _ ⧸ E.fixingSubgroup) = c → (∀ x, s • x - x ∈ Q) → ρ s = 1 := by
    intro c
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    by_cases hg : g ∈ E.fixingSubgroup
    · refine .of_forall fun v Q _ s hs _ => h1 s ?_
      have := mul_mem hg (QuotientGroup.eq.1 hs.symm)
      simpa using this
    · rw [IntermediateField.mem_fixingSubgroup_iff] at hg
      push Not at hg
      obtain ⟨x, hx, hn⟩ := hg
      obtain ⟨m, m0, hm⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 (alg.isAlgebraic x)).exists_integral_multiple
      let y : 𝓞 (AlgebraicClosure F) := ⟨m • x, hm⟩
      have hy : g • y - y ≠ 0 := fun e => hn (by
        have : g (m • x) = m • x := congrArg (fun z : 𝓞 (AlgebraicClosure F) => (z : AlgebraicClosure F)) (sub_eq_zero.1 e)
        rw [map_zsmul] at this
        exact smul_right_injective _ m0 this)
      filter_upwards [eventually_not_mem_of_under_eq _ hy] with v hv Q hQ s hs hI
      refine (hv Q hQ ?_).elim
      have e : g x = s x := by
        have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 (QuotientGroup.eq.1 hs) x hx
        rw [AlgEquiv.mul_apply] at this
        simpa using congrArg s this
      have : g • y = s • y := RingOfIntegers.ext (by
        change g (m • x) = s (m • x)
        rw [map_zsmul, map_zsmul, e])
      rw [this]; exact hI y
  filter_upwards [eventually_all.2 key] with v hv Q hQ s hs using hv _ Q hQ s rfl hs

section dual
variable {H : Type} [Group H] {N : ℕ}
def dual (ρ : H →* GL (Fin N) ℂ) : H →* GL (Fin N) ℂ where
  toFun g := ⟨(ρ g⁻¹).valᵀ, (ρ g).valᵀ, by rw [← transpose_mul, ← Units.val_mul, ← map_mul]; simp,
    by rw [← transpose_mul, ← Units.val_mul, ← map_mul]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp only [_root_.mul_inv_rev, map_mul, Units.val_mul, transpose_mul])
theorem dual_cont [TopologicalSpace H] [IsTopologicalGroup H] {ρ : H →* GL (Fin N) ℂ} (h : Continuous ρ) :
    Continuous (dual ρ) := Units.continuous_iff.2
  ⟨(Units.continuous_val.comp (h.comp continuous_inv)).matrix_transpose, (Units.continuous_val.comp h).matrix_transpose⟩
theorem dual_one {ρ : H →* GL (Fin N) ℂ} {g : H} : dual ρ g = 1 ↔ ρ g = 1 := by
  refine ⟨fun h => Units.ext ?_, fun h => Units.ext ?_⟩
  · have : (ρ g).valᵀ = 1 := congrArg Units.inv h
    simpa using this
  · change (ρ g⁻¹).valᵀ = 1
    simp [h]
theorem dual_irr {ρ : H →* GL (Fin N) ℂ}
    (hI : ∀ W : Submodule ℂ (Fin N → ℂ), (∀ σ, ∀ y ∈ W, (ρ σ).val *ᵥ y ∈ W) → W = ⊥ ∨ W = ⊤)
    (V : Submodule ℂ (Fin N → ℂ)) (hV : ∀ σ, ∀ y ∈ V, (dual ρ σ).val *ᵥ y ∈ V) : V = ⊥ ∨ V = ⊤ := by
  let W : Submodule ℂ (Fin N → ℂ) :=
    { carrier := {w | ∀ v ∈ V, w ⬝ᵥ v = 0}
      add_mem' := fun {a b} ha hb v hv => by rw [add_dotProduct, ha v hv, hb v hv, add_zero]
      zero_mem' := fun v _ => zero_dotProduct v
      smul_mem' := fun c a ha v hv => by rw [smul_dotProduct, ha v hv, smul_zero] }
  rcases hI W (fun g w hw v hv => by
    have h1 : w ⬝ᵥ (ρ g⁻¹⁻¹).valᵀ *ᵥ v = 0 := hw _ (hV g⁻¹ v hv)
    rwa [inv_inv, dotProduct_mulVec, vecMul_transpose] at h1) with h | h
  · right
    by_contra hne
    obtain ⟨f, hf, hk⟩ := V.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
    have hw : (fun i => f (Pi.single i 1)) ∈ W := by
      intro v hv
      have h1 : f v = 0 := hk hv
      rw [LinearMap.pi_apply_eq_sum_univ f v] at h1
      rw [← h1]
      simp only [dotProduct, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    rw [h] at hw
    apply hf
    ext i
    simpa using congrFun ((Submodule.mem_bot ℂ).1 hw) i
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    ext i
    have hw : (Pi.single i 1 : Fin N → ℂ) ∈ W := by rw [h]; trivial
    simpa using hw v hv
end dual

variable {K : Type} [Field K] [NumberField K] [Algebra F K]
def ovE (v : P F) : {w : P K | w.under (𝓞 F) = v} ≃ v.asIdeal.primesOver (𝓞 K) where
  toFun w := ⟨w.1.asIdeal, w.1.isPrime, ⟨(congrArg (·.asIdeal) w.2).symm⟩⟩
  invFun Q := ⟨⟨Q.1, Q.2.1, have := Q.2.2; Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.1⟩,
    HeightOneSpectrum.ext Q.2.2.over.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem finite_setOf_under_eq₂ (v : P F) : {w : P K | w.under (𝓞 F) = v}.Finite :=
  have := v.isMaximal
  have : Finite (v.asIdeal.primesOver (𝓞 K)) := (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).to_subtype
  Finite.of_equiv _ (ovE v).symm
theorem sum_f (v : P F) (h : ∀ w : P K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ w ∈ (finite_setOf_under_eq₂ (K := K) v).toFinset, w.asIdeal.inertiaDeg (𝓞 F) = Module.finrank F K := by
  have := v.isMaximal
  let _ : Fintype (v.asIdeal.primesOver (𝓞 K)) := (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).fintype
  let _ := (finite_setOf_under_eq₂ (K := K) v).fintype
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal,
    Finset.sum_subtype (p := (· ∈ {w : P K | w.under (𝓞 F) = v})) _ (fun _ => Set.Finite.mem_toFinset _)]
  refine Fintype.sum_equiv (ovE v) _ _ fun w => ?_
  change _ = w.1.asIdeal.ramificationIdx (𝓞 F) * _
  rw [h _ w.2, one_mul]; rfl
theorem eventually_cofinite_forall_under_eq₂ {p : P K → Prop} (h : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v : P F in cofinite, ∀ w : P K, w.under (𝓞 F) = v → p w := by
  filter_upwards [((eventually_cofinite.1 h).image fun w : P K => w.under (𝓞 F)).compl_mem_cofinite] with v hv w hw
  by_contra c
  exact hv ⟨w, c, hw⟩
theorem eventually_cofinite_under₆ {p : P F → Prop} (h : ∀ᶠ v in cofinite, p v) : ∀ᶠ w : P K in cofinite, p (w.under (𝓞 F)) :=
  (Filter.Tendsto.cofinite_of_finite_preimage_singleton (f := fun w : P K => w.under (𝓞 F))
    fun v => (finite_setOf_under_eq₂ v).to_subtype).eventually h
theorem e_ae : ∀ᶠ w : P K in cofinite, w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))).compl_mem_cofinite] with w hw
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)
theorem card_nth (f : ℕ) (a : ℂ) : (nthRoots f a).card = f := by
  rw [nthRoots, IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]
theorem prod_nth (f : ℕ) (hf : 0 < f) (a : ℂ) : ((nthRoots f a).map fun b => X - C b).prod = X ^ f - C a :=
  prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_X_pow_sub_C a hf.ne') IsAlgClosed.card_roots_eq_natDegree
end RamanujanSelberg.CuspFormVectorClauses
