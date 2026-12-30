import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.NormBounds.MagnusHomomorphismBound
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def nrm_N {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (k : ℕ) : Subgroup F where
  carrier := {v | v ∈ V ∧ ∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v}
  one_mem' := ⟨V.one_mem, fun l hl => by
    have h0 : l 1 = 0 := by
      have h := hl.2 1 V.one_mem 1 V.one_mem
      rw [mul_one] at h
      linear_combination -h
    rw [h0]; exact dvd_zero _⟩
  mul_mem' := fun {x y} hx hy => ⟨V.mul_mem hx.1 hy.1, fun l hl => by
    rw [hl.2 x hx.1 y hy.1]; exact dvd_add (hx.2 l hl) (hy.2 l hl)⟩
  inv_mem' := fun {x} hx => ⟨V.inv_mem hx.1, fun l hl => by
    have h0 : l 1 = 0 := by
      have h := hl.2 1 V.one_mem 1 V.one_mem
      rw [mul_one] at h
      linear_combination -h
    have h := hl.2 x⁻¹ (V.inv_mem hx.1) x hx.1
    rw [inv_mul_cancel, h0] at h
    have e : l x⁻¹ = -l x := by linear_combination -h
    rw [e]; exact dvd_neg.2 (hx.2 l hl)⟩

theorem nrm_N_mem {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (k : ℕ) (v : F) :
    v ∈ nrm_N p V k ↔ v ∈ V ∧ ∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v := Iff.rfl

theorem nrm_N_le {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) (k : ℕ) :
    nrm_N p V k ≤ V := fun _ h => h.1

theorem nrm_N_normal {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (V : Subgroup F)
    (hV : V.Normal) (k : ℕ) : (nrm_N p V k).Normal := by
  refine ⟨fun n hn g => ⟨hV.conj_mem n hn.1 g, fun l hl => ?_⟩⟩
  have hl' : IsHom p V (fun x => l (g * x * g⁻¹)) := by
    refine ⟨?_, fun x hx y hy => ?_⟩
    · exact hl.1.comp (by fun_prop : Continuous fun x : F => g * x * g⁻¹).continuousOn
        (fun x hx => hV.conj_mem x hx g)
    · have e : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
      show l _ = l _ + l _
      rw [e]; exact hl.2 _ (hV.conj_mem x hx g) _ (hV.conj_mem y hy g)
  exact hn.2 _ hl'

theorem nrm_N_open (hMAG : MagnusExpansion p) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (V : Subgroup F) (hVo : IsOpen (V : Set F))
    (hP : ProP p V) {R : ℕ} {b : Fin R → (⊤ : Subgroup V)} {μ : V → List (Fin R) → ℤ_[p]}
    (hb : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ) (k : ℕ) : IsOpen (nrm_N p V k : Set F) := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp (V.isClosed_of_isOpen hVo).isCompact
  have hε : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) :=
    zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  let S : Set V := ⋂ r : Fin R, (fun v : V => μ v [r]) ⁻¹' Metric.closedBall 0 ((p : ℝ) ^ (-(k : ℤ)))
  have hS : IsOpen S := isOpen_iInter_of_finite fun r =>
    (IsUltrametricDist.isOpen_closedBall (x := (0 : ℤ_[p])) hε.ne').preimage (hμ.1 [r])
  have hSN : Subtype.val '' S ⊆ (nrm_N p V k : Set F) := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨v.2, fun l hl => ?_⟩
    have hv' : ∀ r, ‖μ v [r]‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := fun r =>
      mem_closedBall_zero_iff.1 (Set.mem_iInter.1 hv r)
    have hc : Continuous fun x : V => padicIntToComplexPadic p (l x) :=
      (AbsoluteGrothendieck.TruncatedMagnusSeries.Top.continuous_padicIntToComplexPadic p).comp (continuousOn_iff_continuous_domRestrict.1 hl.1)
    have ha : ∀ x y : V, padicIntToComplexPadic p (l ((x * y : V) : F)) = padicIntToComplexPadic p (l x) + padicIntToComplexPadic p (l y) := by
      intro x y
      rw [Subgroup.coe_mul, hl.2 x x.2 y y.2, padicIntToComplexPadic_add]
    have hg := norm_additive_le_mul_of_generators p hMAG hP hb hμ (fun x : V => padicIntToComplexPadic p (l x)) hc ha zero_le_one hε.le
      (fun r => AbsoluteGrothendieck.SenOperatorTraceBound.Ba.norm_padicIntToComplexPadic_le_one p _) v hv'
    rw [one_mul, norm_padicIntToComplexPadic] at hg
    exact Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 hg)
  have h1 : (1 : F) ∈ Subtype.val '' S := by
    refine ⟨1, Set.mem_iInter.2 fun r => ?_, rfl⟩
    have h0 : μ 1 [r] = 0 := by
      have h := nrm_mu_add p hμ 1 1 r
      rw [mul_one] at h
      linear_combination -h
    show μ 1 [r] ∈ Metric.closedBall 0 _
    rw [h0]; exact Metric.mem_closedBall_self hε.le
  exact Subgroup.isOpen_of_mem_nhds _
    (Filter.mem_of_superset ((hVo.isOpenMap_subtype_val S hS).mem_nhds h1) hSN)

end
end AbsoluteGrothendieck.SenOperatorOnFunctions.FunctionNormBounds
