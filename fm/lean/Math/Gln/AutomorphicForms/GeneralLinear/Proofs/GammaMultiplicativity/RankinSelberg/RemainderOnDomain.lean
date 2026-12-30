import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.RemainderContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem uni_det (hm : St_mat) {R : Type} [CommRing R] {y : GL (Fin m) R} (hy : Uni y) : y.val.det = 1 := by
  have := ((hm R m).z0 y).2.2.2.2.2.2 hy
  rw [← Matrix.GeneralLinearGroup.val_det_apply, this]; rfl

theorem norm_det_eq_one_of_unipotentCompact (hb : St_bas) (hm : St_mat) {v : Pl k} {g : G k m} (h : NK v g) : ‖(gv v g).val.det‖ = 1 := by
  obtain ⟨y, hy, hκ⟩ := h
  have := norm_det_integralGL₂ (hb k) v _ hκ
  rwa [Units.val_mul, det_mul, uni_det hm hy, one_mul] at this

theorem character_det_eq_one (hb : St_bas) (hc : St_cmp) (hm : St_mat) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) {S₀ P : Finset (Pl k)} {e : Pl k → ℂ}
    (ht : IsTrivialAtInfinityAndOn₂ S₀ χ) (he : ∀ u ∉ S₀ ∪ P, IsUnramifiedWithValueAt χ u (e u)) (g : G k m) (h1 : ∀ u ∈ P, gv u g = 1) (h2 : ∀ v ∉ S₀ ∪ P, NK v g) :
    χ (GeneralLinearGroup.det g) = 1 := by
  have C := hc k m
  let f : ∀ v : Pl k, GL (Fin m) (v.adicCompletion k) := fun v => if h : v ∉ S₀ ∪ P then (h2 v h).choose * gv v g else 1
  have fK : ∀ v, f v ∈ KO v m := by
    intro v
    by_cases h : v ∉ S₀ ∪ P
    · simp only [f, dif_pos h]; exact (h2 v h).choose_spec.2
    · simp only [f, dif_neg h]; exact one_mem _
  obtain ⟨o, o1, o2⟩ := C.ex 1 f (Filter.Eventually.of_forall fK)
  have L : Lev ((↑(S₀ ∪ P) : Set (Pl k))ᶜ) 1 (fun y : G k m => χ (GeneralLinearGroup.det y)) := by
    refine C.lev _ 1 _ (hχ.cont.comp det_cont) fun v hv y g' hy => ?_
    have hv' : v ∉ S₀ ∪ P := fun h => hv (Finset.mem_coe.2 h)
    have ey : y = finitePlaceEmbedding v (gv v y) := by
      refine C.ext _ _ ?_ fun w => ?_
      · rw [(C.jF v _).1]
        exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
      · by_cases hw : w = v
        · subst hw; rw [(C.jF _ _).2.1]
        · rw [(C.jF v _).2.2 w hw]; exact hy.2.1 w hw
    show χ (GeneralLinearGroup.det (g' * y)) = χ (GeneralLinearGroup.det g')
    rw [map_mul, map_mul, ey, ← localCharacter_det hb hc hm]
    have := he v hv' (GeneralLinearGroup.det (gv v y)) 0 ((((hb k).nrm v _).2.1 0).2 (by
      rw [Matrix.GeneralLinearGroup.val_det_apply, norm_det_integralGL₂ (hb k) v _ (hy.2.2 v).1]; simp))
    unfold cu
    rw [this, zpow_zero, mul_one]
  have eo : χ (GeneralLinearGroup.det o) = 1 := by
    have := L o 1 ⟨by rw [o1]; simp, fun v hv => ?_, fun v => ⟨o2 v ▸ fK v, fun a b => ?_⟩⟩
    · simpa using this
    · rw [o2 v]
      have : ¬ v ∉ S₀ ∪ P := fun h => hv fun h' => h (Finset.mem_coe.1 h')
      simp only [f, dif_neg this]
    · rw [o2 v, Matrix.sub_apply, sub_eq_add_neg]
      refine ((((hb k).nrm v _).2.2 _).2).trans ?_
      have e1 : ‖pv v ((1 : (Ad k)ˣ) : Ad k)‖ = 1 := by simp
      rw [e1, norm_neg]
      refine max_le (((C.ko v _).1 (fK v) a b).1) ?_
      rw [Matrix.one_apply]; split_ifs <;> simp
  have e3 : χ (GeneralLinearGroup.det (g * o⁻¹)) = 1 := by
    refine ht _ fun u hu => ?_
    rw [localPart_det, map_mul, map_inv, o2 u]
    by_cases hP : u ∈ P
    · have : ¬ u ∉ S₀ ∪ P := fun h => h (Finset.mem_union_right _ hP)
      simp only [f, dif_neg this, h1 u hP]; simp
    · have : u ∉ S₀ ∪ P := fun h => (Finset.mem_union.1 h).elim hu hP
      simp only [f, dif_pos this]
      rw [_root_.mul_inv_rev, mul_inv_cancel_left]
      exact uni_det hm (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_inv (hm _ m) (h2 u this).choose_spec.1)
  have : g = g * o⁻¹ * o := by rw [inv_mul_cancel_right]
  rw [this, map_mul, map_mul, e3, eo, one_mul]

theorem remainder_ph_eq_exp_lnd (ho : ReductionTheoryDef3) (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hl : AllIdeleLogNormProperties) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) {S₀ P : Finset (Pl k)}
    {e : Pl k → ℂ} (hd : Disjoint S₀ P) (ht : IsTrivialAtInfinityAndOn₂ S₀ χ) (he : ∀ u ∉ S₀ ∪ P, IsUnramifiedWithValueAt χ u (e u)) (s : ℂ) (h : G k m) (hh : ∀ u ∉ S₀, NK u h) :
    LocalFactorRemainder (ph χ s) P h = exp ((s - 1 / 2) * lnd h) := by
  have M := multiplicative_ph (m := m) ho hm hl hχ s
  obtain ⟨z, z1, z2, z3, z4⟩ := mv hc P h fun _ => 1
  rw [← z4 _ (fun u hu x g => remainder_mul_localEmbedding M P hc u hu x g) h]
  unfold LocalFactorRemainder
  have p1 : ∏ u ∈ P, ph χ s (finitePlaceEmbedding u (gv u (h * z)) : G k m) = 1 := Finset.prod_eq_one fun u hu => by rw [z1 u hu, map_one, M.one]
  rw [p1, div_one]
  unfold ph
  have hz : lnd z = 0 := by
    unfold lnd
    rw [(hl k).fin _ P (by rw [infinitePart_det₃, z3]; simp) (fun v hv => by rw [localPart_det, z2 v hv]; simp)]
    refine Finset.sum_eq_zero fun u hu => ?_
    have e1 := z1 u hu
    rw [map_mul] at e1
    have e2 : (gv u h).val.det * (gv u z).val.det = 1 := by rw [← det_mul, ← Units.val_mul, e1]; simp
    have e3 := congrArg norm e2
    rw [norm_mul, norm_det_eq_one_of_unipotentCompact hb hm (hh u (Finset.disjoint_right.1 hd hu)), one_mul, norm_one] at e3
    rw [localPart_det, e3, Real.log_one]
  rw [character_det_eq_one hb hc hm hχ ht he (h * z) z1 (fun v hv => ?_), (ho k m).lnd.2.1, hz, add_zero, one_mul]
  have hv1 : v ∉ S₀ := fun h => hv (Finset.mem_union_left _ h)
  have hv2 : v ∉ P := fun h => hv (Finset.mem_union_right _ h)
  obtain ⟨y, hy, hk⟩ := hh v hv1
  exact ⟨y, hy, by rw [map_mul, z2 v hv2, mul_one]; exact hk⟩

end GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
