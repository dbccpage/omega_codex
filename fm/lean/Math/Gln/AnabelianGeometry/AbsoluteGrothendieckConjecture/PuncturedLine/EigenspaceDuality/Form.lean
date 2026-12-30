import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.EigenspaceDuality.FormMultiplier
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
open AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {g m : ℕ}

def IsContinuousAdditiveMap₃ (φ : F → ℂ_[p]) : Prop := Continuous φ ∧ ∀ u v : F, φ (u * v) = φ u + φ v
def cuspidalSymplecticForm (α β : Fin g → F) (φ ψ : F → ℂ_[p]) : ℂ_[p] := ∑ i, (φ (α i) * ψ (β i) - φ (β i) * ψ (α i))

theorem isHom_top_of_isContinuousAdditiveMap {φ : F → ℂ_[p]} (h : IsContinuousAdditiveMap₃ φ) : isContinuousHomToCp p ⊤ (fun u : (⊤ : Subgroup F) => φ u) :=
  ⟨h.1.comp continuous_subtype_val, fun u v => h.2 u v⟩

theorem isContinuousAdditiveMap_of_isHom_top {φ : (⊤ : Subgroup F) → ℂ_[p]} (h : isContinuousHomToCp p ⊤ φ) : IsContinuousAdditiveMap₃ fun u : F => φ (iso0_t u) :=
  ⟨h.1.comp (continuous_id.subtype_mk _), fun u v => h.2 (iso0_t u) (iso0_t v)⟩

theorem continuousAdditiveMap_conj {φ : F → ℂ_[p]} (h : IsContinuousAdditiveMap₃ φ) (t u : F) : φ (t * u * t⁻¹) = φ u := by
  have h1 := h.2 (t * u * t⁻¹) t
  rw [inv_mul_cancel_right, h.2] at h1
  linear_combination -h1

variable [IsTopologicalGroup F] {α β : Fin g → F} {x : Fin (m + 1) → F}

theorem additive_cusp_eq_zero_of_succ (hM : MarkSys p α β x) {φ : F → ℂ_[p]} (h : IsContinuousAdditiveMap₃ φ) (h0 : ∀ c : Fin m, φ (x c.succ) = 0)
    (c : Fin (m + 1)) : φ (x c) = 0 := by
  refine Fin.cases ?_ h0 c
  let t : F →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun u => Multiplicative.ofAdd (φ u)) fun u v => by
    rw [h.2, ofAdd_add]
  have h3 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspWeights.map_rel₂ t α β x
  have h4 : ∀ c : Fin m, t (x c.succ) = 1 := fun c => congrArg Multiplicative.ofAdd (h0 c)
  rw [hM.2.2.1, map_one, rel, List.ofFn_succ, List.prod_cons] at h3
  simp only [h4, mul_inv_cancel_comm, mul_inv_cancel, List.prod_ofFn, Finset.prod_const_one, one_mul, mul_one] at h3
  exact Multiplicative.ofAdd.injective h3.symm

variable [CompactSpace F]

theorem cuspidalSymplecticForm_comp_eq_mul (hM : MarkSys p α β x) {φ ψ : F → ℂ_[p]} (hφ : IsContinuousAdditiveMap₃ φ) (hψ : IsContinuousAdditiveMap₃ ψ) (hc : ∀ c, φ (x c) = 0)
    (hc' : ∀ c, ψ (x c) = 0) (e : Fin (m + 1) → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c) (T : F →* F) (χ : ℤ_[p]) (τ : Equiv.Perm (Fin (m + 1)))
    (hTx : ∀ c, ∃ s, T (x c) = s * e (τ c) (Multiplicative.ofAdd χ) * s⁻¹) :
    cuspidalSymplecticForm α β (fun u => φ (T u)) (fun u => ψ (T u)) = GaussFieldAbelConverse.zc p χ * cuspidalSymplecticForm α β φ ψ := by
  classical
  obtain ⟨π, hπ, hπc, hrep⟩ := exists_dual_homs_killing_cusps p hM
  set a : Fin g → (⊤ : Subgroup F) := fun j => iso0_t (α j) with ha
  set b : Fin g → (⊤ : Subgroup F) := fun j => iso0_t (β j) with hb
  have hrel : ∀ j j', om p a b (fun z => π j (T z)) (fun z => π j' (T z)) = χ * om p a b (π j) (π j') :=
    fun j j' => heisenberg_form_map_eq_mul_of_permutes_cusps p hM (hπ j) (hπ j') (hπc j) (hπc j') e he he1 T χ τ hTx
  have r1 := hrep _ (isHom_top_of_isContinuousAdditiveMap hφ) fun c => hc _
  have r2 := hrep _ (isHom_top_of_isContinuousAdditiveMap hψ) fun c => hc' _
  show intersectionFormCp p a b (fun u => φ (T u)) (fun u => ψ (T u)) =
    (rankOneBaseCp p).ι χ * intersectionFormCp p a b (fun u => φ u) (fun u => ψ u)
  rw [intersectionFormCp_sum_left p a b (fun u => φ (T u)) _ _ (fun j (u : (⊤ : Subgroup F)) => (rankOneBaseCp p).ι (π j (T u)))
      (fun u => r1 (iso0_t (T u))), intersectionFormCp_sum_left p a b _ _ _ _ r1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intersectionFormCp_sum_right p a b _ (fun u => ψ (T u)) _ (fun j (u : (⊤ : Subgroup F)) => (rankOneBaseCp p).ι (π j (T u)))
      (fun u => r2 (iso0_t (T u))), intersectionFormCp_sum_right p a b _ _ _ _ r2, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [intersectionFormCp_coe p a b (fun z => π j (T z)) (fun z => π j' (T z)), intersectionFormCp_coe, hrel, map_mul]
  ring

theorem cuspidalSymplecticForm_nondegenerate (hM : MarkSys p α β x) {φ : F → ℂ_[p]} (hφ : IsContinuousAdditiveMap₃ φ) (hc : ∀ c, φ (x c) = 0)
    (h : ∀ ψ : F → ℂ_[p], IsContinuousAdditiveMap₃ ψ → (∀ c, ψ (x c) = 0) → cuspidalSymplecticForm α β φ ψ = 0) (u : F) : φ u = 0 := by
  classical
  obtain ⟨π, hπ, hπe, -⟩ := exists_dual_homs p (iso0_mmgen p hM)
  have hom : ∀ j : Fin g ⊕ Fin g, cuspidalSymplecticForm α β φ (fun u => (rankOneBaseCp p).ι (π (.inl j) u)) = 0 := fun j => by
    have h1 : IsContinuousAdditiveMap₃ fun u => (rankOneBaseCp p).ι (π (.inl j) u) := isContinuousAdditiveMap_of_isHom_top (u0_h2_isHomC p (hπ (.inl j)))
    refine h _ h1 (additive_cusp_eq_zero_of_succ hM h1 fun b => ?_)
    have h2 := hπe (.inl j) (.inr b)
    rw [if_neg (by simp)] at h2
    have h3 : π (.inl j) (x b.succ) = 0 := h2
    rw [h3, map_zero]
  have ha : ∀ (j : Fin g ⊕ Fin g) (i : Fin g), π (.inl j) (α i) =
      if (Sum.inl (Sum.inl i) : (Fin g ⊕ Fin g) ⊕ Fin m) = .inl j then 1 else 0 :=
    fun j i => hπe (.inl j) (.inl (.inl i))
  have hb : ∀ (j : Fin g ⊕ Fin g) (i : Fin g), π (.inl j) (β i) =
      if (Sum.inl (Sum.inr i) : (Fin g ⊕ Fin g) ⊕ Fin m) = .inl j then 1 else 0 :=
    fun j i => hπe (.inl j) (.inl (.inr i))
  refine congrFun (markSys_hom_eq_zero_of_generators p hM (isHom_top_of_isContinuousAdditiveMap hφ) ?_) (iso0_t u)
  rintro ((i | i) | b)
  · have h := hom (.inr i)
    simp only [cuspidalSymplecticForm, ha, hb] at h
    simpa [apply_ite, iso0_gen, iso0_t] using h
  · have h := hom (.inl i)
    simp only [cuspidalSymplecticForm, ha, hb] at h
    simpa [apply_ite, iso0_gen, iso0_t] using h
  · exact hc _

end
end AbsoluteGrothendieck.PuncturedLineGroup.EigenspaceDuality
