import Gln.AutomorphicForms.GeneralLinear.Proofs.QuadraticCharacters.CharacterWellDefined

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleCharacterConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Rq

variable {k : Type} [Field k] [NumberField k]

theorem F_one (hb : AdeleComponentProperties k) (S : Finset (Pl k)) (e : Pl k → ℂ) : F S e 1 = 1 :=
  F_unit hb S e 1 fun v _ => by simp

section
variable (hb : AdeleComponentProperties k) (hs : St_sa) {S : Finset (Pl k)} {M : (Ad k)ˣ} {e : Pl k → ℂ} (he : ∀ v ∉ S, ‖e v‖ = 1)
  (hM : ∀ v ∈ S, ‖pv v M.val‖ < 1) (H : ∀ ξ, One S M ξ → ∏ᶠ v ∉ S, e v ^ ordv v (algebraMap k _ ξ) = 1)
include hb he hM H

theorem chi_U (x : (Ad k)ˣ) (h : IsSquareAtInfinityCongruentOne S M x) : chi S M e x = F S e x := by
  have := wd hb he hM H x 1 (by rw [principalIdele_one, mul_one]; exact h)
  rwa [principalIdele_one, mul_one] at this

theorem chi_principalIdele_eq_one (ξ : kˣ) : chi S M e (ru ξ) = 1 := by
  rw [wd hb he hM H (ru ξ) ξ⁻¹ (by rw [ru_map_inv, mul_inv_cancel]; exact isSquareAtInfinityCongruentOne_one S M), ru_map_inv, mul_inv_cancel, F_one hb]

include hs in
theorem chi_mul (x y : (Ad k)ˣ) : chi S M e (x * y) = chi S M e x * chi S M e y := by
  obtain ⟨ξ, hξ⟩ := exU hb hs S M x
  obtain ⟨η, hη⟩ := exU hb hs S M y
  have e1 : x * y * ru (ξ * η) = x * ru ξ * (y * ru η) := by rw [principalIdele_mul, mul_mul_mul_comm]
  rw [wd hb he hM H x ξ hξ, wd hb he hM H y η hη, wd hb he hM H (x * y) (ξ * η) (by rw [e1]; exact isSquareAtInfinityCongruentOne_mul hb hM hξ hη), e1,
    F_mul hb he]

include hs in
theorem chi_norm (x : (Ad k)ˣ) : ‖chi S M e x‖ = 1 := by
  obtain ⟨ξ, hξ⟩ := exU hb hs S M x
  rw [wd hb he hM H x ξ hξ, F_norm he]
end

theorem localComponent_det_eq_entry (v : Pl k) (g : G k 1) : pv v (GeneralLinearGroup.det g).val = (gv v g).val 0 0 := by
  rw [← GeneralLinearForms.Proofs₂.AdelicWeakApproximation.localPart_diagOne_apply v (GeneralLinearGroup.det g), GeneralLinearForms.Proofs₂.TwistCentralCharacter.dia_one_det_eq_self]

theorem infiniteComponent_det_eq_entry (g : G k 1) : pinf (GeneralLinearGroup.det g).val = (glInfiniteComponent g).val 0 0 := by
  rw [← GeneralLinearForms.Proofs₂.AdelicWeakApproximation.infinitePart_diagOne_apply (GeneralLinearGroup.det g), GeneralLinearForms.Proofs₂.TwistCentralCharacter.dia_one_det_eq_self]

theorem norm_localComponent_det_eq_one (hc : AdelicGLComponentProperties k 1) (v : Pl k) (y : G k 1) (h : gv v y ∈ KO v 1) : ‖pv v (GeneralLinearGroup.det y).val‖ = 1 := by
  have h1 := ((hc.ko v _).1 h 0 0).1
  have h2 := ((hc.ko v _).1 (inv_mem h) 0 0).1
  rw [← map_inv, ← localComponent_det_eq_entry, map_inv] at h2
  rw [← localComponent_det_eq_entry] at h1
  have h3 : ‖pv v (GeneralLinearGroup.det y).val‖ * ‖pv v ((GeneralLinearGroup.det y)⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  refine le_antisymm h1 ?_
  calc (1 : ℝ) = _ := h3.symm
    _ ≤ ‖pv v (GeneralLinearGroup.det y).val‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = _ := mul_one _

theorem cont_of_nhd {Γ : Type} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ] (f : Γ → ℂ) (V : Set Γ) (hV : V ∈ 𝓝 (1 : Γ))
    (hf : ∀ g y, y ∈ V → f (g * y) = f g) : Continuous f := continuous_iff_continuousAt.2 fun g => by
  have hev : ∀ᶠ h in 𝓝 g, f h = f g := by
    have ht : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
      have := (continuous_const_mul g⁻¹).tendsto g
      rwa [inv_mul_cancel] at this
    filter_upwards [ht hV] with h hh
    have := hf g _ hh
    rwa [mul_inv_cancel_left] at this
  exact (continuousAt_const (y := f g)).congr (hev.mono fun h hh => hh.symm)

def ph (S : Finset (Pl k)) (M : (Ad k)ˣ) (e : Pl k → ℂ) (g : G k 1) : ℂ := chi S M e (GeneralLinearGroup.det g)

section
variable (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k 1) (hs : St_sa) {S : Finset (Pl k)} {M : (Ad k)ˣ} {e : Pl k → ℂ} (he : ∀ v ∉ S, ‖e v‖ = 1)
  (hM : ∀ v ∈ S, ‖pv v M.val‖ < 1) (H : ∀ ξ, One S M ξ → ∏ᶠ v ∉ S, e v ^ ordv v (algebraMap k _ ξ) = 1)
include hb he hM H

include hs in
theorem glOneCharacter_mul (g h : G k 1) : ph S M e (g * h) = ph S M e g * ph S M e h := by
  unfold ph; rw [map_mul, chi_mul hb hs he hM H]

theorem glOneCharacter_one : ph S M e 1 = 1 := by
  unfold ph; rw [map_one, chi_U hb he hM H 1 (isSquareAtInfinityCongruentOne_one S M), F_one hb]

include hc in
theorem hloc (v : Pl k) (hv : v ∉ S) (y : GL (Fin 1) (v.adicCompletion k)) : ph S M e (finitePlaceEmbedding v y) = e v ^ ordv v (y.val 0 0) := by
  have hj := hc.jF v y
  have hw : ∀ w ≠ v, pv w (GeneralLinearGroup.det (finitePlaceEmbedding v y : G k 1)).val = 1 := fun w hw => by
    rw [localComponent_det_eq_entry, hj.2.2 w hw]; simp
  have hU : IsSquareAtInfinityCongruentOne S M (GeneralLinearGroup.det (finitePlaceEmbedding v y : G k 1)) :=
    ⟨by rw [infiniteComponent_det_eq_entry, hj.1]; simp, fun w hwS => by rw [hw w (fun h => hv (h ▸ hwS))]; simp⟩
  unfold ph
  rw [chi_U hb he hM H _ hU, F_single hb S e _ v hv hw, localComponent_det_eq_entry, hj.2.1]

include hc in
theorem hnear (y : G k 1) (hy : Near Set.univ (1 / 2) M y) : ph S M e y = 1 := by
  have hU : IsSquareAtInfinityCongruentOne S M (GeneralLinearGroup.det y) := by
    refine ⟨sq_near _ ?_, fun v _ => ?_⟩
    · have := hy.1
      rw [GeneralLinearForms.Proofs₂.AdelicWeakApproximation.norm_matrix_fin_one] at this
      rw [infiniteComponent_det_eq_entry]; simpa using this
    · have := (hy.2.2 v).2 0 0
      rw [localComponent_det_eq_entry]; simpa using this
  unfold ph
  rw [chi_U hb he hM H _ hU, F_unit hb S e _ fun v _ => norm_localComponent_det_eq_one hc v y (hy.2.2 v).1]

include hc hs in
theorem hcont : Continuous (ph S M e) :=
  cont_of_nhd (ph S M e) _ (hc.opn (1 / 2) M (by norm_num)) fun g y hy => by
    rw [glOneCharacter_mul hb hs he hM H, hnear hb hc he hM H y hy, mul_one]

theorem character_rational_eq_one (γ : GL (Fin 1) k) : ph S M e (GeneralLinearGroup.map (algebraMap k (Ad k)) γ) = 1 := by
  unfold ph
  rw [Matrix.GeneralLinearGroup.map_det]; exact chi_principalIdele_eq_one hb he hM H _

include hc hs in
theorem hcusp : IsCuspForm (ph S M e) where
  cont := hcont hb hc hs he hM H
  inv := fun γ g => by rw [glOneCharacter_mul hb hs he hM H, character_rational_eq_one hb he hM H, one_mul]
  cen := fun z => ⟨ph S M e (blockScalarDiagonal 1 z), fun g => glOneCharacter_mul hb hs he hM H _ _⟩
  bdd := ⟨1, fun g => (chi_norm hb hs he hM H _).le⟩
  cusp := fun i hi hin => by omega
  ne := fun h => by
    have := congrFun h 1
    rw [glOneCharacter_one hb he hM H] at this
    exact one_ne_zero this

include hc hs in
theorem hKO (v : Pl k) (hv : v ∉ S) (h : GL (Fin 1) (v.adicCompletion k)) (hh : h ∈ KO v 1) (g : G k 1) :
    ph S M e (g * finitePlaceEmbedding v h) = ph S M e g := by
  have h1 := norm_localComponent_det_eq_one hc v (finitePlaceEmbedding v h) (by rw [(hc.jF v h).2.1]; exact hh)
  rw [localComponent_det_eq_entry, (hc.jF v h).2.1] at h1
  rw [glOneCharacter_mul hb hs he hM H, hloc hb hc he hM H v hv, ord_one hb v _ h1, zpow_zero, mul_one]

include hc in
theorem hval (v : Pl k) (hv : v ∉ S) (ϖ' : (v.adicCompletion k)ˣ) (h' : Unif v ϖ') : ph S M e (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ')) = e v := by
  have h7 : ((blockScalarDiagonal 1 ϖ' : GL (Fin 1) (v.adicCompletion k))).val 0 0 = ϖ'.val := by simp [blockScalarDiagonal]
  have h8 : Valued.v ϖ'.val = WithZero.exp (-1 : ℤ) := h'
  rw [hloc hb hc he hM H v hv, h7]; simp [ordv, h8]
end

end GeneralLinearForms.Proofs₂.IdeleCharacterConstruction
