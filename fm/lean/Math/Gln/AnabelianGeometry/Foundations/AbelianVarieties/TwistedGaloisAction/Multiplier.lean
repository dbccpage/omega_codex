import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.SymmetricSections
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.Lemmas
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.Evenness

namespace PadicSections.G.Multiplier₂

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem sim_comp {T : ThetaVarietyData K Ω} {f g : T.M → Ω} (hs : Sim f g) (L : T.M →+ T.M) :
    Sim (T := T) (fun X => f (L X)) (fun X => g (L X)) := by
  obtain ⟨a, η, hη⟩ := hs
  exact ⟨a, η.comp L, fun X => hη (L X)⟩

theorem isQuadratic_const_one {M : Type} [AddCommGroup M] : IsQuadraticUnitsFunction (fun _ : M => (1 : Ωˣ)) := by
  intro x a b c; simp

theorem isQuadratic_mul {M : Type} [AddCommGroup M] {Q Q' : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (hQ' : IsQuadraticUnitsFunction Q') :
    IsQuadraticUnitsFunction (fun X => Q X * Q' X) := by
  intro x a b c
  have e := hQ x a b c
  have e' := hQ' x a b c
  calc Q (x + a + b + c) * Q' (x + a + b + c) * (Q (x + a) * Q' (x + a)) * (Q (x + b) * Q' (x + b)) *
        (Q (x + c) * Q' (x + c))
      = (Q (x + a + b + c) * Q (x + a) * Q (x + b) * Q (x + c)) *
        (Q' (x + a + b + c) * Q' (x + a) * Q' (x + b) * Q' (x + c)) := by ac_rfl
    _ = (Q (x + a + b) * Q (x + a + c) * Q (x + b + c) * Q x) *
        (Q' (x + a + b) * Q' (x + a + c) * Q' (x + b + c) * Q' x) := by rw [e, e']
    _ = _ := by simp only []; ac_rfl

theorem isQuadratic_comp_addMonoidHom {M : Type} [AddCommGroup M] {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (L : M →+ M) :
    IsQuadraticUnitsFunction (fun X => Q (L X)) := by
  intro x a b c
  simp only [map_add]
  exact hQ (L x) (L a) (L b) (L c)

theorem isQuadratic_map_algEquiv {M : Type} [AddCommGroup M] {Q : M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (σ : Ω ≃ₐ[K] Ω) :
    IsQuadraticUnitsFunction (fun X => Units.map (MonoidHomClass.toMonoidHom σ) (Q X)) := by
  intro x a b c
  simp only [← map_mul]
  rw [hQ x a b c]

theorem q_uniq {p h : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {Q Q' : T.M → Ωˣ}
    (hQ : IsQuadraticUnitsFunction Q) (hQ' : IsQuadraticUnitsFunction Q') (hl : ∀ X, T.ϑ X ≠ 0 → Q X = Q' X) : Q = Q' := by
  classical
  funext Y
  obtain ⟨B1, -, h1⟩ := PadicSections.G.GaloisMultiplierEven.exists_galoisFixed_theta_add_ne_zero hp hT {Y}
  obtain ⟨B2, -, h2⟩ := PadicSections.G.GaloisMultiplierEven.exists_galoisFixed_theta_add_ne_zero hp hT {Y, Y + B1}
  obtain ⟨B3, -, h3⟩ := PadicSections.G.GaloisMultiplierEven.exists_galoisFixed_theta_add_ne_zero hp hT {Y, Y + B1, Y + B2, Y + B1 + B2}
  have e := hQ (Y + B1 + B2 + B3) (-B1) (-B2) (-B3)
  have e' := hQ' (Y + B1 + B2 + B3) (-B1) (-B2) (-B3)
  have x0 : Y + B1 + B2 + B3 + -B1 + -B2 + -B3 = Y := by abel
  have x4 : Y + B1 + B2 + B3 + -B1 + -B2 = Y + B3 := by abel
  have x5 : Y + B1 + B2 + B3 + -B1 + -B3 = Y + B2 := by abel
  have x6 : Y + B1 + B2 + B3 + -B2 + -B3 = Y + B1 := by abel
  have x1 : Y + B1 + B2 + B3 + -B1 = Y + B2 + B3 := by abel
  have x2 : Y + B1 + B2 + B3 + -B2 = Y + B1 + B3 := by abel
  have x3 : Y + B1 + B2 + B3 + -B3 = Y + B1 + B2 := by abel
  rw [x0, x4, x5, x6, x1, x2, x3] at e e'
  have n1 : T.ϑ (Y + B1) ≠ 0 := h1 Y (by simp)
  have n2 : T.ϑ (Y + B2) ≠ 0 := h2 Y (by simp)
  have n12 : T.ϑ (Y + B1 + B2) ≠ 0 := h2 (Y + B1) (by simp)
  have n3 : T.ϑ (Y + B3) ≠ 0 := h3 Y (by simp)
  have n13 : T.ϑ (Y + B1 + B3) ≠ 0 := h3 (Y + B1) (by simp)
  have n23 : T.ϑ (Y + B2 + B3) ≠ 0 := h3 (Y + B2) (by simp)
  have hthetaSumNeZero : T.ϑ (Y + B1 + B2 + B3) ≠ 0 := h3 (Y + B1 + B2) (by simp)
  rw [hl _ n1, hl _ n2, hl _ n12, hl _ n3, hl _ n13, hl _ n23, hl _ hthetaSumNeZero] at e
  exact mul_right_cancel (mul_right_cancel (mul_right_cancel (e.trans e'.symm)))

theorem exists_quadratic_theta_galois_multiplier {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) :
    ∃ Q : T.M → Ωˣ, IsQuadraticUnitsFunction Q ∧ ∀ X, T.ϑ (σ • X) = Q X * σ (T.ϑ X) := (hT.o4 σ).2.2

noncomputable def qs {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) : T.M → Ωˣ :=
  Classical.choose (exists_quadratic_theta_galois_multiplier hT σ)

theorem Qd_qs {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) : IsQuadraticUnitsFunction (qs hT σ) :=
  (Classical.choose_spec (exists_quadratic_theta_galois_multiplier hT σ)).1

theorem theta_smul_eq_qs_mul {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω) (X : T.M) :
    T.ϑ (σ • X) = qs hT σ X * σ (T.ϑ X) :=
  (Classical.choose_spec (exists_quadratic_theta_galois_multiplier hT σ)).2 X

theorem eq_thetaGaloisMultiplier {p h : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ : Ω ≃ₐ[K] Ω)
    {Q : T.M → Ωˣ} (hQ : IsQuadraticUnitsFunction Q) (hϑ : ∀ X, T.ϑ (σ • X) = Q X * σ (T.ϑ X)) : Q = qs hT σ := by
  refine q_uniq hp hT hQ (Qd_qs hT σ) fun X hX => ?_
  have a := hϑ X
  have b := theta_smul_eq_qs_mul hT σ X
  have hs : σ (T.ϑ X) ≠ 0 := by simpa using hX
  exact Units.ext (mul_right_cancel₀ hs (a.symm.trans b))

theorem thetaGaloisMultiplier_one {p h : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) :
    qs hT 1 = fun _ => (1 : Ωˣ) :=
  (eq_thetaGaloisMultiplier hp hT 1 isQuadratic_const_one fun X => by simp).symm

theorem thetaGaloisMultiplier_mul {p h : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (σ τ : Ω ≃ₐ[K] Ω) :
    qs hT (σ * τ) = fun X => qs hT σ (τ • X) * Units.map (MonoidHomClass.toMonoidHom σ) (qs hT τ X) := by
  refine (eq_thetaGaloisMultiplier hp hT (σ * τ) (isQuadratic_mul (isQuadratic_comp_addMonoidHom (Qd_qs hT σ) (DistribSMul.toAddMonoidHom T.M τ))
    (isQuadratic_map_algEquiv (Qd_qs hT τ) σ)) fun X => ?_).symm
  rw [mul_smul, theta_smul_eq_qs_mul hT σ, theta_smul_eq_qs_mul hT τ, map_mul, AlgEquiv.mul_apply]
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, DistribSMul.toAddMonoidHom_apply]
  ring

end PadicSections.G.Multiplier₂
