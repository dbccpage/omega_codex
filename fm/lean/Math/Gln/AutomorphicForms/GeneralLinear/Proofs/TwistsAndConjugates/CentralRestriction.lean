import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.ScalarMatrices

open RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistCentralCharacter

theorem partialScalar_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {n : ℕ} (i : ℕ) (u : Rˣ) :
    (blockScalarDiagonal i (Units.map (f : R →* S) u) : GL (Fin n) S) = GeneralLinearGroup.map f (blockScalarDiagonal i u) := by
  apply Units.ext; ext a b
  simp only [blockScalarDiagonal, GeneralLinearGroup.map_apply, diagonal_apply]
  split_ifs <;> simp

variable {k : Type} [Field k] [NumberField k]

def om (f : Form k) (g₀ : G k f.n) (g : G k 1) : ℂ := f.φ (blockScalarDiagonal f.n (GeneralLinearGroup.det g) * g₀)

theorem om_mul_right (f : Form k) (g₀ : G k f.n) (g x : G k 1) : om f g₀ (g * x) =
    f.φ (blockScalarDiagonal f.n (GeneralLinearGroup.det g) * g₀ * blockScalarDiagonal f.n (GeneralLinearGroup.det x)) := by
  unfold om; rw [map_mul, partialScalar_mul₆, mul_assoc, scalarMatrix_comm₃ (GeneralLinearGroup.det x) g₀, mul_assoc]

theorem om_mul_left (f : Form k) (g₀ : G k f.n) (x g : G k 1) : om f g₀ (x * g) =
    f.φ (blockScalarDiagonal f.n (GeneralLinearGroup.det x) * (blockScalarDiagonal f.n (GeneralLinearGroup.det g) * g₀)) := by
  unfold om; rw [map_mul, partialScalar_mul₆, mul_assoc]

theorem isCuspForm_om (f : Form k) (g₀ : G k f.n) (h0 : f.φ g₀ ≠ 0) : IsCuspForm (om f g₀) where
  cont := f.cusp.cont.comp ((continuous_dia_det 1 f.n).mul continuous_const)
  inv γ g := by
    rw [om_mul_left, GeneralLinearGroup.map_det, partialScalar_map]; exact f.cusp.inv _ _
  cen z := by
    obtain ⟨c, hc⟩ := f.cusp.cen z
    exact ⟨c, fun g => by rw [om_mul_left, det_dia_one₃, hc]; rfl⟩
  bdd := by
    obtain ⟨C, hC⟩ := f.cusp.bdd
    exact ⟨C, fun g => hC _⟩
  cusp i hi hi1 := absurd hi1 (by omega)
  ne h := h0 (by simpa [om, dia_one_eq_one] using congrFun h 1)

end GeneralLinearForms.Proofs₂.TwistCentralCharacter
