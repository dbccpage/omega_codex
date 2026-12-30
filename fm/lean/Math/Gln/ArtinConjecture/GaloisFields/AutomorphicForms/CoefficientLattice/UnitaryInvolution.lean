import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CoefficientLattice.WeylLatticeBound
import Gln.ArtinConjecture.GaloisFields.LocalFields.LocalNorm.NormRelation
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open NumberField IsDedekindDomain AutomorphyLiftingStatement LocalLiftingRing
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.CoefficientPlaceEmbedding
variable {p : ℕ} [hp : Fact p.Prime]

theorem map_diagonal_inv {R S : Type} [CommRing R] [CommRing S] {N : ℕ} (φ : R →+* S) (t : Fin N → Rˣ) :
    Matrix.GeneralLinearGroup.map φ (SymplecticTransfer.dg t)⁻¹ = SymplecticTransfer.dg (fun r => Units.map φ.toMonoidHom (t r)⁻¹) := by
  ext i j
  show (Matrix.diagonal fun i => ((t i)⁻¹ : Rˣ).val).map φ i j =
    Matrix.diagonal (fun r => (Units.map φ.toMonoidHom (t r)⁻¹).val) i j
  rw [Matrix.diagonal_map (map_zero φ)]
  rfl


theorem norm_u {k : Type} [Field k] [NumberField k] (w : HeightOneSpectrum (𝓞 k))
    (h1 : (p : 𝓞 k) ∈ w.asIdeal) (h2 : (p : 𝓞 k) ∉ w.asIdeal ^ 2) (ex : w.adicCompletion k →+* Ql p)
    (hex : ∀ x, Valued.v x ≤ 1 ↔ ‖ex x‖ ≤ 1) (m : ℤ) :
    ‖((Units.map ex.toMonoidHom ((SymplecticTransfer.unif w ^ m)⁻¹) : (Ql p)ˣ) : Ql p)‖ = (p : ℝ) ^ m := by
  show ‖ex (((SymplecticTransfer.unif w ^ m)⁻¹ : (w.adicCompletion k)ˣ) : w.adicCompletion k)‖ = _
  rw [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, map_inv₀, map_zpow₀, norm_inv, norm_zpow,
    norm_ext_unif w h1 h2 ex hex, inv_zpow, inv_inv]

theorem prod_p (κ b k : ℕ) (hκ : 0 < κ) (hk : k ≤ 2 * b + 1) (a : Fin (2 * b + 1) → ℤ)
    (ha : ∀ r, a r = ((κ : ℤ) - 1) * ((b : ℤ) - (r : ℕ))) :
    ∏ r : Fin (2 * b + 1), ((p : ℝ) ^ (if (r : ℕ) < k then (1 : ℤ) else 0)) ^ a r =
      (p : ℝ) ^ ((κ - 1) * k * (2 * b + 1 - k) / 2) := by
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  simp_rw [← zpow_mul]
  rw [zpow_sum'' p0, ← zpow_natCast, ← sum_a κ b k hκ hk]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [ha]

theorem int_integralGLSubgroup {k : Type} [Field k] [NumberField k] {w : HeightOneSpectrum (𝓞 k)} {N : ℕ}
    (ex : w.adicCompletion k →+* Ql p) (hex : ∀ x, Valued.v x ≤ 1 ↔ ‖ex x‖ ≤ 1)
    (x : GL (Fin N) (w.adicCompletion k)) (hx : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) :
    ∀ r s, ‖(Matrix.GeneralLinearGroup.map ex x).val r s‖ ≤ 1 ∧
      ‖((Matrix.GeneralLinearGroup.map ex x)⁻¹).val r s‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_integralGLSubgroup.1 hx
  intro r s
  rw [← map_inv]
  refine ⟨(hex _).1 ?_, (hex _).1 ?_⟩
  · have := (ArtinGaloisProofs.LocalNormPrimesOver.vle w (x.val r s) 1).2 (by rw [norm_one]; exact h1 r s)
    rwa [map_one] at this
  · have := (ArtinGaloisProofs.LocalNormPrimesOver.vle w ((x⁻¹).val r s) 1).2 (by rw [norm_one]; exact h2 r s)
    rwa [map_one] at this

theorem scalar_map {n : Type} [Fintype n] [DecidableEq n] {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (c : R) : (Matrix.scalar n c).map f = Matrix.scalar n (f c) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem unit_flip {E : Type} [Field E] [NumberField E] [IsCMField E] {B : Type} [DivisionRing B] [Algebra E B]
    [StarRing B] [StarModule E B] {N : ℕ} (A : UnitaryTraceComparison.Arch N (E := E) B) (i : A.I) (γ : unitary B) :
    invTransposeHom₂ (Units.map ((RingHom.mapMatrix (starRingEnd ℂ)).comp (A.ψ i)).toMonoidHom (Unitary.toUnits γ)) =
      Units.map (A.ψ i).toMonoidHom (Unitary.toUnits γ) := by
  ext r s
  rw [invTransposeHom_val, ← map_inv]
  show ((A.ψ i (((Unitary.toUnits γ)⁻¹ : Bˣ) : B)).map (starRingEnd ℂ)) s r = A.ψ i (γ : B) r s
  rw [show (((Unitary.toUnits γ)⁻¹ : Bˣ) : B) = star (γ : B) from rfl, A.adj]
  simp [Matrix.conjTranspose_apply]

end ArtinGaloisProofs.CoefficientPlaceEmbedding
