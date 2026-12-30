import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CentralCharacterLaws.SplitPlace
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticSupercuspidal
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterFromLocal

theorem inj_of_loc {F : Type} [Field F] [NumberField F] {N : ℕ} {w : RamanujanSelberg.Pl F}
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N} (T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F N → ℂ)) (hT0 : T ≠ 0)
    (hTi : ∀ g y x, T (σ.π g y) x = T y (x * RamanujanSelberg.finitePlaceEmbedding w g)) : Function.Injective T := by
  have := σ.irr
  let W : Subrepresentation σ.π := ⟨LinearMap.ker T, fun g y hy => by
    rw [LinearMap.mem_ker] at hy ⊢
    funext x; rw [hTi, hy]; rfl⟩
  rcases eq_bot_or_eq_top W with h | h
  · exact LinearMap.ker_eq_bot.1 (congrArg Subrepresentation.toSubmodule h)
  · exact absurd (LinearMap.ker_eq_top.1 (congrArg Subrepresentation.toSubmodule h)) hT0

theorem diagonalElement_fullRank_mul {A : Type} [CommRing A] (N : ℕ) (z₁ z₂ : Aˣ) :
    (RamanujanSelberg.blockScalarDiagonal N (z₁ * z₂) : GL (Fin N) A) = RamanujanSelberg.blockScalarDiagonal N z₁ * RamanujanSelberg.blockScalarDiagonal N z₂ := by
  apply Units.ext
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply]

theorem diagonalElement_fullRank_one {A : Type} [CommRing A] (N : ℕ) : (RamanujanSelberg.blockScalarDiagonal N (1 : Aˣ) : GL (Fin N) A) = 1 := by
  apply Units.ext
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.one_apply]

theorem cc_of_loc {k : DworkFamily.St.Fld} [NumberField k] {N : ℕ} {w : RamanujanSelberg.Pl k} {φ : RamanujanSelberg.G k N → ℂ}
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) N} (hl : ArtinGalois.Aut.Loc w φ σ) :
    ∃ ω : (LocalCorrespondence.lf w).Kˣ →* ℂˣ, σ.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1 := by
  obtain ⟨_, T, hT0, hTi, hTc⟩ := hl
  have hinj := inj_of_loc T hT0 hTi
  obtain ⟨a0, ha0⟩ : ∃ a, T a ≠ 0 := by
    by_contra hc; push Not at hc; exact hT0 (LinearMap.ext hc)
  have hcf := (hTc a0 ha0).1
  obtain ⟨x0, hx0⟩ : ∃ x, T a0 x ≠ 0 := by
    by_contra hc; push Not at hc; exact ha0 (funext hc)
  let f : (LocalCorrespondence.lf w).Kˣ → ℂ := fun z => T a0 (x0 * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal N z)) / T a0 x0
  have descentField1 : ∀ z x, T a0 (x * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal N z)) = f z * T a0 x := by
    intro z x
    obtain ⟨c, hc⟩ := hcf.cen (ArtinGalois.AutomorphicHeckeAnalysis.Cen2.finitePlaceIdele w z)
    have e1 : ∀ y : RamanujanSelberg.G k N, y * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal N z) = RamanujanSelberg.blockScalarDiagonal N (ArtinGalois.AutomorphicHeckeAnalysis.Cen2.finitePlaceIdele w z) * y := by
      intro y
      rw [ArtinGaloisProofs.SplitCentralCharacter.jFin_scalar₂ w N z, ArtinGaloisProofs.SplitCentralCharacter.scalarGL_comm₂]
    rw [e1, hc]
    show c * T a0 x = T a0 (x0 * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal N z)) / T a0 x0 * T a0 x
    rw [e1, hc, mul_div_assoc, div_self hx0, mul_one]
  have f1 : f 1 = 1 := by
    show T a0 (x0 * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal N 1)) / T a0 x0 = 1
    rw [diagonalElement_fullRank_one, map_one, mul_one, div_self hx0]
  have fmul : ∀ z₁ z₂, f (z₁ * z₂) = f z₁ * f z₂ := by
    intro z₁ z₂
    have h1 : T a0 (x0 * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal N (z₁ * z₂))) = f z₂ * (f z₁ * T a0 x0) := by
      rw [diagonalElement_fullRank_mul, map_mul, ← mul_assoc, descentField1, descentField1]
    show T a0 (x0 * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal N (z₁ * z₂))) / T a0 x0 = f z₁ * f z₂
    rw [h1, div_eq_iff hx0]; ring
  let fh : (LocalCorrespondence.lf w).Kˣ →* ℂ := ⟨⟨f, f1⟩, fmul⟩
  refine ⟨fh.toHomUnits, ?_, ?_⟩
  · intro z
    have hval : ((fh.toHomUnits z : ℂˣ) : ℂ) = f z := rfl
    have ha : σ.π (RamanujanSelberg.blockScalarDiagonal N z) a0 = f z • a0 := hinj (by
      funext x
      rw [hTi, map_smul, Pi.smul_apply, smul_eq_mul, descentField1])
    have a0ne : a0 ≠ 0 := fun e => ha0 (by rw [e, map_zero])
    let A : σ.V →ₗ[ℂ] σ.V := σ.π (RamanujanSelberg.blockScalarDiagonal N z) - f z • LinearMap.id
    have hA : ∀ y, A y = σ.π (RamanujanSelberg.blockScalarDiagonal N z) y - f z • y := fun y => rfl
    let E : Submodule ℂ σ.V := LinearMap.ker A
    have hE : E = ⊤ := by
      refine ArtinGaloisProofs.EllipticImpliesSupercuspidal.orbit_span σ a0ne (fun g => ?_)
      show A (σ.π g a0) = 0
      rw [hA]
      have hc : σ.π (RamanujanSelberg.blockScalarDiagonal N z) (σ.π g a0) = σ.π g (σ.π (RamanujanSelberg.blockScalarDiagonal N z) a0) := by
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ArtinGaloisProofs.SplitCentralCharacter.scalarGL_comm₂]
      rw [hc, ha, map_smul, sub_self]
    intro a
    have : a ∈ E := hE ▸ Submodule.mem_top
    have h2 : A a = 0 := this
    rw [hA, sub_eq_zero] at h2
    rw [hval]; exact h2
  · have hle : ∀ z, ‖f z‖ ≤ 1 := by
      intro z
      obtain ⟨C, hC⟩ := hcf.bdd
      have hpow : ∀ m : ℕ, ‖f z‖ ^ m * ‖T a0 x0‖ ≤ C := by
        intro m
        have : f (z ^ m) = f z ^ m := map_pow fh z m
        have h3 := hC (x0 * RamanujanSelberg.finitePlaceEmbedding w (RamanujanSelberg.blockScalarDiagonal N (z ^ m)))
        rw [descentField1, this, norm_mul, norm_pow] at h3
        exact h3
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ‖T a0 x0‖ := norm_pos_iff.2 hx0
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (C / ‖T a0 x0‖) hlt
      have := hpow m
      rw [div_lt_iff₀ hpos] at hm
      linarith
    intro z
    show ‖f z‖ = 1
    have hprod : ‖f z‖ * ‖f z⁻¹‖ = 1 := by
      rw [← norm_mul, ← fmul, mul_inv_cancel, f1, norm_one]
    have h1 := hle z
    have h2 := hle z⁻¹
    have h3 := norm_nonneg (f z)
    have h4 := norm_nonneg (f z⁻¹)
    nlinarith

end ArtinGaloisProofs.CentralCharacterFromLocal
