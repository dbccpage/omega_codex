import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetLocal.LocalTerm
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalZetaFourier

theorem hat_int {x : LF} {n : ℕ} (μ : Measure (x.G n)) [μ.IsHaarMeasure] (D : Ms x) (J J₀ : Subgroup (x.G n))
    (hJ : IsOpen (J : Set (x.G n))) (hJJ : J ≤ J₀) (hK : J₀ ≤ RamanujanSelberg.KO x.v n) (hμJ : μ J = 1)
    (κ : x.G n → ℂˣ) (f : Matrix (Fin n) (Fin n) x.K → ℂ) {σ τ : Irr x n} (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ)
    (a : σ.V) (b : τ.V)
    (hhat : ∀ l, (∀ g ∈ J₀, g.val = l → godementJacquetFourier D f l = (κ g : ℂ)⁻¹) ∧ ((∀ g ∈ J₀, g.val ≠ l) → godementJacquetFourier D f l = 0))
    (hinv : ∀ g x y, B (σ.π g x) (τ.π g y) = B x y) (hb : ∀ g ∈ J₀, τ.π g b = (κ g : ℂ) • b) (t : ℂ) :
    godementJacquetZeta₂ μ (godementJacquetFourier D f) (fun g => B (σ.π g⁻¹ a) b) t = (J.relIndex J₀ : ℂ) * B a b := by
  have hJ0 : IsOpen (J₀ : Set (x.G n)) := Subgroup.isOpen_mono hJJ hJ
  have e : (fun g : x.G n => godementJacquetFourier D f g.val * B (σ.π g⁻¹ a) b * ((‖g.val.det‖ : ℝ) : ℂ) ^ (t + ((n : ℂ) - 1) / 2)) =
      Set.indicator (J₀ : Set (x.G n)) (fun _ => B a b) := by
    funext g
    by_cases hg : g ∈ J₀
    · rw [Set.indicator_of_mem hg, (hhat g.val).1 g hg rfl, ArtinGaloisProofs.z6fact2.norm_det_eq_one_of_mem_KO (hK hg)]
      have hB : B (σ.π g⁻¹ a) b = (κ g : ℂ) * B a b := by
        have e1 : B (σ.π g⁻¹ a) b = B (σ.π g⁻¹ a) (τ.π g⁻¹ (τ.π g b)) := by
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
        rw [e1, hinv, hb g hg, map_smul, smul_eq_mul]
      rw [hB, Complex.ofReal_one, one_cpow, mul_one, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
    · rw [Set.indicator_of_notMem hg, (hhat g.val).2 fun g' hg' he => hg (by rwa [Units.ext he] at hg'),
        zero_mul, zero_mul]
  unfold godementJacquetZeta₂
  rw [e, integral_indicator_const _ hJ0.measurableSet]
  simp [Measure.real, measure_J0 μ J J₀ hJ hJJ hK, hμJ]

end ArtinGaloisProofs.LocalZetaFourier
