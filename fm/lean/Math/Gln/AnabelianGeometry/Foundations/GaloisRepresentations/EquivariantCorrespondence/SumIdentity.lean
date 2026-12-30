import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.SpanAsImage
noncomputable section
namespace PadicSections.G.LocalCurveModels
theorem weighted_sum_apply_eq_smul {R ι W W' Zs Ze Zt : Type} [CommRing R] [Fintype ι] [AddCommGroup W] [AddCommGroup W']
    [AddCommGroup Zs] [AddCommGroup Ze] [AddCommGroup Zt] [Module R W] [Module R W'] [Module R Zs] [Module R Ze]
    [Module R Zt] {m : ι → ℕ} (Jv : ∀ s, Fin (m s) → Zs →ₗ[R] Ze) (Jt : ι → Zt →ₗ[R] Ze) (Jp : ι → Ze →ₗ[R] Zt)
    (io : W →ₗ[R] Zs) (io' : W' →ₗ[R] Zt) (ps : W →ₗ[R] W') (Nv Ns tt : ι → ℤ) (Nb : ℤ) (N0 : ℕ)
    (hRel : ∀ s, Ns s • (Jt s ∘ₗ io' ∘ₗ ps) = (∑ i, Jv s i) ∘ₗ io) (htt : ∀ s, tt s * (Nv s * Ns s) = Nb)
    (hU : ∀ x, N0 • io' (ps x) = ∑ s, Jp s (Jt s (io' (ps x)))) :
    ∀ x, ∑ s, tt s • Jp s ((∑ i, Nv s • Jv s i) (io x)) = io' ((Nb * N0) • ps x) := by
  intro x
  have h1 : ∀ s, tt s • Jp s ((∑ i, Nv s • Jv s i) (io x)) = Nb • Jp s (Jt s (io' (ps x))) := by
    intro s
    have hr := LinearMap.congr_fun (hRel s) x
    simp only [LinearMap.smul_apply, LinearMap.comp_apply] at hr
    have hJs : (∑ i, Nv s • Jv s i) (io x) = Nv s • (∑ i, Jv s i) (io x) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
    rw [hJs, ← hr, map_zsmul, map_zsmul, smul_smul, smul_smul, mul_assoc, htt s]
  rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.smul_sum, ← hU, map_zsmul, mul_smul, natCast_zsmul]
end PadicSections.G.LocalCurveModels
