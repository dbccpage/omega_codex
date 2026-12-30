import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.ExponentBounds
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.Reduction
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift

theorem test_mono {h : ℝ} {r r' : ℕ} {b : ℝ} {η : ℝ → ℂ} (hT : Test h r b η) (hr : r' ≤ r) : Test h r' b η :=
  ⟨hT.1.of_le (by exact_mod_cast hr), hT.2.1, fun k hk ν => hT.2.2 k (hk.trans hr) ν⟩

theorem adm_mono {B : Base} {W : TowerWithFamilies B} {i : W.Fam} {Y : Set (Option B.Form)} {n₀ r r' : ℕ} {vdm : Bool}
    {ψ : Fin (hh B n₀) → Option B.Form} {η : Fin (hh B n₀) → ℝ → ℂ} {j : ℤ} (h : Adm W i Y n₀ r vdm ψ η j)
    (hr : r' ≤ r) : Adm W i Y n₀ r' vdm ψ η j :=
  ⟨h.1, h.2.1, h.2.2.1, fun a => ⟨(h.2.2.2 a).1, (h.2.2.2 a).2.1, test_mono (h.2.2.2 a).2.2 hr⟩⟩

theorem fin_arith (T X y₀ e₄ CJ KD KJ K₀ Ee Ec A E I₁ I₂ m : ℝ) (hT : 0 < T) (hX : 0 < X) (hy : 0 < y₀)
    (hKD : 0 ≤ KD) (hKJ : 0 ≤ KJ) (hK₀ : 0 ≤ K₀) (hEe : 0 ≤ Ee) (hEc : 0 ≤ Ec) (hA : 0 ≤ A) (hE0 : 0 ≤ E)
    (hE : E ≤ Ee * X ^ (y₀ * (m / 5))) (hI₁0 : 0 ≤ I₁) (hI₂0 : 0 ≤ I₂)
    (hI₁ : I₁ ≤ K₀ * (T ^ (e₄ * (3 * y₀ + 1)) * (A * T) * Ec * X ^ (y₀ / 20) / (3 * y₀)))
    (hI₂ : I₂ ≤ K₀ * (T ^ (e₄ * (3 * y₀ + 1)) * (A * T) * Ec * X ^ (y₀ / 20) / (3 * y₀))) :
    KD * (KJ * T ^ CJ) * E * (I₁ * I₂) ≤
      (KD * KJ * Ee * (K₀ * A * Ec / (3 * y₀)) ^ 2) * T ^ (CJ + 2 * (e₄ * (3 * y₀ + 1) + 1)) *
        X ^ (y₀ * (m / 5 + 1 / 10)) := by
  set Q := K₀ * (T ^ (e₄ * (3 * y₀ + 1)) * (A * T) * Ec * X ^ (y₀ / 20) / (3 * y₀))
  have hQ : 0 ≤ Q := by positivity
  have h1 : KD * (KJ * T ^ CJ) * E * (I₁ * I₂) ≤ KD * (KJ * T ^ CJ) * (Ee * X ^ (y₀ * (m / 5))) * (Q * Q) := by
    gcongr
  refine h1.trans (le_of_eq ?_)
  have eT : T ^ (CJ + 2 * (e₄ * (3 * y₀ + 1) + 1)) = T ^ CJ * (T ^ (e₄ * (3 * y₀ + 1)) * T) ^ 2 := by
    rw [show T ^ (e₄ * (3 * y₀ + 1)) * T = T ^ (e₄ * (3 * y₀ + 1) + 1) by rw [Real.rpow_add hT, Real.rpow_one],
      ← Real.rpow_natCast, ← Real.rpow_mul hT.le, ← Real.rpow_add hT]
    congr 1; push_cast; ring
  have eX : X ^ (y₀ * (m / 5 + 1 / 10)) = X ^ (y₀ * (m / 5)) * (X ^ (y₀ / 20)) ^ 2 := by
    rw [← Real.rpow_natCast (X ^ (y₀ / 20)), ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
    push_cast; ring_nf
  rw [eT, eX]
  simp only [Q]
  field_simp

end ArtinGaloisProofs.NonemptyConfigurationTerms
