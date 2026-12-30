import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.DoubleCosets
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Spherical.NormalisedTrace
noncomputable section
namespace ArtinSoluble.SphericalTraceIntegrality
open ArtinGalois.Fam Filter Topology Module
open DworkFamily.St (Ql)
variable [CanP] {B : ArtinGalois.Fam.Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ₀ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ₀} {w : RamanujanSelberg.Pl D.K}

def IsHeckeInterpolated (z : Ap 𝓕 → ℕ → Ql B.p) : Prop := ∃ a, ∀ j, Tendsto (z j) (hyperfilter ℕ) (𝓝 (j.x a))

theorem IsHeckeInterpolated.cancel {z : Ap 𝓕 → ℕ → Ql B.p} (o : c.O) (ne : o ≠ 0) (h : IsHeckeInterpolated fun j n => o * z j n) : ∀ᶠ k in atTop, IsHeckeInterpolated fun j n => (B.p : Ql B.p) ^ k * z j n := by
  obtain ⟨a, h⟩ := h
  have lt : ‖(B.p : Ql B.p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[B.p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).div_const o.1).norm.eventually_le_const (u := 1) (by simp)] with k le
  let b : c.O := ⟨B.p ^ k / o, show _ ∈ c.Ep from div_mem (pow_mem (natCast_mem _ _) _) o.2.1, le⟩
  refine ⟨algebraMap (WeightDiamondIwasawaAlgebra D c) _ (algebraMap _ _ b) * a, fun j => ?_⟩
  rw [map_mul, ← RingHom.comp_apply j.x, j.appr.1.2.2.1]
  exact ((h j).const_mul b.1).congr fun n => by rw [← mul_assoc, div_mul_cancel₀ _ (by simpa using ne)]

end ArtinSoluble.SphericalTraceIntegrality
