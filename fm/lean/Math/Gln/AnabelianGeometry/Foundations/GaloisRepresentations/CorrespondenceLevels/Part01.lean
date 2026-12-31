import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Levels
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.CommonExtension
import Gln.AnabelianGeometry.Foundations.LocalFields.UniformizerAndResidueField.Main
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_Uf_even_power {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) : ∃ (ϖ : k.1) (f : ℕ), HilbertFormsHodgeTate.IsUniformizerWithResiduePower k ϖ (l ^ (2 * f)) := by
  obtain ⟨-, -, ϖ, q, ⟨h0, h1, ⟨f, hf, hq⟩, h3⟩, -⟩ := PadicSections.G.LocalFieldUniformizerData.U0_of l k
  refine ⟨ϖ, f, h0, h1, ⟨2 * f, by omega, rfl⟩, fun a ha => ⟨(h3 a ha).1, fun hle => ?_⟩⟩
  have e : l ^ (2 * f) = q * q := by rw [hq, two_mul, pow_add]
  have hb : a ^ q ∈ k.1 := pow_mem ha q
  have hble : ‖a ^ q‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hle
  have e2 : a ^ (l ^ (2 * f)) - a = ((a ^ q) ^ q - a ^ q) + (a ^ q - a) := by rw [e, pow_mul]; ring
  rw [e2]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ((h3 _ hb).2 hble) ((h3 a ha).2 hle))

theorem existsLevelField_holds (hG3 : G3) (hP4 : P4) : ExistsLevelField := by
  intro l _ Ω κ _ _ b e ε ks hl hS
  obtain ⟨k₀, hk₀⟩ := hG3 l Ω κ b e ε hl hS
  obtain ⟨k1, hN, hk1⟩ := exists_common_extension_field k₀ ![ks]
  obtain ⟨ϖ, f, hU⟩ := exists_Uf_even_power k1
  obtain ⟨R, hR, ⟨P⟩⟩ := hP4 l f k1 ϖ hU
  let _ := hR
  exact ⟨k1, _, f, R, hR, P, hk1 0, (hk₀ k1 _ f R P).1 hN.1⟩

end PadicSections.G.LocalCurveModels
