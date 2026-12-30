import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.RootsFieldCardinality

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (p l : ℕ) [hp : Fact p.Prime] (D : Datum K)

abbrev constantsRatFuncField (e1 : D.Om → RatFuncZModClosure p) (m b : ℕ) : IntermediateField (RatFunc (ZMod p)) (RatFuncZModClosure p) :=
  IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' LevelConstants p l D m b)

theorem galois_mem_image_levelConstants (e1 : D.Om → RatFuncZModClosure p) (hE : IsConstantFieldEmbedding p D e1) (m b : ℕ) (g : RatFuncZModGaloisGroup p) (a : ProfiniteInteger)
    (ha : CDegIs p g a) (c : D.Om) (hc : c ∈ LevelConstants p l D m b) : g (e1 c) ∈ e1 '' LevelConstants p l D m b := by
  obtain ⟨N, hN, hcN⟩ := hE.2.1 hc.2
  have hN' : 0 < N := hN
  have h1 := ha ⟨N, hN'⟩ _ (hE.2.1 hc.2) hcN
  rw [h1, ← FrobeniusValueDerivation.e1_pow p D e1 hE hc.2]
  exact ⟨_, ⟨pow_mem hc.1 _, FrobeniusValueDerivation.algebraicConstants_pow_mem p D hc.2 _⟩, rfl⟩

theorem galois_mem_constantsRatFuncField (e1 : D.Om → RatFuncZModClosure p) (hE : IsConstantFieldEmbedding p D e1) (m b : ℕ) (deg : RatFuncZModGaloisGroup p → ProfiniteInteger)
    (hdeg : ∀ x, CDegIs p x (deg x)) (g : RatFuncZModGaloisGroup p) (y : RatFuncZModClosure p) (hy : y ∈ constantsRatFuncField p l D e1 m b) :
    g y ∈ constantsRatFuncField p l D e1 m b := by
  have hle : constantsRatFuncField p l D e1 m b ≤ (constantsRatFuncField p l D e1 m b).comap g.toAlgHom := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, hc, rfl⟩
    exact IntermediateField.subset_adjoin _ _ (galois_mem_image_levelConstants p l D e1 hE m b g (deg g) (hdeg g) c hc)
  exact hle hy

theorem conj_mem_levelSubgroup (e1 : D.Om → RatFuncZModClosure p) (hE : IsConstantFieldEmbedding p D e1) (m b : ℕ) (deg : RatFuncZModGaloisGroup p → ProfiniteInteger)
    (hdeg : ∀ x, CDegIs p x (deg x)) (g x : RatFuncZModGaloisGroup p) (hx : x ∈ LevelConstantsFixingSubgroup p l D e1 m b) :
    g * x * g⁻¹ ∈ LevelConstantsFixingSubgroup p l D e1 m b := by
  show g * x * g⁻¹ ∈ (constantsRatFuncField p l D e1 m b).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have h1 := galois_mem_constantsRatFuncField p l D e1 hE m b deg hdeg g⁻¹ y hy
  have h2 := (IntermediateField.mem_fixingSubgroup_iff _ x).1 hx _ h1
  simp only [AlgEquiv.mul_apply, h2]
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

end G
end PadicSections
