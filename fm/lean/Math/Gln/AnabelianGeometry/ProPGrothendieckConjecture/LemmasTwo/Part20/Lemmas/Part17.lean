import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open ProPGrothendieck.IR
variable {Q E R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {O : Subgroup Q}
def coboundaryDefect (ψ : O →* R) (w : O → R) (q : O × O) : R := w q.1 * (ψ q.2 - 1) - w q.2 * (ψ q.1 - 1)
theorem mem_memberwiseBoundingCocycles_iff {ψ : O →* R} {𝓐 : Set (Subgroup Q)} {w : O → R} : w ∈ MemberwiseBoundingCocycles ψ 𝓐 ↔ w ∈ ContinuousTwistedCocycles ψ ∧ ∀ A ∈ 𝓐, ∀ y z : O, y.1 ∈ A → z.1 ∈ A → coboundaryDefect ψ w (y, z) = 0 := by
  simp only [MemberwiseBoundingCocycles, coboundaryDefect, sub_eq_zero, Set.mem_ofPred_eq]
theorem coboundaryDefect_smul_add_smul (ψ : O →* R) (a b : R) (w w' : O → R) (q) : coboundaryDefect ψ (a • w + b • w') q = a * coboundaryDefect ψ w q + b * coboundaryDefect ψ w' q := by
  simp only [coboundaryDefect, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem smul_add_smul_mem_boundingCocycles {ψ : O →* R} {𝓐 : Set (Subgroup Q)} {w w' : O → R} (a b : R) (h : w ∈ MemberwiseBoundingCocycles ψ 𝓐) (h' : w' ∈ MemberwiseBoundingCocycles ψ 𝓐) : a • w + b • w' ∈ MemberwiseBoundingCocycles ψ 𝓐 :=
  mem_memberwiseBoundingCocycles_iff.2 ⟨add_mem (Submodule.smul_mem _ _ (mem_memberwiseBoundingCocycles_iff.1 h).1) (Submodule.smul_mem _ _ (mem_memberwiseBoundingCocycles_iff.1 h').1), fun A m y z hy hz => by
    rw [coboundaryDefect_smul_add_smul, (mem_memberwiseBoundingCocycles_iff.1 h).2 A m y z hy hz, (mem_memberwiseBoundingCocycles_iff.1 h').2 A m y z hy hz, mul_zero, mul_zero, add_zero]⟩
def subgroupFamilyImage (k : MulAut Q) (𝓐 : Set (Subgroup Q)) : Set (Subgroup Q) := (fun A => A.map k.toMonoidHom) '' 𝓐
theorem subgroupFamilyImage_mul (k k' : MulAut Q) (𝓐 : Set (Subgroup Q)) : subgroupFamilyImage (k * k') 𝓐 = subgroupFamilyImage k (subgroupFamilyImage k' 𝓐) := by
  rw [subgroupFamilyImage, subgroupFamilyImage, subgroupFamilyImage, Set.image_image]
  exact Set.image_congr fun A _ => by rw [Subgroup.map_map]; rfl
theorem subgroupFamilyImage_one (𝓐 : Set (Subgroup Q)) : subgroupFamilyImage 1 𝓐 = 𝓐 := by
  rw [subgroupFamilyImage]
  exact (Set.image_congr fun A _ => Subgroup.map_id A).trans (Set.image_id _)
section
variable {χ : O →* R} {k : MulAut Q} {σ : R →+* R} {c : O → O} (hc : ∀ y, (c y).1 = k y) (hσ : ∀ y, σ (χ (c y)) = χ y)
include hc in
theorem restricted_automorphism_map_mul (u v : O) : c (u * v) = c u * c v := Subtype.ext (by simp [hc])
include hσ in
theorem coboundaryDefect_comp_comp (w : O → R) (y z : O) : coboundaryDefect χ (σ ∘ w ∘ c) (y, z) = σ (coboundaryDefect χ w (c y, c z)) := by
  simp only [coboundaryDefect, Function.comp_apply, map_sub, map_mul, map_one, hσ]
include hc hσ in
theorem comp_comp_mem_cocycles (cσ : Continuous σ) (cc : Continuous c) {w : O → R} (h : w ∈ ContinuousTwistedCocycles χ) : σ ∘ w ∘ c ∈ ContinuousTwistedCocycles χ :=
  mem_Zc_iff_continuous_cocycle.2 ⟨cσ.comp ((mem_Zc_iff_continuous_cocycle.1 h).1.comp cc), fun u v => by simp only [Function.comp_apply, restricted_automorphism_map_mul hc, (mem_Zc_iff_continuous_cocycle.1 h).2, map_add, map_mul, hσ]⟩
include hc hσ in
theorem comp_comp_mem_boundingCocycles_of_mem_image (cσ : Continuous σ) (cc : Continuous c) {𝓐 : Set (Subgroup Q)} {w : O → R} (h : w ∈ MemberwiseBoundingCocycles χ (subgroupFamilyImage k 𝓐)) : σ ∘ w ∘ c ∈ MemberwiseBoundingCocycles χ 𝓐 :=
  mem_memberwiseBoundingCocycles_iff.2 ⟨comp_comp_mem_cocycles hc hσ cσ cc (mem_memberwiseBoundingCocycles_iff.1 h).1, fun A m y z hy hz => by
    rw [coboundaryDefect_comp_comp hσ, (mem_memberwiseBoundingCocycles_iff.1 h).2 _ ⟨A, m, rfl⟩ (c y) (c z) ⟨y, hy, (hc y).symm⟩ ⟨z, hz, (hc z).symm⟩, map_zero]⟩
include hc hσ in
theorem mem_boundingCocycles_image_of_comp_comp_mem (iσ : Function.Injective σ) (sc : Function.Surjective c) {𝓐 : Set (Subgroup Q)} {w : O → R} (hw : w ∈ ContinuousTwistedCocycles χ) (h : σ ∘ w ∘ c ∈ MemberwiseBoundingCocycles χ 𝓐) : w ∈ MemberwiseBoundingCocycles χ (subgroupFamilyImage k 𝓐) :=
  mem_memberwiseBoundingCocycles_iff.2 ⟨hw, by
    rintro _ ⟨A, m, rfl⟩ y' z' ⟨a, ha, ea⟩ ⟨b, hb, eb⟩
    obtain ⟨y, rfl⟩ := sc y'
    obtain ⟨z, rfl⟩ := sc z'
    have e1 : y.1 = a := k.injective ((hc y).symm.trans ea.symm)
    have e2 : z.1 = b := k.injective ((hc z).symm.trans eb.symm)
    have := (mem_memberwiseBoundingCocycles_iff.1 h).2 A m y z (e1 ▸ ha) (e2 ▸ hb)
    rw [coboundaryDefect_comp_comp hσ] at this
    exact iσ (this.trans (map_zero σ).symm)⟩
end
def preservesAndLiftsToRing (α : E →* MulAut Q) (χ : O →* R) (e : E) : Prop := ∃ (σ σ' : R →+* R) (c c' : O → O), Continuous σ ∧ Continuous σ' ∧ Continuous c ∧ Continuous c' ∧ (∀ y, (c y).1 = α e y) ∧ (∀ y, (c' y).1 = α e⁻¹ y) ∧
  (∀ y, σ (χ (c y)) = χ y) ∧ (∀ y, σ' (χ (c' y)) = χ y) ∧ (∀ r, σ' (σ r) = r) ∧ ∀ r, σ (σ' r) = r
def splitsUpToFactor (χ : O →* R) (𝓧 𝓓 𝓥 : Set (Subgroup Q)) : Prop := ∃ δ : R, δ ≠ 0 ∧ ∀ w ∈ MemberwiseBoundingCocycles χ 𝓧, ∃ a ∈ MemberwiseBoundingCocycles χ 𝓓 ∩ MemberwiseBoundingCocycles χ 𝓧, δ • w - a ∈ MemberwiseBoundingCocycles χ 𝓥 ∩ MemberwiseBoundingCocycles χ 𝓧
def meetInCoboundaries (χ : O →* R) (𝓓 𝓥 : Set (Subgroup Q)) : Prop := ∀ w ∈ MemberwiseBoundingCocycles χ 𝓓 ∩ MemberwiseBoundingCocycles χ 𝓥, ∀ q, coboundaryDefect χ w q = 0
variable {α : E →* MulAut Q} {χ : O →* R} {e : E}
theorem boundingCocycles_subgroupFamilyImage_mono (g : preservesAndLiftsToRing α χ e) {𝓐 𝓐' : Set (Subgroup Q)} (h : MemberwiseBoundingCocycles χ 𝓐 ⊆ MemberwiseBoundingCocycles χ 𝓐') : MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) 𝓐) ⊆ MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) 𝓐') := by
  obtain ⟨σ, σ', c, c', cσ, -, cc, -, hc, hc', hσ, -, ss, -⟩ := g
  have sc : Function.Surjective c := fun y => ⟨c' y, Subtype.ext (by rw [hc, hc', map_inv, MulAut.apply_inv_self])⟩
  exact fun w hw => mem_boundingCocycles_image_of_comp_comp_mem hc hσ (Function.LeftInverse.injective ss) sc (mem_memberwiseBoundingCocycles_iff.1 hw).1 (h (comp_comp_mem_boundingCocycles_of_mem_image hc hσ cσ cc hw))
theorem exists_transport_boundingCocycles_image (g : preservesAndLiftsToRing α χ e) : ∃ (σ σ' : R →+* R) (c c' : O → O), (∀ r, σ' (σ r) = r) ∧ (∀ r, σ (σ' r) = r) ∧ (∀ y, c (c' y) = y) ∧ (∀ y, c' (c y) = y) ∧
    (∀ 𝓐 : Set (Subgroup Q), ∀ w ∈ MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) 𝓐), σ ∘ w ∘ c ∈ MemberwiseBoundingCocycles χ 𝓐) ∧ (∀ 𝓐 : Set (Subgroup Q), ∀ a ∈ MemberwiseBoundingCocycles χ 𝓐, σ' ∘ a ∘ c' ∈ MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) 𝓐)) ∧
    ∀ w y z, coboundaryDefect χ (σ ∘ w ∘ c) (y, z) = σ (coboundaryDefect χ w (c y, c z)) := by
  obtain ⟨σ, σ', c, c', cσ, cσ', cc, cc', hc, hc', hσ, hσ', ss, ss'⟩ := g
  have c1 : ∀ y, c (c' y) = y := fun y => Subtype.ext (by rw [hc, hc', map_inv, MulAut.apply_inv_self])
  have c2 : ∀ y, c' (c y) = y := fun y => Subtype.ext (by rw [hc', hc, map_inv, MulAut.inv_apply_self])
  refine ⟨σ, σ', c, c', ss, ss', c1, c2, fun 𝓐 w hw => comp_comp_mem_boundingCocycles_of_mem_image hc hσ cσ cc hw, fun 𝓐 a ha => ?_, coboundaryDefect_comp_comp hσ⟩
  refine mem_boundingCocycles_image_of_comp_comp_mem hc hσ (Function.LeftInverse.injective ss) (fun y => ⟨c' y, c1 y⟩) (comp_comp_mem_cocycles hc' hσ' cσ' cc' (mem_memberwiseBoundingCocycles_iff.1 ha).1) ?_
  rwa [show σ ∘ (σ' ∘ a ∘ c') ∘ c = a from funext fun y => by simp only [Function.comp_apply, ss', c2]]
theorem splitsUpToFactor_subgroupFamilyImage (g : preservesAndLiftsToRing α χ e) {𝓧 𝓓 𝓥 : Set (Subgroup Q)} (h : splitsUpToFactor χ 𝓧 𝓓 𝓥) : splitsUpToFactor χ (subgroupFamilyImage (α e) 𝓧) (subgroupFamilyImage (α e) 𝓓) (subgroupFamilyImage (α e) 𝓥) := by
  obtain ⟨σ, σ', c, c', ss, ss', c1, c2, f, b, -⟩ := exists_transport_boundingCocycles_image g
  obtain ⟨δ, δ0, H⟩ := h
  refine ⟨σ' δ, fun o => δ0 (by rw [← ss' δ, o, map_zero]), fun w hw => ?_⟩
  obtain ⟨a, ha, hb⟩ := H _ (f _ w hw)
  refine ⟨σ' ∘ a ∘ c', ⟨b _ a ha.1, b _ a ha.2⟩, ?_⟩
  rw [show σ' δ • w - σ' ∘ a ∘ c' = σ' ∘ (δ • (σ ∘ w ∘ c) - a) ∘ c' from funext fun y => by
    simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, ss, c1]]
  exact ⟨b _ _ hb.1, b _ _ hb.2⟩
theorem meetInCoboundaries_subgroupFamilyImage (g : preservesAndLiftsToRing α χ e) {𝓓 𝓥 : Set (Subgroup Q)} (h : meetInCoboundaries χ 𝓓 𝓥) : meetInCoboundaries χ (subgroupFamilyImage (α e) 𝓓) (subgroupFamilyImage (α e) 𝓥) := by
  obtain ⟨σ, σ', c, c', ss, ss', c1, c2, f, b, t⟩ := exists_transport_boundingCocycles_image g
  rintro w hw ⟨y, z⟩
  have := h _ ⟨f _ w hw.1, f _ w hw.2⟩ (c' y, c' z)
  rw [t, c1, c1] at this
  exact Function.LeftInverse.injective ss (this.trans (map_zero σ).symm)
theorem preserves_boundingCocycles_of_subset_image (ca : ∀ e, Continuous (α e)) {𝓐 : Set (Subgroup Q)} (h : MemberwiseBoundingCocycles χ 𝓐 ⊆ MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) 𝓐)) : Kw α χ (MemberwiseBoundingCocycles χ 𝓐) e := fun σ c cσ hc w hw =>
  comp_comp_mem_boundingCocycles_of_mem_image (fun y => (hc y).1) (fun y => (hc y).2) cσ (continuous_induced_rng.2 (((ca e).comp continuous_subtype_val).congr fun y => (hc y).1.symm)) (h hw)
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
