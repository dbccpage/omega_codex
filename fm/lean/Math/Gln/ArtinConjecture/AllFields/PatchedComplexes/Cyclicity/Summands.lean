import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Exterior
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.OneModule
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Ring
namespace ArtinAllFields.CyclicPatchedModules
open CategoryTheory Ideal
variable {A : Type} [CommRing A] {r p q : ℕ} {E X : Cx A} {Φ : Frame r E X}
  {u dL : Fin (r + 1) → A} {σ : Fin (r + 1)} {g j : ℤ} {𝔯 : Ideal A} {L : Bool → A} {L' : A} [IsLocalRing A] [IsNoetherianRing A]

theorem Frame.Over.theoremA (h : Φ.Over p q u σ g j 𝔯 L dL) (d : IsSimple p σ 𝔯 (L false) L' dL)
    (hq : L true - L false - q * L' ∈ 𝔯) : ∃ 𝔞, IsTop X ⊥ (j - g) 𝔞 ∧ IsFirst p u 𝔯 𝔞 (L false) dL ∧
      (IsThin p 𝔯 𝔞 (L false) ∨ Reg (𝔯 ⊔ span {(p : A), L false}) L' → IsLine X ⊥ (j - g) 𝔞 ∧ IsStep p q u σ 𝔯 𝔞 (L false) L' dL) := by
  obtain ⟨a, ne, un⟩ := d.unit
  have ex := h.exterior d hq
  obtain ⟨𝔞, t, eq, law⟩ := ex.first h.units h.cut.ffX ne un
  obtain ⟨e, x⟩ := h.top d hq t
  have mem : ∀ b, u b ∈ 𝔯 := fun b => by
    obtain ⟨v, -, -, hv⟩ := h.line.gen
    exact (hv _).1 (Submodule.mem_sup_right (Submodule.smul_mem_smul (subset_span ⟨b, rfl⟩) trivial))
  have f := IsFirst.of_one h.units.p_mem d mem un (le_sup_left.trans e.le) eq law
  refine ⟨𝔞, t, f, fun th => ?_⟩
  obtain ⟨l, cm, reg, free, pair⟩ := ex.one h.units h.cut.ffX ne un d.cm_quot t (th.elim id (f.thin h.units.toIsRoot d))
  exact ⟨l, f.step h.units.toIsRoot d un cm reg free pair x⟩

end ArtinAllFields.CyclicPatchedModules
