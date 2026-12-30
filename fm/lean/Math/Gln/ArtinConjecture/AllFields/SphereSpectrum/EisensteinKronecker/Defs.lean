import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.JoinDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.SchwartzFunctions
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.SphericalCochains
noncomputable section
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open PerfectRings CategoryTheory
variable {p : ℕ} [Fact p.Prime] {E k J H Y Y' : Type} [Field E] [CharZero E] [Fintype J] [DecidableEq J] [Field k] [CharP k p] [PerfectRing k p]
  [Algebra (ZMod p) k] [Group H] [TopologicalSpace Y] [TopologicalSpace Y'] {r : GL J E →* GL J E}
  (𝔟 : Type) [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟]

def glAct : GL J E →* (J → 𝔟) ≃ₜ (J → 𝔟) := mkAct (fun γ => mat 𝔟 γ.val) mat_one (fun _ _ _ => (mat_mat _ _ _).symm) fun _ => map_continuous _

variable [One 𝔟]

def affAct : TwistedAffineMap r →* (J → 𝔟) ≃ₜ (J → 𝔟) := mkAct (fun a y => line 𝔟 a.v 1 + mat 𝔟 (r a.γ).val y) (fun _ => by ext; simp [line_apply])
  (fun _ _ _ => by ext; simp [mat_line, mat_mat, line_apply, add_smul, add_assoc]) (by fun_prop)

def prodAct (a : H →* Y ≃ₜ Y) (b : H →* Y' ≃ₜ Y') : H →* (Y × Y') ≃ₜ (Y × Y') := .mk' (fun γ => (a γ).prodCongr (b γ)) fun _ _ => by simp only [map_mul]; rfl

variable (p) in
abbrev schwartzBarResolution (a : H →* Y ≃ₜ Y) (O : Set Y) (h : ∀ γ, Set.MapsTo (a γ) O O := by exact fun _ _ _ => trivial) :=
  Fam.bar (p := p) (.smul H H) (.ofRep (scRep a (.trivial (ZMod p) H (ZMod p)) O h) fun _ => scRep_mean .id)

variable (p) in
abbrev chr (ω : H →* k) : MeanDiagram p fun _ : SingleObj H => k := .ofRep ((Algebra.lmul k k : k →* Module.End k k).comp ω) fun γ => IsMean₂.mul.right (ω γ)

def OnTorus (a : TwistedAffineMap r →* Y ≃ₜ Y) (n : ℕ) (c : List (TwistedAffineMap r) → SchwartzSubmodule₂ (ZMod p) (ZMod p) (.univ : Set Y) → k) : Prop :=
  ∃ (t : Fin n → J → E) (f : SchwartzSubmodule₂ (ZMod p) (ZMod p) .univ), (∀ i y, f.1 (a ⟨t i, 1⟩ y) = f.1 y) ∧ Kron.kuhn (c · f) (fun T => ⟨∑ i ∈ T, t i, 1⟩) ≠ 0

variable (k) in
def IsTwist [StableData p] [Stable p] (L : Pic p (GL J E)) : Prop := ∀ (ω : GL J E →* k) c,
  (schwartzBarResolution p (affAct (r := .id _) 𝔟) .univ).IsCocycle (chr p (ω.comp TwistedAffineMap.lin)).toDg (Fintype.card J) (fun _ => c) → OnTorus (affAct 𝔟) (Fintype.card J) c →
    (schwartzBarResolution p (affAct (r := .id _) 𝔟) .univ).Spherical (chr p (ω.comp TwistedAffineMap.lin)) (Pic.comap TwistedAffineMap.lin L) (Fintype.card J) fun _ => c

def inverseDetCharacter (χ : Eˣ →* k) : GL J E →* k := χ.comp Matrix.GeneralLinearGroup.det⁻¹

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
