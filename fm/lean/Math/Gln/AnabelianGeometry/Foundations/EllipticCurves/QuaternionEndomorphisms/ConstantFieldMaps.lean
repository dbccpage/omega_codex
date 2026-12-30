import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.QuaternionEndomorphisms.MatrixUnitPoints
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.Pushforward
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.Pullback
noncomputable section
open Classical
namespace PadicSections.G.LtL_T2_I
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.ArtinSchreierPicard

section S
variable {l : ℕ} {κ F K L : Type} [Field κ] [Field F] [Field K] [Field L] [Algebra κ F] [Algebra κ K]
  [Algebra K L] [Algebra F L]

theorem k_side (hE2 : E2) (hE3 : E3) (hT1 : PadicSections.G.LocalCurveModels.T1) (hX1 : X1) [IsAlgClosed κ] [IsAlgClosed K]
    (hXt : IsConstantFieldExtension₄ l κ F K L) {a : κ} {ε : ℤˣ} (hS : IsSupersingularParameter l ε a) {u0 : PtL a F} (hNc : IsNonconstantPoint a u0) (uE : PtL a F) :
    ∃ (r : ℕ) (δ : AddMonoid.End (Pt (algebraMap κ K a))), IsRationalEndomorphism (algebraMap κ K a) (Set.range (algebraMap κ K)) δ ∧
      ∀ P : Pt a, δ (ct a P) = l ^ r • (ct a (pu a uE (pl a u0 P)) : PtL a K) := by
  have ha : IsLegendreParameter a := hS.1
  have hF : IsFunField κ F := hXt.2.2.2.2.2.1
  have hL : IsFunField K L := hXt.2.2.2.2.2.2.1
  have hE : PadicSections.V.IsConstantFieldExtension κ F K L := hXt.2.2.2.2.2.2.2.1
  have hx : ∀ c, algebraMap F L (algebraMap κ F c) = algebraMap K L (algebraMap κ K c) := hXt.2.2.2.2.2.2.2.2
  obtain ⟨⟨ψ, -, hW⟩, -⟩ := hX1 l κ F K L hXt
  let Wp : HPlace κ F → HPlace K L := fun W => (hW W).1.exists.choose
  have hWp : ∀ W, (Wp W).1.comap (algebraMap F L) = W.1 := fun W => (hW W).1.exists.choose_spec
  have hψ : ∀ W, ψ (QuotientAddGroup.mk (Finsupp.single W 1)) = QuotientAddGroup.mk (Finsupp.single (Wp W) 1) :=
    fun W => ((hW W).2 (Wp W) (hWp W)).2
  have hUn : ∀ W t, IsUnif W t → IsUnif (Wp W) (algebraMap F L t) := fun W t ht => ((hW W).2 (Wp W) (hWp W)).1 t ht
  have hsurj : ∀ Q : HPlace K L, Q.1.comap (algebraMap F L) ≠ ⊤ → ∃ W, Wp W = Q := by
    intro Q hQ
    let W : HPlace κ F := ⟨Q.1.comap (algebraMap F L), fun c => by
      show algebraMap F L (algebraMap κ F c) ∈ Q.1; rw [hx]; exact Q.2.1 _, hQ⟩
    exact ⟨W, (hW W).1.unique (hWp W) rfl⟩
  let tr : PtL a F → PtL (algebraMap κ K a) L := fun v =>
    im (algebraMap K L (algebraMap κ K a)) (fun x x' => algebraMap F L x = x') v
  have hRt : ∀ v, HasCoordsIn₂ (Set.range (algebraMap F L)) (tr v) := fun v => ConstantExtensionPoints.hasCoordsIn_range_image (algebraMap F L) (hx a) v
  have hNc0 : IsNonconstantPoint (algebraMap κ K a) (tr u0) := ConstantExtensionPoints.isNonconstantPoint_image hx hE a u0 hNc
  obtain ⟨r, hr⟩ := (hT1 l κ F K L hXt a ε hS (tr uE) (hRt uE)).1 (tr u0) (hRt u0) hNc0
  refine ⟨r, _, hr, fun P => ?_⟩
  change l ^ r • (pu (algebraMap κ K a) (tr uE)) (pl (algebraMap κ K a) (tr u0) (ct a P)) = _
  rw [ConstantExtensionPoints.pullback_class_constantExtension hx hE3 hF hL hE a ha ψ Wp hWp hsurj hUn hψ u0 hNc P,
    ConstantExtensionPoints.pushforward_image_eq_constPoint hx hE2 hF hL a ha ψ Wp hWp hψ uE]

end S
end PadicSections.G.LtL_T2_I
