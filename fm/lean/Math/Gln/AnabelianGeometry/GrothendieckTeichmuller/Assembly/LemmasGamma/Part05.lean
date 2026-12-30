import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
def AssemblyAuxiliaryThird : Prop := Two fun m _ _ _ _ _ _ s D _ a a' => ∀ θ ρ rt w u c r t rt' w' u' c' r' t',
  a.Top θ ρ rt w u c r t → a'.Top θ ρ rt' w' u' c' r' t' →
  ProfiniteLoopLemmas.IsConjugateIn a'.H (ee s.E u) (lp u' m) → (∀ (x : Option D.S) n n', a.IsCuspPair θ ρ (x.map Subtype.val) (c x) n →
    a'.IsCuspPair θ ρ (x.map Subtype.val) (c' x) n' → ∃ h ∈ a'.H, h * ee s.E (c x) * h⁻¹ = lp (c' x) m ∧
      (h * ee s.E n * h⁻¹).2.1 = lp n'.2.1 m) → ∀ i, ∃ i', ∃ h ∈ a'.H,
    h * ee s.E (r i) * h⁻¹ = lp (r' i') m ∧ (h * ee s.E u * h⁻¹).2.1 = lp u'.2.1 m
def C5b : Prop := Two fun m _ _ _ _ _ _ s _ _ a a' => ∀ θ ρ rt w u c r t rt' w' u' c' r' t',
  a.Top θ ρ rt w u c r t → a'.Top θ ρ rt' w' u' c' r' t' →
  ∀ i i', ∀ h ∈ a'.H, h * ee s.E (r i) * h⁻¹ = lp (r' i') m →
    (h * ee s.E u * h⁻¹).2.1 = lp u'.2.1 m → h * ee s.E (a.Φ (t i)) * h⁻¹ = lp (a'.Φ (t' i')) m
theorem c5_of_c5a_c5b (ha : AssemblyAuxiliaryThird) (hb : C5b) : C5 := by
  intro m B K L _ _ _ s D y a a' hy θ ρ rt w u c r t rt' w' u' c' r' t' h1 h2
  exact ⟨ha m B K L s D y a a' hy θ ρ rt w u c r t rt' w' u' c' r' t' h1 h2,
    hb m B K L s D y a a' hy θ ρ rt w u c r t rt' w' u' c' r' t' h1 h2⟩
end PadicSections.GrothendieckTeichmullerTheory.Y
end
