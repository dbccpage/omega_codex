import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness

def MarkingsDifferByInner : Prop := ∀ j π π', Mark j π → Mark j π' → ∃ c : F2, ∀ a, π' a = c * π a * c⁻¹
def Main' : Prop := ∀ j : Qb →+* ℂ, (∃ π, Mark j π) ∧ ∀ π, Mark j π →
  (∀ σ, ∃! s : ProfiniteInt₃ × F2, IsGrothendieckTeichmullerPair s.1 s.2 ∧ Ind π σ (act s.1 s.2)) ∧
  ∀ m f, IsGrothendieckTeichmullerPair m f → ∃! σ, Ind π σ (act m f)

def io : F2 →ₜ* F2 := ev fx⁻¹ fy⁻¹
def M1 : Prop := ∀ j π π', Mark j π → Mark j π' →
  ∃ α : F2 →ₜ* F2, Function.Bijective α ∧ ∀ a, π' a = α (π a)
def RingMapsConjugate : Prop := ∀ j L L', GaloisActionOnCovers.IsRingMapOverConstants j L → GaloisActionOnCovers.IsRingMapOverConstants j L' → L tt = L' tt →
  ∃ a : GeometricGaloisGroup₂, ∀ w ∈ GaloisActionOnCovers.IntegralOverRatPolynomial, L' w = L (a.1 w)
def M2 : Prop := ∀ j π π' (α : F2 →ₜ* F2), Mark j π → Mark j π' → (∀ a, π' a = α (π a)) →
  IsConj fx (α fx) ∧ IsConj fy (α fy)
def M3 : Prop := ∀ j π π' (α : F2 →ₜ* F2), Mark j π → Mark j π' → (∀ a, π' a = α (π a)) →
  ∃ h, ∀ w, α (io w) = h * io (α w) * h⁻¹
def M4 : Prop := ∀ g : F2, io g = g → g = 1
def M5 : Prop := ∀ α : F2 →ₜ* F2, IsConj fx (α fx) → IsConj fy (α fy) →
  (∃ h, ∀ w, α (io w) = h * io (α w) * h⁻¹) → ∃ c, ∀ w, α w = c * w * c⁻¹
def M6 : Prop := ∀ (π π' : GeometricGaloisGroup₂ →ₜ* F2) (c : F2) σ (e : F2 →ₜ* F2), Function.Surjective π →
  (∀ a, π' a = c * π a * c⁻¹) → Ind π σ e → Ind π' σ e
def l1 : Prop := GaloisActionOnCovers.GaloisAlgebraStatementA → M1
def lT : Prop := GaloisActionOnCovers.AV → GaloisActionOnCovers.GaloisAlgebraStatementA → GaloisActionOnCovers.FixedElementIsPolynomialQuotient → RingMapsConjugate
def l2 : Prop := GaloisActionOnCovers.AV → GaloisActionOnCovers.GaloisAlgebraStatementA → GaloisActionOnCovers.ValuationStatement₂ → RingMapsConjugate → M2
def l3 : Prop := GaloisActionOnCovers.AV → M3
def l5 : Prop := ProfiniteBraidAction.Cen → M4 → M5

theorem mk_of (a : M1) (b : M2) (c : M3) (e : M5) : MarkingsDifferByInner := fun j π π' h h' => by
  obtain ⟨α, -, hα⟩ := a j π π' h h'
  obtain ⟨u, hu⟩ := e α (b j π π' α h h' hα).1 (b j π π' α h h' hα).2 (c j π π' α h h' hα)
  exact ⟨u, fun g => by rw [hα, hu]⟩

theorem main'_of (k : MarkingsDifferByInner) (s : M6) (h : Main) : Main' := fun j => by
  obtain ⟨π, hπ, h1, h2⟩ := h j
  refine ⟨⟨π, hπ⟩, fun π' hπ' => ?_⟩
  obtain ⟨c, hc⟩ := k j π π' hπ hπ'
  obtain ⟨d, hd⟩ := k j π' π hπ' hπ
  have e : ∀ σ m f, Ind π' σ (act m f) ↔ Ind π σ (act m f) := fun σ m f =>
    ⟨s π' π d σ _ hπ'.onto hd, s π π' c σ _ hπ.onto hc⟩
  simp only [e]
  exact ⟨h1, h2⟩

end PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
