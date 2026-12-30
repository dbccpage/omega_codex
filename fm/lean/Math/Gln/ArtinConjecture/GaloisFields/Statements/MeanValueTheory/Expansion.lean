import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.ExpansionCollapseAssembly
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

section defs
variable {m r n : ℕ} (e₁ e₂ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ) (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ)
def IsAdmissibleGroupMap (s : Finset (Fin r)) (g : Fin m → Option (Fin r)) : Prop := ∀ a l, g a = some l → l ∈ s
def alv (s : Finset (Fin r)) (g : Fin m → Option (Fin r)) (θ : s → ℝ) (a : Fin m) : ℂ :=
  match g a with | none => 0 | some l => if h : l ∈ s then ((4 * W.ι i : ℝ) : ℂ) + θ ⟨l, h⟩ * I else 0
def Psi (s : Finset (Fin r)) (g : Fin m → Option (Fin r)) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ) : ℂ :=
  (∏ a, ∏ b, if a < b then pfG W (if g a = g b then 0 else α a + α b) (ξ a) (ξ b) else 1) *
  (∏ a, src W a₀ (α a) (ξ a)) *
  (∏ l, ∑ a, if l ∈ s then (if g a = some l then pr (lg l) (chG W (ξ a)) else 0)
    else pr (lg l) (sh (chG W (ξ a)) (α a))) *
  (∏ k, ∑ a, pr (med k) (sh (chG W (ξ a)) (α a))) * (∏ a, wt W c i (ξ a)) *
  W.placewiseMean i 1 (a₀ + ∑ a, sh (chG W (ξ a)) (α a)) * ∫ o, ∏ a, W.Γs i (α a) (kindPointMembers (ξ a)) o ∂W.μΩ i
def U (s : Finset (Fin r)) (g : Fin m → Option (Fin r)) : ℂ := ((2 * Real.pi : ℂ) ^ (m + s.card))⁻¹ * ∫ θ : s → ℝ,
  (∏ l, ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + θ l * I) * kk (((4 * W.ι i : ℝ) : ℂ) + θ l * I)) *
    ∑ᶠ (κ : Fin m → Kind B) (_ : (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R),
      ∫ t in Set.univ.pi fun a => rng W c i (κ a), Psi W c i a₀ med lg s g (fun a => pt W i M (κ a) (t a)) (alv W i s g θ)
def ReplacedLegsSummand (s : Finset (Fin r)) : ℂ := nu' W c i M fun l => aux' W c i e₂ M s.card fun gs =>
  if rkG ((0, l.flatMap kindPointMembers) :: gs) ≤ c.R then
    integrand W i a₀ ((s.sort).map lg) (List.ofFn med ++ ((sᶜ).sort).map lg) ((0, l.flatMap kindPointMembers) :: gs) else 0
end defs

def Collapse : Prop := MeanValueTheory.BasicEstimatesConjunction → A6.ContourWeightEstimate → A6.FactorApproximationEstimate →
  Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i _ => AllLegs c e₁ W nB i fun M a₀ n r med lg => ∀ m ≤ c.R,
    ∑ᶠ (d : Dg m r n) (_ : d.Valid), (-1) ^ d.s.card * term W c i e₁ e₂ M a₀ med lg d =
      ∑ s : Finset (Fin r), (-1) ^ s.card * ∑ g ∈ Finset.univ.filter (fun g : Fin m → Option (Fin r) => IsAdmissibleGroupMap s g),
        U W c i e₂ M a₀ med lg s g
def Group : Prop := MeanValueTheory.BasicEstimatesConjunction → A6.ContourWeightEstimate → A6.FactorApproximationEstimate →
  Ord fun _ c e₁ e₂ W nB => W.EventuallyWithUniformConstant fun i _ => AllLegs c e₁ W nB i fun M a₀ n r med lg => ∀ s : Finset (Fin r),
    ReplacedLegsSummand W c i e₂ M a₀ med lg s = ∑ m ∈ Finset.range (c.R + 1), ((m.factorial : ℂ))⁻¹ *
      ∑ g ∈ Finset.univ.filter (fun g : Fin m → Option (Fin r) => IsAdmissibleGroupMap s g), U W c i e₂ M a₀ med lg s g
def ExpansionOfCollapseGroup : Prop := Collapse → Group → MeanValueTheory.ExpandB
end ArtinGalois.ExpansionCollapseAssembly
