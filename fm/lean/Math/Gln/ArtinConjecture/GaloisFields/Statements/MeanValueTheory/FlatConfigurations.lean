import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BlockLabelling
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.NestingAssembly
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def groupsOfFlatConfig {k : ℕ} (ms : Fin k → ℕ) (α : Fin k → ℂ) (ξ : Fin (∑ j, ms j) → KindPoint B) : List (Grp B) :=
  List.ofFn fun j => (α j, (List.ofFn fun a : Fin (ms j) => ξ (finSigmaFinEquiv ⟨j, a⟩)).flatMap kindPointMembers)
def innerPairFactors {k : ℕ} (ms : Fin k → ℕ) (ξ : Fin (∑ j, ms j) → KindPoint B) : ℂ :=
  ∏ a, ∏ b, if a < b ∧ (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm b).1 then pfG W 0 (ξ a) (ξ b) else 1
def gv {r : ℕ} (s : Finset (Fin r)) (θ : s → ℝ) (j : Fin (s.card + 1)) : ℂ :=
  match blk s j with | none => 0 | some l => if h : l ∈ s then ((4 * W.ι i : ℝ) : ℂ) + θ ⟨l, h⟩ * I else 0

def Point : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → ∀ (i : W.Fam) {n r : ℕ} (a₀ : B.P → ℂ)
  (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ), (∀ p : B.P, nm (bar p) = nm p) → (∃ F : Finset B.P, ∀ p ∉ F, a₀ p = 0 ∧ (∀ k, med k p = 0) ∧ ∀ k, lg k p = 0) →
  ∀ (s : Finset (Fin r)) (ms : Fin (s.card + 1) → ℕ) (θ : s → ℝ) (ξ : Fin (∑ j, ms j) → KindPoint B),
    innerPairFactors W ms ξ * (∏ a, wt W c i (ξ a)) *
      integrand W i a₀ ((s.sort).map lg) (List.ofFn med ++ ((sᶜ).sort).map lg) (groupsOfFlatConfig ms (gv W i s θ) ξ) =
    Psi W c i a₀ med lg s (canon s ms) ξ (alv W i s (canon s ms) θ)

def Nest : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → ∀ (i : W.Fam) (M : Set B.Form) (e₂ : ℝ),
  0 < W.T i → Integrable (fun t : ℝ => kk (((4 * W.ι i : ℝ) : ℂ) + t * I)) → {κ : Kind B | IsAdmissibleKind W c i M κ}.Finite →
  (∃ K, ∀ κ, IsAdmissibleKind W c i M κ → ∀ t ∈ rng W c i κ, ‖wt W c i (pt W i M κ t)‖ ≤ K) →
  (∃ K, ∀ κ κ', IsAdmissibleKind W c i M κ → IsAdmissibleKind W c i M κ' → ∀ t ∈ rng W c i κ, ∀ t' ∈ rng W c i κ',
    ‖pfG W 0 (pt W i M κ t) (pt W i M κ' t')‖ ≤ K) →
  (∀ κ, IsAdmissibleKind W c i M κ → Measurable fun t => wt W c i (pt W i M κ t)) →
  (∀ κ κ', IsAdmissibleKind W c i M κ → IsAdmissibleKind W c i M κ' → Measurable fun q : ℝ × ℝ => pfG W 0 (pt W i M κ q.1) (pt W i M κ' q.2)) →
  ∀ {r : ℕ} (s : Finset (Fin r)) (F : List (Grp B) → ℂ), (∀ gs, c.R < rkG gs → F gs = 0) →
  (∀ (ms : Fin (s.card + 1) → ℕ) (κ : Fin (∑ j, ms j) → Kind B), (∀ a, IsAdmissibleKind W c i M (κ a)) →
    Measurable fun q : (s → ℝ) × (Fin (∑ j, ms j) → ℝ) => F (groupsOfFlatConfig ms (gv W i s q.1) fun a => pt W i M (κ a) (q.2 a))) →
  (∃ K, ∀ (ms : Fin (s.card + 1) → ℕ) (κ : Fin (∑ j, ms j) → Kind B) (θ : s → ℝ) (t : Fin (∑ j, ms j) → ℝ),
    (∀ a, IsAdmissibleKind W c i M (κ a) ∧ t a ∈ rng W c i (κ a)) → ‖F (groupsOfFlatConfig ms (gv W i s θ) fun a => pt W i M (κ a) (t a))‖ ≤ K) →
  nu' W c i M (fun l => aux' W c i e₂ M s.card fun gs => F ((0, l.flatMap kindPointMembers) :: gs)) =
    ∑ ms ∈ Fintype.piFinset (fun _ : Fin (s.card + 1) => Finset.range (c.R + 1)), (∏ j, ((ms j).factorial : ℂ))⁻¹ *
      (((2 * Real.pi : ℂ) ^ ((∑ j, ms j) + s.card))⁻¹ * ∫ θ : s → ℝ,
        (∏ l, ((W.T i ^ e₂ : ℝ) : ℂ) ^ (((4 * W.ι i : ℝ) : ℂ) + θ l * I) * kk (((4 * W.ι i : ℝ) : ℂ) + θ l * I)) *
        ∑ᶠ (κ : Fin (∑ j, ms j) → Kind B) (_ : (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R),
          ∫ t in Set.univ.pi fun a => rng W c i (κ a),
            innerPairFactors W ms (fun a => pt W i M (κ a) (t a)) * (∏ a, wt W c i (pt W i M (κ a) (t a))) *
              F (groupsOfFlatConfig ms (gv W i s θ) fun a => pt W i M (κ a) (t a)))
def UnnestingOfPointNest : Prop := Point → Nest → ArtinGalois.GroupPermutationAssembly.UnnestingExpansion
end ArtinGalois.NestingAssembly
