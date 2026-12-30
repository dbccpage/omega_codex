import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.ContourShiftClaims
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps

variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def dl : ℝ := W.𝓛 i ^ (-4 : ℝ)

def Ist (Φ : List (KindPoint B) → ℂ) {m : ℕ} (π : Fin m → B.Form) (S : Finset (Fin m))
    (mt : Fin m → Option (Fin m)) : ℂ :=
  ((2 * Real.pi : ℂ) ^ Fintype.card {a // mt a = none})⁻¹ *
    ∫ t in Set.univ.pi fun a : {a // mt a = none} => rng W c i (kindOf W c i π mt a),
      (∏ a, ∏ b, if a < b then pfG W 0 (kindOf W c i π mt a, ((W.ι i + (if a.1 ∈ S then dl W i else 0) : ℝ) : ℂ) + t a * I)
        (kindOf W c i π mt b, ((W.ι i + (if b.1 ∈ S then dl W i else 0) : ℝ) : ℂ) + t b * I) else 1) *
      (∏ a, wt W c i (kindOf W c i π mt a, ((W.ι i + (if a.1 ∈ S then dl W i else 0) : ℝ) : ℂ) + t a * I)) *
      Φ ((Finset.univ.sort).map fun a => (kindOf W c i π mt a, ((W.ι i + (if a.1 ∈ S then dl W i else 0) : ℝ) : ℂ) + t a * I))

def IsReachedMatchingState (M : Set B.Form) {m : ℕ} (π : Fin m → B.Form) (S : Finset (Fin m)) (mt : Fin m → Option (Fin m)) : Prop :=
  Matching W c i M π mt ∧ (∀ b ∈ S, π b ∈ M) ∧ ∀ a b, mt b = some a → b ∈ S

def IsSymmetricBoundedOnStrip (Φ : List (Ptc B) → ℂ) (b : ℝ) : Prop :=
  (∀ l l', l.Perm l' → Φ l = Φ l') ∧ (∀ cf, Strip W c i cf → rkL cf ≤ c.R → ‖Φ cf‖ ≤ b) ∧
    ∀ l π, Strip W c i l → W.Pool c i π → B.rank π + rkL l ≤ c.R →
      DifferentiableOn ℂ (fun s => Φ ((π, s) :: l)) {s | W.ι i / 2 < s.re ∧ s.re < 2 * W.ι i}

end ArtinGalois.ContourShiftClaims

namespace ArtinGalois.ContourShiftClaims
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps

def SymmetricJointContinuity : Prop := ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B) (i : W.Fam) (Φ : List (Ptc B) → ℂ) (b : ℝ),
  0 < W.ι i → IsSymmetricBoundedOnStrip W c i Φ b → ∀ (k : ℕ) (π : Fin k → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
    ContinuousOn (fun w : Fin k → ℂ => Φ (List.ofFn fun a => (π a, w a)))
      {w | ∀ a, 3 * W.ι i / 4 ≤ (w a).re ∧ (w a).re ≤ 3 * W.ι i / 2}

def SingleLineShiftStep : Prop := SymmetricJointContinuity → ∀ (B : Base) (c : Consts) (W : TowerWithFamilies B), W.Ax c → ArtinGalois.MeanValueTheory.BasicEstimatesConjunction → ArtinGalois.MeanValueIntermediateSteps.RectRes → ArtinGalois.MeanValueIntermediateSteps.ChoiceEx →
  ∀ n : ℕ, W.EventuallyWithUniformConstant fun i K => ∀ M, Choice W c i M → ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ), IsSymmetricBoundedOnStrip W c i Φ b →
    ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R →
    ∀ (S : Finset (Fin m)) (mt : Fin m → Option (Fin m)), IsReachedMatchingState W c i M π S mt →
    ∀ bb, bb ∉ S → π bb ∈ M → mt bb = none →
      ‖Ist W c i (fun l => Φ (l.flatMap kindPointMembers)) π S mt - Ist W c i (fun l => Φ (l.flatMap kindPointMembers)) π (insert bb S) mt -
        ∑ a ∈ Finset.univ.filter (fun a => mt a = none ∧ (∀ b', mt b' ≠ some a) ∧ ∃ z, Couple W c i (π a) (π bb) z),
          Ist W c i (fun l => Φ (l.flatMap kindPointMembers)) π (insert bb S) (Function.update mt bb (some a))‖ ≤
        K * W.X i ^ (-(n : ℝ)) * b

def LineShiftStepIteration : Prop := SingleLineShiftStep → SymmetricJointContinuity → ArtinGalois.MeanValueTheory.ResidueBoundFirstReduction

end ArtinGalois.ContourShiftClaims
