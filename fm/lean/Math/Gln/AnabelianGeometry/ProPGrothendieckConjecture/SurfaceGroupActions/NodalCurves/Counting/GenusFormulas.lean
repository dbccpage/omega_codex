import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
def CNa : Prop := ForAllBaseFields fun k _ => ∀ M : CoordinatisedFunctionField k, {P : M.FunctionFieldPlace | CoordinatisedFunctionField.e P ≠ 1}.Finite ∧ ∀ S : Finset (Option k), (∀ P : M.FunctionFieldPlace, CoordinatisedFunctionField.xp P ∉ S → CoordinatisedFunctionField.e P = 1) →
  2 * (gen k M.F : ℤ) - 2 + {P : M.FunctionFieldPlace | CoordinatisedFunctionField.xp P ∈ S}.ncard = M.deg * (S.card - 2)
def CNb : Prop := ForAllBaseFields fun k _ => ∀ (V : Type) [Fintype V] (F : V → CoordinatisedFunctionField k) (Z : Set (Σ v, (F v).FunctionFieldPlace)) (C : Type) (c : (Σ v, (F v).FunctionFieldPlace) → C) (D : ∀ v, Dv k (F v).F) (n : ℕ)
  (f : Fin n → ∀ v, (F v).F), Z.Finite → (∀ z ∈ Z, D z.1 z.2 = 0) → (∀ v, 2 * (gen k (F v).F : ℤ) - 1 + Z.ncard ≤ deg (D v)) → LinearIndependent k f → (∀ l v, f l v ∈ LL (D v)) →
  (∀ l, ∀ z ∈ Z, ∀ w ∈ Z, c z = c w → CoordinatisedFunctionField.ev z.2 (f l z.1) = CoordinatisedFunctionField.ev w.2 (f l w.1)) → (n : ℤ) + Z.ncard ≤ ∑ v, (deg (D v) + 1 - gen k (F v).F) + (c '' Z).ncard
def CNc : Prop := ForAllGaussValuationFamilies fun K k _ _ _ _ _ _ M Φ => ∀ Z : Set Φ.GaussFamilyDirection, Z.Finite →
  1 - (gen K M.F : ℤ) + Z.ncard ≤ ∑ v, (1 - (gen k (Φ.F v).F : ℤ)) + ((fun δ => {ε | Φ.AreEdgeDirections ε δ}) '' Z).ncard
def CNe : Prop := ForAllGaussValuationFamilies fun K k _ _ O π T B M Φ => ∀ (L : Set (Option (T.I × k))) (x : Option (T.I × k) → Option K), L.Finite → (∀ w ∈ L, Ce O π T B w (x w)) → none ∈ L →
  (∀ b ∈ B, ∀ w, In O π T w (some b) → w ∈ L) → (∀ δ : Φ.GaussFamilyDirection, CoordinatisedFunctionField.e δ.2 ≠ 1 → Φ.dw δ ∈ L ∨ IsAnnulusDirection π T (Φ.dw δ)) →
  ∑ v, (2 * (gen k (Φ.F v).F : ℤ) - 2) + {δ : Φ.GaussFamilyDirection | Φ.dw δ ∈ L ∨ IsAnnulusDirection π T (Φ.dw δ)}.ncard = 2 * gen K M.F - 2 + {P : M.FunctionFieldPlace | CoordinatisedFunctionField.xp P ∈ x '' L}.ncard
end ProPGrothendieck.NodalCurveReduction
