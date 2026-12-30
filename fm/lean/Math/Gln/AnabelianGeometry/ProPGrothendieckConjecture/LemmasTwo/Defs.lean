import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CappedLevelSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.EdgeGroupDefs

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable (p : ℕ) [Fact p.Prime] {K Ω Q E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (𝓘 : Set (Set Q)) (j : Q →* E) (π : E →* (Ω ≃ₐ[K] Ω))
def LayerCohomologyPowerIsMotivic : Prop := ∀ (O : OpenSubgroup Q) (N : Subgroup E) (Δ : Subgroup N) [Δ.Normal] (H : Submodule ℂ_[p] (O → ℂ_[p])) (ϖ : N ⧸ Δ → Ω → Ω) (η : N ⧸ Δ →* End ℂ_[p] H),
  (∀ e, e ∈ N ↔ ∀ x : O, ∃ y : O, j y = e * j x * e⁻¹) → (∀ e, e ∈ Δ ↔ ∃ x : O, j x = e.1) → (H : Set (O → ℂ_[p])) = AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ 𝓘} → (∀ e : N, ϖ e = π e) →
  (∀ (e : N) (l : H) (x y : O), j y = e * j x * e.1⁻¹ → (η e l).1 y = l.1 x) → H ≠ ⊥ → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra Ω Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField Ω Ω')
    (ε : _) (d : ℕ) (T : Fin d → H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C), AbsoluteGenusZero.IsCurveMotiveRealization C ϖ η ⊥ ε (Set.range T) ∧ Function.Injective fun v : Fin d → H => ∑ i, T i (v i)
def OpenLayersMotivic : Prop := ∀ O : OpenSubgroup Q, ∃ (U : OpenSubgroup E) (k : IntermediateField K Ω) (Ω' : Type) (_ : Field Ω') (_ : Algebra k Ω') (_ : IsAlgClosed Ω') (M : IntermediateField k Ω') (C : _) (θ : Ω →ₐ[k] Ω')
  (T : AbsoluteGenusZero.H1 p (MaxProPUnramifiedKernel M C p : Set (Ge M)) →ₗ[ℚ_[p]] AbsoluteGenusZero.H1 p (∅ : Set O)), FiniteDimensional K k ∧ Cv M C ∧ ¬ commutator (Ge M) ≤ MaxProPUnramifiedKernel M C p ∧ Function.Surjective T ∧ ∀ (s : Ω' ≃ₐ[M] Ω'), ∀ e ∈ U, (∀ y, θ (π e y) = s (θ y)) →
    ∀ l l' : AbsoluteGenusZero.H1 p (MaxProPUnramifiedKernel M C p : Set (Ge M)), (∀ u v : Ge M, v.1 = s * u.1 * s⁻¹ → l'.1 u = l.1 v) → ∀ x y : O, j y = e * j x * e⁻¹ → (T l').1 x = (T l).1 y
variable {p} in
def PairsOverPlace (ι : Ω →+* PadicAlgCl p) : Set (E × padicAbsGaloisGroup p) := {z | ∀ y, ι (π z.1 y) = z.2 (ι y)}
def LayersHodgeTateAtPlace : Prop := ∃ (ι : Ω →+* PadicAlgCl p) (κ : E → Q → Q), (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ ·.1) Prod.snd (PairsOverPlace π ι)
variable {p}
def CuspGroups₄ {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q) : Set (Set Q) := insert {1} {H | ∃ i q, H = Set.range fun t => q * S.c i t * q⁻¹}
end
def ForallMarkedExtensions (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E], Mx (cy p K Ω) g n P E → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    (X : Mx (cy p K Ω) g (n + 1) P E), p ≠ 2 → 2 ≤ 2 * g + n → T p g (n + 1) K Ω P E X
def ForallMotiveWeightClauses (T : ℕ → ℕ → ℕ → (_ _ _ _ : Prop) → Prop) : Prop := ForallMarkedExtensions fun p _ g n _ _ _ _ _ _ _ _ _ _ _ _ X => T p g n (LayerCohomologyPowerIsMotivic p (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom) (LayersHodgeTateAtPlace p X.j.toMonoidHom X.π.toMonoidHom)
  (OpenLayersMotivic p X.j.toMonoidHom X.π.toMonoidHom) (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (CuspGroups₄ X.S) X.j.toMonoidHom X.π.toMonoidHom)
def MotivesAndWeightsGiveCurveOfGenus (h : ℕ) : Prop := ForallMotiveWeightClauses fun _ g _ l w _ c => g = h → l → w → c
def N0 (h : ℕ) : Prop := ForallMotiveWeightClauses fun _ g _ l w _ c => g = h → (c ↔ l ∧ w)
def N1 (h : ℕ) : Prop := ForallMotiveWeightClauses fun _ g _ l _ o c => g = h → (c ↔ l ∧ o)
def N2 (h : ℕ) : Prop := ForallMotiveWeightClauses fun _ g _ l _ _ c => g = h → (c ↔ l)
def MarkedExtensionsExist : Prop := ∀ q k : ℕ, q.Prime → q ≠ 2 → ¬ ForallMotiveWeightClauses fun p g n _ _ _ c => p = q → g = 0 → n = k + 3 → ¬ c
def FirstMotivesGiveCurveStatement : Prop := ForallMotiveWeightClauses fun _ _ _ l _ _ c => c → l
def SecondMotivesGiveCurveStatement : Prop := ForallMotiveWeightClauses fun _ _ _ _ _ o c => c → o
def FirstWeightStatement : Prop := ForallMotiveWeightClauses fun _ _ _ _ w o _ => o → w
def SecondWeightStatement : Prop := ForallMotiveWeightClauses fun _ _ _ l w _ _ => l → w
theorem n_of {h : ℕ} (k : MotivesAndWeightsGiveCurveOfGenus h) (c : FirstMotivesGiveCurveStatement) (o : SecondMotivesGiveCurveStatement) (w : FirstWeightStatement) : N0 h ∧ N1 h ∧ (SecondWeightStatement → N2 h) := by
  refine ⟨?_, ?_, fun v => ?_⟩
  all_goals intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X a b e
  · exact ⟨fun x => ⟨c p g n K Ω P E X a b x, w p g n K Ω P E X a b (o p g n K Ω P E X a b x)⟩, fun x => k p g n K Ω P E X a b e x.1 x.2⟩
  · exact ⟨fun x => ⟨c p g n K Ω P E X a b x, o p g n K Ω P E X a b x⟩, fun x => k p g n K Ω P E X a b e x.1 (w p g n K Ω P E X a b x.2)⟩
  · exact ⟨c p g n K Ω P E X a b, fun x => k p g n K Ω P E X a b e x (v p g n K Ω P E X a b x)⟩
end ProPGrothendieck.MotivicMarkedExtensions
