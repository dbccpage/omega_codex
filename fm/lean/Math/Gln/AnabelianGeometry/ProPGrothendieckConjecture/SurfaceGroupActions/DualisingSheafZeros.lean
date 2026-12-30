import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.FullTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HiggsField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart02

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] {g h : ℕ} (S : NodalCurveWithGroup p Q g) (r : Q →* G) (ω : Fin h → Q → Fin (S.r + 1) → S.X.Ω)
def DualisingSectionVanishesAt (H : S.X.Ω) (v : Fin (S.r + 1)) (W : S.X.ValuationRings) : Prop := IsPlaceTrivialOnConstants ℚ_[p] W ∧ ∃ (u : S.X.Ω) (D : Derivation (Qb p) S.X.Ω S.X.Ω), D S.t = 1 ∧ IsUniformiserIn S.X (S.M v) W u ∧
  W.valuation ((if S.IsMarkedPlaceAtVertex v W then u else 1) * H) < W.valuation (D u)
structure IsLayerChowData (ρ : G →* Matrix (Fin h) (Fin h) (Qb p)) (F : MvPolynomial (Fin h ⊕ Fin h) (Qb p)) : Prop where
  li : LinearIndependent (Qb p) ω
  sp : ∀ H, S.IsLayerDualisingSection r.ker H ↔ H ∈ Submodule.span (Qb p) (Set.range ω)
  ac : ∀ q i f, ω i (q⁻¹ * f) = ∑ j, ρ (r q) j i • ω j f
  bi : NodalCurveReduction.IsSymmetricBihomogeneous (2 * h - 2) F
  ze : ∀ a b, NodalCurveReduction.e2 F a b = 0 ↔ ∃ f v W, DualisingSectionVanishesAt S ((∑ i, a i • ω i) f v) v W ∧ DualisingSectionVanishesAt S ((∑ i, b i • ω i) f v) v W
  pr : ∀ (a : Fin h → Qb p) (f : Fin (2 * h - 2) → Q) (v : Fin (2 * h - 2) → _) (W : Fin (2 * h - 2) → S.X.ValuationRings), (∀ f v, (∑ i, a i • ω i) f v ≠ 0) →
    (∀ l, W l ∈ S.X.PP S.t S.Bᶜ ∧ S.X.ev (W l) ((∑ i, a i • ω i) (f l) (v l)) = 0 ∧ ∀ m, v m = v l → ∀ s ∈ S.X.PointwiseFixingSubgroup (S.M (v l)), r (f m) = r (f l * S.π (v l) s) → s • W m = W l → m = l) →
    ∃ c, ∀ b, NodalCurveReduction.e2 F a b = c * ∏ l, S.X.ev (W l) ((∑ i, b i • ω i) (f l) (v l))
def IsPeriodMatrix₂ (x : Ix h → Q) (A : Matrix (Fin h) (Ix h) ℂ_[p]) : Prop := ∀ α f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, S.cv 1 (NodalCurveWithGroup.hm r.ker x α) f v V = ∑ i, (A *ᵥ α) i * S.X.ev V (ω i f v)
def IsNormalisedPullback (F : MvPolynomial (Fin h ⊕ Fin h) (Qb p)) (A : Matrix (Fin h) (Ix h) ℂ_[p]) (F' : MvPolynomial (Ix h ⊕ Ix h) ℂ_[p]) : Prop := (∀ e, ‖F'.coeff e‖ ≤ 1) ∧ (∃ e, ‖F'.coeff e‖ = 1) ∧
  ∃ c, ∀ a b, NodalCurveReduction.e2 F' a b = c * NodalCurveReduction.e2 (map (algebraMap _ ℂ_[p]) F) (A *ᵥ a) (A *ᵥ b)
def IsPulledBackChowForm (x : Ix h → Q) (F' : MvPolynomial (Ix h ⊕ Ix h) ℂ_[p]) : Prop := ∃ ω ρ F A, IsLayerChowData S r ω ρ F ∧ IsPeriodMatrix₂ S r ω x A ∧ IsNormalisedPullback F A F'
def HasSizeAtMost (n : ℕ) : Prop := S.r ≤ n ∧ S.B.ncard ≤ n ∧ ∀ v, IntermediateField.relfinrank (Qb p)⟮S.t⟯ (S.M v) ≤ n
variable (p g) in
def IsDeepLayerWithGenerators (x : Ix h → Q) : Prop := Function.Surjective r ∧ IsOpen (r.ker : Set Q) ∧ (∃ x' : Ix h → r.ker, (∀ i, x i = x' i) ∧ IsProPSurfaceGroup p (x' ∘ .inl) (x' ∘ .inr)) ∧
  h = r.ker.index * (g - 1) + 1 ∧ NodalCurveReduction.HasTwoElementaryLayers p G (2 * h - 2)
def Mx (x : Ix h → Q) (κ : MulAut Q) (M : Matrix (Ix h) (Ix h) ℂ_[p]) : Prop := ∀ α, ∀ u ∈ r.ker, NodalCurveWithGroup.hm r.ker x (M *ᵥ α) (κ u) = NodalCurveWithGroup.hm r.ker x α u
end
def ForAllFiniteGroupHomTuples (T : ∀ (p : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (Q G : Type) [Group Q] [TopologicalSpace Q] [Group G] [Fintype G] (_ h : ℕ), (Q →* G) → (Ix h → Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] (Q G : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [Group G] [Fintype G]
    (g h : ℕ) (r : Q →* G) (x : Ix h → Q), (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → IsDeepLayerWithGenerators p g r x → T p Q G g h r x
def LayerChowDataExists : Prop := ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g h r _ => ∀ S : NodalCurveWithGroup p Q g, (∃ ω ρ F, IsLayerChowData (h := h) S r ω ρ F) ∧ ∀ ω ρ F, IsLayerChowData (h := h) S r ω ρ F → C.IsFormWithoutRadical (4 * h - 4) F
def ChowFormLimitsAgree : Prop := ForAllFiniteGroupHomTuples fun p _ _ Q _ _ _ _ _ g _ r x => ∀ (E I I' : Type) [NormedField E] [NormedAlgebra ℂ_[p] E] [IsUltrametricDist E] (U : Ultrafilter I) (U' : Ultrafilter I') (χ : _ → E) (χ' : _ → E)
  (S : I → NodalCurveWithGroup p Q g) (S' : I' → NodalCurveWithGroup p Q g) (F : I → _) (F' : I' → _) n, A.Chr U χ → A.Chr U' χ' → (∀ i, HasSizeAtMost (S i) n ∧ Dim p ((S i).CocycleValueSpan r.ker x) ∧ IsPulledBackChowForm (S i) r x (F i)) →
  (∀ i, HasSizeAtMost (S' i) n ∧ Dim p ((S' i).CocycleValueSpan r.ker x) ∧ IsPulledBackChowForm (S' i) r x (F' i)) → (∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ls U χ (fun i => (S i).CocycleValueSpan r.ker x ζ) = ls U' χ' fun i => (S' i).CocycleValueSpan r.ker x ζ) →
  ∀ e e', χ (fun i => (F i).coeff e) * χ' (fun i => (F' i).coeff e') = χ (fun i => (F i).coeff e') * χ' (fun i => (F' i).coeff e)
end ProPGrothendieck.SurfaceActionLimitTower.J
