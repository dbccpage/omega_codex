import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Cut
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Z
open PadicSections.GrothendieckTeichmullerTheory.X
def HasWindingAlong (φ : ℂ × ℂ → ℂ) (u : ℝ → ℂ × ℂ) (n : ℤ) : Prop := ∃ θ : C(unitInterval, ℂ),
  (∀ s : unitInterval, φ (u s) = Complex.exp (θ s)) ∧ θ 1 - θ 0 = 2 * Real.pi * Complex.I * n
def DiscreteWindingNumbers : Prop := ∀ (Y : Type) [TopologicalSpace Y] (φ : C(Y, ℂ)), (∀ y, φ y ≠ 0) →
  ∃ w : PathGroupoidUniversalGroup Y →* Multiplicative ℤ, ∀ (y : Y) (γ : Path y y) (θ : C(unitInterval, ℂ)) (n : ℤ),
    (∀ s, φ (γ s) = Complex.exp (θ s)) → θ 1 - θ 0 = 2 * Real.pi * Complex.I * n →
    w (discretePathClass γ) = Multiplicative.ofAdd n
def CloseCurveWindingNumber : Prop := ∀ (g : C(unitInterval, ℂ)) (c : ℂ) (n : ℤ), g 0 = g 1 →
  (∀ s : unitInterval, ‖g s - c * unitCirclePoint₂ s ^ n‖ < ‖c‖) → ∃ θ : C(unitInterval, ℂ),
    (∀ s, g s = Complex.exp (θ s)) ∧ θ 1 - θ 0 = 2 * Real.pi * Complex.I * n
def FreelyHomotopicConjugate : Prop := ∀ (Y : Type) [TopologicalSpace Y] (F : C(unitInterval × unitInterval, Y))
  (x y : Y) (γ : Path x x) (δ : Path y y), (∀ r, F (r, 0) = F (r, 1)) →
  (∀ s, γ s = F (0, s) ∧ δ s = F (1, s)) → IsConj (discretePathClass γ) (discretePathClass δ)
def FunctorExtendsOverGraphs : Prop := ∀ (J H : Type) [Finite J] [Group H] (U : Set (ℂ × ℂ)) (α β : J → ℂ[X]) (W : Set U)
  (k : PathGroupoidUniversalGroup W →* H), IsOpen U → (∀ z ∈ U, ∀ j, (α j).eval z.1 ≠ 0) →
  (∀ z : U, z ∈ W ↔ ∀ j, (α j).eval z.1.1 * z.1.2 + (β j).eval z.1.1 ≠ 0) →
  (∀ z ∈ U, {j | (α j).eval z.1 * z.2 + (β j).eval z.1 = 0}.Subsingleton) →
  (∀ z : U, z ∉ W → ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (w : W) (γ : Path w w),
    (∀ s, (γ s).1.1 = (z.1.1, z.1.2 + r * unitCirclePoint₂ s)) → k (discretePathClass γ) = 1) →
  ∃ k' : PathGroupoidUniversalGroup U →* H, k'.comp (umap (T.sv W)) = k
def PolynomialQuotientLimit : Prop := ∀ (A B : ℂ[X]) (x : ℂ), B ≠ 0 → ∀ᶠ θ : ℝ in 𝓝[>] 0,
  (∀ᶠ t in 𝓝[≠] x, ‖A.eval t‖ < θ * ‖B.eval t‖) ∧ (A ≠ 0 → B.rootMultiplicity x < A.rootMultiplicity x) ∨
  ∀ᶠ t in 𝓝[≠] x, 2 * θ * ‖B.eval t‖ < ‖A.eval t‖
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f) (ι : K →+* ℂ)
def Ann (t : ℂ) (R : ℝ) : Prop := ¬ Bad D ι t ∧ (∀ h ∈ D.Gr, h ≠ X ^ d → R < ‖h.eval₂ ι t - t ^ d‖) ∧
  ∀ l ∈ D.Pl, ∀ p, (t - ι l.1) * p = l.2.eval₂ ι t → ‖p - t ^ d‖ ≤ R →
    ‖p - t ^ d‖ < R ∧ l ≠ D.j0.1 ∧ ∀ l' ∈ D.Pl, (t - ι l'.1) * p = l'.2.eval₂ ι t → l' = l
def fa (d : ℕ) (z : ℂ × ℂ) : ℂ := z.2 - z.1 ^ d
def fb (z : ℂ × ℂ) : ℂ := (z.1 - ι D.j0.1.1) * z.2 - D.j0.1.2.eval₂ ι z.1
def MemBoxAtRoot (d : ℕ) (z : ℂ) (ε δ : ℝ) (u : ℂ × ℂ) : Prop := ‖u.1 - z‖ < δ ∧ ‖fa d u‖ < ε
structure IsGoodBox (z : ℂ) (ε δ : ℝ) : Prop where
  pos : 0 < ε ∧ 0 < δ ∧ f.eval₂ ι z = 0
  bad : ∀ t, ‖t - z‖ < δ → (∀ x ∈ D.S, t ≠ ι x) ∧ (Bad D ι t → t = z) ∧
    ‖f.eval₂ ι t‖ < ε / 2 * ‖t - ι D.j0.1.1‖ ∧ ∀ h ∈ D.Gr, h ≠ X ^ d → ε < ‖h.eval₂ ι t - t ^ d‖
  one : ∀ u, MemBoxAtRoot d z ε δ u → ‖fb D ι u‖ < 1 ∧ ∀ l ∈ D.Pl, (u.1 - ι l.1) * u.2 = l.2.eval₂ ι u.1 →
    (X - C l.1) * X ^ d - l.2 = f
def IsFibreCircleInBox (z : ℂ) (ε δ : ℝ) (v : ℝ → ℂ × ℂ) : Prop := ∃ t c η : ℂ, η ≠ 0 ∧ v = (fun s => (t, c + η * unitCirclePoint₂ s)) ∧
  DiscMeetsSingleCurve D ι (D.g2 none - D.g2 (some D.j0)) t c ‖η‖ ∧ ∀ p ∈ Metric.closedBall c ‖η‖, MemBoxAtRoot d z ε δ (t, p)
end
def AbelianCharacterOnTube : Prop := HoldsForAllSides fun _ _ ι _ _ D _ a => ∀ θ (n : TubeData a θ) N (χ : D.GG → ProfiniteLoopLemmas.MultiplicativeZMod N), ProfiniteLoopLemmas.IsContinuousHomOn₂ (a.SubgroupOfMeridian n.m) χ →
  ∃ k : PathGroupoidUniversalGroup (TubeAboutPowerCurve D ι) →* ProfiniteLoopLemmas.MultiplicativeZMod N, ∀ (z : TubeAboutPowerCurve D ι) (γ : Path z z), ∀ π ∈ P n.b z,
    k (discretePathClass γ) = χ (a.Φ (n.ψ (π⁻¹ * cls γ * π)))
def E7 : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f) (x : Option K), TwoParameterCondition fun θ ρ => ∀ w : ℂ, ‖w‖ = 1 →
  Ann D ι (X.tor d θ ρ (x.map ι) w 1).1 (θ * x.elim 1 fun _ => ρ ^ d) ∧
  Ann D ι (X.tor d θ ρ (x.map ι) w 1).1 (2 * θ * x.elim 1 fun _ => ρ ^ d)
def GoodBoxProperty : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f) z, f.eval₂ ι z = 0 → (∃ ε δ, IsGoodBox D ι z ε δ) ∧
  ∀ ε δ, IsGoodBox D ι z ε δ → ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ s, MemBoxAtRoot d z ε δ (arc z ρ d (unitCirclePoint₂ s))) ∧
    HasWindingAlong (fa d) (fun s => arc z ρ d (unitCirclePoint₂ s)) 1 ∧ HasWindingAlong (fb D ι) (fun s => arc z ρ d (unitCirclePoint₂ s)) 1 ∧
    ∃ η > 0, ∀ γ : C(unitInterval, ℂ × ℂ), γ 0 = γ 1 →
      (∀ s, (γ s).1 = z + ρ * unitCirclePoint₂ s ∧ ‖fa d (γ s)‖ < η) → HasWindingAlong (fb D ι) (Set.IccExtend zero_le_one γ) 1
def L1 : Prop := HoldsForAllSides fun _ _ ι d _ D _ a => ∀ z ε δ θ (n : TubeData a θ) u p, IsGoodBox D ι z ε δ → n.Lo u u p p →
  (∀ s : unitInterval, MemBoxAtRoot d z ε δ (u s)) → HasWindingAlong (fa d) u 1 → (a.Φ p).1 = 1 ∧ (a.Φ p).2.1 = n.m.2.1
def L2 : Prop := HoldsForAllSides fun _ _ ι d _ D _ a => ∀ z ε δ θ (n : TubeData a θ) u v p q, IsGoodBox D ι z ε δ → n.Lo u v p q →
  (∀ s : unitInterval, MemBoxAtRoot d z ε δ (u s) ∧ MemBoxAtRoot d z ε δ (v s)) → HasWindingAlong (fb D ι) u 1 → HasWindingAlong (fb D ι) v 1 →
  ∀ k : Fin 3 ↪ Option D.Pl, k 0 = none → k 1 = some D.j0 → k 2 = some D.j1 →
    profinitePathMap (fg k) (a.Φ p).2.2 = profinitePathMap (fg k) (a.Φ q).2.2
def L3 : Prop := HoldsForAllSides fun _ _ ι d _ D _ a => ∀ z ε δ, IsGoodBox D ι z ε δ → ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ θ (n : TubeData a θ),
  ∃ v v' p q, n.Lo (fun s => arc z ρ d (unitCirclePoint₂ s)) v p q ∧ Commute p q ∧
    (∀ s : unitInterval, MemBoxAtRoot d z ε δ (v s)) ∧ HasWindingAlong (fb D ι) v 1 ∧ IsFibreCircleInBox D ι z ε δ v' ∧ n.Lo v' v' q q
def L4 : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f) z ε δ v v' (x y : TubeAboutPowerCurve D ι) (γ : Path x x)
  (γ' : Path y y), IsGoodBox D ι z ε δ → IsFibreCircleInBox D ι z ε δ v → IsFibreCircleInBox D ι z ε δ v' →
  (∀ s, (γ s).1.1 = v s ∧ (γ' s).1.1 = v' s) → IsConj (discretePathClass γ) (discretePathClass γ')
def L5 : Prop := HoldsForAllSides fun _ _ ι d _ D _ a => ∀ z ε δ θ (n : TubeData a θ) u v p q, IsGoodBox D ι z ε δ → n.Lo u u p p →
  (∀ s : unitInterval, MemBoxAtRoot d z ε δ (u s) ∧ (u s).1 ≠ z) → HasWindingAlong (fb D ι) u 1 → IsFibreCircleInBox D ι z ε δ v → n.Lo v v q q →
  ∀ N (χ : D.GG → ProfiniteLoopLemmas.MultiplicativeZMod N), n.CyclicCharacterCondition χ → χ (a.Φ p) = χ (a.Φ q)
def xiClauseOne : Prop := TopologicalInputs → FunctorExtendsOverGraphs
def xiClauseTwo : Prop := TopologicalInputs → FreelyHomotopicConjugate
def lKH : Prop := B0 → AbelianCharacterOnTube
def xiClauseThree : Prop := TopologicalInputs → FunctorExtendsOverGraphs → FreelyHomotopicConjugate → AbelianCharacterOnTube → B0 → B2 → B4 → LoopsInDiscFamily
def xiClauseFour : Prop := TopologicalInputs → PolynomialQuotientLimit → E7
def xiClauseFive : Prop := E7 → B0 → LoopsInDiscFamily → B7
def xiClauseSix : Prop := TopologicalInputs → CloseCurveWindingNumber → GoodBoxProperty
def lL1 : Prop := TopologicalInputs → B0 → L1
def lL2 : Prop := TopologicalInputs → L2
def xiClauseSeven : Prop := TopologicalInputs → B0 → L3
def xiClauseEight : Prop := TopologicalInputs → FreelyHomotopicConjugate → L4
def xiClauseNine : Prop := TopologicalInputs → CloseCurveWindingNumber → FunctorExtendsOverGraphs → FreelyHomotopicConjugate → AbelianCharacterOnTube → DiscreteWindingNumbers → L4 → B0 → B2 → B4 → L5
def assemblyTenthImplication : Prop := GoodBoxProperty → L1 → L2 → L3 → L5 → B0 → B2 → CentralLoopLargeCircle
theorem z_of (wz : DiscreteWindingNumbers) (wr : CloseCurveWindingNumber) (lq : PolynomialQuotientLimit) (a : xiClauseOne) (b : xiClauseTwo) (c : lKH) (e : xiClauseThree) (g : xiClauseFour) (h : xiClauseFive)
    (i : xiClauseSix) (j : lL1) (k : lL2) (l : xiClauseSeven) (o : xiClauseEight) (p : xiClauseNine) (q : assemblyTenthImplication) : LoopCutStatement ∧ K7 ∧ CutAuxiliaryFirst :=
  ⟨fun L b0 b2 b4 => e L (a L) (b L) (c b0) b0 b2 b4, fun L b0 fb => h (g L lq) b0 fb,
    fun L _ b0 b2 b4 _ => q (i L wr) (j L b0) (k L) (l L b0)
      (p L wr (a L) (b L) (c b0) wz (o L (b L)) b0 b2 b4) b0 b2⟩
end PadicSections.GrothendieckTeichmullerTheory.Z
end
