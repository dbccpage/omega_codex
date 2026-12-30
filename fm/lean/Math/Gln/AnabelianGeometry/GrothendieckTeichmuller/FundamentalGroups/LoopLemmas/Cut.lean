import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part12
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasAlpha.Part01
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.X
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K}
abbrev TubeAboutPowerCurve (D : ClosedPlaneData K d f) (ι : K →+* ℂ) : Type :=
  {z : FormSurface ι D.SurfaceFormSet // ∀ g ∈ D.Gr, g ≠ X ^ d → ‖z.1.2 - z.1.1 ^ d‖ < ‖g.eval₂ ι z.1.1 - z.1.1 ^ d‖}
def DiscMeetsSingleCurve (D : ClosedPlaneData K d f) (ι : K →+* ℂ) (g0 : SurfaceForm₂ K) (t c : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ fv ι g0 (t, c) = 0 ∧ ∀ g ∈ D.SurfaceFormSet, g ≠ g0 → ∀ p ∈ Metric.closedBall c r, fv ι g (t, p) ≠ 0
def om (K : Type) [Field K] (d : ℕ) : SurfaceForm₂ K := (0, 1, -X ^ d)
def SurfaceSideData.SideElementCondition (a : SurfaceSideData D ι y) (j : D.Pl) (g : D.GG) : Prop := g ∈ a.H ∧ g.1 = 1 ∧ g.2.1 = 1 ∧ IsClusterTwist {none, some j} (a.f2 a.b) g.2.2
structure TubeData (a : SurfaceSideData D ι y) (θ : ℝ) where
  b : TubeAboutPowerCurve D ι
  π : G (FormSurface ι D.SurfaceFormSet)
  m : D.GG
  typ : D.IsGenericBasePoint y
  discMeetsSingleCurve₂ : DiscMeetsSingleCurve D ι (om K d) (ι y.1) (ι y.1 ^ d) θ
  hb : b.1.1 = (ι y.1, ι y.1 ^ d + θ) ∧ π ∈ P a.b b.1
  hm : ∃ γ : C(unitInterval, FormSurface ι D.SurfaceFormSet), (∀ s, (γ s).1 = (ι y.1, ι y.1 ^ d + θ * unitCirclePoint₂ s)) ∧ m = a.Φ (π⁻¹ * curveClass₂ γ * π)
variable {a : SurfaceSideData D ι y} {θ : ℝ} (n : TubeData a θ)
def TubeData.ψ (p : G (TubeAboutPowerCurve D ι)) : G (FormSurface ι D.SurfaceFormSet) := n.π⁻¹ * profinitePathMap ⟨Subtype.val, continuous_subtype_val⟩ p * n.π
def TubeData.Lo (u v : ℝ → ℂ × ℂ) (p q : G (FormSurface ι D.SurfaceFormSet)) : Prop := u 0 = u 1 ∧ v 0 = v 1 ∧ u 0 = v 0 ∧ ∃ (γ δ : C(unitInterval, TubeAboutPowerCurve D ι)),
  (∀ s, (γ s).1.1 = u s ∧ (δ s).1.1 = v s) ∧ ∃ π ∈ P n.b (γ 0), p = n.ψ (π⁻¹ * curveClass₂ γ * π) ∧ q = n.ψ (π⁻¹ * curveClass₂ δ * π)
def TubeData.Up (t w : ℝ → ℂ) (g : D.GG) : Prop := ∃ p, n.Lo (fun s => (t s, t s ^ d + w s)) (fun s => (t s, t s ^ d + w s)) p p ∧ g = a.Φ p
def TubeData.IsInnerLoop (t : ℝ → ℂ) (g : D.GG) : Prop := ∃ w, n.Up t w g ∧ ∀ s : unitInterval, DiscMeetsSingleCurve D ι (om K d) (t s) (t s ^ d) ‖w s‖
def TubeData.CyclicCharacterCondition {N : ℕ} (χ : D.GG → ProfiniteLoopLemmas.MultiplicativeZMod N) : Prop := ProfiniteLoopLemmas.IsContinuousHomOn₂ (a.SubgroupOfMeridian n.m) χ ∧ χ n.m = 1 ∧ ∀ j ≠ D.j0, ∀ z, a.SideElementCondition j z → χ z = 1
def TubeData.IsSurfaceCuspPair (ρ : ℝ) (x : Option K) (p q : G (FormSurface ι D.SurfaceFormSet)) : Prop :=
  n.Lo (fun s => tor d θ ρ (x.map ι) (unitCirclePoint₂ s) 1) (fun s => tor d θ ρ (x.map ι) 1 (unitCirclePoint₂ s)) p q
def Bad (D : ClosedPlaneData K d f) (ι : K →+* ℂ) (z : ℂ) : Prop := (∃ x ∈ D.S, z = ι x) ∨ ∃ l ∈ D.Pl, (z - ι l.1) * z ^ d = l.2.eval₂ ι z
def SurfaceSideData.BaseSubgroup (a : SurfaceSideData D ι y) : Subgroup (G (M (Option D.S))) := ForgetKernel .some (a.f0 a.b)
end
def HoldsForAllSides (p : ∀ (K : Type) [Field K] (ι : K →+* ℂ) (d : ℕ) (f : K[X]) (D : ClosedPlaneData K d f) (y : K × K), SurfaceSideData D ι y → Prop) : Prop :=
  One fun K _ ι d f => ∀ D y a, D.IsGenericBasePoint y → p K ι d f D y a
def B0 : Prop := HoldsForAllSides fun _ _ ι d _ D _ a => PathConnectedSpace (TubeAboutPowerCurve D ι) ∧ (∀ᶠ θ in 𝓝[>] (0 : ℝ), Nonempty (TubeData a θ)) ∧ ∀ θ (n : TubeData a θ),
  a.IsMeridian₂ θ n.m ∧ n.m ∈ a.SubgroupOfMeridian n.m ∧ (∀ p ∈ ProfiniteFundamentalGroup n.b, a.Φ (n.ψ p) ∈ a.SubgroupOfMeridian n.m) ∧ (∀ u v p q, n.Lo u v p q → a.IsBasedLoopPair u v p q ∧ a.Φ p ∈ a.SubgroupOfMeridian n.m) ∧
  (∀ t g, n.IsInnerLoop t g → ∀ ε > 0, ∃ w, n.Up t w g ∧ ∀ s : unitInterval, ‖w s‖ < ε ∧ ¬ Bad D ι (t s)) ∧
  ∀ t η u p q, n.Lo u (fun s => (t, t ^ d + η * unitCirclePoint₂ s)) p q → (a.Φ q).1 = 1 ∧ (a.Φ q).2.1 = n.m.2.1
def B1 : Prop := HoldsForAllSides fun _ _ _ _ _ D _ a => ∃ w : D.Pl → D.GG, (∀ j, IsClusterTwist {none, some j} (a.f2 a.b) (w j).2.2) ∧ ProfiniteLoopLemmas.Fr a.AuxiliaryProductSubgroup w ∧
  IsClosed ((a.H ⊔ a.AuxiliaryProductSubgroup : Subgroup _) : Set D.GG) ∧ (∀ g ∈ a.H ⊔ a.AuxiliaryProductSubgroup, ∀ j, ProfiniteLoopLemmas.IsConjugateIn a.AuxiliaryProductSubgroup (g * w j * g⁻¹) (w j)) ∧
  ∀ m j z, ProfiniteLoopLemmas.SubgroupGeneratorCondition a.AuxiliaryProductSubgroup (a.SubgroupOfMeridian m) w j z ↔ a.SideElementCondition j z
def B2 : Prop := HoldsForAllSides fun _ _ ι _ _ D _ a => ∀ (j : D.Pl) (t c η : ℂ) p, DiscMeetsSingleCurve D ι (D.g2 none - D.g2 (some j)) t c ‖η‖ →
  a.IsBasedLoopPair (fun s => (t, c + η * unitCirclePoint₂ s)) (fun s => (t, c + η * unitCirclePoint₂ s)) p p → a.SideElementCondition j (a.Φ p)
def B3 : Prop := HoldsForAllSides fun _ _ _ _ _ _ _ a => a.H ⊓ a.AuxiliaryProductSubgroup = ProfiniteLoopLemmas.cl {z | ∃ j, a.SideElementCondition j z}
def B4 : Prop := HoldsForAllSides fun K _ ι d _ D _ a => ∀ θ (n : TubeData a θ),
  (∀ x ∈ a.BaseSubgroup, ∃ p ∈ ProfiniteFundamentalGroup n.b, Commute (a.Φ (n.ψ p)) n.m ∧ (a.Φ (n.ψ p)).1 = x) ∧ (∀ g ∈ a.H, g.1 ∈ a.BaseSubgroup) ∧
  ∀ t η g, DiscMeetsSingleCurve D ι (om K d) t (t ^ d) ‖η‖ → n.Up (fun _ => t) (fun s => η * unitCirclePoint₂ s) g → ProfiniteLoopLemmas.IsConjugateIn (a.SubgroupOfMeridian n.m) g n.m
def B5 : Prop := HoldsForAllSides fun _ _ _ _ _ D _ a => ∀ θ (n : TubeData a θ) (c : Option D.S → D.GG), ProfiniteLoopLemmas.Fr a.BaseSubgroup (fun x : D.S => (c (some x)).1) →
  ∃ (v : D.GG →ₜ* ProfiniteInt₃) (κ : ProfiniteInt₃ →ₜ* D.GG), ProfiniteLoopLemmas.Spl a.AuxiliaryProductSubgroup (a.SubgroupOfMeridian n.m) n.m c (ContinuousMonoidHom.fst _ _) a.BaseSubgroup v κ
def B6 : Prop := HoldsForAllSides fun _ _ ι _ _ D _ a => ∃ Z : Finset ℂ, (∀ z, z ∈ Z ↔ Bad D ι z) ∧ ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ θ (n : TubeData a θ),
  ∃ (g0 : D.GG) (g : ℂ → D.GG), n.IsInnerLoop (fun s => (ρ * unitCirclePoint₂ s)⁻¹) g0 ∧ (∀ z ∈ Z, n.IsInnerLoop (fun s => z + ρ * unitCirclePoint₂ s) (g z)) ∧
    ∀ N (χ : D.GG → ProfiniteLoopLemmas.MultiplicativeZMod N), ProfiniteLoopLemmas.IsContinuousHomOn₂ (a.SubgroupOfMeridian n.m) χ → (∏ z ∈ Z, χ (g z)) * χ g0 = 1
def LoopsInDiscFamily : Prop := HoldsForAllSides fun _ _ ι d _ D _ a => ∀ θ (n : TubeData a θ) (t w w' : ℝ → ℂ) (R : ℝ → ℝ) g g', Continuous R → R 0 = R 1 →
  n.Up t w g → n.Up t w' g' → (∀ s : unitInterval, ‖w s‖ < R s ∧ ‖w' s‖ < R s ∧ ¬ Bad D ι (t s) ∧
    (∀ h ∈ D.Gr, h ≠ X ^ d → R s < ‖h.eval₂ ι (t s) - t s ^ d‖) ∧ ∀ l ∈ D.Pl, ∀ p, (t s - ι l.1) * p = l.2.eval₂ ι (t s) →
      ‖p - t s ^ d‖ ≤ R s → ‖p - t s ^ d‖ < R s ∧ l ≠ D.j0.1 ∧ ∀ l' ∈ D.Pl, (t s - ι l'.1) * p = l'.2.eval₂ ι (t s) → l' = l) →
  ∀ N (χ : D.GG → ProfiniteLoopLemmas.MultiplicativeZMod N), n.CyclicCharacterCondition χ → χ g = χ g'
def B7 : Prop := HoldsForAllSides fun _ _ ι d _ D _ a => TwoParameterCondition fun θ ρ => ∀ (n : TubeData a θ) (x : Option D.S), (∃ p q, n.IsSurfaceCuspPair ρ (x.map Subtype.val) p q) ∧
  ∀ p q g, n.IsSurfaceCuspPair ρ (x.map Subtype.val) p q → n.IsInnerLoop (fun s => (tor d θ ρ ((x.map Subtype.val).map ι) (unitCirclePoint₂ s) 1).1) g →
    ∀ N (χ : D.GG → ProfiniteLoopLemmas.MultiplicativeZMod N), n.CyclicCharacterCondition χ → χ g = χ (a.Φ p)
def B8 : Prop := HoldsForAllSides fun _ _ _ _ _ D _ a => TwoParameterCondition fun θ ρ => ∀ n : TubeData a θ, ∃ p q : Option D.S → _,
  (∀ x, n.IsSurfaceCuspPair ρ (x.map Subtype.val) (p x) (q x)) ∧ ProfiniteLoopLemmas.Fr a.BaseSubgroup fun x : D.S => (a.Φ (p (some x))).1
def B9 : Prop := HoldsForAllSides fun _ _ ι _ f D _ a => ∀ z, (∀ x ∈ D.S, z ≠ ι x) → f.eval₂ ι z ≠ 0 → ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ θ (n : TubeData a θ) g,
  n.IsInnerLoop (fun s => z + ρ * unitCirclePoint₂ s) g → ∀ N (χ : D.GG → ProfiniteLoopLemmas.MultiplicativeZMod N), n.CyclicCharacterCondition χ → χ g = 1
def CentralLoopLargeCircle : Prop := HoldsForAllSides fun _ _ ι d f D _ a => ∀ z, f.eval₂ ι z = 0 → ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ θ (n : TubeData a θ), ∃ r t, a.SideElementCondition D.j0 r ∧
  n.Lo (fun s => arc z ρ d (unitCirclePoint₂ s)) (fun s => arc z ρ d (unitCirclePoint₂ s)) t t ∧ Commute (a.Φ t) r ∧ (a.Φ t).1 = 1 ∧ (a.Φ t).2.1 = n.m.2.1 ∧
  (∀ k : Fin 3 ↪ Option D.Pl, k 0 = none → k 1 = some D.j0 → k 2 = some D.j1 → profinitePathMap (fg k) (a.Φ t).2.2 = profinitePathMap (fg k) r.2.2) ∧
  ∀ N (χ : D.GG → ProfiniteLoopLemmas.MultiplicativeZMod N), n.CyclicCharacterCondition χ → χ (a.Φ t) = χ r ∧ ∀ g, n.IsInnerLoop (fun s => z + ρ * unitCirclePoint₂ s) g → χ g = χ (a.Φ t)
structure TopologicalInputs : Prop where
  lib : BaseFacts
  rt : SmallPolynomialsSplit
  sq : SquarePathsHomotopic
  cyc : ConvexTimesAnnulusCyclic
  push : PathsAvoidVerticals
  sec : FibrationWithSection
  gen : FibreAndSectionGenerate
  ru : RulingStatement
  th : FibrationTower
  rad : Y.DiscComplementGroup
  evaluationProperty : Y.EVf
  auxEvaluation : Y.EVo
def K0 : Prop := TopologicalInputs → DataClosure → B0
def K1 : Prop := TopologicalInputs → B1
def K2 : Prop := TopologicalInputs → DataClosure → B2
def K3 : Prop := TopologicalInputs → DataClosure → FloorsStatement → B2 → B3
def K4 : Prop := TopologicalInputs → DataClosure → B0 → B4
def K5 : Prop := TopologicalInputs → FloorsStatement → B0 → B4 → B5
def K6 : Prop := TopologicalInputs → DataClosure → B0 → B6
def LoopCutStatement : Prop := TopologicalInputs → B0 → B2 → B4 → LoopsInDiscFamily
def K7 : Prop := TopologicalInputs → B0 → LoopsInDiscFamily → B7
def K8 : Prop := TopologicalInputs → B0 → B4 → B7 → B8
def K9 : Prop := TopologicalInputs → B0 → LoopsInDiscFamily → B9
def CutAuxiliaryFirst : Prop := TopologicalInputs → DataClosure → B0 → B2 → B4 → LoopsInDiscFamily → CentralLoopLargeCircle
def CutAuxiliarySecond : Prop := B0 → B1 → B3 → B5 → B6 → B7 → B8 → B9 → CentralLoopLargeCircle → LocalModelProperties₂
theorem localModelProperties_of_cutAuxiliaries (l : TopologicalInputs) (c : DataClosure) (g : FloorsStatement) (h0 : K0) (h1 : K1) (h2 : K2) (h3 : K3) (h4 : K4) (h5 : K5) (h6 : K6) (hf : LoopCutStatement) (h7 : K7)
    (h8 : K8) (h9 : K9) (h10 : CutAuxiliaryFirst) (h11 : CutAuxiliarySecond) : LocalModelProperties₂ := by
  have b0 := h0 l c; have b2 := h2 l c; have b4 := h4 l c b0; have fb := hf l b0 b2 b4; have b7 := h7 l b0 fb
  exact h11 b0 (h1 l) (h3 l c g b2) (h5 l g b0 b4) (h6 l c b0) b7 (h8 l b0 b4 b7) (h9 l b0 fb) (h10 l c b0 b2 b4 fb)
end PadicSections.GrothendieckTeichmullerTheory.X
