import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part13
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part01
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.X
structure ClosedPlaneData (K : Type) [Field K] (d : ℕ) (f : K[X]) where
  S : Finset K
  Gr : Finset K[X]
  Pl : Finset (K × K[X])
  j0 : Pl
  j1 : Pl
  hj : f = X ^ (d + 1) - C j0.1.1 * X ^ d - j0.1.2 ∧ j0.1.2.degree < d ∧ j1.1 = (j0.1.1, j0.1.2 + 1)
  deg : (∀ g ∈ Gr, g.natDegree ≤ d) ∧ ∀ l ∈ Pl, l.2.natDegree ≤ d
  mem : 0 ∈ Gr ∧ 1 ∈ Gr ∧ X ^ d ∈ Gr ∧ X ^ d + 1 ∈ Gr ∧ (0, 0) ∈ Pl ∧ (1, 0) ∈ Pl
  sl : ∀ l ∈ Pl, l.1 ∈ S ∧ (l.1, 0) ∈ Pl ∧ ∀ g, l.2 = (X - C l.1) * g → g ∈ Gr
  pp : ∀ l ∈ Pl, ∀ l' ∈ Pl, l ≠ l' → (l.1 ≠ l'.1 → C (l.1 - l'.1)⁻¹ * (l'.2 - l.2) ∈ Gr) ∧
    (l.1 = l'.1 → ∀ x, (l.2 - l'.2).IsRoot x → x ∈ S)
  gg : ∀ g ∈ Gr, ∀ g' ∈ Gr, g ≠ g' → ∀ x, (g - g').IsRoot x → x ∈ S
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} (D : ClosedPlaneData K d f)
def ClosedPlaneData.g0 : Option D.S → SurfaceForm₂ K := fun o => o.elim (0, 0, X) fun x => (0, 0, C x.1)
def ClosedPlaneData.g1 : Option D.Gr → SurfaceForm₂ K := fun o => o.elim (0, 1, 0) fun g => (0, 0, g.1)
def ClosedPlaneData.g2 : Option D.Pl → SurfaceForm₂ K := fun o => o.elim (1, 0, 0) fun l => (0, l.1.1, l.1.2)
def ClosedPlaneData.SurfaceFormSet : Set (SurfaceForm₂ K) := Set.range (fun x => D.g0 none - D.g0 (some x)) ∪ Set.range (fun x => D.g1 none - D.g1 (some x)) ∪
  Set.range fun x => D.g2 none - D.g2 (some x)
def ClosedPlaneData.Has (g : SurfaceForm₂ K) : Prop := (g.1 ≠ 0 → (-g.2.1 / g.1, C (-g.1⁻¹) * g.2.2) ∈ D.Pl) ∧
  (g.1 = 0 → g.2.1 ≠ 0 → C (-g.2.1⁻¹) * g.2.2 ∈ D.Gr) ∧ (g.1 = 0 → g.2.1 = 0 → g.2.2 ≠ 0 ∧ ∀ x, g.2.2.IsRoot x → x ∈ D.S)
def ClosedPlaneData.IsDataLe (D' : ClosedPlaneData K d f) : Prop := D.S ⊆ D'.S ∧ D.Gr ⊆ D'.Gr ∧ D.Pl ⊆ D'.Pl
def rr (d : ℕ) (x : K) : K[X] := X ^ d - (X - C x) ^ d
def ClosedPlaneData.Fin (x : K) : Prop := rr d x ∈ D.Gr ∧ rr d x + 1 ∈ D.Gr ∧ (x, (X - C x) * rr d x) ∈ D.Pl ∧ (x + 1, (X - C (x + 1)) * rr d x) ∈ D.Pl
def ClosedPlaneData.IsGenericBasePoint (y : K × K) : Prop := (∀ g ∈ D.SurfaceFormSet, fv (RingHom.id K) g y ≠ 0) ∧ ∀ l ∈ D.Pl, ¬ l.2.IsRoot l.1 →
  (∀ g ∈ D.Gr, l.2.eval y.1 ≠ (y.1 - l.1) * g.eval y.1) ∧ ∀ l' ∈ D.Pl, l' ≠ l → l.2.eval y.1 * (y.1 - l'.1) ≠ l'.2.eval y.1 * (y.1 - l.1)
abbrev ClosedPlaneData.GG : Type := G (M (Option D.S)) × G (M (Option D.Gr)) × G (M (Option D.Pl))
structure SurfaceSideData (ι : K →+* ℂ) (y : K × K) where
  f0 : C(FormSurface ι D.SurfaceFormSet, M (Option D.S))
  f1 : C(FormSurface ι D.SurfaceFormSet, M (Option D.Gr))
  f2 : C(FormSurface ι D.SurfaceFormSet, M (Option D.Pl))
  b : FormSurface ι D.SurfaceFormSet
  rep : Rep f0 (fun z i => fv ι (D.g0 i) z.1) ∧ Rep f1 (fun z i => fv ι (D.g1 i) z.1) ∧ Rep f2 fun z i => fv ι (D.g2 i) z.1
  hb : b.1 = (ι y.1, ι y.2)
variable {D} {ι : K →+* ℂ} {y : K × K} (a : SurfaceSideData D ι y)
def SurfaceSideData.Φ : G (FormSurface ι D.SurfaceFormSet) →ₜ* D.GG := (profinitePathMap a.f0).prod ((profinitePathMap a.f1).prod (profinitePathMap a.f2))
def SurfaceSideData.H : Subgroup D.GG := (ProfiniteFundamentalGroup a.b).map a.Φ.toMonoidHom
def SurfaceSideData.AuxiliaryProductSubgroup : Subgroup D.GG := (⊥ : Subgroup _).prod ((⊥ : Subgroup _).prod (ProfiniteFundamentalGroup (a.f2 a.b) ⊓ (profinitePathMap (fg .some)).toMonoidHom.ker))
def SurfaceSideData.SubgroupOfMeridian (m : D.GG) : Subgroup D.GG := a.H ⊓ (⊤ : Subgroup _).prod ((Subgroup.centralizer {m.2.1}).prod ⊤)
def SurfaceSideData.IsBasedLoopPair (u v : ℝ → ℂ × ℂ) (p q : G (FormSurface ι D.SurfaceFormSet)) : Prop := ∃ (γ δ : C(unitInterval, FormSurface ι D.SurfaceFormSet)),
  (∀ s, (γ s).1 = u s ∧ (δ s).1 = v s) ∧ ∃ π ∈ P a.b (γ 0), p = π⁻¹ * curveClass₂ γ * π ∧ q = π⁻¹ * curveClass₂ δ * π
end
def tor (d : ℕ) (θ ρ : ℝ) (x : Option ℂ) (w η : ℂ) : ℂ × ℂ := match x with
  | some x => (x + ρ * w, (x + ρ * w) ^ d + θ * η * (ρ * w) ^ d)
  | none => ((ρ * w)⁻¹, ((ρ * w)⁻¹) ^ d + θ * η)
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K} (a : SurfaceSideData D ι y)
def SurfaceSideData.IsCuspPair (θ ρ : ℝ) (x : Option K) (c n : D.GG) : Prop := ∃ p q,
  a.IsBasedLoopPair (fun s => tor d θ ρ (x.map ι) (unitCirclePoint₂ s) 1) (fun s => tor d θ ρ (x.map ι) 1 (unitCirclePoint₂ s)) p q ∧ c = a.Φ p ∧ n = a.Φ q
def SurfaceSideData.IsMeridian₂ (θ : ℝ) (m : D.GG) : Prop := ∃ p,
  a.IsBasedLoopPair (fun s => (ι y.1, ι y.1 ^ d + θ * unitCirclePoint₂ s)) (fun s => (ι y.1, ι y.1 ^ d + θ * unitCirclePoint₂ s)) p p ∧ m = a.Φ p
abbrev Rts (ι : K →+* ℂ) (f : K[X]) : Type := {z : ℂ // f.eval₂ ι z = 0}
structure SurfaceSideData.Top (θ ρ : ℝ) (rt : Fin (d + 1) ≃ Rts ι f) (w : D.Pl → D.GG) (m : D.GG) (c : Option D.S → D.GG)
    (r : Fin (d + 1) → D.GG) (t : Fin (d + 1) → G (FormSurface ι D.SurfaceFormSet)) : Prop where
  tw : ∀ j, IsClusterTwist {none, some j} (a.f2 a.b) (w j).2.2
  me : a.IsMeridian₂ θ m
  base : ProfiniteLoopLemmas.Base a.AuxiliaryProductSubgroup (a.SubgroupOfMeridian m) (a.H ⊔ a.AuxiliaryProductSubgroup) w
  spl : ∃ (π : Subgroup (G (M (Option D.S)))) (v : D.GG →ₜ* ProfiniteInt₃) (κ : ProfiniteInt₃ →ₜ* D.GG),
    ProfiniteLoopLemmas.Spl a.AuxiliaryProductSubgroup (a.SubgroupOfMeridian m) m c (ContinuousMonoidHom.fst _ _) π v κ
  rel : ProfiniteLoopLemmas.Rel (a.SubgroupOfMeridian m) m c r {z | ∃ j ≠ D.j0, ProfiniteLoopLemmas.SubgroupGeneratorCondition a.AuxiliaryProductSubgroup (a.SubgroupOfMeridian m) w j z}
  cu : ∀ x, ∃ n, a.IsCuspPair θ ρ (x.map Subtype.val) (c x) n ∧ n.2.1 = m.2.1
  ro : ∀ i, ProfiniteLoopLemmas.SubgroupGeneratorCondition a.AuxiliaryProductSubgroup (a.SubgroupOfMeridian m) w D.j0 (r i) ∧ a.IsBasedLoopPair (fun s => arc (rt i) ρ d (unitCirclePoint₂ s)) (fun s => arc (rt i) ρ d (unitCirclePoint₂ s)) (t i) (t i) ∧
    Commute (a.Φ (t i)) (r i) ∧ (a.Φ (t i)).1 = 1 ∧ (a.Φ (t i)).2.1 = m.2.1 ∧
    ∀ k : Fin 3 ↪ Option D.Pl, k 0 = none → k 1 = some D.j0 → k 2 = some D.j1 → profinitePathMap (fg k) (a.Φ (t i)).2.2 = profinitePathMap (fg k) (r i).2.2
end
def TwoParameterCondition (p : ℝ → ℝ → Prop) : Prop := ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ ρ in 𝓝[>] (0 : ℝ), p θ ρ
def One (p : ∀ (K : Type) [Field K], (K →+* ℂ) → ℕ → K[X] → Prop) : Prop := ∀ (K : Type) [Field K] (ι : K →+* ℂ) (d : ℕ) (f : K[X]),
  0 < d → f.Monic → Irreducible f → f.natDegree = d + 1 → (∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1) → p K ι d f
def DataClosure : Prop := One fun K _ ι d f => (∀ Fo, IsFiniteFormSet d Fo → ∃ D D1 : ClosedPlaneData K d f, (∀ g ∈ Fo, D.Has g) ∧ D.IsDataLe D1 ∧ (∀ x ∈ D.S, D1.Fin x) ∧
  ∃ y, D.IsGenericBasePoint y ∧ D1.IsGenericBasePoint y) ∧ ∀ (D : ClosedPlaneData K d f) y, D.IsGenericBasePoint y → Nonempty (SurfaceSideData D ι y) ∧ PathConnectedSpace (FormSurface ι D.SurfaceFormSet) ∧
    ∀ g, g.2.2.natDegree ≤ d → D.Has g → ∀ z : FormSurface ι D.SurfaceFormSet, fv ι g z.1 ≠ 0
def ThreefoldGroupEmbedding : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f) y (a : SurfaceSideData D ι y) (I : Type) [Finite I] (g : I → SurfaceForm₂ K) (φ : C(FormSurface ι D.SurfaceFormSet, M I)),
  IsFormTuple d {h | D.Has h} g → Rep φ (fun z i => fv ι (g i) z.1) → ∀ p ∈ ProfiniteFundamentalGroup a.b, a.Φ p = 1 → profinitePathMap φ p = 1
def FloorsStatement : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f) y (a : SurfaceSideData D ι y), ∀ g ∈ a.H, g.1 = 1 →
  profinitePathMap (fg .some) g.2.1 = 1 ∧ (g.2.1 = 1 → g ∈ a.AuxiliaryProductSubgroup)
def LocalModelProperties₂ : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f) y (a : SurfaceSideData D ι y), D.IsGenericBasePoint y →
  TwoParameterCondition fun θ ρ => ∃ rt w m c r t, a.Top θ ρ rt w m c r t
def ee (E : Fam) {A B C : Type} (g : G (M A) × G (M B) × G (M C)) : G (M A) × G (M B) × G (M C) := (E _ g.1, E _ g.2.1, E _ g.2.2)
def Two (p : ∀ (m : ProfiniteInt₃) (B : Fam) (K L : Type) [Field K] [Field L] [Algebra K L] (s : InductionStepSetting m B K L) (D : ClosedPlaneData K s.d (minpoly K s.α))
    (y : K × K), SurfaceSideData D s.i y → SurfaceSideData D s.σ y → Prop) : Prop :=
  All fun m B K L _ _ _ s => ∀ D y a a', D.IsGenericBasePoint y → p m B K L s D y a a'
def RulingCurveGeneration : Prop := Two fun _ _ K _ _ _ _ s D _ a a' => ee s.E '' (a.H : Set D.GG) = (a'.H : Set D.GG) ∧
  ∀ (I : Type) [Finite I] (g : I → SurfaceForm₂ K) φ φ', IsFormTuple s.d {h | D.Has h} g → Rep φ (fun z i => fv s.i (g i) z.1) →
    Rep φ' (fun z i => fv s.σ (g i) z.1) → ∀ p ∈ ProfiniteFundamentalGroup a.b, ∀ p' ∈ ProfiniteFundamentalGroup a'.b, ee s.E (a.Φ p) = a'.Φ p' → s.E I (profinitePathMap φ p) = profinitePathMap φ' p'
def LoopAuxiliaryProperty : Prop := Two fun m _ _ _ _ _ _ s _ _ a a' => ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ u u', a.IsMeridian₂ θ u → a'.IsMeridian₂ θ u' → ProfiniteLoopLemmas.IsConjugateIn a'.H (ee s.E u) (lp u' m)
def XM' : Prop := Two fun m _ _ _ _ _ _ s D y a a' => ∀ o : Option D.Gr, ∀ᶠ θ : ℝ in 𝓝[>] (0 : ℝ), ∀ p p',
  let u := fun (ι : _ →+* ℂ) (x : ℝ) => (ι y.1, o.elim ((θ : ℂ) * unitCirclePoint₂ x)⁻¹ fun g => ι (g.1.eval y.1) + θ * unitCirclePoint₂ x)
  a.IsBasedLoopPair (u s.i) (u s.i) p p → a'.IsBasedLoopPair (u s.σ) (u s.σ) p' p' → ProfiniteLoopLemmas.IsConjugateIn a'.H (ee s.E (a.Φ p)) (lp (a'.Φ p') m)
def SidesLinkedAtCusp {m B K L} [Field K] [Field L] [Algebra K L] (s : InductionStepSetting m B K L) {D : ClosedPlaneData K s.d (minpoly K s.α)} {y} (a : SurfaceSideData D s.i y) (a' : SurfaceSideData D s.σ y)
    (x : Option K) : Prop := TwoParameterCondition fun θ ρ => ∀ c n c' n', a.IsCuspPair θ ρ x c n → a'.IsCuspPair θ ρ x c' n' →
  ∃ h ∈ a'.H, h * ee s.E c * h⁻¹ = lp c' m ∧ (h * ee s.E n * h⁻¹).2.1 = lp n'.2.1 m
def X3 : Prop := Two fun _ _ _ _ _ _ _ s D _ a a' => ∀ x ∈ D.S, D.Fin x → SidesLinkedAtCusp s a a' (some x)
def X4 : Prop := Two fun _ _ _ _ _ _ _ s _ _ a a' => SidesLinkedAtCusp s a a' none
def PushDownToBase : Prop := Two fun _ _ K _ _ _ _ s D y a a' => ∀ (D1 : ClosedPlaneData K s.d _) (b : SurfaceSideData D1 s.i y) (b' : SurfaceSideData D1 s.σ y) (x : K),
  D.IsDataLe D1 → D1.IsGenericBasePoint y → D1.Fin x → ee s.E '' (a.H : Set D.GG) = (a'.H : Set D.GG) → SidesLinkedAtCusp s b b' (some x) → SidesLinkedAtCusp s a a' (some x)
def X5 : Prop := DataClosure → ThreefoldGroupEmbedding → FloorsStatement → LocalModelProperties₂ → RulingCurveGeneration → LoopAuxiliaryProperty → X3 → X4 → PushDownToBase → ProfiniteLoopLemmas.A4 → AtomicCaseStatement
end PadicSections.GrothendieckTeichmullerTheory.X
