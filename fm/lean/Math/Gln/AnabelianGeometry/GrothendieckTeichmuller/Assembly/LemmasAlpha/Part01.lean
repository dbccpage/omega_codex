import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part12
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.CoveringLemmas.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.MainStatements
noncomputable section
open Polynomial Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.Y
open PadicSections.GrothendieckTeichmullerTheory.X
structure GroupComparisonOnRoots (m : ProfiniteInt₃) (E : Fam) {I : Type} (a a' : M I) : Prop where
  bij : Set.BijOn (E I) (ProfiniteFundamentalGroup a) (ProfiniteFundamentalGroup a')
  forgetAux : ∀ (J : Type) (j : J ↪ I), ∀ p ∈ ProfiniteFundamentalGroup a, profinitePathMap (fg j) (E I p) = E J (profinitePathMap (fg j) p)
  tw : ∀ A p q, IsClusterTwist A a p → E I p = lp q m → IsClusterTwist A a' q
  wd : ∀ i j k l w, i ≠ j → k ≠ l → IsRatioWinding i j k l w → ∀ p ∈ ProfiniteFundamentalGroup a, ∀ q, E I p = lp q m → w q = w p
def RootAuxiliaryProperty : Prop := ∀ m B, Sys m B → P1.IsTwoMulAddOneUnit m ∧ ∀ (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam),
  Pre ι σ E B → ∀ (I : Type) [Finite I] (a : I ↪ K), GroupComparisonOnRoots m E (pt ι a) (pt σ a)
def DiscComplementGroup : Prop := ∀ (I : Type) [Finite I] (a : PlaneConfiguration I) (r : I → ℝ) (R : ℝ), (∀ i, 0 ≤ r i) →
  (∀ i j, i ≠ j → r i + r j < ‖a.1 i - a.1 j‖) → (∀ i, ‖a.1 i‖ + r i < R) →
  ∀ x y : {z : PuncturedLine a // ‖z.1‖ ≤ R ∧ ∀ i, r i ≤ ‖z.1 - a.1 i‖},
    Set.SurjOn (profinitePathMap ⟨Subtype.val, continuous_subtype_val⟩) (P x y) (P x.1 y.1)
def ArcsWithBaseTurns : Prop := ∀ (I : Type) [Finite I] (a : ℂ → I → ℂ) (v : I → I → ℤ), ModuliFrameLemmas.IsAsymptoticToMonomials a v →
  ∃ ε > 0, ∀ (w : ℂ) (b : PlaneConfiguration I) (γ : Path b b), w ≠ 0 → ‖w‖ < ε → (∀ s, (γ s).1 = a (w * unitCirclePoint₂ s)) →
    ∃ o L g, Tor o L (mk b) g ∧ profinitePathMap mk (cls γ) = multiTwist L g ∧
      (∀ A ∈ L, ∀ δ : Path b b, Turn A δ → g A = profinitePathMap mk (cls δ)) ∧
      ∀ A : Set I, A.Nontrivial → A ≠ Set.univ →
        (A ∈ L ↔ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ k ∉ A, v i k < v i j)
def Cen {I : Type} (a : M I) (τ T : G (M I)) : Prop := ∀ c ∈ ProfiniteFundamentalGroup a, Commute c τ → Commute c T
def TorusMembersFromMultiTwist : Prop := ∀ (I : Type) [Finite I] o L (a : M I) g, Tor o L a g → ∀ A ∈ L, ∀ T, IsClusterTwist A a T →
  (Cen a (multiTwist L g) T ↔ T = g A)
def CuspLoopsInsidePiece : Prop := ∀ (I J : Type) [Finite I] o L (a : M I) g A (k : J ↪ I) (u p : J) (W : Set (G (M I))),
  Tor o L a g → IsChildRepresentative L A k → (∀ i, Sib L A i (k u) → i = k u) → 3 ≤ Nat.card J → p ≠ u →
  (∀ h ∈ W, h ∈ PointPushingSubgroup (k u) a ∧ Commute h (multiTwist L g)) → Set.SurjOn (profinitePathMap (fg k)) W (PointPushingSubgroup u (fg k a)) →
  ∀ t t', IsClusterTwist {k u, k p} a t → IsClusterTwist {k u, k p} a t' → Commute t (multiTwist L g) → Commute t' (multiTwist L g) →
    ∃ h ∈ W, h * t * h⁻¹ = t'
def AssemblySecondImplication : Prop := ModuliFrameLemmas.All → R.ForgetOuterInjectiveOnFixed
section
variable {K : Type} [Field K] {d : ℕ} {f : K[X]} {D : ClosedPlaneData K d f} {ι : K →+* ℂ} {y : K × K} (a : SurfaceSideData D ι y)
def tb (ι : K →+* ℂ) (g : Option K[X]) (t η : ℂ) : ℂ × ℂ := (t, g.elim η⁻¹ fun g => g.eval₂ ι t + η)
def IsMeridianOfCurve (g : Option K[X]) (u : D.GG) : Prop := ∃ (t : ℂ) (ε : ℝ) (p : _), 0 < ε ∧
  (∀ᶠ t' in 𝓝 t, ∀ η, η ≠ 0 → ‖η‖ ≤ ε → ∀ h ∈ D.SurfaceFormSet, fv ι h (tb ι g t' η) ≠ 0) ∧
  a.IsBasedLoopPair (fun s => tb ι g t (ε * unitCirclePoint₂ s)) (fun s => tb ι g t (ε * unitCirclePoint₂ s)) p p ∧ u = a.Φ p
def T0 (x : Option D.S) (u : G (M (Option D.S))) : Prop := IsClusterTwist (cuspCondition₂ none (x.map some)) (a.f0 a.b) u
def T1 (g : K[X]) (u : G (M (Option D.Gr))) : Prop :=
  ∀ i : D.Gr, i.1 = g → IsClusterTwist {none, some i} (a.f1 a.b) u
def W1 (D : ClosedPlaneData K d f) (g : K[X]) (u : G (M (Option D.Gr))) (n : ℤ) : Prop := ∀ i j : D.Gr, i.1 = g →
  j.1 = g + 1 → ∀ w, IsRatioWinding none (some i) (some j) (some i) w → w u = zi n
def IsAdmissiblePolynomial (D : ClosedPlaneData K d f) (r : K[X]) : Prop := r ∈ D.Gr ∧ r + 1 ∈ D.Gr ∧ ∃ x x' : K, x ≠ x' ∧
  (x, (X - C x) * r) ∈ D.Pl ∧ (x', (X - C x') * r) ∈ D.Pl
def MemTubeWithWinding (g : Option K[X]) (x : Option D.S) (n : ℤ) (z : D.GG) : Prop :=
  z ∈ a.H ∧ (∃ u, IsMeridianOfCurve a g u ∧ Commute u z) ∧ T0 a x z.1 ∧ W1 D (g.getD 0) z.2.1 n
def F3 (x : D.S) (c : D.GG) (n : G (M (Option D.Gr))) : Prop :=
  MemTubeWithWinding a (some (rr d x.1)) (some x) d c ∧ T1 a (X ^ d) n ∧ Commute n c.2.1
def Lo (D : ClosedPlaneData K d f) : Set (Option D.Gr) := some '' {g | g.1.degree < d}
structure G4 (τ : D.GG) (x : G (M (Option D.Pl))) (T : G (M (Option D.Gr))) : Prop where
  tu : MemTubeWithWinding a none none (-d) τ
  hx : IsClusterTwist {none}ᶜ (a.f2 a.b) x ∧ Commute x τ.2.2
  hT : IsClusterTwist (Lo D) (a.f1 a.b) T ∧ Cen (a.f1 a.b) τ.2.1 T
structure H4 (τ : D.GG) (x : G (M (Option D.Pl))) (T : G (M (Option D.Gr))) (c : D.GG)
    (n : G (M (Option D.Gr))) : Prop where
  hn : T1 a (X ^ d) n ∧ Commute n T
  hc : c ∈ a.H ∧ c.1 = τ.1 ∧ Commute c.2.1 n ∧ Commute c.2.2 x ∧ W1 D (X ^ d) c.2.1 0
def F4 (c : D.GG) (n : G (M (Option D.Gr))) : Prop := ∃ τ x T, G4 a τ x T ∧ H4 a τ x T c n
end
def HoldsForEverySide (p : ∀ (K : Type) [Field K] (ι : K →+* ℂ) (d : ℕ) (f : K[X]) (D : ClosedPlaneData K d f) (y : K × K),
    SurfaceSideData D ι y → Prop) : Prop := One fun K _ ι d f => ∀ D y a, D.IsGenericBasePoint y → p K ι d f D y a
def HS : Prop := HoldsForEverySide fun _ _ _ _ _ D _ a => IsClosed (a.H : Set D.GG) ∧ ∀ h ∈ a.H,
  h.1 ∈ PointPushingSubgroup none (a.f0 a.b) ∧ h.2.1 ∈ ProfiniteFundamentalGroup (a.f1 a.b) ∧ h.2.2 ∈ ProfiniteFundamentalGroup (a.f2 a.b) ∧
  (h.1 = 1 → h.2.1 ∈ PointPushingSubgroup none (a.f1 a.b)) ∧ (h.1 = 1 → h.2.1 = 1 → h.2.2 ∈ PointPushingSubgroup none (a.f2 a.b)) ∧
  ∀ (J : Type) (k0 : J ↪ D.S) (k2 : J ↪ D.Pl), ∀ g ∈ D.Gr,
    (∀ j, (k2 j).1 = ((k0 j).1, (X - C (k0 j).1) * g)) →
    profinitePathMap (fg k2.optionMap) h.2.2 = profinitePathMap (fg k0.optionMap) h.1
def MeridianConjugacyClass : Prop := HoldsForEverySide fun K _ _ _ _ D _ a => ∀ g : Option K[X], g.getD 0 ∈ D.Gr →
  (∃ u, IsMeridianOfCurve a g u) ∧ ∀ u, IsMeridianOfCurve a g u → u ∈ a.H ∧ u.1 = 1 ∧ (∀ u', IsMeridianOfCurve a g u' ↔ ProfiniteLoopLemmas.IsConjugateIn a.H u' u) ∧
    (∀ i : Option D.Gr, i.map Subtype.val = g → IsClusterTwist (cuspCondition₂ none (i.map some)) (a.f1 a.b) u.2.1) ∧
    ∀ q ∈ PointPushingSubgroup none (a.f0 a.b), ∃ h ∈ a.H, Commute h u ∧ h.1 = q
def MeridianSecondProperty : Prop := HoldsForEverySide fun K _ _ _ _ D _ a => ∀ (g : Option K[X]) u, IsAdmissiblePolynomial D (g.getD 0) → IsMeridianOfCurve a g u →
  ∀ h ∈ a.H, Commute h u → h.1 = 1 → h.2.1 = 1 → h = 1
def TubeProperty : Prop := HoldsForEverySide fun K _ _ _ _ D _ a => ∀ (g : Option K[X]) x n z z', IsAdmissiblePolynomial D (g.getD 0) →
  MemTubeWithWinding a g x n z → MemTubeWithWinding a g x n z' → ProfiniteLoopLemmas.IsConjugateIn a.H z' z
def EVf : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f) (x : K), ∃ Ka : Finset ℂ, 0 ∉ Ka ∧
  ∀ θ R : ℝ, 0 < θ → ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ k : ℂ, k ≠ 0 → ‖k‖ ≤ R → (∀ κ ∈ Ka, θ ≤ ‖k - κ‖) →
    ∀ h ∈ D.SurfaceFormSet, fv ι h (ι x + w, (rr d x).eval₂ ι (ι x + w) + k * w ^ d) ≠ 0
def EVo : Prop := One fun K _ ι d f => ∀ (D : ClosedPlaneData K d f),
  (∀ ε : ℝ, 0 < ε → ∀ᶠ t in Bornology.cobounded ℂ, (∀ g ∈ D.Gr, g.degree < d → ‖g.eval₂ ι t‖ < ε * ‖t‖ ^ d) ∧
    ∀ p : ℂ, ε * ‖t‖ ^ d ≤ ‖p‖ → ∀ l ∈ D.Pl, ‖ι l.1 * p + l.2.eval₂ ι t‖ < ‖t * p‖) ∧
  (∃ ε R : ℝ, 0 < ε ∧ ∀ᶠ t in Bornology.cobounded ℂ, ∀ g ∈ D.Gr, ‖g.eval₂ ι t‖ < R * ‖t‖ ^ d ∧
    (ε * ‖t‖ ^ d < ‖g.eval₂ ι t‖ ∨ g.degree < d)) ∧
  ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ t in Bornology.cobounded ℂ, ∀ g ∈ D.Gr, g ≠ X ^ d → θ < ‖g.eval₂ ι t - t ^ d‖
def CuspPairsOneClass : Prop := HoldsForEverySide fun K _ _ _ _ _ _ a => ∀ x : Option K, TwoParameterCondition fun θ ρ => ∃ c ∈ a.H, ∃ n ∈ a.H,
  ∀ c' n', a.IsCuspPair θ ρ x c' n' ↔ ∃ h ∈ a.H, c' = h * c * h⁻¹ ∧ n' = h * n * h⁻¹
def T3 : Prop := HoldsForEverySide fun _ _ _ d _ D _ a => ∀ x : D.S, D.Fin x → TwoParameterCondition fun θ ρ => ∀ c n,
  a.IsCuspPair θ ρ (some x.1) c n → F3 a x c n.2.1 ∧ ∀ t, T1 a (X ^ d) t → Commute t c.2.1 →
    ∃ h ∈ a.H, Commute h c ∧ h.2.1 * t * h.2.1⁻¹ = n.2.1
def T4 : Prop := HoldsForEverySide fun _ _ _ d _ _ _ a => TwoParameterCondition fun θ ρ => ∀ c n, a.IsCuspPair θ ρ none c n → ∃ τ x T,
  G4 a τ x T ∧ H4 a τ x T c n.2.1 ∧ (∀ x' T', G4 a τ x' T' → x' = x ∧ T' = T) ∧
  ∀ t, T1 a (X ^ d) t → Commute t T →
    ∃ h ∈ a.H, h.1 = 1 ∧ Commute h.2.2 x ∧ h.2.1 * t * h.2.1⁻¹ = n.2.1
def U3 : Prop := HoldsForEverySide fun _ _ _ _ _ D _ a => ∀ x : D.S, D.Fin x → TwoParameterCondition fun θ ρ => ∀ c n,
  a.IsCuspPair θ ρ (some x.1) c n → n ∈ a.H ∧ F3 a x c n.2.1 ∧ ∀ z ν, F3 a x z ν →
    ∃ h ∈ a.H, h * z * h⁻¹ = c ∧ h.2.1 * ν * h.2.1⁻¹ = n.2.1
def U4 : Prop := HoldsForEverySide fun _ _ _ _ _ _ _ a => TwoParameterCondition fun θ ρ => ∀ c n, a.IsCuspPair θ ρ none c n →
  n ∈ a.H ∧ F4 a c n.2.1 ∧ ∀ z ν, F4 a z ν → ∃ h ∈ a.H, h * z * h⁻¹ = c ∧ h.2.1 * ν * h.2.1⁻¹ = n.2.1
def AssemblyAuxiliaryFirst : Prop := Two fun m _ _ _ _ _ _ s _ _ a a' => P1.IsTwoMulAddOneUnit m ∧ GroupComparisonOnRoots m s.E (a.f0 a.b) (a'.f0 a'.b) ∧
  GroupComparisonOnRoots m s.E (a.f1 a.b) (a'.f1 a'.b) ∧ GroupComparisonOnRoots m s.E (a.f2 a.b) (a'.f2 a'.b)
def AssemblyAuxiliarySecond : Prop := Two fun m _ K _ _ _ _ s D _ a a' => ∀ g : Option K[X], g.getD 0 ∈ D.Gr →
  ∃ u u', IsMeridianOfCurve a g u ∧ IsMeridianOfCurve a' g u' ∧ ee s.E u = lp u' m
def AssemblyAuxStatementA : Prop := Two fun m _ _ _ _ _ _ s D _ a a' => ∀ c n c' n', ee s.E c = lp c' m →
  s.E _ n = lp n' m → (∀ x : D.S, D.Fin x → F3 a x c n → F3 a' x c' n') ∧ (F4 a c n → F4 a' c' n')
def C5 : Prop := Two fun m _ _ _ _ _ _ s D _ a a' => ∀ θ ρ rt w u c r t rt' w' u' c' r' t',
  a.Top θ ρ rt w u c r t → a'.Top θ ρ rt' w' u' c' r' t' →
  (ProfiniteLoopLemmas.IsConjugateIn a'.H (ee s.E u) (lp u' m) → (∀ (x : Option D.S) n n', a.IsCuspPair θ ρ (x.map Subtype.val) (c x) n →
    a'.IsCuspPair θ ρ (x.map Subtype.val) (c' x) n' → ∃ h ∈ a'.H, h * ee s.E (c x) * h⁻¹ = lp (c' x) m ∧
      (h * ee s.E n * h⁻¹).2.1 = lp n'.2.1 m) → ∀ i, ∃ i', ∃ h ∈ a'.H,
    h * ee s.E (r i) * h⁻¹ = lp (r' i') m ∧ (h * ee s.E u * h⁻¹).2.1 = lp u'.2.1 m) ∧
  ∀ i i', ∀ h ∈ a'.H, h * ee s.E (r i) * h⁻¹ = lp (r' i') m →
    (h * ee s.E u * h⁻¹).2.1 = lp u'.2.1 m → h * ee s.E (a.Φ (t i)) * h⁻¹ = lp (a'.Φ (t' i')) m
def AssemblyAuxStatementB : Prop := Two fun m _ K _ _ _ _ s D _ a a' => ∀ Fo, X.IsFiniteFormSet s.d Fo → (∀ g ∈ Fo, D.Has g) →
  ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ (z : Rts s.σ (minpoly K s.α)) t t',
    a.IsBasedLoopPair (fun x => arc (s.ι s.α) ρ s.d (unitCirclePoint₂ x)) (fun x => arc (s.ι s.α) ρ s.d (unitCirclePoint₂ x)) t t →
    a'.IsBasedLoopPair (fun x => arc z ρ s.d (unitCirclePoint₂ x)) (fun x => arc z ρ s.d (unitCirclePoint₂ x)) t' t' →
    ProfiniteLoopLemmas.IsConjugateIn a'.H (lp (a'.Φ t') m) (ee s.E (a.Φ t)) → Nonempty (At s Fo)
structure AssemblyPremises : Prop where
  lib : BaseFacts
  xc : DataClosure
  xg : FloorsStatement
  xk : RulingCurveGeneration
def Top : Prop := AssemblyPremises → LoopAuxiliaryProperty ∧ XM' ∧ X3 ∧ X4 ∧ PushDownToBase ∧ X5
end PadicSections.GrothendieckTeichmullerTheory.Y
end
