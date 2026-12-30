import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement

namespace AbsoluteGrothendieck.UnramifiedTowerOpen
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1
  AbsoluteGrothendieck.TowerFormsPoints Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {Q : Type} [Group Q]

def FormsKillingKernelAtEveryPrime (T : CrossedProductTowers.Pre0AtEveryPrime A) (f : X.F →* Q) (V : Subgroup X.F) : Set T.KK :=
  {g | ∃ w ∈ CrossedProductTowers.WeightOneHomomorphismsAtEveryPrime A V, (∀ v : X.F, f v = 1 → w v = 0) ∧ T.IsFormOfHomomorphism V w g}

def RatiosGenerateFieldAtEveryPrime (T : CrossedProductTowers.Pre0AtEveryPrime A) (S : Set T.KK) : Prop :=
  ∀ a ∈ T.M ⊤, a ∈ IntermediateField.adjoin (Qb p) {z : T.KK | ∃ g ∈ S, ∃ g' ∈ S, z = g / g'}

def RatiosGenerateAndSeparateAtEveryPrime (T : CrossedProductTowers.Pre0AtEveryPrime A) (V : Subgroup X.F) (S : Set T.KK) : Prop :=
  RatiosGenerateFieldAtEveryPrime T S ∧ ∀ h : X.F, (∀ g ∈ S, T.a h g = g) → h ∈ V

def ContainsRootsUnramifiedOffCuspsAtEveryPrime (T : CrossedProductTowers.Pre0AtEveryPrime A) : Prop := ∃ (d : ℕ) (a : Fin (d + 1) → Qb p), 1 ≤ d ∧ Function.Injective a ∧
  (∀ j : Fin (d + 1), ∃ r : ℕ → T.KK, r 0 = T.x - algebraMap (Qb p) T.KK (a j) ∧ ∀ k : ℕ, r (k + 1) ^ p = r k) ∧
  Module.finrank (RatFunc (Qb p)) (T.M ⊤) * d + 2 = 2 * X.g + X.n

def HasOpenKernelStabilizerAtEveryPrime (A : ArithAtEveryPrime X) (f : X.F →* Q) : Prop := ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
  ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v : X.F, f v = 1 → f (A.ρ1 u v) = 1

def KillsKernelAtEveryPrime (M : ModAtEveryPrime X) (f : X.F →* Q) : Prop := ∀ v : X.F, f v = 1 → v ∈ M.V ∧ M.ab v = 0

def IsCrossedHomZeroOnKernelAtEveryPrime (M : ModAtEveryPrime X) (f : X.F →* Q) (ξ : X.F → padicIntMvPowerSeries p M.h) : Prop :=
  (∀ v ∈ M.V, ∀ y ∈ M.V, ξ (v * y) = ξ v + th p (M.ab v) * ξ y) ∧
  (∀ k : ℕ, IsLocallyConstant fun y : M.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (ξ (y : X.F))) ∧
  ∀ v : X.F, f v = 1 → ξ v = 0

def gensAtEveryPrime {V : Subgroup X.F} {g n : ℕ} (α β : Fin g → V) (y : Fin n → V) : ProPSurfaceGroupDuality.Gen g n → X.F :=
  Sum.elim (fun i : Fin g => (α i : X.F)) (Sum.elim (fun i : Fin g => (β i : X.F)) fun c : Fin n => (y c : X.F))

end
variable (p)

def Ker_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (r : ℕ)
    (Φ : Matrix (Fin r) (Fin M.R) (PowerSeries z.G.CC)) (T' : Matrix (Fin r) (Fin r) (PowerSeries z.G.CC)),
    (∀ (j : Fin r) (l : Fin M.R), Hol z.β (Φ j l)) →
    (∀ w : Fin M.R → PowerSeries z.G.CC, Φ *ᵥ ThetaConnection z.T w = ThetaConnection T' (Φ *ᵥ w)) →
    ∀ w : Fin M.R → PowerSeries z.G.CC, dd z.β (fun l : Fin M.R => M.ab (M.b l)) w = 0 → Φ *ᵥ w = 0 →
      ∃ Δ : PowerSeries z.G.CC, Δ ≠ 0 ∧ Δ • w ∈ Submodule.span (PowerSeries z.G.CC)
        {v : Fin M.R → PowerSeries z.G.CC | (∃ y : z.G.CC, v ∈ z.K y) ∧ Φ *ᵥ v = 0}

def Orth_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (g n : ℕ) (α β : Fin g → M.V) (y : Fin n → M.V)
    (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ), MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y →
    (∀ t : ProPSurfaceGroupDuality.Gen g n, u t = expSeriesUnit (z.β (M.ab (gensAtEveryPrime α β y t)))) →
    ProPSurfaceGroupDuality.surfaceRelator₄ u = 1 ∧ (∀ w : Fin M.R → PowerSeries z.G.CC, ∃ h, LiftAtEveryPrime p z (gensAtEveryPrime α β y) h w) ∧
    (∀ h : ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC, LiftAtEveryPrime p z (gensAtEveryPrime α β y) h 0 →
      ∃ c : PowerSeries z.G.CC, h = c • ProPSurfaceGroupDuality.rho u) ∧
    ∀ (x x' : z.G.CC), ∀ w ∈ z.K x, ∀ w' ∈ z.K x', ¬ Eqv z.β x x' → ∀ h h' : ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC,
      LiftAtEveryPrime p z (gensAtEveryPrime α β y) h w → LiftAtEveryPrime p z (gensAtEveryPrime α β y) h' w' →
      ProPSurfaceGroupDuality.bf u h (fun t : ProPSurfaceGroupDuality.Gen g n => PowerSeries.rescale (-1) (h' t)) = 0

def Iso_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] (f : X.F →* Q)
    (g n : ℕ) (α β : Fin g → M.V) (y : Fin n → M.V) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ)
    (ξ ξ' : X.F → padicIntMvPowerSeries p M.h), Continuous f → ProP p Q → KillsKernelAtEveryPrime M f → IsFreeProP p (⊤ : Subgroup (M.V.map f)) →
    MarkSys p α β y → (∀ c : Fin n, f (y c) = 1) → (∀ t : ProPSurfaceGroupDuality.Gen g n, u t = expSeriesUnit (z.β (M.ab (gensAtEveryPrime α β y t)))) →
    IsCrossedHomZeroOnKernelAtEveryPrime M f ξ → IsCrossedHomZeroOnKernelAtEveryPrime M f ξ' →
    (ProPSurfaceGroupDuality.ev u (fun t : ProPSurfaceGroupDuality.Gen g n => onZ z.G.io z.β (ξ (gensAtEveryPrime α β y t)))
      fun t : ProPSurfaceGroupDuality.Gen g n => PowerSeries.rescale (-1) (onZ z.G.io z.β (ξ' (gensAtEveryPrime α β y t)))).z = 0

def Quo_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q]
    (f : X.F →* Q), Continuous f → ProP p Q → HasOpenKernelStabilizerAtEveryPrime A f → KillsKernelAtEveryPrime M f → IsFreeProP p (⊤ : Subgroup (M.V.map f)) →
    ∃ (r : ℕ) (e : Fin r → X.F) (ξ : Fin r → X.F → padicIntMvPowerSeries p M.h)
      (T' : Matrix (Fin r) (Fin r) (PowerSeries z.G.CC)), (∀ j : Fin r, e j ∈ M.V ∧ IsCrossedHomZeroOnKernelAtEveryPrime M f (ξ j)) ∧
      (∀ v ∈ M.V, (∀ j : Fin r, ξ j v = ∑ l, ξ j (M.b l) * M.D v l) ∧
        th p (M.ab v) - 1 = ∑ j, ξ j v * (th p (M.ab (e j)) - 1) ∧
        ∀ i : Fin M.h, M.ab v i = ∑ j, MvPowerSeries.constantCoeff (ξ j v) * M.ab (e j) i) ∧
      ∀ w : Fin M.R → PowerSeries z.G.CC,
        (Matrix.of fun (j : Fin r) (l : Fin M.R) => onZ z.G.io z.β (ξ j (M.b l))) *ᵥ ThetaConnection z.T w =
          ThetaConnection T' ((Matrix.of fun (j : Fin r) (l : Fin M.R) => onZ z.G.io z.β (ξ j (M.b l))) *ᵥ w)

def Van_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q]
    (f : X.F →* Q), Continuous f → ProP p Q → HasOpenKernelStabilizerAtEveryPrime A f → KillsKernelAtEveryPrime M f → (∀ c : Fin X.n, f (X.x c) = 1) →
    IsFreeProP p (⊤ : Subgroup (M.V.map f)) → ∀ x : z.G.CC, z.m x = 1 → ∀ w ∈ z.K x, ∀ i : Fin M.h, yBAtEveryPrime z w i = 0

def Mono_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : CrossedProductTowers.Pre0AtEveryPrime A) (V : Subgroup X.F) (S S' : Set T.KK),
    T.E = ⊤ → S ⊆ Submodule.span (Qb p) S' → RatiosGenerateAndSeparateAtEveryPrime T V S → RatiosGenerateAndSeparateAtEveryPrime T V S'

def Lvl_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A) (Q : Type) [Group Q] (f : X.F →* Q)
    (V : Subgroup X.F), T.E = ⊤ → IsOpen (V : Set X.F) → f.ker ≤ V → RatiosGenerateFieldAtEveryPrime T.toPre0AtEveryPrime (FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f V) →
    ∃ H : Subgroup X.F, IsOpen (H : Set X.F) ∧ f.ker ≤ H ∧ RatiosGenerateAndSeparateAtEveryPrime T.toPre0AtEveryPrime H (FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f H)

def Lat_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A) (Q : Type) [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (f : X.F →* Q)
    (H : Subgroup X.F), Continuous f → ProP p Q → IsOpen (H : Set X.F) → f.ker ≤ H → HasOpenKernelStabilizerAtEveryPrime A f → (∃ g ∈ FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f H, g ≠ 0) →
    ∃ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (g : Fin (M.d + 1) → T.KK), M.V = H ∧ KillsKernelAtEveryPrime M f ∧ z.Alg A ∧ OmZAtEveryPrime T.toPre0AtEveryPrime z g ∧
      FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f H ⊆ Submodule.span (Qb p) (Set.range g)

def Sep_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (io io' : T.KK →+* z.G.CC) (q q' : z.G.De → X.F), T.E = ⊤ → z.Alg A →
    OmZAtEveryPrime T.toPre0AtEveryPrime z g → RatiosGenerateAndSeparateAtEveryPrime T.toPre0AtEveryPrime M.V (Set.range g) → IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q →
    IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io' q' → ∑ j, z.G.θ j * io (g j) = 0 →
    (∀ j k : Fin (M.d + 1), W82.EptAtEveryPrime z q j k = W82.EptAtEveryPrime z q' j k) → ∀ a ∈ T.M M.V, io' a = io a

def Cnt_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK), T.E = ⊤ → ContainsRootsUnramifiedOffCuspsAtEveryPrime T.toPre0AtEveryPrime → M.IsFull → z.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z g →
    ∃ io : Fin (M.R - 1) → (T.KK →+* z.G.CC), (∀ i : Fin (M.R - 1), W83.IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g (io i)) ∧
      ∀ i i' : Fin (M.R - 1), (∀ a ∈ T.M M.V, io i a = io i' a) → i = i'

def Zer_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK), z.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z g → RatiosGenerateFieldAtEveryPrime T.toPre0AtEveryPrime (Set.range g) →
    g ≠ 0 ∧ ∃ io : T.KK →+* z.G.CC, W83.IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io

def All_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)), T.E = ⊤ → ContainsRootsUnramifiedOffCuspsAtEveryPrime T.toPre0AtEveryPrime →
    W83.DatAtEveryPrime T.toPre0AtEveryPrime z g B U → RatiosGenerateAndSeparateAtEveryPrime T.toPre0AtEveryPrime M.V (Set.range g) → ∀ XX : Finset z.G.CC, z.Reps XX →
    ∃ (io : z.G.CC → (T.KK →+* z.G.CC)) (q : z.G.CC → z.G.De → X.F), ∀ x ∈ XX, z.m x = 1 ∧
      IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G (io x) (q x) ∧ ∑ j, z.G.θ j * io x (g j) = 0 ∧
      (∀ j k : Fin (M.d + 1), W82.EptAtEveryPrime z (q x) j k = - z.E x j k) ∧
      ∀ x' ∈ XX, (∀ a ∈ T.M M.V, io x' a = io x a) → x' = x

def Lim_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M')
    (s : StepAtEveryPrime z z') (g : Fin (M'.d + 1) → T.KK) (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* z'.G.CC))
    (q : ℕ → z'.G.De → X.F), z.Alg A → z'.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z' g → (∃ j, g (s.ι j) ≠ 0) →
    (𝒰 : Filter ℕ) ≤ atTop →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsPtAtEveryPrime T.toPre0AtEveryPrime M'.V z'.G (io N) (q N) ∧
      ∀ k, ∑ j, z'.G.θ j * W82.EptAtEveryPrime (W82.onAtEveryPrime z' (s.pt N)) (q N) j k = 0) →
    (¬ ∀ j k : Fin (M.d + 1), Tendsto (fun N : ℕ => W82.EptAtEveryPrime (W82.onAtEveryPrime z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰
      (𝓝 (0 : z'.G.CC))) →
    ∃ (io0 : T.KK →+* z.G.CC) (q0 : z.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io0 q0 ∧
      ∑ j, z.G.θ j * io0 (g (s.ι j)) = 0 ∧ (∀ a : T.KK, Tendsto (fun N : ℕ => io N a) 𝒰 (𝓝 (s.φ (io0 a)))) ∧
      ∀ j k : Fin (M.d + 1), Tendsto (fun N : ℕ => W82.EptAtEveryPrime (W82.onAtEveryPrime z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰
        (𝓝 (s.φ (W82.EptAtEveryPrime z q0 j k)))

def One_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK), 2 ≤ X.n → T.E = ⊤ → ContainsRootsUnramifiedOffCuspsAtEveryPrime T.toPre0AtEveryPrime → z.Alg A → OmZAtEveryPrime T.toPre0AtEveryPrime z g →
    RatiosGenerateAndSeparateAtEveryPrime T.toPre0AtEveryPrime M.V (Set.range g) → ∀ x : z.G.CC, z.Cl x → (∃ j k : Fin (M.d + 1), z.E x j k ≠ 0) → z.m x = 1

def Core_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q]
    (f : X.F →* Q) (V : Subgroup X.F), 2 ≤ X.n → T.E = ⊤ → ContainsRootsUnramifiedOffCuspsAtEveryPrime T.toPre0AtEveryPrime → Continuous f → ProP p Q → HasOpenKernelStabilizerAtEveryPrime A f →
    (∀ c : Fin X.n, f (X.x c) = 1) → IsOpen (V : Set X.F) → f.ker ≤ V → RatiosGenerateFieldAtEveryPrime T.toPre0AtEveryPrime (FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f V) →
    ¬ ∀ H : Subgroup X.F, IsOpen (H : Set X.F) → f.ker ≤ H → IsFreeProP p (⊤ : Subgroup (H.map f))

def PuncturedTowerCurveAtEveryPrime : Prop := ∀ (X0 : CurveHodgeTateWeights.R.CtxAtEveryPrime p) (A0 : CurveHodgeTateWeights.R.ArithAtEveryPrime X0) (T0 : CurveHodgeTateWeights.R.Pre0AtEveryPrime A0), UnrAtEveryPrime T0 →
    ∃ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : CrossedProductTowers.PreAtEveryPrime A) (f : X.F →* X0.F) (ι : T0.KK →ₐ[Qb p] T.KK), 2 ≤ X.n ∧ T.E = ⊤ ∧
      ContainsRootsUnramifiedOffCuspsAtEveryPrime T.toPre0AtEveryPrime ∧ Continuous f ∧ f.range = T0.D ∧ (∀ c : Fin X.n, f (X.x c) = 1) ∧ ι T0.x = T.x ∧
      (∀ a ∈ T.M ⊤, ∃ b ∈ T0.M ⊤, ι b = a) ∧ (∀ (y : X.F) (a : T0.KK), ι (T0.a (f y) a) = T.a y (ι a)) ∧
      ∀ V : Subgroup X0.F, IsOpen (V : Set X0.F) → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
        ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ U → ∃ σ0 : A0.G1, ∃ t ∈ V, (σ0 : padicAbsGaloisGroup p) = σ ∧
          ∀ y : X.F, f (A.ρ1 σ y) = t * A0.ρ1 σ0 (f y) * t⁻¹

end

end AbsoluteGrothendieck.UnramifiedTowerOpen
