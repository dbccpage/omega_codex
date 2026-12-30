import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement

namespace AbsoluteGrothendieck.UnramifiedTowerOpen
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1
  AbsoluteGrothendieck.TowerFormsPoints Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : Ctx p} {A : Arith X} {Q : Type} [Group Q]
def FormsKillingKernel (T : CrossedProductTowers.Pre0 A) (f : X.F →* Q) (V : Subgroup X.F) : Set T.KK :=
  {g | ∃ w ∈ CrossedProductTowers.WeightOneHomomorphisms A V, (∀ v : X.F, f v = 1 → w v = 0) ∧ T.IsFormOfHomomorphism V w g}
def RatiosGenerateField (T : CrossedProductTowers.Pre0 A) (S : Set T.KK) : Prop :=
  ∀ a ∈ T.M ⊤, a ∈ IntermediateField.adjoin (Qb p) {z : T.KK | ∃ g ∈ S, ∃ g' ∈ S, z = g / g'}
def RatiosGenerateAndSeparate (T : CrossedProductTowers.Pre0 A) (V : Subgroup X.F) (S : Set T.KK) : Prop :=
  RatiosGenerateField T S ∧ ∀ h : X.F, (∀ g ∈ S, T.a h g = g) → h ∈ V
def ContainsRootsUnramifiedOffCusps (T : CrossedProductTowers.Pre0 A) : Prop := ∃ (d : ℕ) (a : Fin (d + 1) → Qb p), 1 ≤ d ∧ Function.Injective a ∧
  (∀ j : Fin (d + 1), ∃ r : ℕ → T.KK, r 0 = T.x - algebraMap (Qb p) T.KK (a j) ∧ ∀ k : ℕ, r (k + 1) ^ p = r k) ∧
  Module.finrank (RatFunc (Qb p)) (T.M ⊤) * d + 2 = 2 * X.g + X.n
def HasOpenKernelStabilizer (A : Arith X) (f : X.F →* Q) : Prop := ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
  ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v : X.F, f v = 1 → f (A.ρ1 u v) = 1
def KillsKernel (M : Mod X) (f : X.F →* Q) : Prop := ∀ v : X.F, f v = 1 → v ∈ M.V ∧ M.ab v = 0
def IsCrossedHomZeroOnKernel (M : Mod X) (f : X.F →* Q) (ξ : X.F → padicIntMvPowerSeries p M.h) : Prop :=
  (∀ v ∈ M.V, ∀ y ∈ M.V, ξ (v * y) = ξ v + th p (M.ab v) * ξ y) ∧
  (∀ k : ℕ, IsLocallyConstant fun y : M.V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p M.h ^ k) (ξ (y : X.F))) ∧
  ∀ v : X.F, f v = 1 → ξ v = 0
def gens {V : Subgroup X.F} {g n : ℕ} (α β : Fin g → V) (y : Fin n → V) : ProPSurfaceGroupDuality.Gen g n → X.F :=
  Sum.elim (fun i : Fin g => (α i : X.F)) (Sum.elim (fun i : Fin g => (β i : X.F)) fun c : Fin n => (y c : X.F))
end
variable (p)

def Alg_Cut : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (g n m : ℕ) (u : ProPSurfaceGroupDuality.Gen g n → Rˣ)
    (a b : Fin m → ProPSurfaceGroupDuality.Gen g n → R) (h : ProPSurfaceGroupDuality.Gen g n → R), ProPSurfaceGroupDuality.surfaceRelator₄ u = 1 → (∀ c : Fin n, u (ProPSurfaceGroupDuality.gx c) = 1) →
    (∀ (j : Fin m) (c : Fin n), a j (ProPSurfaceGroupDuality.gx c) = 0 ∧ b j (ProPSurfaceGroupDuality.gx c) = 0) →
    (∀ j k : Fin m, (ProPSurfaceGroupDuality.ev u (a j) (b k)).z = 0) →
    (∀ h' : ProPSurfaceGroupDuality.Gen g n → R, (∀ k : Fin m, b k ⬝ᵥ h' = 0) → ProPSurfaceGroupDuality.bf u h h' = 0) → ∀ j : Fin m, a j ⬝ᵥ h = 0

def Ker_Cut : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (r : ℕ)
    (Φ : Matrix (Fin r) (Fin M.R) (PowerSeries z.G.CC)) (T' : Matrix (Fin r) (Fin r) (PowerSeries z.G.CC)),
    (∀ (j : Fin r) (l : Fin M.R), Hol z.β (Φ j l)) →
    (∀ w : Fin M.R → PowerSeries z.G.CC, Φ *ᵥ ThetaConnection z.T w = ThetaConnection T' (Φ *ᵥ w)) →
    ∀ w : Fin M.R → PowerSeries z.G.CC, dd z.β (fun l : Fin M.R => M.ab (M.b l)) w = 0 → Φ *ᵥ w = 0 →
      ∃ Δ : PowerSeries z.G.CC, Δ ≠ 0 ∧ Δ • w ∈ Submodule.span (PowerSeries z.G.CC)
        {v : Fin M.R → PowerSeries z.G.CC | (∃ y : z.G.CC, v ∈ z.K y) ∧ Φ *ᵥ v = 0}

def UniqueZeroNearSimpleZero : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] (Ω : Type) [NormedField Ω]
    [Algebra k Ω] (n : ℕ) (g : Fin n → M) (c : ℕ → Fin n → Ω) (c0 : Fin n → Ω) (φ φ' : ℕ → (M →+* Ω))
    (φ0 : M →+* Ω) (𝒰 : Ultrafilter ℕ),
    (∀ᶠ N in (𝒰 : Filter ℕ), (∀ s : k, φ N (algebraMap k M s) = algebraMap k Ω s ∧
      φ' N (algebraMap k M s) = algebraMap k Ω s) ∧
      ∑ j, c N j * φ N (g j) = 0 ∧ ∑ j, c N j * φ' N (g j) = 0) →
    (∀ a : M, Tendsto (fun N : ℕ => φ N a) 𝒰 (𝓝 (φ0 a)) ∧ Tendsto (fun N : ℕ => φ' N a) 𝒰 (𝓝 (φ0 a))) →
    (∀ j : Fin n, Tendsto (fun N : ℕ => c N j) 𝒰 (𝓝 (c0 j))) → ∑ j, c0 j * φ0 (dx k M (g j)) ≠ 0 →
    ∀ᶠ N in (𝒰 : Filter ℕ), φ N = φ' N

def Orth_Cut : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (g n : ℕ) (α β : Fin g → M.V) (y : Fin n → M.V)
    (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ), MarkSys p α β y → AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x M.V y →
    (∀ t : ProPSurfaceGroupDuality.Gen g n, u t = expSeriesUnit (z.β (M.ab (gens α β y t)))) →
    ProPSurfaceGroupDuality.surfaceRelator₄ u = 1 ∧ (∀ w : Fin M.R → PowerSeries z.G.CC, ∃ h, Lift p z (gens α β y) h w) ∧
    (∀ h : ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC, Lift p z (gens α β y) h 0 →
      ∃ c : PowerSeries z.G.CC, h = c • ProPSurfaceGroupDuality.rho u) ∧
    ∀ (x x' : z.G.CC), ∀ w ∈ z.K x, ∀ w' ∈ z.K x', ¬ Eqv z.β x x' → ∀ h h' : ProPSurfaceGroupDuality.Gen g n → PowerSeries z.G.CC,
      Lift p z (gens α β y) h w → Lift p z (gens α β y) h' w' →
      ProPSurfaceGroupDuality.bf u h (fun t : ProPSurfaceGroupDuality.Gen g n => PowerSeries.rescale (-1) (h' t)) = 0

def Iso_Cut : Prop := ∀ (X : Ctx p) (M : Mod X) (z : Pt M) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] (f : X.F →* Q)
    (g n : ℕ) (α β : Fin g → M.V) (y : Fin n → M.V) (u : ProPSurfaceGroupDuality.Gen g n → (PowerSeries z.G.CC)ˣ)
    (ξ ξ' : X.F → padicIntMvPowerSeries p M.h), Continuous f → ProP p Q → KillsKernel M f → IsFreeProP p (⊤ : Subgroup (M.V.map f)) →
    MarkSys p α β y → (∀ c : Fin n, f (y c) = 1) → (∀ t : ProPSurfaceGroupDuality.Gen g n, u t = expSeriesUnit (z.β (M.ab (gens α β y t)))) →
    IsCrossedHomZeroOnKernel M f ξ → IsCrossedHomZeroOnKernel M f ξ' →
    (ProPSurfaceGroupDuality.ev u (fun t : ProPSurfaceGroupDuality.Gen g n => onZ z.G.io z.β (ξ (gens α β y t)))
      fun t : ProPSurfaceGroupDuality.Gen g n => PowerSeries.rescale (-1) (onZ z.G.io z.β (ξ' (gens α β y t)))).z = 0

def Quo_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q]
    (f : X.F →* Q), Continuous f → ProP p Q → HasOpenKernelStabilizer A f → KillsKernel M f → IsFreeProP p (⊤ : Subgroup (M.V.map f)) →
    ∃ (r : ℕ) (e : Fin r → X.F) (ξ : Fin r → X.F → padicIntMvPowerSeries p M.h)
      (T' : Matrix (Fin r) (Fin r) (PowerSeries z.G.CC)), (∀ j : Fin r, e j ∈ M.V ∧ IsCrossedHomZeroOnKernel M f (ξ j)) ∧
      (∀ v ∈ M.V, (∀ j : Fin r, ξ j v = ∑ l, ξ j (M.b l) * M.D v l) ∧
        th p (M.ab v) - 1 = ∑ j, ξ j v * (th p (M.ab (e j)) - 1) ∧
        ∀ i : Fin M.h, M.ab v i = ∑ j, MvPowerSeries.constantCoeff (ξ j v) * M.ab (e j) i) ∧
      ∀ w : Fin M.R → PowerSeries z.G.CC,
        (Matrix.of fun (j : Fin r) (l : Fin M.R) => onZ z.G.io z.β (ξ j (M.b l))) *ᵥ ThetaConnection z.T w =
          ThetaConnection T' ((Matrix.of fun (j : Fin r) (l : Fin M.R) => onZ z.G.io z.β (ξ j (M.b l))) *ᵥ w)

def Van_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (M : Mod X) (z : Pt M) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q]
    (f : X.F →* Q), Continuous f → ProP p Q → HasOpenKernelStabilizer A f → KillsKernel M f → (∀ c : Fin X.n, f (X.x c) = 1) →
    IsFreeProP p (⊤ : Subgroup (M.V.map f)) → ∀ x : z.G.CC, z.m x = 1 → ∀ w ∈ z.K x, ∀ i : Fin M.h, yB z w i = 0

def Mono_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : CrossedProductTowers.Pre0 A) (V : Subgroup X.F) (S S' : Set T.KK),
    T.E = ⊤ → S ⊆ Submodule.span (Qb p) S' → RatiosGenerateAndSeparate T V S → RatiosGenerateAndSeparate T V S'
def Lvl_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : CrossedProductTowers.Pre A) (Q : Type) [Group Q] (f : X.F →* Q)
    (V : Subgroup X.F), T.E = ⊤ → IsOpen (V : Set X.F) → f.ker ≤ V → RatiosGenerateField T.toPre0 (FormsKillingKernel T.toPre0 f V) →
    ∃ H : Subgroup X.F, IsOpen (H : Set X.F) ∧ f.ker ≤ H ∧ RatiosGenerateAndSeparate T.toPre0 H (FormsKillingKernel T.toPre0 f H)
def Lat_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : CrossedProductTowers.Pre A) (Q : Type) [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (f : X.F →* Q)
    (H : Subgroup X.F), Continuous f → ProP p Q → IsOpen (H : Set X.F) → f.ker ≤ H → HasOpenKernelStabilizer A f → (∃ g ∈ FormsKillingKernel T.toPre0 f H, g ≠ 0) →
    ∃ (M : Mod X) (z : Pt M) (g : Fin (M.d + 1) → T.KK), M.V = H ∧ KillsKernel M f ∧ z.Alg A ∧ OmZ T.toPre0 z g ∧
      FormsKillingKernel T.toPre0 f H ⊆ Submodule.span (Qb p) (Set.range g)
def Sep_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : CrossedProductTowers.Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (io io' : T.KK →+* z.G.CC) (q q' : z.G.De → X.F), T.E = ⊤ → z.Alg A →
    OmZ T.toPre0 z g → RatiosGenerateAndSeparate T.toPre0 M.V (Set.range g) → IsPt T.toPre0 M.V z.G io q →
    IsPt T.toPre0 M.V z.G io' q' → ∑ j, z.G.θ j * io (g j) = 0 →
    (∀ j k : Fin (M.d + 1), W82.Ept z q j k = W82.Ept z q' j k) → ∀ a ∈ T.M M.V, io' a = io a
def Cnt_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : CrossedProductTowers.Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK), T.E = ⊤ → ContainsRootsUnramifiedOffCusps T.toPre0 → M.IsFull → z.Alg A → OmZ T.toPre0 z g →
    ∃ io : Fin (M.R - 1) → (T.KK →+* z.G.CC), (∀ i : Fin (M.R - 1), W83.IsPointOnHyperplane T.toPre0 z g (io i)) ∧
      ∀ i i' : Fin (M.R - 1), (∀ a ∈ T.M M.V, io i a = io i' a) → i = i'
def Zer_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : CrossedProductTowers.Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK), z.Alg A → OmZ T.toPre0 z g → RatiosGenerateField T.toPre0 (Set.range g) →
    g ≠ 0 ∧ ∃ io : T.KK →+* z.G.CC, W83.IsPointOnHyperplane T.toPre0 z g io
def All_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : CrossedProductTowers.Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)), T.E = ⊤ → ContainsRootsUnramifiedOffCusps T.toPre0 →
    W83.Dat T.toPre0 z g B U → RatiosGenerateAndSeparate T.toPre0 M.V (Set.range g) → ∀ XX : Finset z.G.CC, z.Reps XX →
    ∃ (io : z.G.CC → (T.KK →+* z.G.CC)) (q : z.G.CC → z.G.De → X.F), ∀ x ∈ XX, z.m x = 1 ∧
      IsPt T.toPre0 M.V z.G (io x) (q x) ∧ ∑ j, z.G.θ j * io x (g j) = 0 ∧
      (∀ j k : Fin (M.d + 1), W82.Ept z (q x) j k = - z.E x j k) ∧
      ∀ x' ∈ XX, (∀ a ∈ T.M M.V, io x' a = io x a) → x' = x
def Lim_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : CrossedProductTowers.Pre A) (M M' : Mod X) (z : Pt M) (z' : Pt M')
    (s : Step z z') (g : Fin (M'.d + 1) → T.KK) (𝒰 : Ultrafilter ℕ) (io : ℕ → (T.KK →+* z'.G.CC))
    (q : ℕ → z'.G.De → X.F), z.Alg A → z'.Alg A → OmZ T.toPre0 z' g → (∃ j, g (s.ι j) ≠ 0) →
    (𝒰 : Filter ℕ) ≤ atTop →
    (∀ᶠ N in (𝒰 : Filter ℕ), IsPt T.toPre0 M'.V z'.G (io N) (q N) ∧
      ∀ k, ∑ j, z'.G.θ j * W82.Ept (W82.on z' (s.pt N)) (q N) j k = 0) →
    (¬ ∀ j k : Fin (M.d + 1), Tendsto (fun N : ℕ => W82.Ept (W82.on z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰
      (𝓝 (0 : z'.G.CC))) →
    ∃ (io0 : T.KK →+* z.G.CC) (q0 : z.G.De → X.F), IsPt T.toPre0 M.V z.G io0 q0 ∧
      ∑ j, z.G.θ j * io0 (g (s.ι j)) = 0 ∧ (∀ a : T.KK, Tendsto (fun N : ℕ => io N a) 𝒰 (𝓝 (s.φ (io0 a)))) ∧
      ∀ j k : Fin (M.d + 1), Tendsto (fun N : ℕ => W82.Ept (W82.on z' (s.pt N)) (q N) (s.ι j) (s.ι k)) 𝒰
        (𝓝 (s.φ (W82.Ept z q0 j k)))
def One_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : CrossedProductTowers.Pre A) (M : Mod X) (z : Pt M)
    (g : Fin (M.d + 1) → T.KK), 2 ≤ X.n → T.E = ⊤ → ContainsRootsUnramifiedOffCusps T.toPre0 → z.Alg A → OmZ T.toPre0 z g →
    RatiosGenerateAndSeparate T.toPre0 M.V (Set.range g) → ∀ x : z.G.CC, z.Cl x → (∃ j k : Fin (M.d + 1), z.E x j k ≠ 0) → z.m x = 1

def Core_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : CrossedProductTowers.Pre A) (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q]
    (f : X.F →* Q) (V : Subgroup X.F), 2 ≤ X.n → T.E = ⊤ → ContainsRootsUnramifiedOffCusps T.toPre0 → Continuous f → ProP p Q → HasOpenKernelStabilizer A f →
    (∀ c : Fin X.n, f (X.x c) = 1) → IsOpen (V : Set X.F) → f.ker ≤ V → RatiosGenerateField T.toPre0 (FormsKillingKernel T.toPre0 f V) →
    ¬ ∀ H : Subgroup X.F, IsOpen (H : Set X.F) → f.ker ≤ H → IsFreeProP p (⊤ : Subgroup (H.map f))

def PuncturedTowerCurve : Prop := ∀ (X0 : CurveHodgeTateWeights.R.Ctx p) (A0 : CurveHodgeTateWeights.R.Arith X0) (T0 : CurveHodgeTateWeights.R.Pre0 A0), Unr T0 →
    ∃ (X : Ctx p) (A : Arith X) (T : CrossedProductTowers.Pre A) (f : X.F →* X0.F) (ι : T0.KK →ₐ[Qb p] T.KK), 2 ≤ X.n ∧ T.E = ⊤ ∧
      ContainsRootsUnramifiedOffCusps T.toPre0 ∧ Continuous f ∧ f.range = T0.D ∧ (∀ c : Fin X.n, f (X.x c) = 1) ∧ ι T0.x = T.x ∧
      (∀ a ∈ T.M ⊤, ∃ b ∈ T0.M ⊤, ι b = a) ∧ (∀ (y : X.F) (a : T0.KK), ι (T0.a (f y) a) = T.a y (ι a)) ∧
      ∀ V : Subgroup X0.F, IsOpen (V : Set X0.F) → ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
        ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ U → ∃ σ0 : A0.G1, ∃ t ∈ V, (σ0 : padicAbsGaloisGroup p) = σ ∧
          ∀ y : X.F, f (A.ρ1 σ y) = t * A0.ρ1 σ0 (f y) * t⁻¹

end
end AbsoluteGrothendieck.UnramifiedTowerOpen
