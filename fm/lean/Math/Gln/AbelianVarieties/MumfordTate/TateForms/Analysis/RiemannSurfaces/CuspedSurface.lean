import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.RiemannSurfaces.CocompactSurface
import Gln.AbelianVarieties.MumfordTate.TateForms.GroupTheory.NilpotentLattices.JetOperators

open Matrix Topology Filter Metric PowerSeries
open scoped Pointwise ContDiff

noncomputable section
namespace MumfordTateTateForms.V.Pu

structure Surf (G Y : Type) [Group G] [TopologicalSpace Y] [MulAction G Y] (n : ℕ) where
  t2 : T2Space Y
  conn : ConnectedSpace Y
  cont : ContinuousConstSMul G Y
  proper : ProperlyDiscontinuousSMul G Y
  ch : Y → OpenPartialHomeomorph ℂ Y
  zero_mem : ∀ y, 0 ∈ (ch y).source
  ch_zero : ∀ y, ch y 0 = y
  trans : ∀ y y' w, w ∈ (ch y).source → ch y w ∈ (ch y').target →
    AnalyticAt ℂ (fun w => (ch y').symm (ch y w)) w
  smul_chart : ∀ (g : G) y, ∀ᶠ w in 𝓝 (0 : ℂ), ch (g • y) w = g • ch y w
  disj : ∀ y (g : G), ∀ p ∈ (ch y).target, g • p ∈ (ch y).target → g = 1
  X : Fin (n + 2) → Y → ℂ
  X_inv : ∀ a (g : G) y, X a (g • y) = X a y
  free : ∀ y, X 0 y ≠ 0 ∨ X 1 y ≠ 0
  X_open : ∀ a, IsOpen {y | X a y ≠ 0}
  X_hol : ∀ a b y, X a y ≠ 0 → AnalyticAt ℂ (fun w => X b (ch y w) / X a (ch y w)) 0
  x : Y
  x_zero : X 0 x ≠ 0
  param : ∀ᶠ w in 𝓝 (0 : ℂ), X 1 (ch x w) / X 0 (ch x w) = w
  X_bdd : ∃ B : ℝ, ∀ a y, ‖X a y‖ ≤ B * √(‖X 0 y‖ ^ 2 + ‖X 1 y‖ ^ 2)
  σ : Type
  [fin : Fintype σ]
  κ : σ → ℂ → Y
  γ : σ → G
  kappa_continuous_analytic : ∀ s w, 0 < w.im → ContinuousAt (κ s) w ∧ AnalyticAt ℂ (fun v => (ch (κ s w)).symm (κ s v)) w ∧
    deriv (fun v => (ch (κ s w)).symm (κ s v)) w ≠ 0
  κ_per : ∀ s w, 0 < w.im → κ s (w + 2 * Real.pi) = γ s • κ s w
  κ_inj : ∀ s s' (g : G) w w', 0 < w.im → 0 < w'.im → g • κ s w = κ s' w' →
    s = s' ∧ ∃ a : ℤ, w' = w + a * (2 * Real.pi)
  ht : Y → ℝ
  ht_cont : Continuous ht
  ht_inv : ∀ (g : G) y, ht (g • y) = ht y
  ht_κ : ∀ s w, 0 < w.im → ht (κ s w) = w.im
  ht_pos : ∀ y, 0 < ht y → ∃ (g : G) (s : σ) (w : ℂ), 0 < w.im ∧ y = g • κ s w
  cocpt : ∀ H, ∃ K : Set Y, IsCompact K ∧ ∀ y : Y, ht y ≤ H → ∃ g : G, g • y ∈ K
  ξ : σ → Fin (n + 2) → ℂ → ℂ
  xi_analytic : ∀ s a, AnalyticOnNhd ℂ (ξ s a) (closedBall 0 1)
  κ_X : ∀ s w, 0 < w.im → X 1 (κ s w) ≠ 0 ∧
    ∀ a, X a (κ s w) = ξ s a (Complex.exp (Complex.I * w)) * X 1 (κ s w)
  r : ℕ
  e : ℕ
  e_pos : 0 < e
  π : Fin (r + 1) → MvPolynomial (Fin (n + 2)) ℂ
  π_form : ∀ i, (π i).IsHomogeneous e
  π_ξ : ∀ s i, MvPolynomial.eval (fun a => ξ s a 0) (π i) = 0
  π_ne : ∀ y, ∃ i, MvPolynomial.eval (fun a => X a y) (π i) ≠ 0
attribute [instance] Surf.fin

namespace Surf
variable {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y] {n : ℕ} (S : Surf G Y n)

def HolAt (d : ℕ) (f : Y → ℂ) (y : Y) : Prop :=
  ∀ a, S.X a y ≠ 0 → AnalyticAt ℂ (fun w => f (S.ch y w) / S.X a (S.ch y w) ^ d) 0
def CuspedSmoothSectionAt (d : ℕ) (f : Y → ℂ) (y : Y) : Prop :=
  ∀ a, S.X a y ≠ 0 → ContDiffAt ℝ ∞ (fun w => f (S.ch y w) / S.X a (S.ch y w) ^ d) 0
def nX (y : Y) : ℝ := √(‖S.X 0 y‖ ^ 2 + ‖S.X 1 y‖ ^ 2)
def nrm (d : ℕ) (f : Y → ℂ) (y : Y) : ℝ := ‖f y‖ / S.nX y ^ d
structure Mem (Γ : Subgroup G) (d : ℕ) (f : Y → ℂ) : Prop where
  hol : ∀ y, S.HolAt d f y
  inv : ∀ g ∈ Γ, tr g f = f
  bdd : ∃ b, ∀ y, S.nrm d f y ≤ b
def E (Γ : Subgroup G) (d : ℕ) : Submodule ℂ (Y → ℂ) where
  carrier := {f | S.Mem Γ d f}
  add_mem' := by
    rintro f f' ⟨h, k, b, hb⟩ ⟨h', k', b', hb'⟩
    refine ⟨fun y a ha => ?_, fun g hg => ?_, b + b', fun y => le_trans ?_ (add_le_add (hb y) (hb' y))⟩
    · simp only [Pi.add_apply, add_div]
      exact (h y a ha).add (h' y a ha)
    · funext y
      exact congrArg₂ (· + ·) (congrFun (k g hg) y) (congrFun (k' g hg) y)
    · rw [nrm, nrm, nrm, ← add_div]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) (pow_nonneg (Real.sqrt_nonneg _) _)
  zero_mem' := ⟨fun y a _ => by simpa using analyticAt_const, fun _ _ => rfl, 0, fun y => by simp [nrm]⟩
  smul_mem' := by
    rintro c f ⟨h, k, b, hb⟩
    refine ⟨fun y a ha => ?_, fun g hg => ?_, ‖c‖ * b,
      fun y => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb y) (norm_nonneg c))⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      exact analyticAt_const.mul (h y a ha)
    · funext y
      exact congrArg (c * ·) (congrFun (k g hg) y)
    · simp [nrm, mul_div_assoc]
def ex (d : ℕ) (f : Y → ℂ) : PowerSeries ℂ := tay fun w => f (S.ch S.x w) / S.X 0 (S.ch S.x w) ^ d
def LocDvd (P : Y → ℂ) (d : ℕ) (f : Y → ℂ) (y : Y) : Prop :=
  ∃ g, S.HolAt d g y ∧ ∀ᶠ q in 𝓝 y, f q = P q * g q
def ev (p : MvPolynomial (Fin (n + 2)) ℂ) : Y → ℂ := fun y => MvPolynomial.eval (fun a => S.X a y) p
structure Emb : Prop where
  sep : ∀ y y' (c : ℂ), (∀ a, S.X a y' = c * S.X a y) → ∃ g : G, y' = g • y
  serre : ∃ e : ℕ, ∀ d ≥ e, ∀ f ∈ S.E ⊤ d,
    ∃ p : MvPolynomial (Fin (n + 2)) ℂ, p.IsHomogeneous d ∧ f = S.ev p
def pp (i : Fin (S.r + 1)) : PowerSeries ℂ := S.ex S.e (S.ev (S.π i))
structure CuspedArithmeticSeries (K : IntermediateField ℚ ℂ) : Prop where
  rat : ∀ a, Over K.toSubfield (S.ex 1 (S.X a))
  den : ∃ M, M ≠ 0 ∧ ∀ a, Den M (S.ex 1 (S.X a))
  rad : ∃ ρ > 0, ∀ a (τ : ℂ ≃+* ℂ), Rad ρ (PowerSeries.map (τ : ℂ →+* ℂ) (S.ex 1 (S.X a)))
  points_rational : ∀ i, Over K.toSubfield (S.pp i)
  pne : coeff 0 (S.pp 0) ≠ 0
def OverAll (L : Subfield ℂ) (d : ℕ) (f : Y → ℂ) : Prop := ∀ g : G, Over L (S.ex d (tr g f))
def Rat (L : Subfield ℂ) (Γ : Subgroup G) : Prop :=
  ∀ d, S.E Γ d ≤ Submodule.span ℂ {f | f ∈ S.E Γ d ∧ S.OverAll L d f}
def IsAut {K : IntermediateField ℚ ℂ} (Γ : Subgroup G) [Γ.Normal]
    (aut : (ℂ ≃ₐ[K] ℂ) →* MulAut (G ⧸ Γ)) : Prop :=
  ∀ σ : ℂ ≃ₐ[K] ℂ, (∀ d, ∀ f ∈ S.E Γ d, ∃ f' ∈ S.E Γ d,
      S.ex d f' = PowerSeries.map (σ : ℂ →+* ℂ) (S.ex d f)) ∧
    ∀ γ γ' : G, (∀ d, ∀ f ∈ S.E Γ d, ∀ f' ∈ S.E Γ d,
      S.ex d f' = PowerSeries.map (σ : ℂ →+* ℂ) (S.ex d f) →
      S.ex d (tr γ' f') = PowerSeries.map (σ : ℂ →+* ℂ) (S.ex d (tr γ f))) ↔ aut σ γ = γ'

def QuotientBoundedNearCusp (d : ℕ) (f : Y → ℂ) (e : ℕ) (P : Y → ℂ) : Prop :=
  ∃ H b : ℝ, ∀ y, H < S.ht y → S.nrm d f y ≤ b * S.nrm e P y
def pe {ι : Type} (c : ι → Y) : ι ⊕ S.σ → ℂ → Y := Sum.elim (fun i => S.ch (c i)) S.κ
def sz {ι : Type} : ι ⊕ S.σ → ℂ → ℝ := Sum.elim (fun _ w => ‖w‖) fun _ w => -w.im

structure Peak where
  ι : Type
  [fin : Fintype ι]
  c : ι → Y
  r₁ : ι ⊕ S.σ → ℝ
  r₂ : ι ⊕ S.σ → ℝ
  r₃ : ι ⊕ S.σ → ℝ
  lt : ∀ k, r₁ k < r₂ k ∧ r₂ k < r₃ k
  pos : ∀ i, 0 < r₁ (.inl i)
  neg : ∀ s, r₃ (.inr s) ≤ -1
  sub : ∀ i, closedBall 0 (r₃ (.inl i)) ⊆ (S.ch (c i)).source
  cover : ∀ y : Y, ∃ (k : ι ⊕ S.σ) (g : G) (w : ℂ), S.sz k w < r₁ k ∧ y = g • S.pe c k w
  H₀ : ℝ
  H₀_pos : 1 ≤ H₀
  below : ∀ i, ∀ w ∈ closedBall (0 : ℂ) (r₃ (.inl i)), S.ht (S.ch (c i) w) ≤ H₀
  top : ∀ s, -r₁ (.inr s) ≤ H₀
  s : ι ⊕ S.σ → Y → ℂ
  s_mem : ∀ k, s k ∈ S.E ⊤ 1
  a : ι ⊕ S.σ → ℝ
  θ : ℝ
  θ_lt : 0 < θ ∧ θ < 1
  le_one : ∀ k y, S.nrm 1 (s k) y ≤ 1
  half : ∀ k, 1 / 2 ≤ a k ∧ ∀ w, S.sz k w ≤ r₃ k → 1 / 2 ≤ S.nrm 1 (s k) (S.pe c k w)
  inner : ∀ k w, S.sz k w < r₁ k → a k ≤ S.nrm 1 (s k) (S.pe c k w)
  outer : ∀ k w, r₂ k ≤ S.sz k w → S.sz k w ≤ r₃ k → S.nrm 1 (s k) (S.pe c k w) ≤ θ * a k
  Ct : ℝ
  chg : ∀ k k' (g : G) w w', S.sz k w ≤ r₃ k → S.sz k' w' ≤ r₃ k' → g • S.pe c k w = S.pe c k' w' →
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ w ∧ φ w = w' ∧ ‖deriv φ w‖ ≤ Ct ∧
      ∀ᶠ v in 𝓝 w, g • S.pe c k v = S.pe c k' (φ v)
attribute [instance] Peak.fin

def Slow (ϖ : Y → ℝ) (Λ t : ℝ) : Prop := ∀ s (g : G) (w w' : ℂ), 1 ≤ w.im → 1 ≤ w'.im →
  ϖ (g • S.κ s w) ≤ Λ * Real.exp (t * √|(w - w').re|) * ϖ (g • S.κ s w')
variable {S}
def Peak.Osc (P : S.Peak) (ϖ : Y → ℝ) (Λ t : ℝ) : Prop :=
  (∀ y, 0 < ϖ y) ∧ (∀ i (g : G), ∀ w ∈ closedBall (0 : ℂ) (P.r₃ (.inl i)),
    ∀ w' ∈ closedBall (0 : ℂ) (P.r₃ (.inl i)), ϖ (g • S.ch (P.c i) w) ≤ Λ * ϖ (g • S.ch (P.c i) w')) ∧
    S.Slow ϖ Λ t
def Peak.loc (P : S.Peak) (m : ℕ) (k : P.ι ⊕ S.σ) (g : G) (f : Y → ℂ) : ℂ → ℂ :=
  fun w => f (g • S.pe P.c k w) / P.s k (S.pe P.c k w) ^ m
def Peak.CuspedDbarBound (P : S.Peak) (m : ℕ) (U : Set Y) (f : Y → ℂ) (ϖ : Y → ℝ) (M : ℝ) : Prop :=
  ∀ k (g : G) w, S.sz k w ≤ P.r₃ k → g • S.pe P.c k w ∈ U →
    ‖dbar (P.loc m k g f) w‖ * S.nrm 1 (P.s k) (S.pe P.c k w) ^ m ≤ M * ϖ (g • S.pe P.c k w)
structure Peak.Prob (P : S.Peak) (m : ℕ) (Γ : Subgroup G) (ϖ : Y → ℝ) (M H : ℝ) (U : Bool → Set Y)
    (f : Bool → Y → ℂ) : Prop where
  nn : 0 ≤ M
  opn : ∀ j, IsOpen (U j)
  stab : ∀ j (g : G), ∀ y ∈ U j, g • y ∈ U j
  cov : ∀ y, ∃ j, y ∈ U j
  inv : ∀ j, ∀ g ∈ Γ, tr g (f j) = f j
  sm : ∀ j, ∀ y ∈ U j, S.CuspedSmoothSectionAt m (f j) y
  hol : ∀ y ∈ U true ∩ U false, S.HolAt m (f true - f false) y
  db : ∀ j, P.CuspedDbarBound m (U j) (f j) ϖ M
  hi : ∀ j, ∀ y ∈ U j, H < S.ht y → S.HolAt m (f j) y
def Peak.Part (P : S.Peak) (m : ℕ) (Γ : Subgroup G) (ϖ : Y → ℝ) (B : ℝ) (U : Bool → Set Y)
    (f : Bool → Y → ℂ) (ρ u : Y → ℂ) : Prop :=
  (∀ y, S.CuspedSmoothSectionAt m u y) ∧ (∀ g ∈ Γ, tr g u = u) ∧ (∀ y, S.nrm m u y ≤ 2 ^ m * B * ϖ y) ∧
    ∀ j k (g : G) w, S.sz k w ≤ P.r₃ k → g • S.pe P.c k w ∈ U j →
      ‖ρ (g • S.pe P.c k w) * dbar (P.loc m k g (f j)) w - dbar (P.loc m k g u) w‖
        * S.nrm 1 (P.s k) (S.pe P.c k w) ^ m
        ≤ if P.H₀ < S.ht (S.pe P.c k w) then 0 else P.θ ^ m * B * ϖ (g • S.pe P.c k w)
end Surf

structure Closed {J : Type} (L : Subfield ℂ) (p : J → PowerSeries ℂ) (e₀ M₀ : ℕ)
    (P : ℕ → ℕ → PowerSeries ℂ → Prop) : Prop where
  old : V.Closed L P
  root : ∀ M l d e ν u v (a b : J → PowerSeries ℂ), M₀ ∣ M → 2 ≤ l → Over L u → Over L v →
    (∀ i, Over L (a i) ∧ Over L (b i) ∧ P M e (a i) ∧ P M e (b i)) →
    P M (l * d) (u ^ l) → P M (l * d) (v ^ l) → P M (l * d) (u * v ^ (l - 1)) →
    P M (l * d) (v * u ^ (l - 1)) → e + l * d = ν * e₀ → (∀ i, a i * u ^ l + b i * v ^ l = p i ^ ν) →
    P (M * l ^ 2) d u
  div : ∀ M l d ν q, M₀ ∣ M → 1 ≤ l → (∀ i, P M (d + ν * e₀) (q * p i ^ ν)) → P M (l * d) (q ^ l) → P M d q

end MumfordTateTateForms.V.Pu
