import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.FourierOperatorStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone

def tens {n : ℕ} {S : Type} [CommRing S] (m : ℕ) (g : Matrix (Fin n) (Fin n) S) :
    Matrix (Fin m → Fin n) (Fin m → Fin n) S := fun w w' => ∏ l, g (w l) (w' l)
def Twist {n m N₀ : ℕ} (Ψ e : (Fin m → Fin n) → ℤ) (N : ℕ) (g : (Matrix (Fin n) (Fin n) (ZMod N₀))ˣ)
    (η : (Fin m → Fin n) → ℤ) : Prop :=
  ∃ u : (ZMod N₀)ˣ, (fun w => (Ψ w : ZMod N₀)) ᵥ* tens m g.1 = (fun w => u.1 * (Ψ w : ZMod N₀)) ∧
    tens m g.1 *ᵥ (fun w => ((e w - N * η w : ℤ) : ZMod N₀)) = fun w => u.1 * (e w : ZMod N₀)

structure Stage (A : Arith) {n m : ℕ} (Ψ e : (Fin m → Fin n) → ℤ) {ι κ : Type} (J : ℕ)
    (w : ℕ → FreeGroup (ι × Fin n ⊕ κ)) (C₀ gap : ℝ) (N lam I N₀ ϱ : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  [fin : Fintype G]
  π : G →* GG Name
  card_le : Real.log (card G) ≤ C₀ * Real.log N₀
  s : ι → (Fin n → ZMod N₀) → G
  s_add : ∀ i a b, s i (a + b) = s i a * s i b
  s_inj : ∀ i, Function.Injective (s i)
  τ : κ → G
  Θ : (Matrix (Fin n) (Fin n) (ZMod N₀))ˣ → G
  Θ_s : ∀ g i a, Θ g * s i a = s i (g.1 *ᵥ a) * Θ g
  Θ_τ : ∀ g k, Θ g * τ k = τ k * Θ g
  ς : G
  F : A.M.F
  b : A.M.F
  Pi : ℕ → A.M.F
  par : IsPar A F ∧ IsPar A b ∧ ∀ i, IsPar A (Pi i)
  nrm_le : nrm F ^ 2 ≤ C₀ * Real.log N₀ ∧ nrm b ^ 2 ≤ C₀ * Real.log N₀ ∧ ∀ i, nrm (Pi i) ^ 2 ≤ C₀ * Real.log N₀
  Θ_F : ∀ g, A.mv (π (Θ g)) F = F
  ip_b : ip F b = nrm b ^ 2
  upper : nrm (boxSum (fun j => A.mv (π (FreeGroup.lift (Sum.elim (fun p => s p.1 (_root_.Pi.single p.2 1)) τ) (w j))) F) J) ≤
    J * (√(nrm b ^ 2 + gap) + C₀)
  move_s : ∀ i (a : Fin n → ℤ), (∀ l, |a l| ≤ (ϱ : ℤ)) → dist b (A.mv (π (s i fun l => a l)) b) ≤ C₀
  move_τ : ∀ k, dist b (A.mv (π (τ k)) b) ≤ C₀
  last : ∀ g η, Twist Ψ e N g η →
    ((∀ ρ, (lam : ℤ) ∣ η ρ) → dist (A.mv (π (Θ g)) b ⊞₂ boxSum Pi I) (A.mv (π (ς * Θ g)) b ⊞₂ boxSum Pi I) ≤ C₀) ∧
    ((∃ ρ, IsCoprime (η ρ) lam) → √(2 * I * Real.log lam) - C₀ ≤
      dist (A.mv (π (Θ g)) b ⊞₂ boxSum Pi I) (A.mv (π (ς * Θ g)) b ⊞₂ boxSum Pi I))
attribute [instance] Stage.grp Stage.fin

def OneLevelDataStatement : Prop := ∀ (n m : ℕ) (Ψ : (Fin m → Fin n) → ℤ), (∃ v, Ψ ⬝ᵥ v = 1) → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ J : ℕ, 0 < J →
  ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (w : ℕ → FreeGroup (ι × Fin n ⊕ κ)) (C₀ : ℝ),
  ∀ (A : Arith) (e : (Fin m → Fin n) → ℤ) (N lam I N₀ ϱ q q' : ℕ), N₀ = N * lam ^ I → 2 ≤ N₀ → 1 ≤ q → 1 ≤ q' →
    q ^ m ∣ N → q' ^ m ∣ lam ^ I → ϱ ≤ q → ϱ ≤ q' → (∀ ρ, |e ρ| * lam ^ I ≤ N) →
    Nonempty (Stage A Ψ e J w C₀ (c₁ * (Real.log q + Real.log q' + Real.log N₀ / J)) N lam I N₀ ϱ)

def IsNearCharacterSum {n N₀ : ℕ} (ζ : ℂ) (g : Matrix (Fin n) (Fin n) (ZMod N₀)) (r : ℝ) (R : ℕ) (φ : (Fin n → ZMod N₀) → ℂ) : Prop :=
  ∃ c : (Fin n → Fin (2 * R + 1)) → ℂ, ∀ P,
    ‖φ P - ∑ a, c a * chr ζ (g *ᵥ fun l => ((((a l : ℕ) : ℤ) - R : ℤ) : ZMod N₀)) P‖ ≤ Real.exp (-r)

structure Datum {n m : ℕ} (Ψ e : (Fin m → Fin n) → ℤ) (C ν r : ℝ) (R N lam N₀ : ℕ) : Type 1 where
  L : Type
  [fld : Field L]
  [nf : NumberField L]
  ζ : L
  prim : IsPrimitiveRoot ζ N₀
  deg : Real.log (card (B L)) ≤ C * Real.log N₀
  small : Small L (C * Real.log N₀)
  P : Type
  [fin : Fintype P]
  σ : P → L →+* ℂ
  places : Places σ
  share : (card (B L) : ℝ) ≤ C * card P
  g : P → (Matrix (Fin n) (Fin n) (ZMod N₀))ˣ
  Q₁ : Fin n → (Fin n → ZMod N₀) → L
  Q₂ : Fin n → (Fin n → ZMod N₀) → L
  Q_ne : ∀ a x, Q₁ a x ≠ 0 ∧ Q₂ a x ≠ 0
  Q_int : ∀ a x, IsIntegral ℤ (Q₁ a x) ∧ IsIntegral ℤ (Q₂ a x)
  house : ∀ a x (τ : L →+* ℂ), ‖τ (Q₁ a x)‖ ≤ Real.exp (C * Real.log N₀ ^ 4) ∧
    ‖τ (Q₂ a x)‖ ≤ Real.exp (C * Real.log N₀ ^ 4)
  Bad : Fin n → P → Finset (Fin n → ZMod N₀)
  bad : ∀ a p, ((Bad a p).card : ℝ) ≤ ν * N₀ ^ n
  near : ∀ a p, ∀ x ∉ Bad a p, ‖σ p (Q₁ a x / Q₂ a x) - chr (σ p ζ) ((g p).1 *ᵥ Pi.single a 1) x‖ ≤
    Real.exp (-Real.log N₀ ^ 2)
  α : Fin n → P → (Fin n → ZMod N₀) → ℂ
  β : Fin n → P → (Fin n → ZMod N₀) → ℂ
  val : ∀ a p, ∀ x ∉ Bad a p, β a p x * σ p (Q₁ a x / Q₂ a x) = α a p x
  size : ∀ a p, ∀ x ∉ Bad a p, Real.exp (-(C * Real.log N₀ ^ 4)) ≤ ‖β a p x‖ ∧ ‖β a p x‖ ≤ Real.exp (C * Real.log N₀ ^ 4)
  band : ∀ a p, IsNearCharacterSum (σ p ζ) (g p).1 r R (α a p) ∧ IsNearCharacterSum (σ p ζ) (g p).1 r R (β a p)
  η : P → (Fin m → Fin n) → ℤ
  twist : ∀ p, Twist Ψ e N (g p) (η p)
  P₀ : Finset P
  P₁ : Finset P
  share₀ : card P ≤ lam ^ n ^ m * P₀.card
  share₁ : card P ≤ 2 * P₁.card
  on₀ : ∀ p ∈ P₀, ∀ ρ, (lam : ℤ) ∣ η p ρ
  on₁ : ∀ p ∈ P₁, ∃ ρ, IsCoprime (η p ρ) lam
attribute [instance] Datum.fld Datum.nf Datum.fin

def LimitInequalityStatement : Prop := ∀ (A : Arith), Degree A → ∀ {n m : ℕ} (Ψ : (Fin m → Fin n) → ℤ) {ι κ : Type} [Fintype ι] [Fintype κ]
  (J I : ℕ) (w : ℕ → FreeGroup (ι × Fin n ⊕ κ)) (C₀ C γ θ : ℝ) (e : ℕ → (Fin m → Fin n) → ℤ) (gap ν r : ℕ → ℝ)
  (N lam N₀ ϱ R : ℕ → ℕ), 0 < J → 0 ≤ γ → (∀ j, Stage A Ψ (e j) J w C₀ (gap j) (N j) (lam j) I (N₀ j) (ϱ j)) →
  (∀ j, Datum Ψ (e j) C (ν j) (r j) (R j) (N j) (lam j) (N₀ j)) → (∀ j, 3 ≤ N₀ j) → Tendsto N₀ atTop atTop →
  Tendsto ν atTop (𝓝 0) → (∀ j, 1 ≤ lam j ∧ (lam j : ℝ) ^ n ^ m * Real.log (N₀ j) ^ 5 ≤ r j) →
  (∀ j, 2 * (2 * R j + 1) ^ (n + 1) ≤ ϱ j) → (∀ j, gap j ≤ γ * Real.log (N₀ j)) →
  (∀ j, θ * Real.log (N₀ j) ≤ I * Real.log (lam j)) → θ ≤ 8 * γ

open Tower Tower.Sight in
structure OpsLaws {A : Arith} {T : Tower} (W : LimitConeOverField A T) {n : ℕ} (N : ℕ → ℕ) [∀ j, NeZero (N j)] (ζ : ∀ j, T.L j)
    (s : ∀ j, (Fin n → ZMod (N j)) → T.G j) (f : ∀ j, (Fin n → ZMod (N j)) → T.L j) : Prop where
  inv : Tower.Inv fun j => fourierOperator₂ (ζ j) (s j) (f j)
  prm : ∀ k : ∀ j, T.G j, (Tower.Inv fun j => rightTranslationMatrix₂ (T.L j) (k j)) ∧ ∀ x ∈ W.K, W.op (fun j => rightTranslationMatrix₂ (T.L j) (k j)) x ∈ W.K
  mem : ∀ (q₁ q₂ : ∀ j, (Fin n → ZMod (N j)) → T.L j) (C : ℝ), (∀ j, Real.log (N j) ≤ C * T.H j ∧ ∀ x,
    f j x = q₁ j x / q₂ j x ∧ IsIntegral ℤ (q₁ j x) ∧ IsIntegral ℤ (q₂ j x) ∧ ∀ τ : T.L j →+* ℂ,
      ‖τ (q₁ j x)‖ ≤ Real.exp (C * T.H j) ∧ ‖τ (q₂ j x)‖ ≤ Real.exp (C * T.H j)) →
    ∀ x ∈ W.K, W.op (fun j => fourierOperator₂ (ζ j) (s j) (f j)) x ∈ W.K
  shallow : ∀ (S : T.Sight) (V : View W S) (v : ∀ j, S.P j → Fin n → ZMod (N j))
    (Bad : ∀ j, S.P j → Finset (Fin n → ZMod (N j))) (ν : ℕ → ℝ), Tendsto ν T.U (𝓝 0) →
    (∀ j, Real.log (N j) ≤ S.s.et j ∧ ∀ p, ((Bad j p).card : ℝ) ≤ ν j * N j ^ n ∧ ∀ x ∉ Bad j p,
      ‖S.σ j p (f j x) - chr (S.σ j p (ζ j)) (v j p) x‖ ≤ Real.exp (-S.s.r j)) →
    ∀ x, V.act (fun j p => HeightLimitLattices.rightTranslationMatrix₂ ℂ (s j (v j p))) (V.red x) = V.red (W.op (fun j => fourierOperator₂ (ζ j) (s j) (f j)) x)
  deep : ∀ (S : T.Sight) (V : View W S) (g : ∀ j, S.P j → Matrix (Fin n) (Fin n) (ZMod (N j)))
    (Bad : ∀ j, S.P j → Finset (Fin n → ZMod (N j))) (α β : ∀ j, S.P j → (Fin n → ZMod (N j)) → ℂ) (ν δ : ℕ → ℝ)
    (C : ℝ) (R : ℕ → ℕ) (y : S.Fam A), Tendsto ν T.U (𝓝 0) → Tendsto δ T.U (𝓝 0) → V.Low y →
    (∀ j, Real.log (N j) ≤ S.s.et j ∧ ∀ p, ((Bad j p).card : ℝ) ≤ ν j * N j ^ n ∧
      (∀ x ∉ Bad j p, β j p x * S.σ j p (f j x) = α j p x ∧ |Real.log ‖β j p x‖| ≤ C * S.s.et j ∧ β j p x ≠ 0 ∧
        |Real.log ‖S.σ j p (f j x)‖| ≤ C * S.s.et j) ∧
      IsNearCharacterSum (S.σ j p (ζ j)) (g j p) (S.s.r j) (R j) (α j p) ∧ IsNearCharacterSum (S.σ j p (ζ j)) (g j p) (S.s.r j) (R j) (β j p) ∧
      ∀ a : Fin n → ℤ, (∀ l, |a l| ≤ 2 * (2 * R j + 1) ^ (n + 1)) →
        dist (y j p) (A.mv (T.π j (s j (g j p *ᵥ fun l => a l))) (y j p)) ≤ δ j) →
    ∃ φ : V.Y → V.Y, Isometry φ ∧ φ 0 = 0 ∧ φ (V.fam y) = V.fam y ∧
      ∀ x, φ (V.red x) = V.red (W.op (fun j => fourierOperator₂ (ζ j) (s j) (f j)) x)
def OperatorProperty : Prop := ∀ {A : Arith} {T : Tower} (W : LimitConeOverField A T) {n : ℕ} (N : ℕ → ℕ) [∀ j, NeZero (N j)] (ζ : ∀ j, T.L j)
  (s : ∀ j, (Fin n → ZMod (N j)) → T.G j) (f : ∀ j, (Fin n → ZMod (N j)) → T.L j),
  (∀ j, IsPrimitiveRoot (ζ j) (N j) ∧ (∀ a b, s j (a + b) = s j a * s j b) ∧ Function.Injective (s j) ∧
    ∀ x, f j x ≠ 0) → OpsLaws W N ζ s f

end HeightLimitLattices
