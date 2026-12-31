import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
structure FilledCuspSurfaceGroup (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Group F] [TopologicalSpace F] where
  T : ProPSurfaceGroup p g (n + 1) P
  φ : P →ₜ* F
  hyp : 2 < 2 * g + n
  onto : Function.Surjective φ
  ker : (φ.toMonoidHom.ker : Set P) = closure (Subgroup.normalClosure {T.c (Fin.last n) (ofAdd 1)} : Set P)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F X : Type} [Group P] [TopologicalSpace P] [Group F] [TopologicalSpace F] [TopologicalSpace X] (A : FilledCuspSurfaceGroup p g n P F)
def IsScaledPullback {k : ℕ} (b : ℤ_[p]) (τ : X → X) (φ ψ : LocallyConstant X (ZMod (p ^ k))) : Prop := ∀ t, ψ t = PadicInt.toZModPow k b * φ (τ t)
def FilledCuspSurfaceGroup.N : Subgroup P := A.φ.toMonoidHom.ker
def FilledCuspSurfaceGroup.c (t : ℤ_[p]) : P := A.T.c (Fin.last n) (ofAdd t)
def FilledCuspSurfaceGroup.IsSymbolOf {R : Type} [AddCommGroup R] (j : ℕ) (Φ : P → R) (s : (Fin j → F) → R) : Prop :=
  ∀ q : Fin j → P, IteratedDifference₃ (List.ofFn fun i => q i * A.c 1 * (q i)⁻¹) Φ 1 = s (A.φ ∘ q)
def FilledCuspSurfaceGroup.MovesKernelCusps (σ : P →* P) (b : ℤ_[p]) (τ : F → F) : Prop :=
  Continuous σ ∧ ∀ q, ∃ q', A.φ q' = τ (A.φ q) ∧ σ (q * A.c 1 * q⁻¹) = q' * A.c b * q'⁻¹
structure KernelMeasureFiltration where
  H : ℕ → Subgroup P
  pr : ∀ j, P → TestFunctionFunctional p (Fin j → F)
  one : H 1 = A.N
  zero : H 0 = A.N
  anti : ∀ j, H (j + 1) ≤ H j
  cl : ∀ j, IsClosed (H j : Set P)
  no : ∀ j, (H j).Normal
  comm : ∀ j, ∀ x ∈ A.N, ∀ f ∈ H j, x * f * x⁻¹ * f⁻¹ ∈ H (j + 1)
  sep : ∀ f, (∀ j, f ∈ H j) → f = 1
  lc : ∀ j k φ, IsLocallyConstant fun f => pr j f k φ
  mul : ∀ j k φ, ∀ f ∈ H j, ∀ f' ∈ H j, pr j (f * f') k φ = pr j f k φ + pr j f' k φ
  ms : ∀ j, ∀ f ∈ H j, IsPadicMeasure₂ (pr j f)
  ker : ∀ j, ∀ f ∈ H j, (f ∈ H (j + 1) ↔ ∀ k φ, pr j f k φ = 0)
  en : ∀ σ b τ, A.MovesKernelCusps σ b τ → ∀ j, ∀ f ∈ H j, σ f ∈ H j ∧ ∀ k φ ψ, IsScaledPullback (b ^ j) (τ ∘ ·) φ ψ → pr j (σ f) k φ = pr j f k ψ
  pt : ∀ t k φ, pr 1 (A.c t) k φ = PadicInt.toZModPow k t * φ 1
  lie : ∀ j, ∀ f ∈ H (j + 2), ∀ k (s : F → ZMod (p ^ k)) (φ : LocallyConstant (Fin (j + 2) → F) (ZMod (p ^ k))), IsLocallyConstant s →
    (∀ t, φ t = ((j + 2).factorial : ZMod (p ^ k)) * ∏ i, s (t i)) → pr (j + 2) f k φ = 0
def FilledCuspSurfaceGroup.IsLastCuspAutomorphism (b : MulAut P × MulAut F × ℤ_[p]ˣ) : Prop := Continuous b.1 ∧ (∀ q, A.φ (b.1 q) = b.2.1 (A.φ q)) ∧ (∀ t, b.1 (A.c t) = A.c (b.2.2 * t)) ∧
  ∃ s : Equiv.Perm (Fin (n + 1)), ∀ i, IsConj (A.T.c (s i) (ofAdd (b.2.2 : ℤ_[p]))) (b.1 (A.T.c i (ofAdd 1)))
structure MeasureFilteredGroup₂ {B : Type} [Group B] (la : B →* ℤ_[p]ˣ) (ac : B →* MulAut F) where
  H : ℕ → Subgroup B
  pr : ∀ j, B → TestFunctionFunctional p (Fin j → F)
  one : H 1 = la.ker ⊓ ac.ker
  anti : ∀ j, H (j + 1) ≤ H j
  no : ∀ j, (H j).Normal
  ct : ∀ σ, Continuous (ac σ)
  per : ∀ σ (U : OpenSubgroup F), ∃ r, 0 < r ∧ ∀ x, x⁻¹ * ac (σ ^ r) x ∈ U
  mul : ∀ j k φ, ∀ f ∈ H j, ∀ f' ∈ H j, pr j (f * f') k φ = pr j f k φ + pr j f' k φ
  ms : ∀ j, ∀ f ∈ H j, IsPadicMeasure₂ (pr j f)
  ker : ∀ j, ∀ f ∈ H j, (f ∈ H (j + 1) ↔ ∀ k φ, pr j f k φ = 0)
  cj : ∀ σ j, ∀ f ∈ H j, ∀ k φ ψ, IsScaledPullback ((la σ : ℤ_[p]) ^ j) (ac σ ∘ ·) φ ψ → pr j (σ * f * σ⁻¹) k φ = pr j f k ψ
  co : ∀ j, ∀ f ∈ H j, ∀ k r, pr j f k (LocallyConstant.const _ r) = 0
def IsTwistedMeasureCocycle {G : Type} [Group G] [TopologicalSpace G] (b : G → ℤ_[p]) (τ : G → X → X) (m : G → TestFunctionFunctional p X) : Prop := (∀ x, IsPadicMeasure₂ (m x)) ∧
  (∀ k φ, IsLocallyConstant fun x => m x k φ) ∧ ∀ x y k φ ψ, IsScaledPullback (b x) (τ x) φ ψ → m (x * y) k φ = m x k φ + m y k ψ
def Bd (b : ℤ_[p]) (τ : X → X) (m a : TestFunctionFunctional p X) : Prop := ∀ k φ ψ, IsScaledPullback b τ φ ψ → m k φ = a k ψ - a k φ
end
def FilledCuspLemma1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F),
  ∃ S : ProPSurfaceGroup p g n F, (∀ i, S.a i = A.φ (A.T.a i)) ∧ (∀ i, S.b i = A.φ (A.T.b i)) ∧ ∀ i t, S.c i t = A.φ (A.T.c i.castSucc t)
def HyperbolicSurfaceCuspLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F), 2 < 2 * g + n → Subgroup.center F = ⊥ ∧
  Dense (Subgroup.closure (Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1)) : Set F) ∧ ∀ i, Function.Injective (S.c i) ∧
    (∀ y, Commute y (S.c i (ofAdd 1)) → ∃ t, y = S.c i t) ∧ ∀ i' (u : ℤ_[p]ˣ), IsConj (S.c i' (ofAdd (u : ℤ_[p]))) (S.c i (ofAdd 1)) → i' = i ∧ u = 1
def ProcyclicSubgroupLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [Pf F] (c : Multiplicative ℤ_[p] →ₜ* F) (j : ℕ) (m : TestFunctionFunctional p (Fin (j + 1) → F)),
  Function.Injective c → IsPadicMeasure₂ m → (∀ k φ ψ, IsScaledPullback 1 (c (ofAdd 1) • ·) φ ψ → m k φ = m k ψ) → ∀ k φ, m k φ = 0
def InfiniteProfiniteGroupLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (F I : Type) [Group F] [TopologicalSpace F] [Pf F] [Infinite F] [Fintype I] (x : I → F) (j k : ℕ) (φ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))),
  (∀ U : OpenSubgroup F, ∃ e, U.toSubgroup.index = p ^ e) → Dense (Subgroup.closure (Set.range x) : Set F) →
  ∃ ψ : I → LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)), ∀ t, φ t = ∑ i, (ψ i (x i • t) - ψ i t)
def SurfaceGroupCoefficientLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (k : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod (p ^ k)) V] (ρ : F →* Module.End (ZMod (p ^ k)) V)
  (u v : Fin g → V) (w : Fin n → V), (∀ z, IsOpen {x | ρ x z = z}) →
  (∀ (D : Type) [Group D] (π : D →* F) (o : D → V) (a b : Fin g → D) (c : Fin n → D), (∀ x y, o (x * y) = o x + ρ (π x) (o y)) →
    (∀ i, π (a i) = S.a i ∧ o (a i) = u i) → (∀ i, π (b i) = S.b i ∧ o (b i) = v i) → (∀ i, π (c i) = S.c i (ofAdd 1) ∧ o (c i) = w i) → o (rel a b c) = 0) →
  ∃ o : F → V, IsLocallyConstant o ∧ (∀ x y, o (x * y) = o x + ρ x (o y)) ∧ (∀ i, o (S.a i) = u i) ∧ (∀ i, o (S.b i) = v i) ∧ ∀ i, o (S.c i (ofAdd 1)) = w i
def SurfaceMeasureCocycleLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : ProPSurfaceGroup p g n F) (j : ℕ) (o : F → TestFunctionFunctional p (Fin (j + 1) → F)), 2 < 2 * g + n →
  IsTwistedMeasureCocycle (fun _ => 1) (fun x => (x • ·)) o → (∀ i, ∃ a, IsPadicMeasure₂ a ∧ Bd 1 (S.c i (ofAdd 1) • ·) (o (S.c i (ofAdd 1))) a) → ∃! m, IsPadicMeasure₂ m ∧ ∀ x, Bd 1 (x • ·) (o x) m
def FilledSurfaceGroupLemmaOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F) (j k : ℕ) (Φ : P → ZMod (p ^ k)), IsDegreeBelow A.N (j + 1) Φ →
  (∃ s : LocallyConstant (Fin j → F) (ZMod (p ^ k)), A.IsSymbolOf j Φ s) ∧ (A.IsSymbolOf j Φ 0 → IsDegreeBelow A.N j Φ) ∧ ∀ σ b τ s, A.MovesKernelCusps σ b τ → A.IsSymbolOf j Φ s →
    (∀ f ∈ A.N, σ f ∈ A.N) ∧ IsDegreeBelow A.N (j + 1) (Φ ∘ σ) ∧ A.IsSymbolOf j (Φ ∘ σ) fun t => PadicInt.toZModPow k (b ^ j) * s (τ ∘ t)
def FilledSurfaceGroupLemmaTwo : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F) (j k : ℕ) (s : LocallyConstant (Fin j → F) (ZMod (p ^ k))), ∃ Φ, IsDegreeBelow A.N (j + 1) Φ ∧ A.IsSymbolOf j Φ s
def SL : Prop := ∀ (P R : Type) [Group P] [CommRing R] (N : Subgroup P) (Φ : P → R) (l : List P), (∀ x ∈ N, ∀ y ∈ N, Φ (x * y) = Φ x + Φ y) →
  (∀ x ∈ l, x ∈ N) → ∀ x ∈ N, IteratedDifference₃ l (Φ ^ l.length) x = l.length.factorial * (l.map Φ).prod
def FilledCuspLemma2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F), Nonempty (KernelMeasureFiltration A)
def FilledCuspLemma3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F) (Λ : KernelMeasureFiltration A) (j : ℕ) (β : MulAut P),
  A.IsLastCuspAutomorphism (β, 1, 1) → (∀ q, β q * q⁻¹ ∈ Λ.H (j + 1)) → (∀ i, ∀ f ∈ Λ.H i, β f * f⁻¹ ∈ Λ.H (i + 1)) ∧
    ∃! m, IsPadicMeasure₂ m ∧ ∀ q, Bd 1 (A.φ q • ·) (Λ.pr (j + 1) (β q * q⁻¹)) m
def FilledCuspFiltrationLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F] (A : FilledCuspSurfaceGroup p g n P F), ∃ (B : Subgroup (MulAut P × MulAut F × ℤ_[p]ˣ))
  (Γ : MeasureFilteredGroup₂ (((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)).comp B.subtype) (((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)).comp B.subtype)),
  (∀ b, b ∈ B ↔ A.IsLastCuspAutomorphism b) ∧ (∀ b : B, (∀ j, b ∈ Γ.H j) ↔ ∃ t, b.1 = (MulAut.conj (A.c t), 1, 1)) ∧
  ∀ (Z : Type) [TopologicalSpace Z] (β : Z → B) (j : ℕ), (∀ q, Continuous fun z => (β z).1.1 q) → (∀ z, β z ∈ Γ.H j) → ∀ k φ, IsLocallyConstant fun z => Γ.pr j (β z) k φ
def ScaledMeasureLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X] (m : TestFunctionFunctional p X) (τ : X → X) (u : ℤ_[p]ˣ), IsPadicMeasure₂ m → Continuous τ → ¬ IsOfFinOrder u →
  (∀ k (φ : LocallyConstant X (ZMod (p ^ k))), ∃ r, 0 < r ∧ ∀ t, φ (τ^[r] t) = φ t) → (∀ k φ ψ, IsScaledPullback u τ φ ψ → m k φ = m k ψ) → ∀ k φ, m k φ = 0
def ProfiniteActionLemma2 : Prop := ∀ (G X R : Type) [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X] (φ : X → R),
  IsLocallyConstant φ → ∃ (Y : Type) (_ : Finite Y) (_ : MulAction G Y) (π : X → Y), IsLocallyConstant π ∧ Function.Surjective π ∧
    (∀ (x : G) t, π (x • t) = x • π t) ∧ ∀ t t', π t = π t' → φ t = φ t'
def ProfiniteActionLemma3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X] (χ : G →* ℤ_[p]ˣ), Continuous χ →
  (∀ (x : G) (t : X), x • t = t → χ x = 1) → ∃ ω : X → ℤ_[p]ˣ, Continuous ω ∧ ∀ (x : G) t, ω (x • t) = χ x * ω t
def FunctionCocycleLemma : Prop := ∀ (G Y R : Type) [Group G] [MulAction G Y] [AddCommGroup R] (m : G → Y → R),
  (∀ x x' y, m (x * x') y = m x y + m x' (x⁻¹ • y)) → (∀ x y, x • y = y → m x y = 0) → ∃ ν : Y → R, ∀ x y, m x y = ν (x⁻¹ • y) - ν y
def W0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X] (χ : G →* ℤ_[p]ˣ) (W : Type) (J : W → Subgroup G) (w₀ : W) (e : ℕ) (m : G → TestFunctionFunctional p X),
  ArithmeticCharacterCondition χ J → (∀ (x : G) (t : X), x • t = t → χ x = 1) → IsTwistedMeasureCocycle (fun x => (χ x : ℤ_[p]) ^ e) (fun x => (x • ·)) m →
  (∀ w, ∃ a, IsPadicMeasure₂ a ∧ ∀ x ∈ J w, Bd ((χ x : ℤ_[p]) ^ e) (x • ·) (m x) a) → (∀ x ∈ J w₀, ∀ k φ, m x k φ = 0) → ∀ x k φ, m x k φ = 0
def ProfiniteActionLemma4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (G X : Type) [Group G] [TopologicalSpace G] [Pf G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X] [MulAction G X] [ContinuousSMul G X] (χ : G →* ℤ_[p]ˣ) (W : Type) (J : W → Subgroup G) (w₀ : W) (e : ℕ) (m : G → TestFunctionFunctional p X) (Z : Set X),
  ArithmeticCharacterCondition χ J → IsClosed Z → (∀ (x : G), ∀ t ∈ Z, x • t ∈ Z) → (∀ (x : G) (t : X), t ∉ Z → x • t = t → IsOfFinOrder (χ x)) →
  IsTwistedMeasureCocycle (fun x => (χ x : ℤ_[p]) ^ e) (fun x => (x • ·)) m → (∀ w, ∃ a, IsPadicMeasure₂ a ∧ ∀ x ∈ J w, Bd ((χ x : ℤ_[p]) ^ e) (x • ·) (m x) a) →
  (∀ x ∈ J w₀, ∀ k φ, m x k φ = 0) → ∀ x k (φ : LocallyConstant X (ZMod (p ^ k))), (∀ t ∈ Z, φ t = 0) → m x k φ = 0
def FilteredGroupLemma1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B F : Type) [Group B] [Group F] [TopologicalSpace F] [Pf F] (la : B →* ℤ_[p]ˣ) (ac : B →* MulAut F) (Γ : MeasureFilteredGroup₂ la ac) (a σ : B) (j : ℕ),
  a ∈ Γ.H 1 → ¬ IsOfFinOrder (la σ) → a * σ * a⁻¹ * σ⁻¹ ∈ Γ.H (j + 1) → a ∈ Γ.H (j + 1)
def FilteredGroupLemma2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B F : Type) [Group B] [Group F] [TopologicalSpace F] [Pf F] (la : B →* ℤ_[p]ˣ) (ac : B →* MulAut F) (Γ : MeasureFilteredGroup₂ la ac) (G W : Type) [Group G] [TopologicalSpace G] [Pf G]
  (J : W → Subgroup G) (ρ ρ' : G →* B) (w₀ : W), ArithmeticCharacterCondition (la.comp ρ) J → (∀ x, ρ' x * (ρ x)⁻¹ ∈ Γ.H 1) → (Continuous fun z : G × F => ac (ρ z.1) z.2) →
  (∀ x q, q ≠ 1 → ac (ρ x) q = q → IsOfFinOrder (la (ρ x))) →
  (∀ j, (∀ x, ρ' x * (ρ x)⁻¹ ∈ Γ.H j) → ∀ k φ, IsLocallyConstant fun x => Γ.pr j (ρ' x * (ρ x)⁻¹) k φ) →
  (∀ w, ∃ a ∈ Γ.H 1, ∀ x ∈ J w, ∀ j, ρ' x * (a * ρ x * a⁻¹)⁻¹ ∈ Γ.H j) → (∀ x ∈ J w₀, ∀ j, ρ' x * (ρ x)⁻¹ ∈ Γ.H j) → ∀ x j, ρ' x * (ρ x)⁻¹ ∈ Γ.H j
end ProPGrothendieck.CuspidalExtension
