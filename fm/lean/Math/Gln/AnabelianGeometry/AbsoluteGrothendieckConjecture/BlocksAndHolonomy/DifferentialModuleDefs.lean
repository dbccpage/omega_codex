import Mathlib

namespace AbsoluteGrothendieck.HolonomyTower
noncomputable section

def Der {K : Type} [CommRing K] (E : K → K) : Prop :=
  (∀ a b, E (a + b) = E a + E b) ∧ ∀ a b, E (a * b) = E a * b + a * E b
def Leib {K V : Type} [CommRing K] [AddCommGroup V] [Module K V] (E : K → K) (Θ : V → V) : Prop :=
  (∀ v v', Θ (v + v') = Θ v + Θ v') ∧ ∀ (a : K) (v : V), Θ (a • v) = E a • v + a • Θ v

section
variable {k : Type} [Field k]
def nb (E : k → k) {t : ℕ} (B : Matrix (Fin t) (Fin t) k) (v : Fin t → k) : Fin t → k :=
  fun i => E (v i) + B.mulVec v i
structure Sm (E : k → k) where
  t : ℕ
  B : Matrix (Fin t) (Fin t) k
  pos : 0 < t
  simple : ∀ A : Submodule k (Fin t → k), (∀ v ∈ A, nb E B v ∈ A) → A = ⊥ ∨ A = ⊤
def Sm.Rel {E : k → k} (S S' : Sm E) : Prop := ∃ (j : ℤ) (P : (Fin S.t → k) ≃ₗ[k] (Fin S'.t → k)),
  ∀ v, P (nb E S.B v) = nb E S'.B (P v) + (j : k) • P v
def SimpleObjectsUpToShift (E : k → k) : Type := Quot (Sm.Rel (E := E))
def Sm.cl {E : k → k} (S : Sm E) : SimpleObjectsUpToShift E := Quot.mk _ S
def Comm (E : k → k) (τ : k ≃+* k) : Prop := ∀ a, τ (E a) = E (τ a)
structure Acts (E : k → k) (tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E) (ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E) : Prop where
  twist_spec₂ : ∀ (S S' : Sm E) (c : k) (P : (Fin S.t → k) ≃ₗ[k] (Fin S'.t → k)),
    (∀ v, nb E S'.B (P v) = P (nb E S.B v + c • v)) → S'.cl = tn c S.cl
  ac_spec : ∀ (S S' : Sm E) (τ : k ≃+* k) (P : (Fin S.t → k) ≃+ (Fin S'.t → k)), Comm E τ →
    (∀ (a : k) v, P (a • v) = τ a • P v) → (∀ v, nb E S'.B (P v) = P (nb E S.B v)) → S'.cl = ac τ S.cl
  additiveActionZero : ∀ y, tn 0 y = y
  additiveActionAdd : ∀ a a' y, tn (a + a') y = tn a (tn a' y)
  ac_one : ∀ y, ac (RingEquiv.refl k) y = y
  ac_mul : ∀ τ τ' y, Comm E τ → Comm E τ' → ac (τ'.trans τ) y = ac τ (ac τ' y)
  action_twist : ∀ τ a y, Comm E τ → ac τ (tn a y) = tn (τ a) (ac τ y)

variable {V : Type} [AddCommGroup V] [Module k V]
def IsStableSubmodule₈ (Θ : V → V) (U : Submodule k V) : Prop := ∀ v ∈ U, Θ v ∈ U
def IsSubquotientOf (E : k → k) (Θ : V → V) (y : SimpleObjectsUpToShift E) (U' U : Submodule k V) : Prop :=
  ∃ (S : Sm E) (A : Submodule k V) (π : V →ₗ[k] (Fin S.t → k)), S.cl = y ∧ A ≤ U ∧ IsStableSubmodule₈ Θ A ∧ A.map π = ⊤ ∧
    (∀ a ∈ A, π (Θ a) = nb E S.B (π a)) ∧ ∀ a ∈ A, a ∈ U' → π a = 0
def Bdd (U' U : Submodule k V) (N : ℕ) : Prop := ∀ (t : ℕ) (v : Fin t → V), (∀ i, v i ∈ U) →
  (∀ a : Fin t → k, ∑ i, a i • v i ∈ U' → a = 0) → t ≤ N
end

def TwistsAndConjugatesExist : Prop := ∀ (k : Type) [Field k] [CharZero k] (E : k → k), Der E →
    ∃ (tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E) (ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E), Acts E tn ac ∧
      ∀ (S : Sm E) (a : k), tn a S.cl = S.cl → ∃ (f : k) (j : ℤ), f ≠ 0 ∧ E f = ((S.t : k) * a + (j : k)) * f

def SubquotientProperties : Prop := ∀ (k : Type) [Field k] [CharZero k] (E : k → k) (V : Type) [AddCommGroup V] [Module k V]
    (Θ : V → V), Der E → Leib E Θ →
    (∀ (y : SimpleObjectsUpToShift E) (U'' U' U : Submodule k V), IsStableSubmodule₈ Θ U' → IsSubquotientOf E Θ y U'' U → IsSubquotientOf E Θ y U'' U' ∨ IsSubquotientOf E Θ y U' U) ∧
    ∀ (U' U : Submodule k V) (N : ℕ), IsStableSubmodule₈ Θ U' → IsStableSubmodule₈ Θ U → U' ≤ U → Bdd U' U N →
      (¬ U ≤ U' → ∃ y : SimpleObjectsUpToShift E, IsSubquotientOf E Θ y U' U) ∧
      (∃ Y : Finset (SimpleObjectsUpToShift E), Y.card ≤ N ∧ ∀ y, IsSubquotientOf E Θ y U' U ↔ y ∈ Y) ∧
      ∀ y : SimpleObjectsUpToShift E, IsSubquotientOf E Θ y U' U → ∃ S : Sm E, S.cl = y ∧ S.t ≤ N

def SubquotientTransport : Prop := ∀ (k : Type) [Field k] [CharZero k] (E : k → k) (tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E)
    (ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E) (V V1 : Type) [AddCommGroup V] [Module k V] [AddCommGroup V1] [Module k V1]
    (Θ : V → V) (Θ1 : V1 → V1), Der E → Acts E tn ac → Leib E Θ → Leib E Θ1 →
    (∀ (f : V →+ V1) (τ : k ≃+* k) (c : k) (j : ℤ) (y : SimpleObjectsUpToShift E) (U' U : Submodule k V) (U1' U1 : Submodule k V1),
      Comm E τ → (∀ (a : k), ∀ v ∈ U, f (a • v) = τ a • f v) → IsStableSubmodule₈ Θ1 U1' → U1' ≤ U1 → (∀ v ∈ U, f v ∈ U1) →
      (∀ v ∈ U, f v ∈ U1' → v ∈ U') → (∀ v ∈ U, Θ1 (f v) - f (Θ v) - (c + (j : k)) • f v ∈ U1') →
      IsSubquotientOf E Θ y U' U → IsSubquotientOf E Θ1 (tn c (ac τ y)) U1' U1) ∧
    ∀ (f : V →ₗ[k] V1) (y : SimpleObjectsUpToShift E) (U : Submodule k V) (U1' U1 : Submodule k V1), IsStableSubmodule₈ Θ U → U1 ≤ U.map f →
      (∀ v ∈ U, Θ1 (f v) = f (Θ v)) → IsSubquotientOf E Θ1 y U1' U1 → IsSubquotientOf E Θ y (U1'.comap f) U

def SimpleFactorDescent : Prop := ∀ (k C Γ I : Type) [Field k] [CharZero k] [Field C] [Group Γ] (E : k → k)
    (tn : k → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E) (ac : (k ≃+* k) → SimpleObjectsUpToShift E → SimpleObjectsUpToShift E) (cst : C →+* k) (g : Γ → (C ≃+* C))
    (τ : Γ → (k ≃+* k)) (co : k →+ (I → C)), Der E → Acts E tn ac → (∀ γ, Comm E (τ γ)) →
    (∀ γ γ' a, τ (γ * γ') a = τ γ (τ γ' a)) → (∀ a, E a = 0 ↔ ∃ c, a = cst c) →
    (∀ γ c, τ γ (cst c) = cst (g γ c)) → Function.Injective co → (∀ c a i, co (cst c * a) i = c * co a i) →
    (∀ γ a i, co (τ γ a) i = g γ (co a i)) →
    (∀ P : Polynomial C, 0 < P.natDegree → (∀ γ n, g γ (P.coeff n) = P.coeff n) →
      ∃ c, P.IsRoot c ∧ ∀ γ, g γ c = c) →
    ∀ (R : ℕ) (B : Matrix (Fin R) (Fin R) k), (∀ γ i j, τ γ (B i j) = B i j) →
      ∀ y : SimpleObjectsUpToShift E, IsSubquotientOf E (nb E B) y ⊥ ⊤ → ∀ γ, ac (τ γ) y = y

section
variable {k K V : Type} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module K V] [Module k V]
  [IsScalarTower k K V]
def sm (s : K) (U : Submodule k V) : Submodule k V := U.map ((LinearMap.lsmul K V s).restrictScalars k)
def cap (La : Submodule k V) (W : Submodule K V) : Submodule k V := La ⊓ W.restrictScalars k
end

def GenericPointBlockLemma : Prop := TwistsAndConjugatesExist → SubquotientProperties → SubquotientTransport → ∀ (k K V X : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
    [AddCommGroup V] [Module K V] [Module k V] [IsScalarTower k K V] [Fintype X] (E : k → k) (EK : K → K)
    (Θ : V → V) (s : K) (La : Submodule k V) (W : X → Submodule K V) (N n : ℕ) (S : Set X),
    Der E → Der EK → (∀ a, EK (algebraMap k K a) = algebraMap k K (E a)) → Leib EK Θ → s ≠ 0 → EK s = s →
    IsStableSubmodule₈ Θ La → sm s La ≤ La → Bdd (sm s La) La n → (∀ x, ∀ v ∈ W x, Θ v ∈ W x) → iSupIndep W → iSup W = ⊤ →
    sm (s ^ N) La ≤ ⨆ x, cap La (W x) →
    (∀ x ∈ S, ∀ x' ∉ S, ∀ y : SimpleObjectsUpToShift E, IsSubquotientOf E Θ y (sm s (cap La (W x))) (cap La (W x)) →
      ¬ IsSubquotientOf E Θ y (sm s (cap La (W x'))) (cap La (W x'))) →
    La ≤ cap La (⨆ x ∈ S, W x) ⊔ cap La (⨆ x ∉ S, W x)

def IsUnionOfBlocks {X Ω : Type} (ed : X → Ω → Prop) (S : Set X) : Prop := ∀ x ∈ S, ∀ x' y, ed x y → ed x' y → x' ∈ S

def InvariantBlockHolonomy : Prop := ∀ m : ℕ, ∃ K : ℕ, 1 ≤ K ∧ ∀ (p : ℕ) (G X Ω A : Type) [Group G] [Finite X] [MulAction G X]
    [MulAction G Ω] [AddCommGroup A] [DistribMulAction G A] (G0 : Subgroup G) (A0 : AddSubgroup A)
    (tn : A → Ω → Ω) (ed : X → Ω → Prop) (ν : Set X → ℕ) (κ : G → A), p.Prime → G0.Normal →
    (∀ y, tn 0 y = y) → (∀ a a' y, tn (a + a') y = tn a (tn a' y)) →
    (∀ (g : G) a y, g • tn a y = tn (g • a) (g • y)) → (∀ (g : G) x y, ed (g • x) (g • y) ↔ ed x y) →
    (∀ x, ∃ Y : Finset Ω, Y.card ≤ m ∧ Y.Nonempty ∧ ∀ y, ed x y ↔ y ∈ Y) →
    (∃ T : Finset X, T.card ≤ m ∧ ∀ x, ∃ t ∈ T, ∃ g ∈ G0, x = g • t) →
    (∀ g ∈ G0, ∀ g' ∈ G0, κ (g * g') = κ g + κ g') → (∀ g ∈ G0, ∀ g' ∈ G0, g • κ g' = κ g') →
    (∀ g : G, ∀ g' ∈ G0, ∃ g'' ∈ G0, g • κ g' = κ g'') →
    (∀ g ∈ G0, ∀ x y, ed x y → g • y = tn (κ g) y) → (∀ g : G, ∀ a ∈ A0, g • a ∈ A0) →
    (∀ g ∈ G0, ∀ x y, ed x y → tn (κ g) y = y → κ g ∈ A0) → (∀ a : A, ∃ n : ℕ, p ^ n • a ∈ A0) →
    (∀ g ∈ G0, ∀ S, IsUnionOfBlocks ed S → ν ((fun x => g • x) '' S) = ν S) →
    (∀ S S', IsUnionOfBlocks ed S → IsUnionOfBlocks ed S' → Disjoint S S' → ν (S ∪ S') = ν S + ν S') → ¬ p ∣ ν Set.univ →
    ∀ g : G, ∀ g' ∈ G0, g ^ K • κ g' - κ g' ∈ A0

def ClN {B Ω : Type} [AddCommGroup B] (N : AddSubgroup B) (ed : B → Ω → Prop) (S : Set B) : Prop :=
  ∀ x ∈ S, ∀ x', (x' - x ∈ N ∨ ∃ y, ed x y ∧ ed x' y) → x' ∈ S

def Gd {B Ω A : Type} [AddCommGroup B] [AddCommGroup A] (N : AddSubgroup B) (mul : B → ℕ) (ed : B → Ω → Prop)
    (tn : A → Ω → Ω) (ν : Set B → ℕ) (l : A → A) (τ : B ≃ B) (ω : Ω ≃ Ω) : Prop :=
  (∀ x, mul (τ x) = mul x) ∧ (∀ x x', τ x' - τ x ∈ N ↔ x' - x ∈ N) ∧ (∀ x y, ed (τ x) (ω y) ↔ ed x y) ∧
    (∀ a y, ω (tn a y) = tn (l a) (ω y)) ∧ ∀ S, ClN N ed S → ν (τ '' S) = ν S

def ClassOrbitHolonomy : Prop := InvariantBlockHolonomy → ∀ m : ℕ, ∃ K : ℕ, 1 ≤ K ∧ ∀ (p : ℕ) (F Γ B Ω A : Type) [Group F] [Group Γ]
    [AddCommGroup B] [AddCommGroup A] [DistribMulAction Γ A] (V : ℕ → Subgroup F) (i : ℕ) (ζ : F → A)
    (A0 : AddSubgroup A) (N : ℕ → AddSubgroup B) (bk : ℕ → F → B) (mul : B → ℕ) (XX : Finset B)
    (tn : A → Ω → Ω) (ed : B → Ω → Prop) (ν : Set B → ℕ), p.Prime →
    (∀ k, V (k + 1) ≤ V k) → (V i).relIndex (V 0) ≠ 0 →
    (∀ v ∈ V 0, ∀ v' ∈ V 0, ζ (v * v') = ζ v + ζ v') → (∀ σ : Γ, ∀ v ∈ V 0, ∃ v' ∈ V 0, σ • ζ v = ζ v') →
    (∀ σ : Γ, ∀ a ∈ A0, σ • a ∈ A0) → (∀ a : A, ∃ n : ℕ, p ^ n • a ∈ A0) →
    (∀ k, k < i → N (k + 1) ≤ N k) → (∀ k, ∀ v ∈ V k, ∀ v' ∈ V k, bk k (v * v') = bk k v + bk k v') →
    (∀ k, k < i → ∀ v ∈ V (k + 1), bk (k + 1) v - bk k v ∈ N k) →
    (∀ k, k < i → ∀ v ∈ V k, bk k v ∈ N k → v ∈ V (k + 1)) →
    (∀ x x', x' - x ∈ N i → mul x' = mul x) → (∀ x ∈ XX, 0 < mul x) →
    (∀ x ∈ XX, ∀ x' ∈ XX, x' - x ∈ N i → x = x') → (∀ x, 0 < mul x → ∃ x0 ∈ XX, x - x0 ∈ N i) →
    ∑ x ∈ XX, mul x = m * (V i).relIndex (V 0) →
    (∀ y, tn 0 y = y) → (∀ a a' y, tn (a + a') y = tn a (tn a' y)) →
    (∀ x x' y, x' - x ∈ N i → ed x y → ed x' y) →
    (∀ x, ∃ Y : Finset Ω, Y.card ≤ mul x ∧ (∀ y, ed x y ↔ y ∈ Y) ∧ (0 < mul x → Y.Nonempty)) →
    (∀ x y, ∀ v ∈ V 0, ed x y → mul x ≤ m → tn (ζ v) y = y → ζ v ∈ A0) →
    (∀ S S', ClN (N i) ed S → ClN (N i) ed S' → Disjoint S S' → ν (S ∪ S') = ν S + ν S') →
    (∀ S, (∀ x ∈ S, mul x = 0) → ν S = 0) → ¬ p ∣ ν Set.univ →
    (∀ σ : Γ, ∃ τ ω, Gd (N i) mul ed tn ν (fun a => σ • a) τ ω) →
    (∀ k, k ≤ i → ∀ v ∈ V k, ∃ τ ω, Gd (N i) mul ed tn ν (fun a => a) τ ω ∧ (∀ x y, ed x y → ω y = tn (ζ v) y) ∧
      ∀ x, 0 < mul x → τ x - x + bk k v ∈ N k) →
    ∀ σ : Γ, ∀ v ∈ V 0, σ ^ K • ζ v - ζ v ∈ A0

end
end AbsoluteGrothendieck.HolonomyTower
