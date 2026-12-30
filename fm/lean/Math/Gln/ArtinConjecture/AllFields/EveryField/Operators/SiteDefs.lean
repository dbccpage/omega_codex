import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cube
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdelicCoordinates
noncomputable section
open scoped Classical
open Matrix Filter NumberField
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
variable (p j : ℕ) (k K : Type) {A M L : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [CommRing A] [AddCommGroup M] [Fintype L] (N a b : ℕ)

abbrev MatrixSiteVertex : Type := (GeneralLinearOver K N × GeneralLinearOver K N) × Submodule k (SquareMatrix₁₃ N K)

def dom : Set (Mat K N N) := {y | (∀ v ∈ wild (p * j) K, ev v y.det ≠ 0) ∧ ∃ v ∉ wild (p * j) K, ev v y.det ≠ 0}

abbrev Dir : Type := Fin a × Fin b × Module.Free.ChooseBasisIndex ℤ (𝓞 K)

def big : Filter ℕ := ⨅ (m) (_ : ¬ p ∣ m), 𝓟 {n | m ∣ n ∧ ¬ p ∣ n}

variable {k K N a b}

def MatrixSiteVertex.act (γ : GeneralLinearOver K N × GeneralLinearOver K N) (v : MatrixSiteVertex k K N) : MatrixSiteVertex k K N := (γ * v.1, v.2.map (LinearMap.mulLeftRight k (γ.2.val, γ.1⁻¹.val)))

def move (T : Set (Pl K)) (γ : GeneralLinearOver K N × GeneralLinearOver K N) (y : Mat K N N) : Mat K N N := (part T (rat γ.2)).val * y * (part T (rat γ.1⁻¹)).val

def Near (T : Set (Pl K)) (U : Set (SquareMatrix₁₃ N K)) (y : Mat K N N) : Prop := idem T • y ∈ closure ((fun l => idem T • l.map (algebraMap K (Af K))) '' U)

def Has (U : Submodule k (SquareMatrix₁₃ N K)) (y : Mat K N N) : Prop := Near (wild (p * j) K)ᶜ U y

def Kills (U : Submodule k (SquareMatrix₁₃ N K)) (y : Mat K N N) : Prop :=
  Near (wild j K) {ξ | ∀ l ∈ U, Algebra.trace ℚ K (ξ * l).trace = 0} (idem (wild j K) • (y - 1) + 1)⁻¹

def GoodOn (U : Submodule k (SquareMatrix₁₃ N K)) (Y : Set (Mat K N N)) : Prop := ∀ y ∈ Y, ¬ Has p j U y ∧ ¬ Kills j U y

def parab (F : CoordSubspace K N × CoordSubspace K N) : Set (SquareMatrix₁₃ N K) := {l | ∀ x ∈ F.1, l *ᵥ x ∈ F.2}
def nilrad (F : CoordSubspace K N × CoordSubspace K N) : Set (SquareMatrix₁₃ N K) := parab (F.1, ⊥) ∩ parab (⊤, F.2)

def supp (T : Set (Pl K)) (s : List (MatrixSiteVertex k K N)) : Set (Mat K N N) := {y | Has p j (⨆ v ∈ s, v.2) y ∧ Kills j (⨅ v ∈ s, v.2) y ∧
  ∀ F, (∀ v ∈ s, nilrad F ⊆ v.2 ∧ (v.2 : Set (SquareMatrix₁₃ N K)) ⊆ parab F) → Near T (parab F) y}

def symOf (χ : Kˣ →* A) (γ : GeneralLinearOver K N × GeneralLinearOver K N) : (MatrixSiteVertex k K N → MatrixSiteVertex k K N) × (Mat K N N → Mat K N N) × A := (MatrixSiteVertex.act γ, move .univ γ, χ (γ.1.det / γ.2.det))

variable (k N) in
def site (χ : Kˣ →* A) (T : Set (Pl K)) : Kron.Site (MatrixSiteVertex k K N) (Mat K N N) A := ⟨fun _ => True, dom p j K N, supp p j T, Set.range (symOf χ)⟩

variable (k) in
def above (E : Set (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) : Submodule k (SquareMatrix₁₃ (a + b) K) := .span k (Set.image2 tri (insert 0 E) .univ)

variable (K a b) in
def parSet : Set (GeneralLinearOver K (a + b)) := {γ | ∃ m l, γ = Op.rad m * Op.levi l}

variable (k a b) in
def faceSite (χ : Kˣ →* A) : Kron.Site (MatrixSiteVertex k K (a + b)) (Mat K (a + b) (a + b)) A where
  allowed s := ∀ v ∈ s, v.1 ∈ parSet K a b ×ˢ parSet K a b ∧ ∃ (U : Submodule k (SquareMatrix₁₃ a K)) (U' : Submodule k (SquareMatrix₁₃ b K)), v.2 = above k (U.prod U')
  dom := dom p j K _
  supp := supp p j (wild p K)
  sym := symOf χ '' parSet K a b ×ˢ parSet K a b

def apt (c : List (MatrixSiteVertex k K N) → M) (e : L → SquareMatrix₁₃ N K) : M := cube c fun T : Set L => (1, .span k (e '' T))

def cycle (c : List (MatrixSiteVertex k K (a + b)) → M) (n : ℕ) (e : L → SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) : M := cube c fun T : Set (Dir K a b ⊕ L) =>
  ((1, Op.rad (∑ d with .inl d ∈ T, n • single d.1 d.2.1 (integralBasis K d.2.2))), above k (e '' (Sum.inr ⁻¹' T)))

variable (k) in
def inner (e : L → SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) : Set (Submodule k (SquareMatrix₁₃ (a + b) K)) := {U | ∃ T, T ≠ ∅ ∧ T ≠ .univ ∧ U = above k (e '' T)}

variable (a b) in
def divOn (T : Set (Pl K)) (n : ℕ) : Set (Matrix (Fin a) (Fin b) (Af K)) := {w | ∀ r c, ∃ x ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K, idem T * w r c = n * x}

variable (k) in
structure Fits (e : L → SquareMatrix₁₃ a K × SquareMatrix₁₃ b K) (Y : Set (Mat K (a + b) (a + b))) : Prop where
  test : Kron.IsTest (dom p j K _) Y
  good : ∀ U ∈ inner k e, GoodOn p j U Y
  inv : ∀ m ∈ divOn a b (wild p K) 1, ∀ y ∈ Y, tri 1 (idem (wild p K) • m) * y ∈ Y

def tameTerm (n : ℕ) (Y : Set (Mat K (a + b) (a + b))) (l : Mat K a a × Mat K b b) : ℤ :=
  cosetSum (divOn a b (wild p K)ᶜ n) fun w => Y.indicator 1 (tri l (idem (wild p K)ᶜ • w))

variable [Fact p.Prime] [Algebra ℤ_[p] A]

variable (A) in
def fullTerm (n : ℕ) (Y : Set (Mat K (a + b) (a + b))) (l : Mat K a a × Mat K b b) : A :=
  if h : IsUnit (idem (wild p K) * (l.2.det - 1) + 1) then (eps p (wild p K) A h.unit ^ a : Aˣ) *
    cosetSum (divOn a b (wild p K) 1) fun m => (tameTerm p n ((tri 1 (idem (wild p K) • m) * ·) ⁻¹' Y) l : A) else 0

def Liftable (c : List (MatrixSiteVertex k K N) → Set (Mat K N N) → A) : Prop := ∀ (a b : ℕ) [NeZero a] [NeZero b] (h : a + b = N) (L : Type) [Fintype L]
  (e : Module.Basis L k (SquareMatrix₁₃ a K × SquareMatrix₁₃ b K)) Y, Fits p j k e Y → (∀ l w, tri l w ∉ Y) → ∀ᶠ n in big p, cycle ((h ▸ c) · Y) n e = 0

def OnCycles (κ : Set ((Af K)ˣ × (Af K)ˣ) → A) (c : List (MatrixSiteVertex k K (a + b)) → Set (Mat K (a + b) (a + b)) → A) (c₁ : List (MatrixSiteVertex k K a) → Set (Mat K a a) → A)
    (c₂ : List (MatrixSiteVertex k K b) → Set (Mat K b b) → A) : Prop :=
  ∀ (e₁ : Module.Basis (Fin (dimX K a)) k (SquareMatrix₁₃ a K)) (e₂ : Module.Basis (Fin (dimX K b)) k (SquareMatrix₁₃ b K)) Y, Fits p j k (e₁.prod e₂) Y → ∀ᶠ n in big p,
    cycle (c · Y) n (e₁.prod e₂) = integ κ fun z => integ (apt c₁ e₁) fun l₁ => integ (apt c₂ e₂) fun l₂ => fullTerm p A n Y (z.1.val • l₁, z.2.val • l₂)

end ArtinAllFields.EF.Op
