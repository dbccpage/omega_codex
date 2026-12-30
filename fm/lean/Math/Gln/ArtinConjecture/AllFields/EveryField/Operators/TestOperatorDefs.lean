import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaLattices
import Gln.ArtinConjecture.AllFields.EveryField.Operators.SiteDefs
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K R 𝒟 V W M Y : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup 𝒟] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [AddCommGroup M] (X : Side p K) (S T 𝔲 : Set (Pl K)) (U : Subgroup (GA K N))

def vectorValuedIntegral₂ (μ : Set Y → 𝒟) (H : Y → 𝒟 →+ W) : W := ∑ᶠ w : 𝒟 →+ W, w (μ (H ⁻¹' {w}))

def gOf (y : Mat K N N) : GA K N := part T (Classical.epsilon (Tr.Rel T y))

def lat (j : SubspaceFlagVertex K N) (z : Pt N N K) : Set (GA K N) := mix T ((X.nat (gOf T z.2))⁻¹ * X.emb j.g, z.1) • (U : Set (GA K N))

variable (N K 𝒟 V W) in
abbrev Test : Type := (Af K)ˣ → (GA K N → V) → GA K N → 𝒟 →+ W

variable (c : Ker N N K 𝒟) (t : Test N K 𝒟 V W)

def term (F : (Af K)ˣ → GA K N → M) (a g : GA K N) (y : Mat K N N) (o : GA K N) : M :=
  (stdTest (idem Sᶜ • (o⁻¹.val * y * a.val)) : ℤ) • F (X.cls a / X.cls (mix S (g * a, o))) (mix S (g * a, o))

def corr (F : (Af K)ˣ → GA K N → M) (z : Pt N N K) : M := if z.2 ∈ invOn N S ∧ gOf 𝔲 z.2 ∈ cong 1 K N then
  ∑ᶠ q : GA K N ⧸ Tr.off S (cong p K N), term X S F z.1 (X.nat (gOf (S \ 𝔲) z.2)) z.2 q.out else 0

def pairedIntegralPush (r : List (FibreVertex₂ K N × SubspaceFlagVertex K N)) (h : Pt N N K → 𝒟 →+ W) (a : GA K N) : W := vectorValuedIntegral₂ (c (r.map pairUp)) fun y => h (a, y)

def trans (g : ℕ) (ℓ : SubspaceFlagVertex K N → Pt N N K → Set (GA K N)) (η : List (SubspaceFlagVertex K N) → (GA K N → W) → M) : List (SubspaceFlagVertex K N) → (Pt N N K → 𝒟 →+ W) → M :=
  (fib K N N).pull (dimX K N) (X.fund N N) ℓ (cup g (fun r => η (r.map forget)) (pairedIntegralPush c))

def op (Ψ₂ : OrdinaryCoefficientSystem N K R V) (Ψ₁ : OrdinaryCoefficientSystem N K R W) : Ψ₂.Ch →ₗ[R] Ψ₁.Ch :=
  Ψ₂.desc fun s f => trans X c (dimX K N) (lat X (S \ 𝔲) U) Ψ₁.of s (corr X S 𝔲 (t · f))

structure IsLvl : Prop where
  lev : IsLev p S
  le : 𝔲 ⊆ S
  isOpen : IsOpen (U : Set (GA K N))
  compact : IsCompact (U : Set (GA K N))
  mem : ∀ u, u ∈ U ↔ part 𝔲 u ∈ U ∧ part 𝔲ᶜ u ∈ cong p K N
  good : ∀ a : GA K N, a • (U : Set (GA K N)) ∈ X.good

variable (ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) 𝒟) (𝒮₂ : Submodule R (GA K N → V)) (𝒮₁ : Submodule R (GA K N → W))

structure IsKer : Prop where
  dist : ∀ r, Kron.IsDist (invOn N S) (c r)
  supp : ∀ r F Y, Shares r F → finrank K F.1 ≠ finrank K F.2 → Kron.IsTest (invOn N S) Y → c r Y = 0
  sym : ∀ γ r Y, Kron.IsTest (invOn N S) Y → c (r.map (Tr.movePairVertex γ)) (move 𝔲ᶜ γ '' Y) = ρ γ (c r Y)

structure IsCoc : Prop extends IsKer S 𝔲 c ρ where
  closed : ∀ r Y, Kron.IsTest (invOn N S) Y → cob (c · Y) r = 0

def cutAt (b : GA K N) (f : GA K N → M) (a : GA K N) : M := if b⁻¹ * a ∈ Tr.off T U then f a else 0

structure IsTest : Prop extends IsLvl X S 𝔲 U where
  source : ∀ γ, ∀ f ∈ 𝒮₂, (fun a => f ((X.emb γ)⁻¹ * a)) ∈ 𝒮₂
  target : ∀ g, ∀ f ∈ 𝒮₁, (fun a => f (g * a)) ∈ 𝒮₁
  cut : ∀ b, ∀ f ∈ 𝒮₁, cutAt (S \ 𝔲) U b f ∈ 𝒮₁
  lin : ∀ x, LinOn 𝒮₂ (t x)
  maps : ∀ f ∈ 𝒮₂, ∀ x D b, cutAt (S \ 𝔲) U b (t x f · D) ∈ 𝒮₁
  smooth : IsLocallyConstant t
  unram : ∀ x u, IsSUnit S u → t (x * part Sᶜ u) = t x
  left : ∀ f ∈ 𝒮₂, ∀ᶠ g in 𝓝 1, ∀ x a, t x f (part 𝔲ᶜ g * a) = t x f a
  right : ∀ f ∈ 𝒮₂, ∀ u ∈ cong p K N, ∀ x a, t x f (a * part Sᶜ u) = t x f a
  supp : ∀ f ∈ 𝒮₂, ∃ C, IsCompact C ∧ ∀ x a, part Sᶜ a ∉ C → t x f a = 0
  eqv : ∀ f ∈ 𝒮₂, ∀ (γ : GeneralLinearOver K N × GeneralLinearOver K N) x a D,
    t (x * part 𝔲ᶜ (princ (γ.1.det / γ.2.det))) (fun a => f ((X.emb γ.2)⁻¹ * a)) (mix 𝔲 (X.emb γ.1, X.emb γ.2) * a) (ρ γ D) = t x f a D

def mv (γ : GeneralLinearOver K N × GeneralLinearOver K N) (z : Pt N N K) : Pt N N K := (X.emb γ.1 * z.1, move 𝔲ᶜ γ z.2)

variable (𝒟) in
def homValuedSchwartz : Submodule R (Pt N N K → 𝒟 →+ W) where
  carrier := {h | (Lc.IsSch (invOn N S) fun y a => h (a, y)) ∧ ∀ y D, (fun a => h (a, y) D) ∈ 𝒮₁}
  zero_mem' := ⟨.zero, fun _ _ => 𝒮₁.zero_mem⟩
  add_mem' a b := ⟨a.1.add b.1, fun y D => 𝒮₁.add_mem (a.2 y D) (b.2 y D)⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun y D => 𝒮₁.smul_mem r (a.2 y D)⟩

def IsNegligibleSimplex (A : Set (Pos K)) (r : List (FibreVertex₂ K N × SubspaceFlagVertex K N)) : Prop :=
  (A = ∅ ∧ ∃ F, F ≠ ⊥ ∧ F ≠ ⊤ ∧ Shares (r.map forget) F) ∨ ∃ F, Shares (r.map pairUp) F ∧ finrank K F.1 ≠ finrank K F.2

def sys (A : Set (Pos K)) : Sys R (GeneralLinearOver K N × GeneralLinearOver K N) (FibreVertex₂ K N × SubspaceFlagVertex K N) (Pt N N K → 𝒟 →+ W) where
  act γ := Prod.map (γ.1 • ·) (γ.2 • ·)
  ρ γ h z := (h (mv X 𝔲 γ⁻¹ z)).comp (ρ γ⁻¹).toAddMonoidHom
  sub _ := homValuedSchwartz 𝒟 S 𝒮₁
  null r := vanish R _ {_z | ¬ IsNegligibleSimplex A r}

end ArtinAllFields.EF.Op.TestVectors₂
