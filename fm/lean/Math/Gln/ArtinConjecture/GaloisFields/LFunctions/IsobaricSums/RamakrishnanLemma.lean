import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.VirtualIsobaricSum
open Filter IsDedekindDomain NumberField
open scoped Classical

structure VirtualIsobaricSum₂ (F : Type) [Field F] [NumberField F] (k : ℕ) where
  rk : Fin k → ℕ
  φ : (i : Fin k) → RamanujanSelberg.G F (rk i) → ℂ
  n : Fin k → ℤ
  y : Fin k → ℝ
  sat : Fin k → RamanujanSelberg.Pl F → Multiset ℂ

variable {F : Type} [Field F] [NumberField F] {k : ℕ}

structure VirtualIsobaricSum₂.Valid (D : VirtualIsobaricSum₂ F k) : Prop where
  pos : ∀ i, 0 < D.rk i
  cusp : ∀ i, RamanujanSelberg.IsCuspForm (D.φ i)
  n_ne : ∀ i, D.n i ≠ 0
  sat : ∀ i, ∀ᶠ v in cofinite, RamanujanSelberg.Sat v (D.φ i) (D.sat i v)
  distinct : ∀ i j, i ≠ j → D.y i ≠ D.y j ∨ ∃ᶠ v in cofinite, D.sat i v ≠ D.sat j v

def VirtualIsobaricSum₂.a (D : VirtualIsobaricSum₂ F k) (v : RamanujanSelberg.Pl F) (r : ℕ) : ℂ :=
  ∑ i, (D.n i : ℂ) * ((RamanujanSelberg.q v ^ ((r : ℝ) * D.y i) : ℝ) : ℂ) * ((D.sat i v).map (· ^ r)).sum

def VirtualIsobaricSum₂.Sparse (D : VirtualIsobaricSum₂ F k) (P : Finset ℕ) : Prop :=
  ∀ᶠ v in cofinite, ∀ r : ℕ, 1 ≤ r → D.a v r ≠ 0 → ∃ l ∈ P, ∃ m : ℕ, m ^ l = Ideal.absNorm v.asIdeal ^ r

def SparseVirtualIsobaricSumZero : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (D : VirtualIsobaricSum₂ F k) (P : Finset ℕ),
    (∀ l ∈ P, l.Prime) → D.Valid → D.Sparse P → k = 0


def CuspFormRamifiedTwistLemma : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (P0 : RamanujanSelberg.Form K) (α : RamanujanSelberg.G K 1 → ℂ) (s0 : RamanujanSelberg.Pl K → Multiset ℂ) (t : RamanujanSelberg.Pl K → ℂ)
    (V : Set (RamanujanSelberg.Pl K)) (u : RamanujanSelberg.Pl K) (P' : RamanujanSelberg.RealIsobaricSum K),
    Odd N → P0.n = N → RamanujanSelberg.IsCuspForm α →
    (∀ᶠ w in cofinite, RamanujanSelberg.Sat w P0.φ (s0 w)) →
    (∀ᶠ w in cofinite, RamanujanSelberg.Sat w α {t w}) →
    (∀ g, α g ^ N = α 1 ^ N) →
    (∃ a, RamanujanSelberg.Sat u P0.φ a) →
    (∀ j, 0 < j → j < N → ¬ ∀ k ∈ RamanujanSelberg.KO u 1, ∀ g, α (g * RamanujanSelberg.finitePlaceEmbedding u k) ^ j = α g ^ j) →
    (∀ᶠ w in cofinite, (Ideal.absNorm w.asIdeal).Prime → t w = 1 → w ∈ V) →
    P'.rank = N →
    (∀ᶠ w in cofinite, ∃ a, P'.HasIsobaricSatakeParameters w a) →
    (∀ᶠ w in cofinite, w ∈ V → ∀ a, P'.HasIsobaricSatakeParameters w a → a = s0 w) →
    (∃ i < N, ∀ᶠ w in cofinite, ∀ a, P'.HasIsobaricSatakeParameters w a → a = (s0 w).map (· * t w ^ i)) ∧
    ∀ i j, i < N → j < N → i ≠ j → ∃ᶠ w in cofinite, (Ideal.absNorm w.asIdeal).Prime ∧ (s0 w).map (· * t w ^ i) ≠ (s0 w).map (· * t w ^ j)

def RankinSelbergLogTerm {F : Type} [Field F] [NumberField F] (a b : RamanujanSelberg.Pl F → Multiset ℂ) (χ : ℕ → ℂ) (t : ℝ)
    (x : RamanujanSelberg.Pl F × ℕ) : ℂ :=
  ((a x.1).map (· ^ (x.2 + 1))).sum * star ((b x.1).map (· ^ (x.2 + 1))).sum *
    χ (Ideal.absNorm x.1.asIdeal ^ (x.2 + 1)) /
    (((x.2 + 1 : ℕ) : ℂ) * (((Ideal.absNorm x.1.asIdeal : ℝ) ^ (((x.2 + 1 : ℕ) : ℝ) * t) : ℝ) : ℂ))

def RankinSelbergJacquetShalikaShahidi : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (m m' : ℕ) (φ : RamanujanSelberg.G F m → ℂ) (φ' : RamanujanSelberg.G F m' → ℂ)
    (a b : RamanujanSelberg.Pl F → Multiset ℂ) (S : Finset (RamanujanSelberg.Pl F)),
    0 < m → 0 < m' → RamanujanSelberg.IsCuspForm φ → RamanujanSelberg.IsCuspForm φ' → (∀ w ∉ S, RamanujanSelberg.Sat w φ (a w)) → (∀ w ∉ S, RamanujanSelberg.Sat w φ' (b w)) →
    let Z : (ℕ → ℂ) → ℝ → ℂ := fun χ t => ∑' x : RamanujanSelberg.Pl F × ℕ, if x.1 ∈ S then 0 else RankinSelbergLogTerm a b χ t x
    (∀ χ : ℕ → ℂ, (∀ k, ‖χ k‖ ≤ 1) → ∀ t : ℝ, 1 < t →
      Summable fun x : RamanujanSelberg.Pl F × ℕ => ‖if x.1 ∈ S then 0 else RankinSelbergLogTerm a b χ t x‖) ∧
    (∃ C : ℝ, ∀ t ∈ Set.Ioc (1 : ℝ) 2,
      ‖Z (fun _ => 1) t - (if ∀ᶠ w in cofinite, a w = b w then (Real.log (1 / (t - 1)) : ℂ) else 0)‖ ≤ C) ∧
    ∀ (M : ℕ) (ε : DirichletCharacter ℂ M), M.Prime → ε ≠ 1 → ¬ (M : ℤ) ∣ NumberField.discr F →
      (∀ w : RamanujanSelberg.Pl F, ((M : ℤ) : 𝓞 F) ∈ w.asIdeal → w ∉ S) →
      ∃ C : ℝ, ∀ t ∈ Set.Ioc (1 : ℝ) 2, |(Z (fun k => ε k) t).re| ≤ C

def twist {F : Type} [Field F] [NumberField F] {N : ℕ} (φ : RamanujanSelberg.G F N → ℂ) (χ : RamanujanSelberg.G F 1 → ℂ) (k : ℕ) :
    RamanujanSelberg.G F N → ℂ :=
  fun g => φ g * χ (Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det g)) ^ k

def RamTw : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (φ : RamanujanSelberg.G F N → ℂ) (χ : RamanujanSelberg.G F 1 → ℂ) (u : RamanujanSelberg.Pl F) (k : ℕ) (a : Multiset ℂ),
    0 < N → RamanujanSelberg.IsCuspForm φ → RamanujanSelberg.IsCuspForm χ → RamanujanSelberg.Sat u φ a →
    (¬ ∀ z ∈ RamanujanSelberg.KO u 1, ∀ g, χ (g * RamanujanSelberg.finitePlaceEmbedding u z) ^ k = χ g ^ k) →
    RamanujanSelberg.IsCuspForm (twist φ χ k) ∧
    ¬ ∀ᶠ w in cofinite, ∀ b t, RamanujanSelberg.Sat w φ b → RamanujanSelberg.Sat w χ {t} → b = b.map (· * t ^ k)

def VirtualSumLemmaOfRankinSelberg : Prop := RankinSelbergJacquetShalikaShahidi → SparseVirtualIsobaricSumZero
def TwistLemmaOfVirtualSum : Prop := SparseVirtualIsobaricSumZero → RamTw → CuspFormRamifiedTwistLemma

end ArtinGalois.VirtualIsobaricSum
