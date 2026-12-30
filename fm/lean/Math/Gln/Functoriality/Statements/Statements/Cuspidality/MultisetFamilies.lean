import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.Statement
open NumberField Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace SatakeCuspidality
section defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def Has (f : Form F) (A : Pl F → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, Sat v f.φ (A v)
def Cusp (A : Pl F → Multiset ℂ) : Prop := ∃ f : Form F, Has f A
def IsCuspidalOfRank (n : ℕ) (A : Pl F → Multiset ℂ) : Prop := ∃ f : Form F, f.n = n ∧ Has f A
def Iso (f g : Form F) : Prop := ∃ A, Has f A ∧ Has g A
def Triv (η : Pl F → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, η v = {1}
def Tens (A B C : Pl F → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, C v = (A v).bind fun z => (B v).map (z * ·)
def IsSymmetricPowerFamily₂ (k : ℕ) (A C : Pl F → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, ∃ α β, A v = {α, β} ∧
  C v = (Multiset.range (k + 1)).map fun j => α ^ (k - j) * β ^ j
def Adj (A C : Pl F → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, 1 ::ₘ C v = (A v).bind fun z => (A v).map (z * ·⁻¹)
def IsBaseChangeFamily₂ (A : Pl F → Multiset ℂ) (B : Pl K → Multiset ℂ) : Prop := ∀ᶠ w in cofinite,
  B w = (A (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F))
def IsAutomorphicInduction₃ (B : Pl K → Multiset ℂ) (A : Pl F → Multiset ℂ) : Prop := ∀ᶠ v in cofinite,
  A v = ∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, (B w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))
def Fixed (σ : K ≃ₐ[F] K) (B : Pl K → Multiset ℂ) : Prop := ∀ᶠ w in cofinite, ∀ w' : Pl K,
  (∀ x : 𝓞 K, x ∈ w.asIdeal ↔ σ • x ∈ w'.asIdeal) → B w' = B w
def SelfTw (A : Pl F → Multiset ℂ) : Prop := ∃ η, IsCuspidalOfRank 1 η ∧ ¬Triv η ∧ Tens A η A
def Twist (A B : Pl F → Multiset ℂ) : Prop := ∃ η, IsCuspidalOfRank 1 η ∧ Tens A η B
def Const (C B : Pl F → Multiset ℂ) : Prop := ∃ S : RealIsobaricSum F, (∀ᶠ v in cofinite, S.HasIsobaricSatakeParameters v (C v)) ∧
  ∃ i b, Has (S.f i) b ∧ ∀ᶠ v in cofinite, B v = (b v).map fun z : ℂ => z * (q v ^ (-S.x i) : ℝ)
def IsRankinSelbergLFunction (σ : ℝ) (S : Finset (Pl F)) (A B : Pl F → Multiset ℂ) (L : ℂ → ℂ) : Prop := MeromorphicOn L Set.univ ∧
  ∀ s : ℂ, σ < s.re → L s ≠ 0 ∧ HasProd (fun v : {v : Pl F // v ∉ S} =>
    ((A v).bind fun α => (B v).map fun β => (1 - α * β⁻¹ * ((q v.1 : ℝ) : ℂ) ^ (-s))⁻¹).prod) (L s)
def Pole (L : ℂ → ℂ) (m : ℕ) : Prop := meromorphicOrderAt L 1 = ((-(m : ℤ) : ℤ) : WithTop ℤ)
def IsDihedral₃ (A : Pl F → Multiset ℂ) : Prop := SelfTw A
def Tet (A : Pl F → Multiset ℂ) : Prop := ¬IsDihedral₃ A ∧ ∃ C, IsSymmetricPowerFamily₂ 2 A C ∧ SelfTw C
def Oct (A : Pl F → Multiset ℂ) : Prop := ¬IsDihedral₃ A ∧ ¬Tet A ∧ ∃ C, IsSymmetricPowerFamily₂ 3 A C ∧ SelfTw C
def Ico (A : Pl F → Multiset ℂ) : Prop := ¬IsDihedral₃ A ∧ ¬Tet A ∧ ¬Oct A ∧
  ∃ A' C D T, IsCuspidalOfRank 2 A' ∧ IsSymmetricPowerFamily₂ 5 A C ∧ Adj A' D ∧ Tens D A T ∧ Tens T (fun v => {(A v).prod ^ 2}) C
def IsSymPowerCuspidal (k : ℕ) (A : Pl F → Multiset ℂ) : Prop := ∃ C, IsSymmetricPowerFamily₂ k A C ∧ Cusp C
def TensCusp (A B : Pl F → Multiset ℂ) : Prop := ∃ C, Tens A B C ∧ Cusp C
end defs
section clauses
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
def T1 : Prop :=
  (∀ (P Q : RealIsobaricSum F) (S : Finset (Pl F)) (A B : Pl F → Multiset ℂ), P.Unitary → Q.Unitary →
    (∀ v ∉ S, P.HasIsobaricSatakeParameters v (A v)) → (∀ v ∉ S, Q.HasIsobaricSatakeParameters v (B v)) →
    ∃ L, IsRankinSelbergLFunction 1 S A B L ∧ Pole L (Finset.univ.filter fun p : Fin P.r × Fin Q.r => Iso (P.f p.1) (Q.f p.2)).card) ∧
  ∀ (P : RealIsobaricSum F) (S : Finset (Pl F)) (A : Pl F → Multiset ℂ), P.Unitary → (∀ v ∉ S, P.HasIsobaricSatakeParameters v (A v)) →
    (Cusp A ↔ P.r = 1) ∧ ∀ L, IsRankinSelbergLFunction 1 S A A L → (P.r = 1 ↔ Pole L 1)
def T2 : Prop := ∀ A : Pl F → Multiset ℂ, IsCuspidalOfRank 2 A →
  (IsDihedral₃ A → ∀ k, IsSymPowerCuspidal k A ↔ k < 2) ∧ (Tet A → ∀ k, IsSymPowerCuspidal k A ↔ k < 3) ∧ (Oct A → ∀ k, IsSymPowerCuspidal k A ↔ k < 4) ∧
  (Ico A → ∀ k, IsSymPowerCuspidal k A ↔ k < 6) ∧ (¬IsDihedral₃ A → ¬Tet A → ¬Oct A → ¬Ico A → ∀ k, IsSymPowerCuspidal k A) ∧
  ((∀ k, IsSymPowerCuspidal k A) ↔ IsSymPowerCuspidal 6 A) ∧
  (IsSymPowerCuspidal 6 A ↔ ¬∃ j C B, 0 < j ∧ j ≤ 12 ∧ IsSymmetricPowerFamily₂ j A C ∧ Const C B ∧ ∀ᶠ v in cofinite, (B v).card = 1)
def T3 : Prop :=
  (∀ A : Pl F → Multiset ℂ, IsCuspidalOfRank 2 A → ¬IsDihedral₃ A →
    (∀ A', IsCuspidalOfRank 2 A' → (TensCusp A A' ↔ ¬Twist A A')) ∧
    ∀ A', IsCuspidalOfRank 3 A' → (TensCusp A A' ↔ ¬∃ D, Adj A D ∧ Twist D A')) ∧
  (∀ A A' C : Pl F → Multiset ℂ, Cusp A → Cusp A' → Tens A A' C → ∀ᶠ S : Finset (Pl F) in atTop, ∃ σ L,
    IsRankinSelbergLFunction σ S C C L ∧ (Cusp C ↔ Pole L 1 ∧ ∀ x : ℝ, 1 < x → 0 ≤ meromorphicOrderAt L x)) ∧
  ∀ (n n' : ℕ) (A A' : Pl F → Multiset ℂ), IsCuspidalOfRank n A → IsCuspidalOfRank n' A' → n ≤ 6 → n' ≤ 6 →
    (TensCusp A A' ↔ ¬∃ D D' B, Adj A D ∧ Adj A' D' ∧ Const D B ∧ Const D' B)
def T4a : Prop := IsAbelianGalois F K → ∀ A : Pl F → Multiset ℂ, Cusp A →
  ((∃ B : Pl K → Multiset ℂ, IsBaseChangeFamily₂ A B ∧ Cusp B) ↔
    ∀ χ, IsCuspidalOfRank 1 χ → ¬Triv χ → (∃ ψ : Pl K → Multiset ℂ, IsBaseChangeFamily₂ χ ψ ∧ Triv ψ) → ¬Tens A χ A)
def T4b : Prop := IsGalois F K → ∀ B : Pl K → Multiset ℂ, Cusp B →
  ((∃ A : Pl F → Multiset ℂ, IsAutomorphicInduction₃ B A ∧ Cusp A) ↔ ∀ σ : K ≃ₐ[F] K, σ ≠ 1 → ¬Fixed σ B)
def T4c : Prop := ∀ A : Pl F → Multiset ℂ, Cusp A →
  (SelfTw A ↔ ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E), IsGalois F E ∧
    (Module.finrank F E).Prime ∧ ∃ B : Pl E → Multiset ℂ, Cusp B ∧ IsAutomorphicInduction₃ B A)
end clauses
def Thm : Prop := ∀ (F : Type) [Field F] [NumberField F], T1 F ∧ (SolubleTowers.Admissible F → T2 F ∧ T3 F ∧ T4c F ∧
  ∀ (K : Type) [Field K] [NumberField K] [Algebra F K], SolubleTowers.Admissible K → T4a F K ∧ T4b F K)
end SatakeCuspidality
