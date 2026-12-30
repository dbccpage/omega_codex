import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Boundedness.Contraction
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Boundedness.Main
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Chains.HomologicalDimension
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Control.Main
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.BoundFromFiniteSubgroups
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch

def Uniform (P : ∀ (p : ℕ) [Fact p.Prime] (K R W : Type) [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W],
    Side p K → Set (Pl K) → ℕ → Prop) : Prop :=
  ∀ s D : ℕ, ∃ B, ∀ (p : ℕ) [Fact p.Prime] (K R W : Type) [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
    (X : Side p K) S, IsLev p S → IsNilpotent (p : R) → S.ncard ≤ s → deg K ≤ D → P p K R W X S B

def ExactAbove (M : Type) [AddCommGroup M] [DifferentialGrading M] (B : ℕ) : Prop := ∀ n > (B : ℤ), ExactAt M n

section
variable (p : ℕ) {N : ℕ} {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (S T : Set (Pl K))

variable (W) in
def TorFree (δ : Fin N → (Af K)ˣ →* Rˣ) : Prop := ∀ Δ : Subgroup (Fin N → (Af K)ˣ), Finite Δ → IsPGroup p Δ → (∀ t ∈ Δ, (∀ i, part T (t i) = 1) → t = 1) →
  ∀ ρ : Representation ℤ Δ W, (∀ t w, ρ t w = (∏ i, δ i (part S (t.1 i)) : R) • w) → Vanishes ρ 0

def GrpFree (𝒮 : Submodule R (GA K N → W)) : Prop := ∀ Δ : Subgroup (GA K N), Finite Δ → IsPGroup p Δ → (∀ x ∈ Δ, part T x = 1 → x = 1) →
  ∀ ρ : Representation ℤ Δ 𝒮, (∀ x f a, (ρ x f).1 (x * a) = f.1 a) → Vanishes ρ 0

end

theorem bounded_of_finite (N e : ℕ) : Uniform fun p _ K R W _ _ _ _ _ _ X S B => ∀ U (π : Submodule R (GA K N → W)) A, IsLevelSubgroup p U → X.IsSupp S A →
    (∀ Δ : Subgroup (GeneralLinearOver K N), Finite Δ → IsPGroup p Δ → ExactAbove ((X.sys (coef S U π) A).res Δ.subtype).Ch e) →
    ExactAbove (X.sys (coef S U π) A).Ch B := OfFin.exists_bound N e

theorem bounded_smooth (N : ℕ) : Uniform fun p _ K R W _ _ _ _ _ _ X S B => ∀ U (π : Submodule R (GA K N → W)) v, IsLevelSubgroup p U → GrpFree p {v} (coef S U π) →
    ∀ A, A = ∅ ∨ A = .univ → ExactAbove (X.sys (coef S U π) A).Ch B := fun s D =>
  (bounded_of_finite N (N + 1) s D).imp fun _ H p _ K R W _ _ _ _ _ _ X S lev nil hs hD U π _ hU free A hA =>
    H p K R W X S lev nil hs hD U π A hU (by obtain rfl | rfl := hA <;> exact fun _ m _ _ => m) fun Δ _ pg _ lt => Bd.exact_smooth X X.valid_sys free hA Δ pg lt

theorem bounded (N : ℕ) : Uniform fun p _ K R W _ _ _ _ _ _ X S B => ∀ δ : Fin N → (Af K)ˣ →* Rˣ, IsChar p S δ → ∀ v ∈ S, TorFree p W S {v} δ →
    ∀ A, X.IsSupp S A → ExactAbove (X.ord S δ A W).Ch B := fun s D =>
  (bounded_of_finite N (N + 1) s D).imp fun _ H p _ K R W _ _ _ _ _ _ X S lev nil hs hD _ hδ _ hv free A hA =>
    H p K R W X S lev nil hs hD _ _ A isLv_congruence_group hA fun Δ _ pg _ lt => Bd.exact_ord X hδ hv free hA Δ pg lt

theorem bounded_htpy (N : ℕ) : Uniform fun p _ K R _ _ _ _ _ _ _ X S B => ∀ δ : Fin N → (Af K)ˣ →* Rˣ, IsChar p S δ → ∀ v ∈ S,
    ∀ (R₀ : Type) [CommRing R₀] [IsArtinianRing R₀] [Algebra R₀ R] [Module.Free R₀ R],
    (∀ (M : Type) [AddCommGroup M] [Module R₀ M], TorFree p (R ⊗[R₀] M) S {v} δ) → ∀ A, X.IsSupp S A →
    ∃ h : (X.ord S δ A R).Ch →+ (X.ord S δ A R).Ch, Deg 1 h ∧ (∀ (r : R₀) x, h (algebraMap R₀ R r • x) = algebraMap R₀ R r • h x) ∧
      ∀ n > (B : ℤ), ∀ x ∈ DifferentialGrading.X n, x = d (h x) + h (d x) := fun s D =>
  (bounded N s D).imp fun _ H p _ K R _ _ _ _ _ _ _ X S lev nil hs hD δ hδ v hv _ _ _ _ _ free A hA =>
    Bd.htpy_of_exact X hδ hA (H p K R _ X S lev nil hs hD δ hδ v hv (free _) A hA)

theorem control (n : ℕ) : Uniform fun p _ K R W _ _ _ _ _ _ X S B => ∀ δ : Fin n → (Af K)ˣ →* Rˣ, IsChar p S δ → TorFree p W S X.P δ →
    ∀ 𝓘 b, n ≠ 0 → IsProper n 𝓘 → ExactAbove (X.high S (X.principalSeriesAt W S δ) 1 𝓘 {b}).Ch B := fun s D =>
  (bounded_of_finite (n + 1) (2 * n + 4) s D).imp fun _ H p _ K R W _ _ _ _ _ _ X S lev nil hs hD _ hδ free _ _ pos pr =>
    H p K R W X S lev nil hs hD _ _ _ isLv_congruence_group (X.isSupp_allow lev) fun _ _ pg _ lt => OrdinaryControl.exactAt_high_flagged_res lev pos pr pg (by omega) hδ free

theorem control_smooth (n : ℕ) : Uniform fun p _ K R W _ _ _ _ _ _ X S B => ∀ π : Submodule R (GA K n → W), GrpFree p X.P (coef S (cong p K n) π) →
    ∀ 𝓘 b, n ≠ 0 → IsProper n 𝓘 → 𝓘.all = ∅ → ExactAbove (X.high S π 1 𝓘 {b}).Ch B := fun s D =>
  (bounded_of_finite (n + 1) (2 * n + 4) s D).imp fun _ H p _ K R W _ _ _ _ _ _ X S lev nil hs hD _ free _ _ pos pr all =>
    H p K R W X S lev nil hs hD _ _ _ isLv_congruence_group (X.isSupp_allow lev) fun _ _ pg _ lt => OrdinaryControl.exact_smooth lev pos pr pg (by omega) nil all free

end ArtinAllFields.Cx
