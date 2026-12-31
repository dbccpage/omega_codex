import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.LayerReduction

noncomputable section

namespace PadicSections.G

open B

def AutRestrictsToLayer : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsAlgClosed A → Algebra.IsAlgebraic L A → B.IsFunField k L →
  ∀ (p l : ℕ), p.Prime → CharP k p → l.Prime → l ≠ p → UltralimitFunctionField.PicAll →
  ∀ (S : Set (HPlace k L)), twHypS (k := k) (L := L) S →
  ∀ σ : twT k L A l S ≃+* twT k L A l S,
    (∀ c : k, σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c)) →
    (∀ x : L, ∃ y : L, σ (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, σ.symm (algebraMap L _ x) = algebraMap L _ y) →
    (∀ (δ : towerGaloisGroup₂ k L A l S) (a : twT k L A l S), σ (δ a) = δ (σ a)) →
  ∀ N : IntermediateField L A, GenRigLayer l S N →
    (∀ a : twT k L A l S, ((a : A) ∈ N ↔ ((σ a : twT k L A l S) : A) ∈ N)) →
    letI := GenRigAlg k L A N
    ∃ s : ConstantPreservingAut₃ k N,
      (∀ (a : twT k L A l S) (ha : (a : A) ∈ N),
        ((s.σ ⟨(a : A), ha⟩ : N) : A) = ((σ a : twT k L A l S) : A)) ∧
      (∀ c : k, s.σ (algebraMap k N c) = algebraMap k N c)

def DivisibleDivisorHasRootInTower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsAlgClosed A → Algebra.IsAlgebraic L A → B.IsFunField k L →
  ∀ l : ℕ, l.Prime → (l : k) ≠ 0 → ∀ (S : Set (HPlace k L)) (N : IntermediateField L A),
    GenRigLayer l S N →
    letI := GenRigAlg k L A N
    ∀ (n : ℕ) (f : N) (D : HDiv k N), f ≠ 0 → IsDivOf k N f ((l ^ n) • D) →
      ∃ y : twT k L A l S, (y : A) ^ (l ^ n) = (f : A)

def RootQuotientMemLayer : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsAlgClosed A → Algebra.IsAlgebraic L A → B.IsFunField k L →
  ∀ (p l : ℕ), p.Prime → CharP k p → l.Prime → l ≠ p → UltralimitFunctionField.PicAll →
  ∀ (S : Set (HPlace k L)), twHypS (k := k) (L := L) S →
  ∀ σ : twT k L A l S ≃+* twT k L A l S,
    (∀ c : k, σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c)) →
    (∀ x : L, ∃ y : L, σ (algebraMap L _ x) = algebraMap L _ y) →
    (∀ x : L, ∃ y : L, σ.symm (algebraMap L _ x) = algebraMap L _ y) →
    (∀ (δ : towerGaloisGroup₂ k L A l S) (a : twT k L A l S), σ (δ a) = δ (σ a)) →
  ∀ N : IntermediateField L A, GenRigLayer l S N →
    ∀ (n : ℕ) (y : twT k L A l S), y ≠ 0 → ((y ^ (l ^ n) : twT k L A l S) : A) ∈ N →
      ((σ y / y : twT k L A l S) : A) ∈ N

def DivisorOfCocycleFactor : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (s : ConstantPreservingAut₃ K F) (m : ℕ), m ≠ 0 →
  ∀ (f h : F) (D : HDiv K F), f ≠ 0 → IsDivOf K F f (m • D) → s.σ f = h ^ m * f →
    IsDivOf K F h (HDiv.push s D - D)

theorem kummerLayerAutTrivialOnTorsion_of_steps (hRes : AutRestrictsToLayer) (hRoot : DivisibleDivisorHasRootInTower) (hQ : RootQuotientMemLayer)
    (hDiv : DivisorOfCocycleFactor) : KummerLayerAutTrivialOnTorsion := by
  intro k L A _ _ _ _ _ hk hA halg hL p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 N hN hg hkeep
  letI := GenRigAlg k L A N
  obtain ⟨s, hs1, hs2⟩ := hRes k L A hk hA halg hL p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 N hN hkeep
  refine ⟨s, hs1, hs2, ?_⟩
  intro n D _ hD
  obtain ⟨f, hf, hfD⟩ := hD
  have hl0 : (l : k) ≠ 0 := by
    intro h0
    have := (CharP.cast_eq_zero_iff k p l).1 h0
    exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 this).symm
  obtain ⟨y, hy⟩ := hRoot k L A hk hA halg hL l hl hl0 S N hN n f D hf hfD
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hf
    apply Subtype.ext
    rw [← hy]
    simp [hl.pos.ne']
  have hyN : ((y ^ (l ^ n) : twT k L A l S) : A) ∈ N := by
    rw [IntermediateField.coe_pow, hy]; exact f.2
  have hq := hQ k L A hk hA halg hL p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 N hN n y hy0 hyN
  set h : N := ⟨_, hq⟩
  have hmul : s.σ f = h ^ (l ^ n) * f := by
    apply Subtype.ext
    have e1 := hs1 (y ^ (l ^ n)) hyN
    have e2 : (⟨((y ^ (l ^ n) : twT k L A l S) : A), hyN⟩ : N) = f := by
      apply Subtype.ext; rw [IntermediateField.coe_pow, hy]
    rw [e2] at e1
    rw [e1, IntermediateField.coe_mul, IntermediateField.coe_pow]
    change _ = ((σ y / y : twT k L A l S) : A) ^ (l ^ n) * (f : A)
    rw [← hy, ← IntermediateField.coe_pow, ← IntermediateField.coe_pow, ← IntermediateField.coe_mul,
      map_pow, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hy0)]
  have hdiv := hDiv k N s (l ^ n) (pow_ne_zero _ hl.pos.ne') f h D hf hfD hmul
  have hh0 : h ≠ 0 := by
    rintro h0
    rw [h0, zero_pow (pow_ne_zero _ hl.pos.ne'), zero_mul] at hmul
    exact hf (s.σ.injective (by rw [hmul, map_zero]))
  exact ⟨h, hh0, hdiv⟩

end PadicSections.G
