import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.MovingPart
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace MovingConstantSums
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {Ω F' K L : Type} [Field Ω] [Field F'] [Field K] [Field L] [Algebra Ω K] [Algebra Ω F'] [Algebra K L] [Algebra F' L]
theorem cm_iff_comap (U : ValuationSubring K) (R : HPlace K L) (τ : F' →ₐ[Ω] K) (hR : ∀ z, Val R (algebraMap F' L z) (τ z))
    (P : HPlace Ω F') : IsCompositePlace U R P ↔ U.comap τ.toRingHom = P.1 := by
  constructor
  · intro h; ext z
    rw [ValuationSubring.mem_comap, h z]
    constructor
    · intro hz; exact ⟨_, hz, hR z⟩
    · rintro ⟨a, haU, ha⟩; show τ z ∈ U; rw [CompositePlace.val_uniq R.1 R.2.1 (hR z) ha]; exact haU
  · intro h z
    rw [← h, ValuationSubring.mem_comap]
    constructor
    · intro hz; exact ⟨_, hz, hR z⟩
    · rintro ⟨a, haU, ha⟩; show τ z ∈ U; rw [CompositePlace.val_uniq R.1 R.2.1 (hR z) ha]; exact haU
theorem moving_sum (De : HDiv K L) (pt : (F' →ₐ[Ω] K) → HPlace K L) (Emb : Finset (F' →ₐ[Ω] K))
    (hpt : ∀ τ z, Val (pt τ) (algebraMap F' L z) (τ z)) (memEmb : ∀ τ, τ ∈ Emb ↔ De (pt τ) ≠ 0)
    (hcov : ∀ R ∈ De.support, R.1.comap (algebraMap F' L) = ⊤ → ∃ τ ∈ Emb, pt τ = R) (U : ValuationSubring K) (P : HPlace Ω F') :
    ∑ R ∈ (De.support.filter (fun R => IsCompositePlace U R P)).filter (fun R => R.1.comap (algebraMap F' L) = ⊤), De R =
      ∑ τ ∈ Emb, if U.comap τ.toRingHom = P.1 then De (pt τ) else 0 := by
  rw [← Finset.sum_filter]
  choose τR hτR using hcov
  have m1 : ∀ {R}, R ∈ (De.support.filter (fun R => IsCompositePlace U R P)).filter (fun R => R.1.comap (algebraMap F' L) = ⊤) →
      R ∈ De.support := fun h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).1
  have m2 : ∀ {R}, R ∈ (De.support.filter (fun R => IsCompositePlace U R P)).filter (fun R => R.1.comap (algebraMap F' L) = ⊤) →
      R.1.comap (algebraMap F' L) = ⊤ := fun h => (Finset.mem_filter.1 h).2
  have m3 : ∀ {R}, R ∈ (De.support.filter (fun R => IsCompositePlace U R P)).filter (fun R => R.1.comap (algebraMap F' L) = ⊤) →
      IsCompositePlace U R P := fun h => (Finset.mem_filter.1 (Finset.mem_filter.1 h).1).2
  refine Finset.sum_bij (fun R hR => τR R (m1 hR) (m2 hR)) (fun R hR => ?_) (fun R hR R' hR' h => ?_) (fun τ hτ => ?_)
    (fun R hR => ?_)
  · obtain ⟨hτE, hpτ⟩ := hτR R (m1 hR) (m2 hR)
    refine Finset.mem_filter.2 ⟨hτE, ?_⟩
    have := hpt (τR R (m1 hR) (m2 hR)); rw [hpτ] at this
    exact (cm_iff_comap U R _ this P).1 (m3 hR)
  · rw [← (hτR R (m1 hR) (m2 hR)).2, ← (hτR R' (m1 hR') (m2 hR')).2]
    exact congrArg pt h
  · obtain ⟨hτE, hτP⟩ := Finset.mem_filter.1 hτ
    have hsupp : pt τ ∈ De.support := Finsupp.mem_support_iff.2 ((memEmb τ).1 hτE)
    have hmv : (pt τ).1.comap (algebraMap F' L) = ⊤ := by
      ext z; simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
      exact PlaceEmbeddingMoving.mem_of_val (hpt τ z)
    refine ⟨pt τ, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hsupp, (cm_iff_comap U _ τ (hpt τ) P).2 hτP⟩, hmv⟩, ?_⟩
    obtain ⟨-, hpτ⟩ := hτR (pt τ) hsupp hmv
    ext z
    have h1 := hpt (τR (pt τ) hsupp hmv) z; rw [hpτ] at h1
    exact CompositePlace.val_uniq (pt τ).1 (pt τ).2.1 h1 (hpt τ z)
  · rw [(hτR R (m1 hR) (m2 hR)).2]
end MovingConstantSums

namespace MovingConstantSums
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {Ω F' K L : Type} [Field Ω] [Field F'] [Field K] [Field L] [Algebra Ω K] [Algebra Ω F'] [Algebra K L] [Algebra F' L]
theorem const_sum [IsAlgClosed Ω] [IsAlgClosed K] (hF' : IsFunField Ω F') (hL : IsFunField K L)
    (hc : ∀ c, algebraMap F' L (algebraMap Ω F' c) = algebraMap K L (algebraMap Ω K c)) (U : ValuationSubring K)
    (hUΩ : ∀ c : Ω, algebraMap Ω K c ∈ U) (hres : ∀ a ∈ U, ∃ c : Ω, U.valuation (a - algebraMap Ω K c) < 1) (De : HDiv K L)
    (P0 : ∀ R : HPlace K L, ¬ R.1.comap (algebraMap F' L) = ⊤ → HPlace Ω F')
    (hP0 : ∀ R h, R.1.comap (algebraMap F' L) = (P0 R h).1) (P : HPlace Ω F') :
    ∑ R ∈ (De.support.filter (fun R => IsCompositePlace U R P)).filter (fun R => ¬ R.1.comap (algebraMap F' L) = ⊤), De R =
      ∑ R ∈ (De.support.filter (fun R => ¬ R.1.comap (algebraMap F' L) = ⊤)).attach,
        De R.1 * (Finsupp.single (P0 R.1 (Finset.mem_filter.1 R.2).2) (1 : ℤ)) P := by
  have key : ∀ R (h : ¬ R.1.comap (algebraMap F' L) = ⊤), (IsCompositePlace U R P ↔ P0 R h = P) := by
    intro R h
    have hcm := EvaluationHomComap.const_cm hc hF' R (P0 R h) (hP0 R h) U hUΩ
    constructor
    · intro hP; exact ((CompositePlace.existsUnique_isCompositePlace hL hF' hc U hUΩ hres R).unique hcm hP)
    · rintro rfl; exact hcm
  rw [Finset.sum_congr rfl (g := fun R : (De.support.filter (fun R => ¬ R.1.comap (algebraMap F' L) = ⊤)) =>
      (fun R => if IsCompositePlace U R P then De R else 0) R.1) (fun R _ => by
    simp only [Finsupp.single_apply]
    by_cases hP : P0 R.1 (Finset.mem_filter.1 R.2).2 = P
    · rw [if_pos hP, if_pos ((key _ _).2 hP), mul_one]
    · rw [if_neg hP, if_neg (fun h => hP ((key _ _).1 h)), mul_zero])]
  refine Eq.trans ?_ (Finset.sum_attach _ (fun R => if IsCompositePlace U R P then De R else 0)).symm
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter]
  congr 1
  ext R; simp only [Finset.mem_filter]; tauto
end MovingConstantSums
end PadicSections.G.LocalCurveModels
