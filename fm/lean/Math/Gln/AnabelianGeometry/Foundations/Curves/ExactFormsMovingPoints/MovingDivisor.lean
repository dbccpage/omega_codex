import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.LocalLemmas
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.LocalCoefficients

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O PadicSections.Z

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem movingPointsDivisor_apply_self {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ}
    (zP : Fin N → HPlace k K₁ → HPlace k F) (rr : Fin N → ℕ) (P : HPlace k K₁)
    (hinj : Function.Injective (fun j => zP j P)) (j : Fin N) :
    MovingPointsDivisor zP rr P (zP j P) = rr j := by
  unfold MovingPointsDivisor
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have : zP b P ≠ zP j P := fun h => hb (hinj h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem movingPointsDivisor_apply_of_ne {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ}
    (zP : Fin N → HPlace k K₁ → HPlace k F) (rr : Fin N → ℕ) (P : HPlace k K₁)
    (V : HPlace k F) (hV : ∀ j, zP j P ≠ V) : MovingPointsDivisor zP rr P V = 0 := by
  unfold MovingPointsDivisor
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp [hV j]

theorem movingPointsDivisor_nonneg {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ}
    (zP : Fin N → HPlace k K₁ → HPlace k F) (rr : Fin N → ℕ) (P : HPlace k K₁) :
    0 ≤ MovingPointsDivisor zP rr P := by
  intro V
  unfold MovingPointsDivisor
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun j _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul]
  refine mul_nonneg (by positivity) ?_
  classical
  rw [Finsupp.single_apply]
  split_ifs <;> norm_num

theorem differential_sub_algebraMap (t : F) (c : k) : dd (k := k) (t - algebraMap k F c) = dd (k := k) t := by
  simp [dd]

theorem formIn_movingPointsDivisor (hDI : DerivIntegralOfIntegralOn k F) (hDt : DUniformizerNeZeroOn k F)
    {K₁ : Type} [Field K₁] [Algebra k K₁] {N : ℕ}
    (zP : Fin N → HPlace k K₁ → HPlace k F) (G : HDiv k F) (rr : Fin N → ℕ) (t : F)
    (P : HPlace k K₁) (hinj : Function.Injective (fun j => zP j P)) (hG : ∀ j, G (zP j P) = 0)
    (cs : Fin N → k) (hu : ∀ j, IsUnif (zP j P) (t - algebraMap k F (cs j)))
    (hdt : dd (k := k) t ≠ 0) (η : KaehlerDifferential k F) (hη : FormIn (-G) η)
    (h : F) (hh : η = h • dd (k := k) t) :
    FormIn (-(G + MovingPointsDivisor zP rr P)) η ↔
      ∀ j, (zP j P).1.valuation h ≤ (zP j P).1.valuation (t - algebraMap k F (cs j)) ^ (rr j) := by
  constructor
  · intro hF j
    obtain ⟨h', e', hv⟩ := hF (zP j P) _ (hu j)
    rw [differential_sub_algebraMap] at e'
    have := BOrdRegOutA_coef hdt hh e'
    subst this
    have ex : -((-(G + MovingPointsDivisor zP rr P)) (zP j P)) = ((rr j : ℕ) : ℤ) := by
      simp [hG j, movingPointsDivisor_apply_self zP rr P hinj j]
    rw [ex, zpow_natCast] at hv
    exact hv
  · intro hj V u hu'
    by_cases hV : ∃ j, zP j P = V
    · obtain ⟨j, rfl⟩ := hV
      obtain ⟨c'', hc, hcv⟩ := BOrdRegOutA_chg hDI hDt (hu j) hu'
      refine ⟨h * c'', ?_, ?_⟩
      · rw [hh, ← differential_sub_algebraMap t (cs j), hc, mul_smul]
      · have ex : -((-(G + MovingPointsDivisor zP rr P)) (zP j P)) = ((rr j : ℕ) : ℤ) := by
          simp [hG j, movingPointsDivisor_apply_self zP rr P hinj j]
        rw [ex, zpow_natCast, map_mul, hcv, mul_one, ← valuation_eq_of_isUnif₇ (hu j) hu']
        exact hj j
    · push Not at hV
      obtain ⟨h1, e1, hv1⟩ := hη V u hu'
      refine ⟨h1, e1, ?_⟩
      have ex : -((-(G + MovingPointsDivisor zP rr P)) V) = -((-G) V) := by
        simp [Finsupp.neg_apply, movingPointsDivisor_apply_of_ne zP rr P V hV]
      rw [ex]; exact hv1

theorem valuation_sum_le_pow_iff_jets_eq_zero {V : HPlace k F} {u : F} (hu : IsUnif V u) {R n : ℕ}
    (J : Fin R → (F →ₗ[k] F))
    (hJ : ∀ g : F, g ∈ V.1 → (∀ i, J i g ∈ V.1) ∧ ∃ a : Fin R → k,
        (∀ i, V.1.valuation (J i g - algebraMap k F (a i)) < 1) ∧
        V.1.valuation (g - ∑ i, algebraMap k F (a i) * u ^ (i : ℕ)) ≤ V.1.valuation u ^ R)
    (hm : Fin n → F) (hmV : ∀ m, hm m ∈ V.1) (A : Fin R → Fin n → k)
    (hA : ∀ i m, V.1.valuation (J i (hm m) - algebraMap k F (A i m)) < 1) (x : Fin n → k) :
    V.1.valuation (∑ m, algebraMap k F (x m) * hm m) ≤ V.1.valuation u ^ R ↔
      ∀ i, ∑ m, A i m * x m = 0 := by
  set g : F := ∑ m, algebraMap k F (x m) * hm m with hgdef
  have hg : g ∈ V.1 := V.1.sum_mem fun m _ => V.1.mul_mem _ _ (V.2.1 _) (hmV m)
  obtain ⟨-, a, ha1, ha2⟩ := hJ g hg
  have key : ∀ i, a i = ∑ m, A i m * x m := by
    intro i
    have e1 : J i g - algebraMap k F (∑ m, A i m * x m) =
        ∑ m, algebraMap k F (x m) * (J i (hm m) - algebraMap k F (A i m)) := by
      rw [hgdef, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Algebra.smul_def, map_smul, Algebra.smul_def, map_mul]; ring
    have e2 : V.1.valuation (J i g - algebraMap k F (∑ m, A i m * x m)) < 1 := by
      rw [e1]
      refine Valuation.map_sum_lt _ one_ne_zero fun m _ => ?_
      rw [map_mul]
      calc V.1.valuation (algebraMap k F (x m)) * V.1.valuation (J i (hm m) - algebraMap k F (A i m))
          ≤ 1 * V.1.valuation (J i (hm m) - algebraMap k F (A i m)) := by
            gcongr; exact (V.1.valuation_le_one_iff _).2 (V.2.1 _)
        _ < 1 := by rw [one_mul]; exact hA i m
    have e3 : V.1.valuation (algebraMap k F (a i - ∑ m, A i m * x m)) < 1 := by
      have : algebraMap k F (a i - ∑ m, A i m * x m) =
          (J i g - algebraMap k F (∑ m, A i m * x m)) - (J i g - algebraMap k F (a i)) := by
        rw [map_sub]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt e2 (ha1 i))
    exact sub_eq_zero.1 ((valuation_algebraMap_lt_one_iff₃ V _).1 e3)
  constructor
  · intro hv i
    have hs : V.1.valuation (∑ i, algebraMap k F (a i) * u ^ (i : ℕ)) ≤ V.1.valuation u ^ R := by
      have : (∑ i, algebraMap k F (a i) * u ^ (i : ℕ)) = g - (g - ∑ i, algebraMap k F (a i) * u ^ (i : ℕ)) := by ring
      rw [this]
      exact (Valuation.map_sub _ _ _).trans (max_le hv ha2)
    rw [← key]
    exact coeff_eq_zero_of_valuation_sum_le_pow V hu R a hs i
  · intro h0
    have : ∀ i, a i = 0 := fun i => (key i).trans (h0 i)
    simpa [this] using ha2

end G
end PadicSections
