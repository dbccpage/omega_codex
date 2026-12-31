import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeFiltration.Exhaustive
import Gln.AnabelianGeometry.Foundations.Algebra.MultiplicativeFiltration.LiftedCoefficients

noncomputable section

namespace PadicSections
namespace G
namespace FiltrationMulBound

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel PadicSections.G.FiltrationMulBasic PadicSections.G.FiltrationCoeffLift

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ)
  (Fs : Finset k) (Fb : Polynomial (Polynomial k))

theorem finite_bound {R : Type} [CommRing R] {Y : Finset R} (g : ℕ → A0 R Y) (d : ℕ) :
    ∃ N, ∀ i < d, g i ∈ PoleOrderFiltrationStep R Y N := by
  induction d with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ d ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨N', hN'⟩ := exists_mem_filtration_FN (g d)
    refine ⟨N + N', fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact fn_mono' (Nat.le_add_right N N') (hN i h)
    · subst h; exact fn_mono' (Nat.le_add_left N' N) hN'

theorem of_mul_thk_pow_mem_Fm {m : ℕ} {c : A0k om q κ Fs} (hc : c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) m) {l : ℕ}
    (hl : l < Fb.natDegree) :
    AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) c * levelAdjoinedRoot om q κ Fs Fb ^ l ∈ LevelAlgebraFiltration om q κ Fs Fb m :=
  Submodule.subset_span (Set.mem_image2_of_mem hc hl)

theorem Fm_le_Fm_of_le {m n : ℕ} (h : m ≤ n) : LevelAlgebraFiltration om q κ Fs Fb m ≤ LevelAlgebraFiltration om q κ Fs Fb n :=
  Submodule.span_mono (Set.image2_subset (fn_mono' h) subset_rfl)

theorem of_mul_mem_Fm_add {m n : ℕ} {b : A0k om q κ Fs} (hb : b ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) n)
    {a : LevelAdjoinRootRing om q κ Fs Fb} (ha : a ∈ LevelAlgebraFiltration om q κ Fs Fb m) :
    AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) b * a ∈ LevelAlgebraFiltration om q κ Fs Fb (m + n) := by
  have : LevelAlgebraFiltration om q κ Fs Fb m ≤ (LevelAlgebraFiltration om q κ Fs Fb (m + n)).comap
      (LinearMap.mulLeft (WittLevelRing om q κ) (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) b)) := by
    apply Submodule.span_le.2
    rintro _ ⟨c, hc, l, hl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc, ← map_mul]
    exact of_mul_thk_pow_mem_Fm om q κ Fs Fb (by rw [add_comm]; exact fn_mul hb hc) hl
  exact this ha


theorem natDegree_Fk_lt_succ : (LevelPolynomialLift om q κ Fs Fb).natDegree < Fb.natDegree + 1 := by
  refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 (fun n hn => ?_))
  rw [coeff_Fk_eq_algebraMap_liftP, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), liftP_zero', map_zero]

theorem root_pow_d (hF : Fb.Monic) :
    levelAdjoinedRoot om q κ Fs Fb ^ Fb.natDegree = -∑ i ∈ Finset.range Fb.natDegree,
      AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) ((LevelPolynomialLift om q κ Fs Fb).coeff i) * levelAdjoinedRoot om q κ Fs Fb ^ i := by
  have h0 : eval₂ (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)) (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb))
      (LevelPolynomialLift om q κ Fs Fb) = 0 := AdjoinRoot.eval₂_root _
  rw [eval₂_eq_sum_range' _ (natDegree_Fk_lt_succ om q κ Fs Fb), Finset.sum_range_succ, coeff_Fk_eq_algebraMap_liftP,
    hF.coeff_natDegree, liftP_one', map_one, map_one, one_mul] at h0
  unfold levelAdjoinedRoot
  linear_combination h0

theorem thk_mul_mem_Fm_add (hF : Fb.Monic) (c0 : ℕ)
    (hc0 : ∀ i < Fb.natDegree, (LevelPolynomialLift om q κ Fs Fb).coeff i ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) c0)
    {m : ℕ} {a : LevelAdjoinRootRing om q κ Fs Fb} (ha : a ∈ LevelAlgebraFiltration om q κ Fs Fb m) :
    levelAdjoinedRoot om q κ Fs Fb * a ∈ LevelAlgebraFiltration om q κ Fs Fb (m + c0) := by
  have : LevelAlgebraFiltration om q κ Fs Fb m ≤ (LevelAlgebraFiltration om q κ Fs Fb (m + c0)).comap
      (LinearMap.mulLeft (WittLevelRing om q κ) (levelAdjoinedRoot om q κ Fs Fb)) := by
    apply Submodule.span_le.2
    rintro _ ⟨c, hc, l, hl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply, mul_left_comm, ← pow_succ']
    by_cases h : l + 1 < Fb.natDegree
    · exact Fm_le_Fm_of_le om q κ Fs Fb (Nat.le_add_right m c0) (of_mul_thk_pow_mem_Fm om q κ Fs Fb hc h)
    · have hl' : l + 1 = Fb.natDegree := by
        have : l < Fb.natDegree := hl
        omega
      rw [hl', root_pow_d om q κ Fs Fb hF, mul_neg, Finset.mul_sum]
      refine neg_mem (Submodule.sum_mem _ (fun i hi => ?_))
      rw [← mul_assoc, ← map_mul]
      exact of_mul_thk_pow_mem_Fm om q κ Fs Fb (fn_mul hc (hc0 i (Finset.mem_range.1 hi))) (Finset.mem_range.1 hi)
  exact this ha

theorem thk_pow_mul_mem_Fm_add (hF : Fb.Monic) (c0 : ℕ)
    (hc0 : ∀ i < Fb.natDegree, (LevelPolynomialLift om q κ Fs Fb).coeff i ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) c0)
    (j : ℕ) {m : ℕ} {a : LevelAdjoinRootRing om q κ Fs Fb} (ha : a ∈ LevelAlgebraFiltration om q κ Fs Fb m) :
    levelAdjoinedRoot om q κ Fs Fb ^ j * a ∈ LevelAlgebraFiltration om q κ Fs Fb (m + j * c0) := by
  induction j with
  | zero => simpa using ha
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    have := thk_mul_mem_Fm_add om q κ Fs Fb hF c0 hc0 ih
    rwa [add_mul, one_mul, ← add_assoc]

theorem exists_mul_mem_filtration_add (hF : Fb.Monic) (x : LevelAdjoinRootRing om q κ Fs Fb) :
    ∃ c, ∀ m, ∀ a ∈ LevelAlgebraFiltration om q κ Fs Fb m, x * a ∈ LevelAlgebraFiltration om q κ Fs Fb (m + c) := by
  obtain ⟨c0, hc0⟩ := finite_bound (fun i => (LevelPolynomialLift om q κ Fs Fb).coeff i) Fb.natDegree
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨N, hN⟩ := finite_bound (fun i => g.coeff i) (g.natDegree + 1)
  refine ⟨(g.natDegree + 1) * c0 + N, fun m a ha => ?_⟩
  have hx : AdjoinRoot.mk (LevelPolynomialLift om q κ Fs Fb) g = ∑ i ∈ Finset.range (g.natDegree + 1),
      AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (g.coeff i) * levelAdjoinedRoot om q κ Fs Fb ^ i := by
    rw [← AdjoinRoot.aeval_eq, aeval_def, eval₂_eq_sum_range, AdjoinRoot.algebraMap_eq]
    rfl
  rw [hx, Finset.sum_mul]
  refine Submodule.sum_mem _ (fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  rw [mul_assoc]
  have h1 := of_mul_mem_Fm_add om q κ Fs Fb (hN i hi') (thk_pow_mul_mem_Fm_add om q κ Fs Fb hF c0 hc0 i ha)
  refine Fm_le_Fm_of_le om q κ Fs Fb ?_ h1
  have := Nat.mul_le_mul_right c0 (le_of_lt hi')
  omega

end FiltrationMulBound
end G
end PadicSections
