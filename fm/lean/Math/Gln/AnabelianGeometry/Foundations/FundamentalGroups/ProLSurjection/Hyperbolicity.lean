import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLine.Main
import Gln.AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.GaussRingReduction

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace HR

open B Polynomial IsDedekindDomain RatFuncValuations RatFuncFinitePlaces RatFuncGenusZero RatFuncLinearPrimes

variable {k : Type} [Field k]

theorem projLinePlace_valuation_lt_one_iff (o : Option (HeightOneSpectrum k[X])) (x : RatFunc k) :
    (pl o).1.valuation x < 1 ↔ wv o x < 1 :=
  (pl_valuation_isEquiv_wv o).lt_one_iff_lt_one

theorem one_lt_projLinePlace_valuation_iff (o : Option (HeightOneSpectrum k[X])) (x : RatFunc k) :
    1 < (pl o).1.valuation x ↔ 1 < wv o x :=
  (pl_valuation_isEquiv_wv o).one_lt_iff_one_lt

def pointToPlace : Option k → Option (HeightOneSpectrum k[X])
  | some c => some (ue c)
  | none => none

theorem overPt_iff_eq_pointToPlace (x : Option k) (o : Option (HeightOneSpectrum k[X])) :
    OverPt x (pl o) ↔ o = pointToPlace x := by
  cases x with
  | some c =>
    show (pl o).1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1 ↔ _
    rw [projLinePlace_valuation_lt_one_iff, RatFunc.algebraMap_eq_C]
    cases o with
    | none =>
      simp only [pointToPlace, reduceCtorEq, iff_false, not_lt]
      rw [wv_none_X_sub_C]
      exact le_of_lt (by decide)
    | some u =>
      simp only [pointToPlace, Option.some.injEq]
      constructor
      · intro h; exact (wv_some_X_sub_C_ne_one_iff u c).1 (ne_of_lt h)
      · rintro rfl; rw [wv_ue_X_sub_C_self]; exact e1_lt
  | none =>
    show 1 < (pl o).1.valuation RatFunc.X ↔ _
    rw [one_lt_projLinePlace_valuation_iff]
    cases o with
    | none =>
      simp only [pointToPlace, iff_true]
      have := wv_none_X_sub_C (k := k) 0
      simp only [map_zero, sub_zero] at this
      rw [this]; decide
    | some u =>
      simp only [pointToPlace, reduceCtorEq, iff_false, not_lt]
      have : (RatFunc.X : RatFunc k) = algebraMap k[X] (RatFunc k) X := RatFunc.algebraMap_X.symm
      rw [this]
      exact wv_some_polynomial_le_one u X

theorem pointToPlace_inj : Function.Injective (pointToPlace (k := k)) := by
  intro x y h
  cases x with
  | none => cases y with
    | none => rfl
    | some _ => exact absurd h (by simp [pointToPlace])
  | some c => cases y with
    | none => exact absurd h (by simp [pointToPlace])
    | some c' =>
      simp only [pointToPlace, Option.some.injEq] at h
      have hmem : (X - C c : k[X]) ∈ (ue c').asIdeal := by
        rw [← h]; exact Ideal.subset_span (Set.mem_singleton _)
      have hd : (X - C c' : k[X]) ∣ X - C c := Ideal.mem_span_singleton.mp hmem
      rw [dvd_iff_isRoot] at hd
      simp [sub_eq_zero] at hd
      rw [hd]

theorem pointToPlace_mem_cusps {n : ℕ} (a : Fin n → Option k) (i : Fin n) :
    pl (pointToPlace (a i)) ∈ ptS a :=
  ⟨i, (overPt_iff_eq_pointToPlace (a i) _).2 rfl⟩

theorem finite_cuspPlaces {n : ℕ} (a : Fin n → Option k) : (ptS a).Finite := by
  refine (Set.finite_range (fun i => pl (pointToPlace (a i)))).subset ?_
  rintro V ⟨i, hi⟩
  obtain ⟨o, rfl⟩ := pl_surjective₃ V
  exact ⟨i, by rw [(overPt_iff_eq_pointToPlace (a i) o).1 hi]⟩

theorem towerHypothesis_cuspPlaces_of_ptNorm {n : ℕ} (hn : 3 ≤ n) (a : Fin n → Option k) (ha : PtNorm a) :
    twHypS (ptS a) := by
  have hfin := finite_cuspPlaces a
  refine ⟨hfin, fun g hg => ?_⟩
  have hg0 : g = 0 := K.GaussRingReduction₂.genus_unique hg RatFuncGenusZero.isGenus
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have hne : ∀ i j : Fin n, i ≠ j → pl (pointToPlace (a i)) ≠ pl (pointToPlace (a j)) := by
    intro i j hij h
    exact hij (ha.1 (pointToPlace_inj (projectiveLinePlace_inj h)))
  have h3 : ({pl (pointToPlace (a i0)), pl (pointToPlace (a i1)), pl (pointToPlace (a i2))} :
      Set (HPlace k (RatFunc k))).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨_, _, _, hne i0 i1 (by simp [i0, i1, Fin.ext_iff]),
      hne i0 i2 (by simp [i0, i2, Fin.ext_iff]), hne i1 i2 (by simp [i1, i2, Fin.ext_iff]), rfl⟩
  have hsub : ({pl (pointToPlace (a i0)), pl (pointToPlace (a i1)), pl (pointToPlace (a i2))} :
      Set (HPlace k (RatFunc k))) ⊆ ptS a := by
    intro V hV
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hV
    rcases hV with rfl | rfl | rfl <;> exact pointToPlace_mem_cusps a _
  have hle := Set.ncard_le_ncard hsub hfin
  rw [h3] at hle
  rw [hg0]
  have : (3 : ℤ) ≤ ((ptS a).ncard : ℤ) := by exact_mod_cast hle
  omega

end HR
end G
end PadicSections
