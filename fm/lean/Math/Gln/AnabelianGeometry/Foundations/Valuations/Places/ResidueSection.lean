import Gln.AnabelianGeometry.Foundations.Statements.Places.Basic
import Gln.AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusCorrespondence.ConjugateSecond
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.RootsOfUnityConstant
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusElements.Existence

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots CharacterSumRootsModLevel EulerProductAndPowerSums KummerReductionSourceData

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [hc : CharP (HE.Cl K) p]

omit hc in
theorem valuation_constant₂ (w : ValuationSubring (HE.Cl K)) {c : HE.Cl K} (hcs : c ∈ HE.kSet (K := K) p)
    (h0 : c ≠ 0) : w.valuation c = 1 := by
  obtain ⟨n, hn, h⟩ := hcs
  have h2 : 2 ≤ p ^ n := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hn
  have e : p ^ n = (p ^ n - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hk : c ^ (p ^ n - 1) = 1 := by
    rw [e, pow_succ] at h
    exact mul_right_cancel₀ h0 (h.trans (one_mul c).symm)
  have hm : p ^ n - 1 ≠ 0 := by omega
  have hv : w.valuation c ^ (p ^ n - 1) = 1 := by rw [← map_pow, hk, map_one]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := pow_lt_one₀ zero_le hlt hm
    rw [hv] at this; exact lt_irrefl _ this
  · have := one_lt_pow₀ hgt hm
    rw [hv] at this; exact lt_irrefl _ this

omit hc in
theorem constant_mem_valuationSubring₃ (w : ValuationSubring (HE.Cl K)) {c : HE.Cl K} (hcs : c ∈ HE.kSet (K := K) p) :
    c ∈ w := by
  by_cases h0 : c = 0
  · rw [h0]; exact w.zero_mem
  · exact (w.valuation_le_one_iff c).mp (le_of_eq (valuation_constant₂ w hcs h0))

theorem constant_eq_of_valuation_sub_lt_one₂ (w : ValuationSubring (HE.Cl K)) {c c' : HE.Cl K} (hcs : c ∈ HE.kSet (K := K) p)
    (hcs' : c' ∈ HE.kSet (K := K) p) (hv : w.valuation (c - c') < 1) : c = c' := by
  have hF : c - c' ∈ kF (K := K) p :=
    (kF (K := K) p).sub_mem (Subfield.subset_closure hcs) (Subfield.subset_closure hcs')
  have hS := (FrobeniusOnClosureConstants.mem_constantField_iff hp.out hc).mp hF
  by_contra hne
  have := valuation_constant₂ w hS (sub_ne_zero.mpr hne)
  rw [this] at hv; exact lt_irrefl _ hv

omit hp hc in
theorem valuation_sub_lt_one₂ (w : ValuationSubring (HE.Cl K)) {a b : HE.Cl K} (ha : w.valuation a < 1)
    (hb : w.valuation b < 1) : w.valuation (a - b) < 1 := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ ha (by rwa [Valuation.map_neg])

omit hp hc in
theorem valuation_mul_lt_one_of_mem (w : ValuationSubring (HE.Cl K)) {a b : HE.Cl K} (ha : a ∈ w)
    (hb : w.valuation b < 1) : w.valuation (a * b) < 1 := by
  rw [map_mul]
  calc w.valuation a * w.valuation b ≤ 1 * w.valuation b :=
        mul_le_mul' ((w.valuation_le_one_iff a).mpr ha) (le_refl _)
    _ = w.valuation b := one_mul _
    _ < 1 := hb

theorem exists_residue_section_onto_constants (w : ValuationSubring (HE.Cl K))
    (hres : ∀ x ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1) :
    ∃! rs : w →+* kF (K := K) p, ∀ x : w, w.valuation ((x : HE.Cl K) - (rs x : HE.Cl K)) < 1 := by
  classical
  let f : w → HE.Cl K := fun x => Classical.choose (hres x x.2)
  have hf : ∀ x : w, f x ∈ HE.kSet (K := K) p ∧ w.valuation ((x : HE.Cl K) - f x) < 1 :=
    fun x => Classical.choose_spec (hres x x.2)
  have hu : ∀ (x : w) (c : HE.Cl K), c ∈ HE.kSet (K := K) p → w.valuation ((x : HE.Cl K) - c) < 1 →
      f x = c := by
    intro x c hcs hv
    refine constant_eq_of_valuation_sub_lt_one₂ w (hf x).1 hcs ?_
    have : f x - c = ((x : HE.Cl K) - c) - ((x : HE.Cl K) - f x) := by ring
    rw [this]; exact valuation_sub_lt_one₂ w hv (hf x).2
  have hk : ∀ {c : HE.Cl K}, c ∈ kF (K := K) p → c ∈ HE.kSet (K := K) p :=
    fun h => (FrobeniusOnClosureConstants.mem_constantField_iff hp.out hc).mp h
  let rs : w →+* kF (K := K) p :=
    { toFun := fun x => ⟨f x, Subfield.subset_closure (hf x).1⟩
      map_one' := by
        apply Subtype.ext
        show f 1 = 1
        exact hu 1 1 (hk (kF (K := K) p).one_mem) (by simp)
      map_mul' := by
        intro x y
        apply Subtype.ext
        show f (x * y) = f x * f y
        refine hu _ _ (hk ((kF (K := K) p).mul_mem (Subfield.subset_closure (hf x).1)
          (Subfield.subset_closure (hf y).1))) ?_
        have : ((x * y : w) : HE.Cl K) - f x * f y =
            (x : HE.Cl K) * ((y : HE.Cl K) - f y) + -(f y * -((x : HE.Cl K) - f x)) := by
          push_cast; ring
        rw [this]
        refine Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem w x.2 (hf y).2) ?_
        rw [Valuation.map_neg]
        refine valuation_mul_lt_one_of_mem w (constant_mem_valuationSubring₃ w (hf y).1) ?_
        rw [Valuation.map_neg]; exact (hf x).2
      map_zero' := by
        apply Subtype.ext
        show f 0 = 0
        exact hu 0 0 (hk (kF (K := K) p).zero_mem) (by simp)
      map_add' := by
        intro x y
        apply Subtype.ext
        show f (x + y) = f x + f y
        refine hu _ _ (hk ((kF (K := K) p).add_mem (Subfield.subset_closure (hf x).1)
          (Subfield.subset_closure (hf y).1))) ?_
        have : ((x + y : w) : HE.Cl K) - (f x + f y) =
            ((x : HE.Cl K) - f x) + ((y : HE.Cl K) - f y) := by
          push_cast; ring
        rw [this]
        exact Valuation.map_add_lt _ (hf x).2 (hf y).2 }
  refine ⟨rs, fun x => (hf x).2, ?_⟩
  intro rs' h'
  ext x
  show (rs' x : HE.Cl K) = f x
  exact (hu x _ (hk (rs' x).2) (h' x)).symm

end AffineCurveCorrespondences
end G
end PadicSections
