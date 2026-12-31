import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.ClassRepresentatives

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem hecke_piE_principal_eq_one_of_empty_conductor {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (hf : HeckeConductorPlaces M ch = ∅)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {E : B.HDiv ka K}
    (hE : E ∈ B.Prin ka K) : ch (piE pi E) = 1 := by
  obtain ⟨a, ha, hdiv⟩ := hE
  have hdiv' : B.IsDivOf ka K ((Units.mk0 a ha : Kˣ) : K) E := hdiv
  have h1 : ch (unitPartIdele pi (Units.mk0 a ha) E) = 1 :=
    hecke_eq_one_of_principalUnit_on_conductor hch _ (valuation_unitPartIdele hpi hdiv' hu) (fun v hv => by
      rw [hf] at hv; exact absurd hv (Finset.notMem_empty v))
  have h2 : piE pi E * unitPartIdele pi (Units.mk0 a ha) E = constantIdele (Units.mk0 a ha) := by
    unfold unitPartIdele; rw [mul_left_comm, mul_inv_cancel, mul_one]
  have h3 := congrArg ch h2
  rw [map_mul, h1, mul_one, hecke_constantIdele_eq_one hch] at h3
  exact h3

theorem hecke_piE_eq_of_sub_mem_prin {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (hf : HeckeConductorPlaces M ch = ∅)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {D D' : B.HDiv ka K}
    (h : D - D' ∈ B.Prin ka K) : ch (piE pi D) = ch (piE pi D') := by
  have : D = (D - D') + D' := by abel
  rw [this, piE_map_add, map_mul, hecke_piE_principal_eq_one_of_empty_conductor hch hf hpi hu h, one_mul]

theorem sum_hecke_piE_classReps_eq_zero {R : Type} [Field R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (hf : HeckeConductorPlaces M ch = ∅)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {n : ℤ} {S : Finset (B.HDiv ka K)}
    (hS : isDivisorClassReps n S) {E : B.HDiv ka K} (hE0 : E.deg = 0) (hE : ch (piE pi E) ≠ 1) :
    ∑ D ∈ S, ((ch (piE pi D) : Rˣ) : R) = 0 := by
  have hdeg : ∀ D ∈ S, (D + E).deg = n := fun D hD => by
    rw [divisor_add_deg, hS.1 D hD, hE0, add_zero]
  have key : ∑ D ∈ S, ((ch (piE pi (D + E)) : Rˣ) : R) = ∑ D ∈ S, ((ch (piE pi D) : Rˣ) : R) := by
    refine Finset.sum_bij (fun D hD => (hS.2.1 (D + E) (hdeg D hD)).choose)
      (fun D hD => (hS.2.1 (D + E) (hdeg D hD)).choose_spec.1) (fun D1 h1 D2 h2 h12 => ?_)
      (fun D' hD' => ?_) (fun D hD => ?_)
    · have s1 := (hS.2.1 (D1 + E) (hdeg D1 h1)).choose_spec.2
      have s2 := (hS.2.1 (D2 + E) (hdeg D2 h2)).choose_spec.2
      rw [h12] at s1
      refine hS.2.2 D1 h1 D2 h2 ?_
      have : D1 - D2 = (D1 + E - (hS.2.1 (D2 + E) (hdeg D2 h2)).choose) -
          (D2 + E - (hS.2.1 (D2 + E) (hdeg D2 h2)).choose) := by abel
      rw [this]; exact sub_mem s1 s2
    · have hd' : (D' - E).deg = n := by rw [divisor_sub_deg, hS.1 D' hD', hE0, sub_zero]
      obtain ⟨D, hD, hP⟩ := hS.2.1 (D' - E) hd'
      refine ⟨D, hD, ?_⟩
      have s := (hS.2.1 (D + E) (hdeg D hD)).choose_spec
      refine hS.2.2 _ s.1 D' hD' ?_
      have : (hS.2.1 (D + E) (hdeg D hD)).choose - D' =
          -(D + E - (hS.2.1 (D + E) (hdeg D hD)).choose) - (D' - E - D) := by abel
      rw [this]; exact sub_mem (neg_mem s.2) hP
    · rw [hecke_piE_eq_of_sub_mem_prin hch hf hpi hu (hS.2.1 (D + E) (hdeg D hD)).choose_spec.2]
  have h2 : ∑ D ∈ S, ((ch (piE pi (D + E)) : Rˣ) : R) =
      ((ch (piE pi E) : Rˣ) : R) * ∑ D ∈ S, ((ch (piE pi D) : Rˣ) : R) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [piE_map_add, map_mul, Units.val_mul, mul_comm]
  rw [key] at h2
  have h3 : (((ch (piE pi E) : Rˣ) : R) - 1) * ∑ D ∈ S, ((ch (piE pi D) : Rˣ) : R) = 0 := by
    rw [sub_mul, one_mul, ← h2, sub_self]
  refine (mul_eq_zero.1 h3).resolve_left fun h => hE ?_
  exact Units.ext (sub_eq_zero.1 h)

end FunctionFieldLFunctionRoots
end G
end PadicSections
