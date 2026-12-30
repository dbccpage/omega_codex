import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.Subgroup

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p)

theorem teichmullerMap_apply_one : om.om 1 = 1 := by
  have h := om.mul 1 1
  rw [one_mul] at h
  obtain ⟨n, hn, hr⟩ := om.root 1 one_ne_zero
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpn : 1 ≤ p ^ n - 1 := by
    have : p ≤ p ^ n := Nat.le_self_pow (by omega) p
    omega
  have h0 : om.om 1 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hr
    exact zero_ne_one hr
  have := mul_left_cancel₀ h0 (h.symm.trans (mul_one _).symm)
  exact this

variable [Finite X.k]

theorem teichmuller_const_mem_wittRing (c : X.k) :
    om.om (algebraMap X.k (AlgebraicClosure X.k) c) ∈ TeichmullerWittSubring X.k om (qq X) := by
  apply Subring.subset_closure
  refine Or.inr ⟨_, ?_, rfl⟩
  show (algebraMap X.k (AlgebraicClosure X.k) c) ^ (qq X) = _
  haveI := Fintype.ofFinite X.k
  rw [← map_pow, qq, Nat.card_eq_fintype_card, FiniteField.pow_card]

open Classical in
def TeichmullerUnitOrOne (c : X.k) : (WittRingOfSource X om)ˣ :=
  if hc : c = 0 then 1 else
  { val := ⟨_, teichmuller_const_mem_wittRing X om c⟩
    inv := ⟨_, teichmuller_const_mem_wittRing X om c⁻¹⟩
    val_inv := by
      apply Subtype.ext
      show om.om _ * om.om _ = 1
      rw [← om.mul, ← map_mul, mul_inv_cancel₀ hc, map_one, teichmullerMap_apply_one]
    inv_val := by
      apply Subtype.ext
      show om.om _ * om.om _ = 1
      rw [← om.mul, ← map_mul, inv_mul_cancel₀ hc, map_one, teichmullerMap_apply_one] }

theorem teichmullerUnitOrOne_val {c : X.k} (hc : c ≠ 0) :
    (((TeichmullerUnitOrOne X om c : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) : PadicAlgCl p) =
      om.om (algebraMap X.k (AlgebraicClosure X.k) c) := by
  unfold TeichmullerUnitOrOne; rw [dif_neg hc]

theorem teichmullerUnitOrOne_mul {a b : X.k} (ha : a ≠ 0) (hb : b ≠ 0) :
    TeichmullerUnitOrOne X om (a * b) = TeichmullerUnitOrOne X om a * TeichmullerUnitOrOne X om b := by
  apply Units.ext; apply Subtype.ext
  rw [Units.val_mul, Subring.coe_mul, teichmullerUnitOrOne_val X om (mul_ne_zero ha hb),
    teichmullerUnitOrOne_val X om ha, teichmullerUnitOrOne_val X om hb, map_mul, om.mul]

theorem teichmullerUnitOrOne_one : TeichmullerUnitOrOne X om 1 = 1 := by
  apply Units.ext; apply Subtype.ext
  rw [teichmullerUnitOrOne_val X om one_ne_zero, map_one, teichmullerMap_apply_one]; rfl

theorem teichmullerUnitOrOne_pow (c : X.k) (n : ℕ) (hc : c ≠ 0) :
    TeichmullerUnitOrOne X om (c ^ n) = TeichmullerUnitOrOne X om c ^ n := by
  induction n with
  | zero => simp [teichmullerUnitOrOne_one]
  | succ n ih => rw [pow_succ, teichmullerUnitOrOne_mul X om (pow_ne_zero _ hc) hc, ih, pow_succ]

theorem teichmullerUnitOrOne_q (c : X.k) : TeichmullerUnitOrOne X om c ^ (qq X - 1) = 1 := by
  by_cases hc : c = 0
  · unfold TeichmullerUnitOrOne; rw [dif_pos hc, one_pow]
  · haveI := Fintype.ofFinite X.k
    have e : c ^ (qq X - 1) = 1 := by
      have := FiniteField.pow_card_sub_one_eq_one c hc
      rwa [← Nat.card_eq_fintype_card] at this
    rw [← teichmullerUnitOrOne_pow X om c _ hc, e, teichmullerUnitOrOne_one]

theorem teichmullerUnitOrOne_inj {c : X.k} (hc : c ≠ 0) (h : TeichmullerUnitOrOne X om c = 1) : c = 1 := by
  have h1 := congrArg (fun u : (WittRingOfSource X om)ˣ => ((u : WittRingOfSource X om) : PadicAlgCl p)) h
  rw [teichmullerUnitOrOne_val X om hc] at h1
  have h2 : om.om (algebraMap X.k (AlgebraicClosure X.k) c) = om.om (algebraMap X.k (AlgebraicClosure X.k) 1) := by
    rw [h1, map_one, teichmullerMap_apply_one]; rfl
  have h3 := om.sep (algebraMap X.k (AlgebraicClosure X.k) c) (algebraMap X.k (AlgebraicClosure X.k) 1) (by rw [h2, sub_self, norm_zero]; exact one_pos)
  exact (algebraMap X.k (AlgebraicClosure X.k)).injective h3

end

end Hzk
end G
end PadicSections
