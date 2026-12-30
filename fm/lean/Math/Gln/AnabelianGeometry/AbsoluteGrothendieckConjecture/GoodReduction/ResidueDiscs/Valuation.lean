import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.KummerFormulaStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv)
noncomputable section
section Val
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] {Q : Place k F}

theorem disc_vc (Q : Place k F) {c : k} (h : Q.1.valuation (algebraMap k F c) < 1) : c = 0 := by
  by_contra hc
  have h1 : Q.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (Q.1.valuation_le_one_iff _).mpr (Q.2.1 _)
  have h2 := mul_lt_one_of_lt_of_le h h1
  rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one] at h2
  exact lt_irrefl _ h2

theorem mem_place_of_val₃ {f : F} {b : k} (h : Val Q f b) : f ∈ Q.1 := by
  have h1 := add_mem ((Q.1.valuation_le_one_iff _).mp (le_of_lt h)) (Q.2.1 b)
  rwa [sub_add_cancel] at h1

theorem val_at_place_unique {f : F} {b c : k} (h : Val Q f b) (h' : Val Q f c) : b = c := by
  have h1 := Valuation.map_sub_lt _ h' h
  rw [sub_sub_sub_cancel_left, ← map_sub] at h1
  exact sub_eq_zero.mp (disc_vc Q h1)

theorem val_at_place_algebraMap (Q : Place k F) (c : k) : Val Q (algebraMap k F c) c := by simp [Val]

theorem disc_vadd {f g : F} {b c : k} (h : Val Q f b) (h' : Val Q g c) : Val Q (f + g) (b + c) := by
  have h1 := Valuation.map_add_lt _ h h'
  unfold Val
  convert h1 using 2
  rw [map_add]; ring

theorem disc_vsub {f g : F} {b c : k} (h : Val Q f b) (h' : Val Q g c) : Val Q (f - g) (b - c) := by
  have h1 := Valuation.map_sub_lt _ h h'
  unfold Val
  convert h1 using 2
  rw [map_sub]; ring

theorem val_mul_at_place {f g : F} {b c : k} (h : Val Q f b) (h' : Val Q g c) : Val Q (f * g) (b * c) := by
  have h1 := mul_lt_one_of_lt_of_le h ((Q.1.valuation_le_one_iff _).mpr (mem_place_of_val₃ h'))
  have h2 := mul_lt_one_of_lt_of_le h' ((Q.1.valuation_le_one_iff _).mpr (Q.2.1 b))
  rw [← map_mul] at h1 h2
  have h3 := Valuation.map_add_lt _ h1 h2
  unfold Val
  convert h3 using 2
  rw [map_mul]; ring

theorem val_pow_at_place {f : F} {b : k} (h : Val Q f b) (n : ℕ) : Val Q (f ^ n) (b ^ n) := by
  induction n with
  | zero => simp [Val]
  | succ n ih => rw [pow_succ, pow_succ]; exact val_mul_at_place ih h
end Val

theorem disc_map {α β : Type} [DecidableEq β] (f : α → β) (D : α →₀ ℤ) (b : β) :
    Finsupp.mapDomain f D b = ∑ a ∈ D.support.filter (fun a => f a = b), D a := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => Finsupp.single_apply

theorem mapDomain_apply_eq_zero_of_fibre_zero {α β : Type} (f : α → β) (D : α →₀ ℤ) (b : β) (h : ∀ a, f a = b → D a = 0) :
    Finsupp.mapDomain f D b = 0 := by
  classical
  rw [disc_map]
  exact Finset.sum_eq_zero fun a ha => h a (Finset.mem_filter.mp ha).2

theorem mapDomain_apply_congr_of_fibre {α β : Type} (f : α → β) (D E : α →₀ ℤ) (b : β) (h : ∀ a, f a = b → D a = E a) :
    Finsupp.mapDomain f D b = Finsupp.mapDomain f E b := by
  have h1 := mapDomain_apply_eq_zero_of_fibre_zero f (D - E) b fun a ha => by rw [Finsupp.sub_apply, h a ha, sub_self]
  have h2 : D = (D - E) + E := (sub_add_cancel D E).symm
  rw [h2, Finsupp.mapDomain_add, Finsupp.add_apply, h1, zero_add]

theorem sum_le_mapDomain_apply_of_nonneg {α β : Type} (f : α → β) (D : α →₀ ℤ) (b : β) (h : ∀ a, f a = b → 0 ≤ D a) (S : Finset α)
    (hS : ∀ a ∈ S, f a = b) : ∑ a ∈ S, D a ≤ Finsupp.mapDomain f D b := by
  classical
  rw [disc_map, ← Finset.sum_filter_ne_zero S]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a ha _ => h a (Finset.mem_filter.mp ha).2
  have h1 := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h1.2, hS a h1.1⟩

section Good
variable {k : Type} [NontriviallyNormedField k] {κ : Type} [Field κ] {X : Cv k} {Y : Cv κ} (R : GoodReductionData₂ X Y)

theorem disc_le (c : k) (f : X.F) : R.AbsLeConstant c f ↔ R.O.valuation f ≤ R.O.valuation (algebraMap k X.F c) := by
  rw [ValuationSubring.valuation_le_iff]
  exact ⟨fun ⟨o, h⟩ => ⟨o, by rw [h, mul_comm]⟩, fun ⟨o, h⟩ => ⟨o, by rw [← h, mul_comm]⟩⟩

theorem disc_cle (c d : k) :
    R.O.valuation (algebraMap k X.F c) ≤ R.O.valuation (algebraMap k X.F d) ↔ ‖c‖ ≤ ‖d‖ := by
  by_cases hd : d = 0
  · simp [hd]
  have h0 : 0 < R.O.valuation (algebraMap k X.F d) := zero_lt_iff.mpr (by simpa using hd)
  rw [← div_le_one₀ h0, ← map_div₀, ← map_div₀, R.O.valuation_le_one_iff, R.nrm, norm_div,
    div_le_one (norm_pos_iff.mpr hd)]

theorem reduction_valuation_algebraMap_lt_iff_norm_lt (c d : k) :
    R.O.valuation (algebraMap k X.F c) < R.O.valuation (algebraMap k X.F d) ↔ ‖c‖ < ‖d‖ := by
  rw [← not_le, disc_cle, not_le]

theorem reduction_valuation_algebraMap_lt_one_iff (c : k) : R.O.valuation (algebraMap k X.F c) < 1 ↔ ‖c‖ < 1 := by
  simpa using reduction_valuation_algebraMap_lt_iff_norm_lt R c 1

theorem disc_ker (o : R.O) : R.r o = 0 ↔ R.O.valuation (o : X.F) < 1 := by
  rw [← RingHom.mem_ker, IsLocalRing.ker_eq_maximalIdeal R.r R.onto, ValuationSubring.valuation_lt_one_iff]

theorem disc_unit (o : R.O) : R.r o ≠ 0 ↔ R.O.valuation (o : X.F) = 1 := by
  rw [Ne, disc_ker, not_lt]
  exact ⟨le_antisymm (R.O.valuation_le_one o), fun h => h.ge⟩

variable [IsAlgClosed k] [IsAlgClosed κ]

theorem disc_div (o : R.O) (h : R.r o ≠ 0) (P : Place κ Y.F) : (o : X.F) ≠ 0 ∧
    ord P (R.r o) = Finsupp.mapDomain R.red (ClassGroupPTorsion.C.dv k (o : X.F)) P := by
  have h0 : (o : X.F) ≠ 0 := fun e => h (by rw [show o = 0 from Subtype.ext e, map_zero])
  exact ⟨h0, ((R.div o _ h ⟨h0, fun V => rfl⟩).2 P).symm⟩

theorem disc_sum (o : R.O) (h : R.r o ≠ 0) {P : Place κ Y.F} (ho : R.Reg P o) (S : Finset (Place k X.F))
    (hS : ∀ Q ∈ S, R.red Q = P) : ∑ Q ∈ S, ord Q (o : X.F) ≤ ord P (R.r o) := by
  rw [(disc_div R o h P).2]
  exact sum_le_mapDomain_apply_of_nonneg R.red (ClassGroupPTorsion.C.dv k (o : X.F)) P (fun Q hQ => (ClassGroupPTorsion.C.mem_iff_ord Q _).mp (ho Q hQ)) S hS

theorem reduction_mem_place_of_regular (o : R.O) {P : Place κ Y.F} (ho : R.Reg P o) : R.r o ∈ P.1 := by
  by_cases h : R.r o = 0
  · rw [h]; exact zero_mem _
  · simpa [ClassGroupPTorsion.C.mem_iff_ord] using disc_sum R o h ho ∅ (by simp)

theorem valuation_reduction_lt_one_of_regular (o : R.O) {P : Place κ Y.F} (ho : R.Reg P o) {Q : Place k X.F} (hQ : R.red Q = P)
    (hv : Q.1.valuation (o : X.F) < 1) : P.1.valuation (R.r o) < 1 := by
  rw [ClassGroupPTorsion.C.val_lt_one_iff]
  by_cases h : R.r o = 0
  · exact Or.inl h
  · have h1 := disc_sum R o h ho {Q} (by simpa using hQ)
    rw [Finset.sum_singleton] at h1
    exact Or.inr ((((ClassGroupPTorsion.C.val_lt_one_iff Q _).mp hv).resolve_left (disc_div R o h P).1).trans h1)

theorem disc_bound {P : Place κ Y.F} {f : X.F} (hf : R.Reg P f) {Q : Place k X.F} (hQ : R.red Q = P) {b c : k}
    (hb : Val Q f b) (hc : R.AbsLeConstant c f) : ‖b‖ ≤ ‖c‖ := by
  by_contra hn
  rw [not_le] at hn
  have hb0 : b ≠ 0 := norm_pos_iff.mp ((norm_nonneg c).trans_lt hn)
  have hb1 : algebraMap k X.F b ≠ 0 := by simpa using hb0
  have h0 : 0 < R.O.valuation (algebraMap k X.F b) := zero_lt_iff.mpr (by simpa using hb0)
  have h1 : R.O.valuation (f * algebraMap k X.F b⁻¹) < 1 := by
    rw [map_inv₀, ← div_eq_mul_inv, map_div₀, div_lt_one₀ h0]
    exact ((disc_le R c f).mp hc).trans_lt ((reduction_valuation_algebraMap_lt_iff_norm_lt R c b).mpr hn)
  let o : R.O := ⟨_, (R.O.valuation_le_one_iff _).mp h1.le⟩
  have h2 := valuation_reduction_lt_one_of_regular R (o - 1) (P := P) (fun S hS => sub_mem (mul_mem (hf S hS) (S.2.1 _)) (one_mem _)) hQ (by
    have h3 := val_mul_at_place hb (val_at_place_algebraMap Q b⁻¹)
    rw [mul_inv_cancel₀ hb0, Val, map_one] at h3
    exact h3)
  rw [map_sub, (disc_ker R o).mpr h1, map_one, zero_sub, Valuation.map_neg, map_one] at h2
  exact lt_irrefl _ h2
end Good

end
end AbsoluteGrothendieck.GoodReductionLogForms
