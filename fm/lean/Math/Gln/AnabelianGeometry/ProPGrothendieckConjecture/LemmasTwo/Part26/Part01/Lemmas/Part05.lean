import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Divisors.AdeleMultiplication

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL)
theorem three_mul_card_addSubgroup_le_of_odd_torsion {M : Type} [AddCommGroup M] [Finite M] {p : ℕ} (o : Odd p) (h : ∀ x : M, p • x = 0) (S : AddSubgroup M) {y} (n : y ∉ S) : 3 * Nat.card S ≤ Nat.card M := by
  rw [← S.index_mul_card]
  refine Nat.mul_le_mul_right _ (not_lt.1 fun l => n ?_)
  obtain ⟨k, rfl⟩ := o
  have := S.nsmul_index_mem y
  have := S.index_ne_zero_of_finite
  obtain e | e : S.index = 1 ∨ S.index = 2 := by omega
  · simp_all
  rw [← neg_eq_of_add_eq_zero_right ((succ_nsmul y _).symm.trans (h y)), mul_nsmul]
  exact neg_mem (nsmul_mem (e ▸ ‹_›) k)
theorem zeroOfOrderPrimeToP_of_riemannRoch (rk : RiemannRochWithForms) (vb : RatiosAndCoordinates) : ZeroOfOrderPrimeToP := by
  classical
  intro p hp k _ _ _ Y d x dx g t K gY ht hK p2 g2 M va
  by_contra! H
  have : CharP Y.F p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have dg := GoodReductionTowerFrames.deg_form_eq_two_mul_genus_sub_two rk p k Y d x dx g t K gY ht hK
  obtain ⟨_, -, vb⟩ := vb p k Y d x dx g t K gY ht hK M va
  choose m m1 m' m2 c m3 _ m4 using fun P => vb P P
  have m0 : ∀ P, m P ≠ 0 := fun P e => by have := C.ord_unif P (m4 P); rw [e, div_zero, zero_sub, C.ord_neg, C.ord_const] at this; omega
  have L : ∀ V (f : Y.F), d f ≠ 0 → (p : ℤ) ∣ ord V f → ord V f - K V ≤ ord V (d f) := fun V f f0 ⟨n, e⟩ => by
    have u0 := pow_ne_zero p (zpow_ne_zero n (m4 V).1)
    have u1 := (C.ord_pow V _ p).trans (congrArg _ ((C.ord_zpow V _ n).trans (congrArg _ (C.ord_unif V (m4 V)))))
    obtain ⟨a, rfl⟩ : ∃ a, f = ((m' V / m V - algebraMap k _ (c V)) ^ n) ^ p * a := ⟨_, (mul_div_cancel₀ _ u0).symm⟩
    rw [d.leibniz, d.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, smul_zero, add_zero, smul_eq_mul] at f0 ⊢
    have a1 := right_ne_zero_of_mul f0
    rw [C.ord_mul V u0 fun z => a1 (by simp [z])] at e ⊢
    have := (rk_reg hK V ((C.mem_iff_ord V a).2 (by linarith))).resolve_left a1
    rw [C.ord_mul V u0 a1]; linarith
  have le : ∀ (V : Place k Y.F) {f h : Y.F}, h ≠ 0 → V.1.valuation h ≤ V.1.valuation f → ord V f ≤ ord V h := fun V f h o q => by
    have f0 : f ≠ 0 := fun z => o (by simpa [z] using q)
    have := (C.mem_iff_ord V _).1 ((V.1.valuation_le_one_iff (h / f)).1 (by rw [map_div₀]; exact div_le_one_of_le₀ q zero_le))
    rw [C.ord_div V o f0] at this; omega
  obtain ⟨P⟩ : Nonempty (Place k Y.F) := C.exists_place
  obtain ⟨A, hA⟩ : ∃ A, A = C.dv k (m P) + K := ⟨_, rfl⟩
  have A1 : ∀ V, A V = ord V (m P) + K V := fun V => hA ▸ rfl
  have A0 : ∀ V, 0 ≤ A V := fun V => by have := (va.1 (m1 P)).1.resolve_left (m0 P) V; rw [A1]; omega
  have A2 : deg A = 2 * g - 2 := by rw [hA, C.deg_add, C.deg_principal_divisor_eq_zero₃, dg, zero_add]
  let S : Place k Y.F → AddSubgroup M := fun V => ⟨⟨⟨{x | V.1.valuation x.1 < V.1.valuation (m V)}, V.1.valuation.map_add_lt⟩, by simpa [zero_lt_iff] using m0 V⟩, fun o => (V.1.valuation.map_neg _).trans_lt o⟩
  let Z : AddSubgroup M := (d.toLinearMap.toAddMonoidHom.comp ((AddMonoidHom.mulRight (m P)⁻¹).comp M.subtype)).ker
  have y1 : ∀ x : M, x ∉ Z → 2 * deg (A.filter (x ∉ S ·)) ≤ 2 * g - 2 := fun x o => by
    obtain ⟨h, e⟩ : ∃ h, x.1 = h * m P := ⟨_, (div_mul_cancel₀ _ (m0 P)).symm⟩
    replace o : d h ≠ 0 := fun z => o (show d (x.1 * _) = 0 by rwa [e, mul_inv_cancel_right₀ (m0 P)])
    have k1 : ∀ V f, d f = d h → f * m P ∈ M → ord V f - K V ≤ ord V (d h) := fun V f q u => by
      have f0 : f ≠ 0 := fun z => o (by simp [← q, z])
      have := (H _ u (mul_ne_zero f0 (m0 P)) V).sub (H _ (m1 P) (m0 P) V)
      exact q ▸ L V f (q ▸ o) (by simpa [C.ord_mul V f0 (m0 P)] using this)
    have h0 : h ≠ 0 := fun z => o (by simp [z])
    have := C.deg_mono (D := C.dv k h + C.dv k (h - 1) + C.dv k (h + 1) + (2 : ℤ) • A.filter (x ∉ S ·)) (E := C.dv k (d h) + K) fun V => by
      have a1 := k1 V h rfl (e ▸ x.2)
      have a2 := k1 V (h - 1) (by simp) (by rw [sub_one_mul, ← e]; exact sub_mem x.2 (m1 P))
      have a3 := k1 V (h + 1) (by simp) (by rw [add_one_mul, ← e]; exact add_mem x.2 (m1 P))
      have a4 : A.filter (x ∉ S ·) V ≤ max 0 (-ord V h) := by
        rw [Finsupp.filter_apply]
        split_ifs with q
        · exact le_max_left ..
        have := le V (m0 V) (not_lt.1 q)
        rw [e, C.ord_mul V h0 (m0 P), m3] at this
        rw [A1]; omega
      have o1 := fun f q => (le V (f := f) one_ne_zero q).trans_eq (C.ord_one V)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, C.principalDivisor_apply₂, smul_eq_mul]
      obtain q | q | q := lt_trichotomy (V.1.valuation h) (V.1.valuation 1)
      · have := o1 _ (V.1.valuation.map_sub_eq_of_lt_right q).ge
        have := o1 _ (V.1.valuation.map_add_eq_of_lt_right q).ge
        have := (C.ord_one V).ge.trans (le V h0 q.le)
        omega
      · have := o1 _ q.ge
        have := (C.ord_one V).ge.trans (le V h0 q.le)
        have t0 : ((2 : ℕ) : Y.F) ≠ 0 := fun z => (Nat.le_of_dvd two_pos ((CharP.cast_eq_zero_iff _ p 2).1 z)).not_gt p2
        have t1 : ord V ((2 : ℕ) : Y.F) = 0 := by rw [← map_natCast (algebraMap k Y.F), C.ord_const]
        obtain u | u := le_max_iff.1 ((congrArg _ (show ((2 : ℕ) : Y.F) = _ by push_cast; ring)).trans_le (V.1.valuation.map_sub (h + 1) (h - 1))) <;> have := le V t0 u <;> omega
      have := le V h0 (V.1.valuation.map_sub_eq_of_lt_left q).ge
      have := le V h0 (V.1.valuation.map_add_eq_of_lt_left q).ge
      have := o1 _ q.le
      omega
    simpa only [C.deg_add, C.deg_principal_divisor_eq_zero₃, C.deg_smul, dg, zero_add] using this
  have y2 : ∀ x : M, deg (A.filter (x ∉ S ·)) = ∑ V ∈ A.support, if x ∈ S V then 0 else A V := fun x => (Finsupp.sum_of_support_subset _ (Finset.filter_subset _ _) _ fun _ _ => rfl).trans (Finset.sum_congr rfl fun V _ => by
    rw [Finsupp.filter_apply, ite_not])
  have := Fintype.ofFinite M
  have cd : ∀ (T : AddSubgroup M) y, y ∉ T → ∀ a : ℤ, 0 ≤ a → 3 * ∑ x, (if x ∈ T then a else 0) ≤ ∑ _ : M, a := fun T y n a o => by
    have := three_mul_card_addSubgroup_le_of_odd_torsion (hp.out.odd_of_ne_two p2.ne') (fun x => Subtype.ext (by simp)) T n
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) o
  have s1 : 2 * ∑ _ : M, (2 * g - 2 : ℤ) ≤ 3 * ∑ x : M, deg (A.filter (x ∉ S ·)) := by
    simp only [y2, ← A2, show deg A = ∑ V ∈ A.support, A V from rfl]
    rw [Finset.sum_comm, Finset.sum_comm (t := A.support), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun V _ => ?_
    have := cd (S V) ⟨_, m1 V⟩ (lt_irrefl (V.1.valuation (m V))) _ (A0 V)
    have e : ∑ x : M, (if x ∈ S V then A V else 0) + ∑ x : M, (if x ∈ S V then 0 else A V) = ∑ _ : M, A V := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    omega
  have s2 : ∑ x : M, 2 * deg (A.filter (x ∉ S ·)) < ∑ x : M, (2 * g - 2 + if x ∈ Z then (2 * g - 2 : ℤ) else 0 : ℤ) := Finset.sum_lt_sum (fun x _ => by
    have := C.deg_mono (D := A.filter (x ∉ S ·)) (E := A) fun V => by rw [Finsupp.filter_apply]; split_ifs; exacts [A0 V, le_rfl]
    have := y1 x
    split_ifs with q
    exacts [by omega, by simpa using this q]) ⟨0, Finset.mem_univ _, by rw [y2]; simp; omega⟩
  have s3 : 3 * ∑ x : M, (if x ∈ Z then (2 * g - 2 : ℤ) else 0) ≤ ∑ _ : M, (2 * g - 2 : ℤ) := by
    convert cd Z ⟨_, m2 P⟩ (fun o => (hK P _ (m4 P)).1 (by rw [map_sub, d.map_algebraMap, sub_zero, div_eq_mul_inv]; exact o)) (2 * g - 2) (by omega)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at s2
  omega
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
