import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.PlaceTransport.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Divisor

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {X : Cv k} {P : Place k X.F} {f g : X.F} {a b : k}

theorem kap_uniq (ha : Val P f a) (hb : Val P f b) : a = b := by
  by_contra hne
  have h1 := ClassGroupPTorsion.C.places_val_const P (sub_ne_zero.mpr hne)
  have h2 : P.1.valuation ((f - algebraMap k X.F b) + -(f - algebraMap k X.F a)) < 1 :=
    Valuation.map_add_lt _ hb (by rw [Valuation.map_neg]; exact ha)
  rw [show (f - algebraMap k X.F b) + -(f - algebraMap k X.F a) = algebraMap k X.F (a - b) by
    rw [map_sub]; ring, h1] at h2
  exact lt_irrefl _ h2

theorem kap_cst (P : Place k X.F) (c : k) : Val P (algebraMap k X.F c) c := by
  unfold Val
  rw [sub_self, map_zero]
  exact zero_lt_one

theorem kap_mul (ha : Val P f a) (hb : Val P g b) : Val P (f * g) (a * b) := by
  have hc : ∀ c : k, P.1.valuation (algebraMap k X.F c) ≤ 1 := fun c => (P.1.valuation_le_one_iff _).mpr (P.2.1 c)
  have hf : P.1.valuation f ≤ 1 := by
    rw [← sub_add_cancel f (algebraMap k X.F a)]
    exact Valuation.map_add_le _ (le_of_lt ha) (hc a)
  unfold Val
  rw [show f * g - algebraMap k X.F (a * b) = f * (g - algebraMap k X.F b) +
    algebraMap k X.F b * (f - algebraMap k X.F a) by rw [map_mul]; ring]
  refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
  · exact lt_of_le_of_lt (mul_le_of_le_one_left' hf) hb
  · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc b)) ha

theorem kap_pow (ha : Val P f a) (n : ℕ) : Val P (f ^ n) (a ^ n) := by
  induction n with
  | zero => simpa using kap_cst P 1
  | succ n ih => rw [pow_succ, pow_succ]; exact kap_mul ih ha

theorem kap_ord (ha : Val P f a) (h0 : a ≠ 0) : f ≠ 0 ∧ ord P f = 0 := by
  have h1 := ClassGroupPTorsion.C.places_val_const P h0
  have h2 : P.1.valuation f = 1 := by
    rw [← sub_add_cancel f (algebraMap k X.F a), Valuation.map_add_eq_of_lt_right _ (h1 ▸ ha), h1]
  obtain ⟨t, ht⟩ := ClassGroupPTorsion.C.exists_isUnif_thm P
  exact ⟨fun e => by simp [e] at h2, ClassGroupPTorsion.C.ord_eq_of_val P ht (by rw [h2, zpow_zero])⟩

theorem kap_ex (hf : f ≠ 0) (h : ord P f = 0) : ∃ a : k, a ≠ 0 ∧ Val P f a := by
  obtain ⟨a, ha⟩ := ClassGroupPTorsion.C.exists_value_thm P ((ClassGroupPTorsion.C.mem_iff_ord P f).mpr h.ge)
  refine ⟨a, fun e => ?_, ha⟩
  rw [e, map_zero, sub_zero, ClassGroupPTorsion.C.val_lt_one_iff] at ha
  rcases ha with ha | ha
  · exact hf ha
  · omega

theorem kap_const (hf : f ≠ 0) (hg : g ≠ 0) (h : ∀ V : Place k X.F, ord V f = ord V g) :
    ∃ c : k, c ≠ 0 ∧ f = algebraMap k X.F c * g := by
  obtain ⟨c, hc⟩ := ClassGroupPTorsion.C.const_of_regular (k := k) (f := f / g) fun V => by
    rw [ClassGroupPTorsion.C.ord_div V hf hg, h, sub_self]
  refine ⟨c, fun e => ?_, by rw [← hc, div_mul_cancel₀ _ hg]⟩
  rw [e, map_zero] at hc
  exact div_ne_zero hf hg hc

theorem kap_div {n : ℕ} {E : Dv k X.F} (hf : IsDiv X f (-(n • E))) (V : Place k X.F) : ord V f = -(n * E V) := by
  rw [← hf.2]
  simp

theorem kap_h {n : ℕ} (hn : 1 ≤ n) {σ : RingAut X.F} {π : Place k X.F → Place k X.F}
    (hπ : ∀ (V : Place k X.F) (f : X.F), ord (π V) (σ f) = ord V f) {E : Dv k X.F} {h : X.F} {c : k}
    (hf : IsDiv X f (-(n • E))) (hh : h ≠ 0) (e : σ f = algebraMap k X.F c * f * h ^ n) :
    c ≠ 0 ∧ ∀ V : Place k X.F, ord (π V) h = E (π V) - E V := by
  have hc : algebraMap k X.F c ≠ 0 := fun e0 => by
    rw [e0, zero_mul, zero_mul] at e
    exact (map_ne_zero σ).mpr hf.1 e
  refine ⟨fun e0 => hc (by rw [e0, map_zero]), fun V => ?_⟩
  have h1 := hπ V f
  rw [e, ClassGroupPTorsion.C.ord_mul _ (mul_ne_zero hc hf.1) (pow_ne_zero _ hh), ClassGroupPTorsion.C.ord_mul _ hc hf.1, ClassGroupPTorsion.C.ord_const,
    ClassGroupPTorsion.C.ord_pow, kap_div hf, kap_div hf] at h1
  have h2 : (n : ℤ) ≠ 0 := by omega
  apply mul_left_cancel₀ h2
  linear_combination h1

end
end AbsoluteGrothendieck.GoodReductionLogForms
