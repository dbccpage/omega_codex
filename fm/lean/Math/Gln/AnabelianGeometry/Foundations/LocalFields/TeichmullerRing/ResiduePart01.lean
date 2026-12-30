import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Statements
import Gln.AnabelianGeometry.Foundations.LocalFields.Teichmuller.ResidueField
import Gln.AnabelianGeometry.Foundations.LocalFields.TeichmullerRing.ResiduePart02

noncomputable section

namespace PadicSections
namespace G
namespace WResA

open Polynomial KummerReductionSourceData WittFunctionFieldModel OmExR

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem norm_teichmullerMap_le_one (om : TeichmullerMapData k p) (x : AlgebraicClosure k) : ‖om.om x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, om.zero, norm_zero]; exact zero_le_one
  · obtain ⟨n, hn, h⟩ := om.root x hx
    have hm : p ^ n - 1 ≠ 0 := by
      have := Nat.one_lt_pow (by omega : n ≠ 0) (Fact.out : p.Prime).one_lt
      omega
    have : ‖om.om x‖ ^ (p ^ n - 1) = 1 := by rw [← norm_pow, h, norm_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 this).le

theorem wf_mem (om : TeichmullerMapData k p) (q : ℕ) (y : PadicAlgCl p) (hy : y ∈ TeichmullerWittSubring k om q) : y ∈ OO p := by
  have h : TeichmullerWittSubring k om q ≤ (OO p).toSubring := by
    unfold TeichmullerWittSubring
    rw [Subring.closure_le]
    rintro y (⟨z, -, rfl⟩ | ⟨x, -, rfl⟩)
    · change _ ∈ OO p
      rw [mem_padicIntegers_iff_norm_le_one₇, PadicAlgCl.norm_extends]
      exact PadicInt.norm_le_one z
    · change _ ∈ OO p
      rw [mem_padicIntegers_iff_norm_le_one₇]
      exact norm_teichmullerMap_le_one om x
  exact h hy

def psi (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) : AlgebraicClosure k →+* TeichmullerResidueField p where
  toFun x := IsLocalRing.residue (OO p) ⟨om.om x, (mem_padicIntegers_iff_norm_le_one₇ p _).2 (norm_teichmullerMap_le_one om x)⟩
  map_one' := by
    rw [← map_one (IsLocalRing.residue (OO p))]
    congr 1
    exact Subtype.ext (WResF.teichmullerMap_one₆ om)
  map_mul' x y := by
    rw [← map_mul]
    congr 1
    exact Subtype.ext (om.mul x y)
  map_zero' := by
    rw [← map_zero (IsLocalRing.residue (OO p))]
    congr 1
    exact Subtype.ext om.zero
  map_add' x y := by
    rw [← map_add, ← sub_eq_zero, ← map_sub, res_eq_zero]
    push_cast
    rw [← sub_sub]
    exact hadd x y

def rho (om : TeichmullerMapData k p) (q : ℕ) : TeichmullerWittSubring k om q →+* TeichmullerResidueField p :=
  (IsLocalRing.residue (OO p)).comp
    { toFun := fun w => ⟨w.1, wf_mem om q w.1 w.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem rho_eq_zero (om : TeichmullerMapData k p) (q : ℕ) (w : TeichmullerWittSubring k om q) :
    rho om q w = 0 ↔ ‖(w : PadicAlgCl p)‖ < 1 :=
  res_eq_zero p _

theorem fixed_range [Finite k] (q : ℕ) (hq : q = Nat.card k) (x : AlgebraicClosure k)
    (hx : x ^ q = x) : ∃ a : k, algebraMap k (AlgebraicClosure k) a = x := by
  classical
  let _ := Fintype.ofFinite k
  have hq' : q = Fintype.card k := by rw [hq, Nat.card_eq_fintype_card]
  have h1 : 1 < q := by rw [hq']; exact Fintype.one_lt_card
  have hP : (X ^ q - X : (AlgebraicClosure k)[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ h1
  have hdeg : (X ^ q - X : (AlgebraicClosure k)[X]).natDegree = q :=
    FiniteField.X_pow_card_sub_X_natDegree_eq _ h1
  set S := (X ^ q - X : (AlgebraicClosure k)[X]).roots.toFinset with hS
  have himg : Finset.univ.image (algebraMap k (AlgebraicClosure k)) ⊆ S := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
    rw [hS, Multiset.mem_toFinset, mem_roots hP]
    simp [← map_pow, hq', FiniteField.pow_card]
  have hc1 : S.card ≤ q := by
    calc S.card ≤ Multiset.card (X ^ q - X : (AlgebraicClosure k)[X]).roots :=
          Multiset.toFinset_card_le _
      _ ≤ _ := card_roots' _
      _ = q := hdeg
  have hc2 : (Finset.univ.image (algebraMap k (AlgebraicClosure k))).card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap k (AlgebraicClosure k)).injective,
      Finset.card_univ, hq']
  have heq := Finset.eq_of_subset_of_card_le himg (by omega)
  have hxS : x ∈ S := by
    rw [hS, Multiset.mem_toFinset, mem_roots hP]
    simp [hx]
  rw [← heq] at hxS
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hxS
  exact ⟨a, ha⟩


def chi (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) : k →+* TeichmullerResidueField p :=
  (psi om hadd).comp (algebraMap k (AlgebraicClosure k))

theorem rho_range [Finite k] (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) (hq : q = Nat.card k)
    (w : TeichmullerWittSubring k om q) : rho om q w ∈ (chi om hadd).range := by
  obtain ⟨y, hy⟩ := w
  have key : ∀ (x : PadicAlgCl p) (hx : x ∈ Subring.closure
      ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ om.om '' {x | x ^ q = x})),
      rho om q (⟨x, hx⟩ : TeichmullerWittSubring k om q) ∈ (chi om hadd).range := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨z, -, rfl⟩ | ⟨t, ht, rfl⟩
      · obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range z
        have hn' : ‖z - n‖ < 1 := PadicInt.mem_nonunits.1 hn
        set w0 : TeichmullerWittSubring k om q := ⟨((z : ℚ_[p]) : PadicAlgCl p),
          Subring.subset_closure (Or.inl ⟨z, trivial, rfl⟩)⟩ with hw0
        have h0 : rho om q (w0 - n) = 0 := by
          rw [rho_eq_zero]
          have e : ((w0 - n : TeichmullerWittSubring k om q) : PadicAlgCl p) = (((z - n : ℤ_[p]) : ℚ_[p]) : PadicAlgCl p) := by
            rw [hw0]; push_cast
            simp only [PadicInt.coe_sub, PadicInt.coe_natCast, map_sub, map_natCast]
          rw [e, PadicAlgCl.norm_extends]
          exact hn'
        have h1 : rho om q w0 = n := by
          rw [map_sub, map_natCast, sub_eq_zero] at h0
          exact h0
        rw [h1]
        exact ⟨n, map_natCast _ n⟩
      · obtain ⟨a, rfl⟩ := fixed_range q hq t ht
        exact ⟨a, rfl⟩
    | zero => exact Subring.zero_mem _
    | one => exact ⟨1, (map_one _).trans (map_one (rho om q)).symm⟩
    | add x y hx hy ihx ihy =>
      have e := map_add (rho om q) (⟨x, hx⟩ : TeichmullerWittSubring k om q) ⟨y, hy⟩
      exact e ▸ Subring.add_mem _ ihx ihy
    | neg x hx ihx =>
      have e := map_neg (rho om q) (⟨x, hx⟩ : TeichmullerWittSubring k om q)
      exact e ▸ Subring.neg_mem _ ihx
    | mul x y hx hy ihx ihy =>
      have e := map_mul (rho om q) (⟨x, hx⟩ : TeichmullerWittSubring k om q) ⟨y, hy⟩
      exact e ▸ Subring.mul_mem _ ihx ihy
  exact key y hy

theorem chi_inj (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) : Function.Injective (chi om hadd) :=
  (chi om hadd).injective

theorem teichmuller_algebraMap_mem₂ [Finite k] (om : TeichmullerMapData k p) (q : ℕ) (hq : q = Nat.card k) (a : k) :
    om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om q := by
  let _ := Fintype.ofFinite k
  have hq' : q = Fintype.card k := by rw [hq, Nat.card_eq_fintype_card]
  refine Subring.subset_closure (Or.inr ⟨_, ?_, rfl⟩)
  change (algebraMap k (AlgebraicClosure k) a) ^ q = _
  rw [← map_pow, hq', FiniteField.pow_card]

theorem resid [Finite k] (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) (hq : q = Nat.card k) :
    ∃ π : TeichmullerWittSubring k om q →+* k, (∀ a, π (tk om q a) = a) ∧
      ∀ w, π w = 0 → ‖(w : PadicAlgCl p)‖ < 1 := by
  let e : k ≃+* (chi om hadd).range := RingEquiv.ofBijective (chi om hadd).rangeRestrict
    ⟨fun a b h => chi_inj om hadd (congrArg Subtype.val h), (chi om hadd).rangeRestrict_surjective⟩
  let r : TeichmullerWittSubring k om q →+* (chi om hadd).range :=
    (rho om q).codRestrict (chi om hadd).range (rho_range om hadd q hq)
  refine ⟨e.symm.toRingHom.comp r, ?_, ?_⟩
  · intro a
    have h1 : r (tk om q a) = (chi om hadd).rangeRestrict a := by
      apply Subtype.ext
      change rho om q (tk om q a) = chi om hadd a
      unfold tk
      rw [dif_pos (teichmuller_algebraMap_mem₂ om q hq a)]
      rfl
    change e.symm (r (tk om q a)) = a
    rw [h1]
    exact e.symm_apply_apply a
  · intro w hw
    have h1 : r w = 0 := by
      have : e (e.symm (r w)) = e 0 := congrArg e hw
      rwa [e.apply_symm_apply, map_zero] at this
    have h2 : rho om q w = 0 := congrArg Subtype.val h1
    exact (rho_eq_zero om q w).1 h2

end WResA
end G
end PadicSections
