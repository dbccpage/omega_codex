import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Statements

noncomputable section

namespace PadicSections
namespace G
namespace WResF

open KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem teichmullerMap_one₆ (om : TeichmullerMapData k p) : om.om 1 = 1 := by
  have h1 : om.om 1 * om.om 1 = om.om 1 * 1 := by rw [← om.mul, one_mul, mul_one]
  have h2 : om.om 1 ≠ 0 := by
    intro h
    have := om.sep 1 0 (by rw [h, om.zero, sub_zero, norm_zero]; exact one_pos)
    exact one_ne_zero this
  exact mul_left_cancel₀ h2 h1

theorem teichmullerMap_pow₅ (om : TeichmullerMapData k p) (x : AlgebraicClosure k) (n : ℕ) :
    om.om (x ^ n) = om.om x ^ n := by
  induction n with
  | zero => simp [teichmullerMap_one₆]
  | succ n ih => rw [pow_succ, om.mul, ih, pow_succ]

theorem padicAlgCl_coe_natCast_add_mul (p : ℕ) [Fact p.Prime] (n : ℕ) (c : ℤ_[p]) :
    (((n + c * p : ℤ_[p]) : ℚ_[p]) : PadicAlgCl p) =
      (n : PadicAlgCl p) + (p : PadicAlgCl p) * ((c : ℚ_[p]) : PadicAlgCl p) := by
  rw [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_natCast]
  simp only [map_add, map_mul, map_natCast]
  ring

def IsFixedByPowModP (om : TeichmullerMapData k p) (q : ℕ) (w : TeichmullerWittSubring k om q) : Prop :=
  ∃ v : TeichmullerWittSubring k om q, w ^ q = w + (p : TeichmullerWittSubring k om q) * v

theorem fp_add (om : TeichmullerMapData k p) (q f : ℕ) (hq : q = p ^ f) {a b : TeichmullerWittSubring k om q}
    (ha : IsFixedByPowModP om q a) (hb : IsFixedByPowModP om q b) : IsFixedByPowModP om q (a + b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) a b f
  rw [← hq] at hr
  exact ⟨u + v + a * b * r, by rw [hr, hu, hv]; ring⟩

theorem fp_mul (om : TeichmullerMapData k p) (q : ℕ) {a b : TeichmullerWittSubring k om q}
    (ha : IsFixedByPowModP om q a) (hb : IsFixedByPowModP om q b) : IsFixedByPowModP om q (a * b) := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨a * v + u * b + (p : TeichmullerWittSubring k om q) * u * v, by rw [mul_pow, hu, hv]; ring⟩

theorem fp_pmul (om : TeichmullerMapData k p) (q : ℕ) (hq : 1 ≤ q) (y : TeichmullerWittSubring k om q) :
    IsFixedByPowModP om q ((p : TeichmullerWittSubring k om q) * y) := by
  refine ⟨(p : TeichmullerWittSubring k om q) ^ (q - 1) * y ^ q - y, ?_⟩
  have e : (p : TeichmullerWittSubring k om q) ^ q = (p : TeichmullerWittSubring k om q) ^ (q - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  rw [mul_pow, e]; ring

theorem fp_nat (om : TeichmullerMapData k p) (q f : ℕ) (hq : q = p ^ f) (n : ℕ) :
    IsFixedByPowModP om q (n : TeichmullerWittSubring k om q) := by
  have h1 : 1 ≤ q := hq ▸ Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    have := fp_pmul om q h1 0
    rwa [mul_zero] at this
  | succ n ih =>
    rw [Nat.cast_succ]
    exact fp_add om q f hq ih ⟨0, by simp⟩

theorem fp_neg_one (om : TeichmullerMapData k p) (q f : ℕ) (hq : q = p ^ f) :
    IsFixedByPowModP om q (-1 : TeichmullerWittSubring k om q) := by
  have h1 : 1 ≤ q := hq ▸ Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have e : (-1 : TeichmullerWittSubring k om q) = ((p - 1 : ℕ) : TeichmullerWittSubring k om q) + (p : TeichmullerWittSubring k om q) * (-1) := by
    rw [Nat.cast_sub (Fact.out : p.Prime).one_le]; ring
  rw [e]
  exact fp_add om q f hq (fp_nat om q f hq _) (fp_pmul om q h1 _)

theorem fp_all (om : TeichmullerMapData k p) (q f : ℕ) (hq : q = p ^ f) (w : TeichmullerWittSubring k om q) : IsFixedByPowModP om q w := by
  have h1 : 1 ≤ q := hq ▸ Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  obtain ⟨y, hy⟩ := w
  have key : ∀ (x : PadicAlgCl p) (hx : x ∈ Subring.closure
      ((fun x : ℤ_[p] => ((x : ℚ_[p]) : PadicAlgCl p)) '' Set.univ ∪ om.om '' {x | x ^ q = x})),
      IsFixedByPowModP om q (⟨x, hx⟩ : TeichmullerWittSubring k om q) := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨z, -, rfl⟩ | ⟨t, ht, rfl⟩
      · obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range z
        rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hn
        obtain ⟨c, hc⟩ := hn
        let c' : TeichmullerWittSubring k om q := ⟨((c : ℚ_[p]) : PadicAlgCl p),
          Subring.subset_closure (Or.inl ⟨c, trivial, rfl⟩)⟩
        have e : (⟨((z : ℚ_[p]) : PadicAlgCl p), Subring.subset_closure (Or.inl ⟨z, trivial, rfl⟩)⟩ :
            TeichmullerWittSubring k om q) = (n : TeichmullerWittSubring k om q) + (p : TeichmullerWittSubring k om q) * c' := by
          apply Subtype.ext
          have hz : z = n + c * p := by rw [hc]; ring
          change _ = ((n : TeichmullerWittSubring k om q) : PadicAlgCl p) + ((p : TeichmullerWittSubring k om q) : PadicAlgCl p) *
            ((c : ℚ_[p]) : PadicAlgCl p)
          push_cast
          rw [hz]
          exact padicAlgCl_coe_natCast_add_mul p n c
        rw [e]
        exact fp_add om q f hq (fp_nat om q f hq n) (fp_pmul om q h1 c')
      · refine ⟨0, ?_⟩
        rw [mul_zero, add_zero]
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow]
        change om.om t ^ q = om.om t
        rw [← teichmullerMap_pow₅]
        simp only [Set.mem_ofPred_eq] at ht
        rw [ht]
    | zero =>
      have := fp_pmul om q h1 0
      rw [mul_zero] at this
      exact this
    | one =>
      refine ⟨0, ?_⟩
      rw [mul_zero, add_zero]
      exact one_pow q
    | add x y hx hy ihx ihy => exact fp_add om q f hq ihx ihy
    | neg x hx ihx =>
      have := fp_mul om q (fp_neg_one om q f hq) ihx
      rw [neg_one_mul] at this
      exact this
    | mul x y hx hy ihx ihy => exact fp_mul om q ihx ihy
  exact key y hy

end WResF
end G
end PadicSections
