import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.B3break
variable {p : ℕ} [Fact p.Prime]

theorem norm_sum_lt (L : Multiset (PadicAlgCl p)) (h : ∀ x ∈ L, ‖x‖ < 1) : ‖L.sum‖ < 1 := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    rw [Multiset.sum_cons]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (h a (Multiset.mem_cons_self _ _)) ?_)
    exact ih fun x hx => h x (Multiset.mem_cons_of_mem hx)

theorem ultra_sum (L : Multiset (PadicAlgCl p)) (h1 : ∀ x ∈ L, ‖x‖ ≤ 1)
    (h2 : (L.filter fun x => ‖x‖ = 1).card ≤ 1) :
    ‖L.sum‖ ≤ 1 ∧ (‖L.sum‖ = 1 ↔ ∃ x ∈ L, ‖x‖ = 1) := by
  classical
  by_cases hx : ∃ x ∈ L, ‖x‖ = 1
  · obtain ⟨x, hxL, hx1⟩ := hx
    have hL : L = x ::ₘ L.erase x := (Multiset.cons_erase hxL).symm
    have hrest : ∀ y ∈ L.erase x, ‖y‖ < 1 := by
      intro y hy
      refine lt_of_le_of_ne (h1 y (Multiset.mem_of_mem_erase hy)) fun hy1 => ?_
      have : 2 ≤ (L.filter fun x => ‖x‖ = 1).card := by
        rw [hL, Multiset.filter_cons_of_pos (p := fun x : PadicAlgCl p => ‖x‖ = 1) _ hx1, Multiset.card_cons]
        have : 0 < ((L.erase x).filter fun x => ‖x‖ = 1).card :=
          Multiset.card_pos_iff_exists_mem.2 ⟨y, Multiset.mem_filter.2 ⟨hy, hy1⟩⟩
        omega
      omega
    have hs := norm_sum_lt _ hrest
    have e : ‖L.sum‖ = 1 := by
      rw [hL, Multiset.sum_cons, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hx1]; exact hs.ne'), hx1]
      exact max_eq_left hs.le
    exact ⟨e.le, fun _ => ⟨x, hxL, hx1⟩, fun _ => e⟩
  · simp only [not_exists, not_and] at hx
    have hs := norm_sum_lt L fun x hxL => lt_of_le_of_ne (h1 x hxL) (hx x hxL)
    exact ⟨hs.le, fun h => absurd h hs.ne, fun ⟨x, hxL, h⟩ => absurd h (hx x hxL)⟩

theorem norm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have : (p : PadicAlgCl p) = ((p : ℚ_[p]) : PadicAlgCl p) := by
    exact (map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p).symm
  rw [this, PadicAlgCl.norm_extends, Padic.norm_p]

theorem norm_term (P : PadicAlgCl p) (f c0 : ℕ) (hf : 0 < f) (hP : P ≠ 0) :
    ‖(p : PadicAlgCl p) ^ (f * c0) * P⁻¹‖ =
      (p : ℝ) ^ (-((f : ℝ) * (Real.logb p ‖P‖ / f + c0))) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have ht : 0 < ‖P‖ := norm_pos_iff.2 hP
  have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  rw [norm_mul, norm_pow, norm_inv, norm_p]
  have e1 : ((p : ℝ)⁻¹) ^ (f * c0) = (p : ℝ) ^ (-((f * c0 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hp0.le, Real.rpow_natCast, inv_pow]
  have e2 : ‖P‖⁻¹ = (p : ℝ) ^ (-(Real.logb p ‖P‖)) := by
    rw [Real.rpow_neg hp0.le, Real.rpow_logb hp0 hp.ne' ht]
  rw [e1, e2, ← Real.rpow_add hp0]
  congr 1
  rw [mul_add, mul_div_cancel₀ _ hf']
  push_cast; ring

theorem rpow_le_one_iff' (x : ℝ) (hp : (1 : ℝ) < p) : (p : ℝ) ^ x ≤ 1 ↔ x ≤ 0 := by
  constructor
  · intro h; by_contra h'; push Not at h'
    exact absurd h (not_le.2 (Real.one_lt_rpow hp h'))
  · intro h; exact Real.rpow_le_one_of_one_le_of_nonpos hp.le h

theorem rpow_eq_one_iff' (x : ℝ) (hp : (1 : ℝ) < p) : (p : ℝ) ^ x = 1 ↔ x = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy x 0 with h' | h' | h'
    · exact absurd h (Real.rpow_lt_one_of_one_lt_of_neg hp h').ne
    · exact h'
    · exact absurd h (Real.one_lt_rpow hp h').ne'
  · rintro rfl; simp

theorem term_facts (P : PadicAlgCl p) (f c0 : ℕ) (hf : 0 < f) (hc : 0 < c0) :
    (0 ≤ Real.logb p ‖P‖ / f + c0 → ‖(p : PadicAlgCl p) ^ (f * c0) * P⁻¹‖ ≤ 1) ∧
    (‖(p : PadicAlgCl p) ^ (f * c0) * P⁻¹‖ = 1 ↔ Real.logb p ‖P‖ / f + c0 = 0) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  by_cases hP : P = 0
  · subst hP
    have : Real.logb p ‖(0 : PadicAlgCl p)‖ / f + c0 = c0 := by simp
    rw [this]
    have hc' : (0 : ℝ) < c0 := by exact_mod_cast hc
    simp [hc'.ne']
  · rw [norm_term P f c0 hf hP, rpow_le_one_iff' _ hp, rpow_eq_one_iff' _ hp]
    constructor
    · intro h; nlinarith
    · constructor
      · intro h
        rcases mul_eq_zero.1 (neg_eq_zero.1 h) with h | h
        · exact absurd h hf'.ne'
        · exact h
      · intro h; rw [h]; simp

theorem esymm_inv (R : Multiset (PadicAlgCl p)) (i f c0 : ℕ) :
    (p : PadicAlgCl p) ^ (f * c0) * (R.map (·⁻¹)).esymm i =
      ((R.powersetCard i).map fun S => (p : PadicAlgCl p) ^ (f * c0) * S.prod⁻¹).sum := by
  rw [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, Multiset.sum_map_mul_left]
  congr 2
  refine Multiset.map_congr rfl fun S _ => ?_
  simp only [Function.comp_apply]
  exact Multiset.prod_map_inv' S

theorem core (R : Multiset (PadicAlgCl p)) (i f c0 : ℕ) (hf : 0 < f) (hc : 0 < c0) (s : Multiset ℝ)
    (hs : s = (R.powersetCard i).map fun S => Real.logb p ‖S.prod‖ / f + c0)
    (h1 : ∀ x ∈ s, 0 ≤ x) (h2 : s.count 0 ≤ 1) :
    ‖(p : PadicAlgCl p) ^ (f * c0) * (R.map (·⁻¹)).esymm i‖ ≤ 1 ∧
      (‖(p : PadicAlgCl p) ^ (f * c0) * (R.map (·⁻¹)).esymm i‖ = 1 ↔ (0 : ℝ) ∈ s) := by
  classical
  rw [esymm_inv]
  set M := R.powersetCard i
  set u : Multiset (PadicAlgCl p) → PadicAlgCl p := fun S => (p : PadicAlgCl p) ^ (f * c0) * S.prod⁻¹
  set x : Multiset (PadicAlgCl p) → ℝ := fun S => Real.logb p ‖S.prod‖ / f + c0
  have hT := fun S : Multiset (PadicAlgCl p) => term_facts (p := p) S.prod f c0 hf hc
  have hx : ∀ S ∈ M, 0 ≤ x S := fun S hS => h1 _ (hs ▸ Multiset.mem_map_of_mem _ hS)
  have hb : ∀ v ∈ M.map u, ‖v‖ ≤ 1 := by
    intro v hv
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hv
    exact (hT S).1 (hx S hS)
  have hcard : ((M.map u).filter fun v => ‖v‖ = 1).card ≤ 1 := by
    rw [Multiset.filter_map, Multiset.card_map]
    refine le_trans (le_of_eq ?_) h2
    rw [hs, Multiset.count_map]
    congr 1
    refine Multiset.filter_congr fun S _ => ?_
    simp only [Function.comp_apply]
    rw [(hT S).2, eq_comm]
  obtain ⟨k1, k2⟩ := ultra_sum (M.map u) hb hcard
  refine ⟨k1, k2.trans ⟨fun ⟨v, hv, h⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hv
    rw [hs]; exact Multiset.mem_map.2 ⟨S, hS, ((hT S).2.1 h)⟩
  · rw [hs] at h
    obtain ⟨S, hS, h⟩ := Multiset.mem_map.1 h
    exact ⟨u S, Multiset.mem_map_of_mem _ hS, (hT S).2.2 h⟩

theorem core' (Ps : Multiset (PadicAlgCl p)) (f c0 : ℕ) (hf : 0 < f) (hc : 0 < c0) (s : Multiset ℝ)
    (hs : s = Ps.map fun P => Real.logb p ‖P‖ / f + c0)
    (h1 : ∀ x ∈ s, 0 ≤ x) (h2 : s.count 0 ≤ 1) :
    ‖(p : PadicAlgCl p) ^ (f * c0) * (Ps.map (·⁻¹)).sum‖ ≤ 1 ∧
      (‖(p : PadicAlgCl p) ^ (f * c0) * (Ps.map (·⁻¹)).sum‖ = 1 ↔ (0 : ℝ) ∈ s) := by
  classical
  rw [← Multiset.sum_map_mul_left]
  set u : PadicAlgCl p → PadicAlgCl p := fun P => (p : PadicAlgCl p) ^ (f * c0) * P⁻¹
  set x : PadicAlgCl p → ℝ := fun P => Real.logb p ‖P‖ / f + c0
  have hT := fun P : PadicAlgCl p => term_facts (p := p) P f c0 hf hc
  have hx : ∀ P ∈ Ps, 0 ≤ x P := fun P hP => h1 _ (hs ▸ Multiset.mem_map_of_mem _ hP)
  have hb : ∀ v ∈ Ps.map u, ‖v‖ ≤ 1 := by
    intro v hv
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hv
    exact (hT P).1 (hx P hP)
  have hcard : ((Ps.map u).filter fun v => ‖v‖ = 1).card ≤ 1 := by
    rw [Multiset.filter_map, Multiset.card_map]
    refine le_trans (le_of_eq ?_) h2
    rw [hs, Multiset.count_map]
    congr 1
    refine Multiset.filter_congr fun P _ => ?_
    simp only [Function.comp_apply]
    rw [(hT P).2, eq_comm]
  obtain ⟨k1, k2⟩ := ultra_sum (Ps.map u) hb hcard
  refine ⟨k1, k2.trans ⟨fun ⟨v, hv, h⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hv
    rw [hs]; exact Multiset.mem_map.2 ⟨P, hP, ((hT P).2.1 h)⟩
  · rw [hs] at h
    obtain ⟨P, hP, h⟩ := Multiset.mem_map.1 h
    exact ⟨u P, Multiset.mem_map_of_mem _ hP, (hT P).2.2 h⟩

theorem slope_shift (P : PadicAlgCl p) (f c0 : ℕ) (hf : 0 < f) (hP : P ≠ 0) :
    Real.logb p ‖((p : PadicAlgCl p) ^ (f * c0))⁻¹ * P‖ / f = Real.logb p ‖P‖ / f + c0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  have ht : 0 < ‖P‖ := norm_pos_iff.2 hP
  rw [norm_mul, norm_inv, norm_pow, norm_p, inv_pow, inv_inv, Real.logb_mul (by positivity) ht.ne',
    Real.logb_pow, Real.logb_self_eq_one hp, add_div]
  field_simp
  push_cast; ring

end ArtinGaloisProofs.B3break
