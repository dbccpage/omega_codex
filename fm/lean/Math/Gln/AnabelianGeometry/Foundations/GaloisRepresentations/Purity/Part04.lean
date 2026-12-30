import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Purity.GenericPurity
import Gln.AnabelianGeometry.Foundations.Algebra.SymmetricFunctions.Algebraicity
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution
theorem purity_in_all_dimensions_of_curve_purity : Pts → Pull → Lin → Nrm → P1 → P2 → P3 → IrreducibleSystemPureWeightZero := by
  intro hP hL _ hM h1 h2 h3 ka kb _ _ _ l _ A _ _ _ a R hb hN hs hd hu n hn z hz
  obtain ⟨g, hg⟩ := GenericPurity.exists_frb_of_mem_PQ hP hb hN hz
  refine ⟨by rw [GenericPurity.ev_eq hP hb hN hu hz.1 hg, GenericPurity.card_system_eigenvalues], fun x hx => ?_⟩
  suffices H : ∀ io : LadicAlgebraicClosure₂ l →+* ℂ, ‖io x‖ = 1 by
    have : Algebra.IsAlgebraic ℚ HR.Qb := AlgebraicClosure.isAlgebraic ℚ
    let j : HR.Qb →ₐ[ℚ] PadicAlgCl l := IsAlgClosed.lift
    obtain ⟨y, rfl⟩ := algebraicity_holds l j.toRingHom x H
    exact ⟨H, (this.1 y).algHom j⟩
  intro io
  obtain ⟨a', a1, a2, -, -, -, a3⟩ := h2 ka kb l A a R hb hN hs hd hu
  obtain ⟨D, _, _, _, f, y, d1, d2, d3, rfl⟩ := h3 ka kb l A a a' z hb hN.2.1 a2 hz.1
  have := d1.2.1
  obtain ⟨T, t1, -, t2⟩ := hL ka kb l A D f a (f a) R hb hN d1 dvd_rfl hu
  obtain ⟨L, c3, c4⟩ := GenericPurity.cons T
  have c5 : ∀ g x, x ∈ GenericPurity.rt T g ↔ ∃ i, x ∈ GenericPurity.rt (L.get i) g := fun g x => by
    rw [c4, show L.map (GenericPurity.rt · g) = List.ofFn fun i => GenericPurity.rt (L.get i) g from (congrArg _ (List.ofFn_get L).symm).trans List.map_ofFn, List.sum_ofFn, Multiset.mem_sum]; simp
  have pT : GenericPurity.IsPureOfModulus ka kb T (f a) io 1 := fun n hn z hz g hg x hx => by
    obtain ⟨i, hx⟩ := (c5 _ _).1 hx
    have hT := c3 _ (L.get_mem i)
    obtain ⟨s, s0, hp⟩ := GenericPurity.exists_pos_pu_of_simple hP hM h1 hb d1 d2 hT.1 (hT.2.unr t1) io
    obtain ⟨m, hm, u, hu'⟩ := GenericPurity.pt_ex hb d3
    have hu2 := GenericPurity.mem_PQ_of_dvd (map_dvd f a1) hu'
    obtain ⟨g', hg'⟩ := GenericPurity.exists_frb_of_mem_PQ hP hb d1 hu2
    obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.1 (hT.1.1.trans (GenericPurity.card_system_eigenvalues (L.get i) g'⁻¹).ge)
    have e1 := hp m hm u hu2.1 g' hg' w hw
    have e2 := (c5 _ _).2 ⟨i, hw⟩
    rw [← GenericPurity.ev_eq hP hb d1 t1 hu2.1 hg', t2 m hm u hu2.1 hu2.2] at e2
    have e3 := a3 io m hm (u.comp f) hu'.1 w e2
    rw [e1, zero_mul, Real.rpow_zero, ← pow_mul, pow_eq_one_iff_of_nonneg s0.le (by omega)] at e3
    rw [hp n hn z hz g hg x hx, e3]
  obtain ⟨m, hm, hy⟩ := GenericPurity.rat_ex hb y
  have e := pT.ev (Nat.mul_pos hn hm) (z := y) hz.1 (x ^ m) (by
    rw [t2 _ (Nat.mul_pos hn hm) y hz.1 (mul_comm m n ▸ (GenericPurity.mem_PQ_mul (a := f a) ⟨hz.1, hy⟩ n).2), GenericPurity.ev_pow hP hb hN hu hz]
    exact Multiset.mem_map_of_mem _ hx)
  rwa [map_pow, norm_pow, one_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)] at e
end PadicSections.G.PurityGeneralLinear
