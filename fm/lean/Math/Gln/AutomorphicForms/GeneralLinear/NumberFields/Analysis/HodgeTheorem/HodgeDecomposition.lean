import Gln.AutomorphicForms.GeneralLinear.NumberFields.Analysis.HodgeTheorem.HodgeStar

open Filter MeasureTheory ComplexConjugate Set Arakelov.Hodge Arakelov.Hodge.Ext

noncomputable section
namespace GeneralLinearForms.KahlerHodge
open Hodge

theorem s_hodge : St_hodge := by
  intro h3 h4 h5 h6 h7 h8 h9 h10 n X _ _ _ _ _ M hi ht
  have l := h3 n X M hi ht
  obtain ⟨O⟩ := h4 n X M hi ht l
  obtain ⟨μ, v⟩ := h5 n X M hi ht l O
  obtain ⟨δ, A⟩ := h6 n X M hi ht l O μ v
  have harm := h10 h9 n X M hi ht l O μ δ v A (h8 n X M hi ht l O μ _ v (h7 n X M hi ht l O _ A.dirac))
  have part (r a) (c : M.D a = 0) (d : M.IsDeg r a) : ∃ g u, a = g + M.D u ∧ M.D g = 0 ∧ δ g = 0 ∧ M.IsDeg r g := by
    obtain ⟨s, h, ⟨u, e⟩, k⟩ := harm a c
    refine ⟨∑ t ∈ s, h t, u, by rw [e, add_sub_cancel], ?_, ?_, isDeg_sum fun t m => (k t m).2.2.2 r d ▸ isDeg (k t m).2.2.1⟩
    all_goals rw [map_sum]
    exacts [Finset.sum_eq_zero fun t m => (k t m).1, Finset.sum_eq_zero fun t m => (k t m).2.1]
  refine ⟨fun r a c d => ?_, fun r a c d ne => ?_⟩
  · obtain ⟨s, h, e, k⟩ := harm a c
    rw [← sub_add_cancel a (∑ t ∈ s, h t)]
    exact Submodule.add_mem_sup e (Submodule.sum_mem _ fun t m => Submodule.subset_span ⟨(k t m).1, _, _, (k t m).2.2.2 r d, (k t m).2.2.1⟩)
  obtain ⟨a, u, rfl, c, co, d⟩ := part r a c d
  replace ne : a ≠ 0 := fun e => ne ⟨u, by rw [e, zero_add]⟩
  let T := innerLinear l O v (M.k ^ n)
  have Te (y) : T y = ∫ x, top (y.1 x) ∂μ := integral_congr_ae (.of_forall fun x => congrArg (ip · _) (k_pow x))
  have Td (y) : T (M.D y) = 0 := (Te _).trans (v.stokes y)
  have star (a) : ∃ b, (∀ y, T (b * y) = M.inn μ a y) ∧ ∀ y, T (y * O.S (-1) b) = M.inn μ a y := by
    obtain ⟨b, hb⟩ := exists_star hi ht l O a
    refine ⟨b, fun y => (Te _).trans (integral_congr_ae (.of_forall fun x => hb x _)), fun y => (Te _).trans (integral_congr_ae (.of_forall fun x => ?_))⟩
    change top (y.1 x * (O.S (-1) b).1 x) = ip _ _
    rw [ht.top_comm, ← O.S_eq, par_par, hb]
  obtain ⟨b, hb, -⟩ := star a
  have cb : M.D b = 0 := by
    obtain ⟨e, -, he⟩ := star (M.D (O.S (-1) b))
    have := Td (O.S (-1) b * O.S (-1) e)
    rw [O.leibniz, map_add, he, par_par, hb, ← conj_inn_symm (M.D _) a, A.adj _ a, co, show M.inn μ _ 0 = 0 from (innerLinear l O v _).map_zero, map_zero, add_zero] at this
    have z := eq_zero_of_inn_self_eq_zero hi l O v this
    rw [d_par, neg_eq_zero] at z
    rw [← par_par O (M.D b), z, map_zero]
  obtain ⟨p, q, b, cb, tb, nb⟩ : ∃ p q b, M.D b = 0 ∧ M.IsType p q b ∧ T (b * a) ≠ 0 := by
    obtain ⟨s, h, ⟨u, e⟩, k⟩ := harm b cb
    by_contra! z
    have := Td (u * a)
    rw [O.leibniz, c, mul_zero, add_zero, e, sub_mul, map_sub, Finset.sum_mul, map_sum, Finset.sum_eq_zero fun t m => z _ _ _ (k t m).1 (k t m).2.2.1, sub_zero, hb] at this
    exact ne (eq_zero_of_inn_self_eq_zero hi l O v this)
  have dg : M.IsDeg (2 * n) (b * a) := by
    have e (x) : scale 2 ((b * a).1 x) = ((2 : ℂ) ^ (p + q) * 2 ^ r) • (b * a).1 x := by
      change scale 2 (b.1 x * a.1 x) = _ • (b.1 x * a.1 x)
      rw [map_mul, isDeg tb, d, smul_mul_smul_comm]
    obtain ⟨x, hx⟩ : ∃ x, top ((b * a).1 x) ≠ 0 := by
      by_contra! z
      exact nb (by simp only [Te, z, integral_zero])
    have := top_scale ht ((b * a).1 x)
    rw [e, top, exteriorInner_smul_right] at this
    intro y
    rw [e, mul_right_cancel₀ hx this]
  obtain ⟨g, w, e, cg, δg, dg⟩ := part _ (b * a) (by rw [O.leibniz, cb, c]; simp) dg
  choose f hf using fun x => ht.line _ (dg x)
  have fn : M.Fn f := by
    convert M.Ω.smul_mem (O.innerProductMem (M.k ^ n) g) (top (om n ^ n))⁻¹ using 1
    refine (iff_of_eq (congrArg (· ∈ M.Ω) (funext fun x => ?_)))
    have := ht.ne
    rw [top] at this
    rw [Pi.smul_apply, smul_smul]
    beta_reduce
    rw [k_pow, hf, exteriorInner_smul_right, top]
    congr 1
    field_simp
  have eg : g = ⟨_, fn⟩ * M.k ^ n := Subtype.ext (funext fun x => by
    change _ = (f x • 1) * (M.k ^ n).1 x
    rw [hf, k_pow, smul_mul_assoc, one_mul])
  refine ⟨p, q, b, ⟨_, fn⟩, cb, tb, Subtype.ext (funext fun x => ?_), fun z x => by simp, fun z => nb ?_, w + O.S (-1) b * u, ?_⟩
  · have := A.dirac f fn (M.k ^ n) x
    rw [← eg, LinearMap.add_apply, LinearMap.add_apply, cg, δg, d_pow O, A.vol, k_pow, ι_vol ht] at this
    exact (l.d_fn fn x).trans (ι_eq_zero hi ht (by simpa using this))
  · rw [e, map_add, Td, eg, z]; simp
  · rw [map_add, O.leibniz, d_par, cb, par_par, mul_add, e, ← eg, map_zero, neg_zero, zero_mul, zero_add]; abel

end GeneralLinearForms.KahlerHodge
