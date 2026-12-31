import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField

open Filter Complex Topology
open scoped ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements

theorem exps_ne {g : ℝ → ℂ} (h : Fast g) : ∀ᶠ x in atTop, g x ≠ 0 := by
  obtain ⟨c, hc, h⟩ := h
  have : Tendsto g atTop (𝓝 c) := by simpa using (h 0).add_const c
  exact this.eventually_ne hc

theorem exps_left (m : Multiset ℂ) (s : ℂ) : ((m.map (1 - ·) + m.map (2 - ·)).map fun z => s - z).prod =
    (m.map fun z => (s - 1 + z) * (s - 2 + z)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_cons, Multiset.prod_cons] at ih ⊢
    rw [← ih]; ring

theorem exps_right (μ : Multiset ℂ) (s : ℂ) : (μ.map (s - 2 + ·)).prod * conj (μ.map (conj (1 - s) + ·)).prod =
    (-1) ^ μ.card * ((μ.map (2 - ·) + μ.map fun w => 1 + conj w).map fun z => s - z).prod := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, map_mul] at ih ⊢
    rw [map_add, conj_conj]
    linear_combination (s - 2 + a) * (1 - s + conj a) * ih

theorem s_exps : St_exps := by
  intro step cmp fast poly μ H m hμ hE hR z hz
  obtain ⟨A, B, N, D, c, hS⟩ := step μ H hμ hE
  obtain ⟨K, hK⟩ := cmp _ _ _ _ _ _ m hS hR
  obtain ⟨n0, n2, n3⟩ := fast.2 N
  obtain ⟨d0, d2, d3⟩ := fast.2 D
  have hg := (fast.1 _ _ (fast.1 _ _ (fast.1 _ _ n2 d0).1 n3).1 (fast.1 _ _ (fast.1 _ _ n0 d2).1 d3).1).2
  have key := poly _ (m.map (1 - ·) + m.map (2 - ·)) (μ.map (2 - ·) + μ.map fun w => 1 + conj w) (K * c * conj c * (-1) ^ μ.card) hg <| by
    filter_upwards [exps_ne n0, exps_ne n3, exps_ne d2, exps_ne d3] with x a0 a3 b2 b3
    obtain ⟨-, a3⟩ := div_ne_zero_iff.1 a3
    obtain ⟨b1, b3⟩ := div_ne_zero_iff.1 b3
    have h1 := hK x
    have h2 : st (fun s => c * (μ.map (s + ·)).prod) (1 - x) = conj c * conj (μ.map (conj (1 - (x : ℂ)) + ·)).prod := map_mul _ _ _
    rw [h2] at h1
    rw [exps_left, mul_assoc (K * c * conj c), ← exps_right]
    generalize (m.map fun z => ((x : ℂ) - 1 + z) * (x - 2 + z)).prod = M at h1 ⊢
    generalize (μ.map ((x : ℂ) - 2 + ·)).prod = P at h1 ⊢
    generalize conj (μ.map (conj (1 - (x : ℂ)) + ·)).prod = P' at h1 ⊢
    field_simp
    linear_combination h1
  have hm : 1 - z ∈ m.map (1 - ·) + m.map (2 - ·) := Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ hz))
  rw [key, Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hm
  rcases hm with ⟨w, hw, h⟩ | ⟨w, hw, h⟩ <;> obtain ⟨j, hj⟩ := hμ w hw <;> have h' := congrArg re h
  · refine ⟨j - 2, ?_⟩
    simp only [sub_re, one_re, re_ofNat] at h'
    push_cast; linarith
  · refine ⟨-j, ?_⟩
    simp only [sub_re, add_re, one_re, conj_re] at h'
    push_cast; linarith

end GeneralLinearForms.LanglandsGroupStatements
