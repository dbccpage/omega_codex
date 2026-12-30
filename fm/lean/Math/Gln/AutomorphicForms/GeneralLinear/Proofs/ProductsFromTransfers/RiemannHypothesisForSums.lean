import Gln.AutomorphicForms.GeneralLinear.Proofs.ProductsFromTransfers.RiemannHypothesisOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.RiemannHypothesisSumsOfForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ProductsFromTransfers

theorem main : GeneralLinearForms.RankinSelbergIntegrals.St_ok0 → GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.EulerProductPoles.AllFieldsEulerProductRules → RiemannHypothesisUnshiftedSums := by
  intro hok _ heulApi k _ _ S mm G hrh0 hmm hE hGm s hs hGs
  have hrh : satakeSystemTheory.CuspidalRiemannHypothesis k := fun S a L ⟨f, hf⟩ => hrh0 f S a L hf
  have apik := hok.api k
  have hEk : GeneralLinearForms.EulerProductPoles.EulerProductRules k := heulApi k
  set M : Multiset (ℝ × Sys k) := mm.map fun b => ((0 : ℝ), b) with hM
  have hM0 : ∀ x ∈ M, x.1 = 0 := by
    intro x hx; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.1 hx; rfl
  have hcusp : ∀ x ∈ M, satakeSystemTheory.Cusp S x.2 := by
    intro x hx; obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx; exact hmm b hb
  have hG : ∀ x : ℝ × Sys k, ∃ f : ℂ → ℂ, x ∈ M → (IsEuler S (fun v => eulerFactorPolynomial (x.2 v)) f ∧
      MeromorphicOn f {s | 1 / 2 < s.re} ∧ ∀ z : ℂ, 2 < z.re → AnalyticAt ℂ f z) := by
    intro x
    by_cases hx : x ∈ M
    · obtain ⟨H, u, n, hH, -, hEu, -⟩ := hok.g3 k S x.2 one (hcusp x hx) (apik.one S)
      refine ⟨fun s => H s / (s - 1 - u * I) ^ n, fun _ => ⟨?_, (meromorphicOn_and_analyticAt_div_pole_pow hH).1, (meromorphicOn_and_analyticAt_div_pole_pow hH).2⟩⟩
      refine hEk.congr S _ _ _ _ (fun v _ => ?_) (fun _ _ => rfl) hEu
      simp [SatakeSystemBackground.ten, cj, one]
      rw [Multiset.bind_singleton, Multiset.map_id']
    · exact ⟨0, fun h => absurd h hx⟩
  choose Lx hLx using hG
  set P : ℂ → ℂ := fun z => (M.map fun x => Lx x (z - x.1)).prod with hP
  have hfar : ∀ z : ℂ, 2 < z.re → G z = P z := by
    intro z hz
    refine (hE z hz).unique ?_
    refine hEk.prod S (fun v => mm.bind (· v)) M Lx z (fun v hv => ?_) (fun x hx => ⟨(hLx x hx).1, ?_⟩)
    · rw [hM]
      simp [Multiset.bind_map]
    · rw [hM0 x hx]; linarith
  have hfac : ∀ x ∈ M, ∀ z : ℂ, 1 / 2 < z.re →
      MeromorphicAt (fun z => Lx x (z - x.1)) z ∧ meromorphicOrderAt (fun z => Lx x (z - x.1)) z ≤ 0 := by
    intro x hx z hz
    have hw : 1 / 2 < (z - x.1).re := by rw [hM0 x hx]; simpa using hz
    constructor
    · exact meromorphicAt_fun_comp_sub_const_iff_meromorphicAt.2 ((hLx x hx).2.1 _ hw)
    · rw [meromorphicOrderAt_fun_comp_sub_const_eq_meromorphicOrderAt]
      exact riemannHypothesis_ord hrh (hcusp x hx) (hLx x hx).1 (hLx x hx).2.1 (hLx x hx).2.2 hw
  have hDm : MeromorphicOn (fun z => G z - P z) {z : ℂ | 1 / 2 < z.re} :=
    fun z hz => (hGm z hz).fun_sub
      (mprod_mero M (fun x z => Lx x (z - x.1)) z (fun x hx => hfac x hx z hz)).1
  have hx0U : ((3 : ℝ) : ℂ) ∈ {z : ℂ | 1 / 2 < z.re} := by
    show 1 / 2 < ((3 : ℝ) : ℂ).re; simp; norm_num
  have hx0 : meromorphicOrderAt (fun z => G z - P z) ((3 : ℝ) : ℂ) = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have h1 : ∀ᶠ z in 𝓝 (((3 : ℝ) : ℂ)), 2 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
    filter_upwards [nhdsWithin_le_nhds h1] with z hz
    rw [hfar z hz, sub_self]
  have hsD : meromorphicOrderAt (fun z => G z - P z) s = ⊤ := by
    by_contra h
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected hDm
      (convex_halfSpace_re_gt _).isPreconnected hs hx0U h hx0
  have hLP : G =ᶠ[𝓝[≠] s] P := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 hsD] with z hz
    exact sub_eq_zero.1 hz
  have hord : meromorphicOrderAt G s ≤ 0 := by
    rw [meromorphicOrderAt_congr hLP]
    exact (mprod_mero M (fun x z => Lx x (z - x.1)) s (fun x hx => hfac x hx s hs)).2
  rw [hGs.meromorphicOrderAt_eq] at hord
  intro h0
  have hne : analyticOrderAt G s ≠ 0 := fun h => (hGs.analyticOrderAt_eq_zero.1 h) h0
  by_cases htop : analyticOrderAt G s = ⊤
  · rw [htop, ENat.map_top] at hord; exact absurd hord (by simp)
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
    rw [← hn, ENat.map_natCast] at hord
    have h1 : (n : ℤ) ≤ 0 := by exact_mod_cast hord
    have hn0 : n = 0 := by omega
    exact hne (by rw [← hn, hn0]; simp)

end GeneralLinearForms.Proofs₂.RiemannHypothesisSumsOfForms
