import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part14
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X
open Polynomial

theorem splits_of_natDegree_le_of_irreducible_linear {K : Type} [Field K] (d : ℕ)
    (h : ∀ p : K[X], Irreducible p → p.natDegree ≤ d → p.natDegree = 1) (p : K[X]) :
    p.natDegree ≤ d → p.Splits := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro _; simp
  | h₂ x hx => intro _; exact Splits.of_natDegree_le_one (by rw [natDegree_eq_zero_of_isUnit hx]; simp)
  | h₃ a q ha hq ih =>
    intro hd
    rw [natDegree_mul hq.ne_zero ha] at hd
    exact (Splits.of_natDegree_le_one (h q hq.irreducible (by omega)).le).mul (ih (by omega))

theorem rt_holds₂ : SmallPolynomialsSplit := by
  intro K _ ι d h p hp hd
  have hs := splits_of_natDegree_le_of_irreducible_linear d h p hd
  refine ⟨hs, fun z hz => ?_⟩
  have hz' : z ∈ (p.map ι).roots := by
    rw [mem_roots (map_ne_zero hp), IsRoot, eval_map]; exact hz
  rw [hs.roots_map] at hz'
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz'
  exact ⟨x, (mem_roots hp).1 hx, rfl⟩

theorem assembly_sq : SquarePathsHomotopic := by
  intro Y _ F b r t l h
  let e : ∀ (f : C(unitInterval, unitInterval × unitInterval)), Path (f 0) (f 1) := fun f => ⟨f, rfl, rfl⟩
  let fb : C(unitInterval, unitInterval × unitInterval) := ⟨fun s => (s, 0), by fun_prop⟩
  let ft : C(unitInterval, unitInterval × unitInterval) := ⟨fun s => (s, 1), by fun_prop⟩
  let fl : C(unitInterval, unitInterval × unitInterval) := ⟨fun s => (0, s), by fun_prop⟩
  let fr : C(unitInterval, unitInterval × unitInterval) := ⟨fun s => (1, s), by fun_prop⟩
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have H := cls_hom (SimplyConnectedSpace.paths_homotopic ((e fl).trans (e ft)) ((e fb).trans (e fr)))
  have H2 := congrArg (profinitePathMap F) H
  rw [cls_trans, cls_trans, map_mul, map_mul, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map, gmap_cls_eq_cls_map] at H2
  have e1 : curveClass₂ t = cls ((e ft).map F.continuous) := cls_congr _ _ fun s => (h s).2.1
  have e2 : curveClass₂ l = cls ((e fl).map F.continuous) := cls_congr _ _ fun s => (h s).2.2.1
  have e3 : curveClass₂ r = cls ((e fr).map F.continuous) := cls_congr _ _ fun s => (h s).2.2.2
  have e4 : curveClass₂ b = cls ((e fb).map F.continuous) := cls_congr _ _ fun s => (h s).1
  rw [e1, e2, e3, e4]
  exact H2

theorem baseSectionImplication_holds : baseSectionImplication := by
  intro fib Z I _ _ τ s hs z u hu p hp
  have hc : (PuncturedLineFamily.pr τ).comp s = ContinuousMap.id Z := ContinuousMap.ext hs
  have h1 : profinitePathMap s (profinitePathMap (PuncturedLineFamily.pr τ) p) ∈ P (s z) (s z) := by
    have := P.map s (P.map (PuncturedLineFamily.pr τ) hp); rwa [hs] at this
  obtain ⟨l, hl, e⟩ := ((fib Z I τ).2 z u u).surjOn (a := p * (profinitePathMap s (profinitePathMap (PuncturedLineFamily.pr τ) p))⁻¹)
    ⟨by rw [hu]; exact P.mul hp (P.inv h1), by
      rw [map_mul, map_inv, ← profinitePathMap_comp (PuncturedLineFamily.pr τ) s, hc, gmap_id_apply, mul_inv_cancel]⟩
  exact ⟨l, hl, by rw [e]; group⟩

theorem deltaClauseOne_holds : deltaClauseOne := by
  intro rt K _ ι d f _ _ _ _ hs D g t p q hd hh ht h1 h2 h0
  by_cases a : g.1 = 0
  · by_cases b : g.2.1 = 0
    · obtain ⟨n, hr⟩ := hh.2.2 a b
      simp only [a, b, map_zero, zero_mul, zero_add] at h0
      obtain ⟨x, hx, e⟩ := (rt K ι d hs _ n hd).2 t h0
      exact ht ⟨x, hr x hx, e.symm⟩
    · have hb : ι g.2.1 ≠ 0 := (map_ne_zero ι).2 b
      refine h1 a b _ (hh.2.1 a b) ?_
      simp only [a, map_zero, zero_mul, zero_add] at h0
      rw [eval₂_mul, eval₂_C, map_neg, map_inv₀]
      field_simp
      linear_combination h0
  · have ha : ι g.1 ≠ 0 := (map_ne_zero ι).2 a
    refine h2 a _ (hh.1 a) ?_
    simp only
    rw [eval₂_mul, eval₂_C, map_div₀, map_neg, map_neg, map_inv₀]
    field_simp
    linear_combination h0

end PadicSections.GrothendieckTeichmullerTheory.X
