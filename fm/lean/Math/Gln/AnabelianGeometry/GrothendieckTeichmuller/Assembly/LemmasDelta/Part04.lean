import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X.D

open Classical in
theorem exists_lam_cnt_rp_sib {N J : Type} [Finite J] [Nontrivial J] (K : J ↪ N) (e : N → ℂ)
    (hi : Function.Injective fun j => e (K j)) (hr : ∀ n, ∃ j, e n = e (K j)) :
    ∃ L : List (Set N), Lam L ∧ (∀ i j, (if e i = e j then (1 : ℤ) else 0) = 0 + cnt L 1 i j) ∧
      IsChildRepresentative L Set.univ K ∧ ∀ i j, Sib L Set.univ i j → e i = e j := by
  let _ := Fintype.ofFinite J
  let A : J → Set N := fun j => {n | e n = e (K j)}
  let L := (Finset.univ : Finset J).toList.map A
  have hL : ∀ B, B ∈ L ↔ ∃ j, A j = B := fun B => by simp [L]
  have hs : ∀ i j, Sib L Set.univ i j ↔ e i = e j := by
    intro i j
    constructor
    · rintro (rfl | ⟨B, hB, -, h1, h2⟩)
      · rfl
      · obtain ⟨m, rfl⟩ := (hL B).1 hB
        exact Eq.trans h1 (Eq.symm h2)
    · intro h
      obtain ⟨m, hm⟩ := hr j
      obtain ⟨m', hm'⟩ := exists_ne m
      refine Or.inr ⟨A m, (hL _).2 ⟨m, rfl⟩, Set.ssubset_univ_iff.2 fun hu => ?_, h.trans hm, hm⟩
      have : K m' ∈ A m := hu ▸ Set.mem_univ _
      exact hm' (hi this)
  refine ⟨L, ?_, ?_, ⟨Or.inr rfl, fun _ => trivial, fun i _ => ?_⟩, fun i j => (hs i j).1⟩
  · intro B hB C hC
    obtain ⟨m, rfl⟩ := (hL B).1 hB
    obtain ⟨m', rfl⟩ := (hL C).1 hC
    by_cases h : m = m'
    · subst h; exact Or.inl subset_rfl
    · exact Or.inr (Or.inr (Set.disjoint_left.2 fun n h1 h2 => h (hi (Eq.trans (Eq.symm h1) h2))))
  · intro i j
    obtain ⟨m, hm⟩ := hr i
    simp only [cnt, L, List.map_map, zero_add]
    rw [Finset.sum_map_toList, Finset.sum_eq_single m]
    · simp only [Function.comp, A, Set.mem_ofPred_eq, hm, true_and, Pi.one_apply, eq_comm]
    · intro b _ hb
      exact if_neg fun h => hb (hi (Eq.trans (Eq.symm h.1) hm))
    · simp
  · obtain ⟨m, hm⟩ := hr i
    exact ⟨m, (hs _ _).2 hm, fun b hb => hi (((hs _ _).1 hb).symm.trans hm)⟩

open Classical in
theorem asy_of_hasDerivAt_sub_ne_zero {N : Type} (f : ℂ → N → ℂ) (hc : Continuous f)
    (ho : ∀ i j, i ≠ j → f 0 i = f 0 j → ∃ l ≠ 0, HasDerivAt (fun z => f z i - f z j) l 0) :
    ModuliFrameLemmas.IsAsymptoticToMonomials f fun i j => if f 0 i = f 0 j then 1 else 0 := by
  intro i j hij
  by_cases h : f 0 i = f 0 j
  · obtain ⟨l, hl, hd⟩ := ho i j hij h
    refine ⟨l, hl, (hasDerivAt_iff_tendsto_slope.1 hd).congr fun z => ?_⟩
    simp [slope_def_field, h]
  · refine ⟨_, sub_ne_zero.2 h, ?_⟩
    simp only [if_neg h, zpow_zero, div_one]
    have : Continuous fun z => f z i - f z j := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds

theorem exists_small_circle_loop_conj {N : Type} (f : ℂ → N → ℂ) (hc : Continuous f)
    (hi : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z ≠ 0 → Function.Injective (f z)) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (a : PlaneConfiguration N) (ha : a.1 = f 1) (z : G (M N)) (hz : Cv (fun s => f (unitCirclePoint₂ s)) z) :
    ∃ (b : PlaneConfiguration N) (γ : Path b b), (∀ s, (γ s).1 = f (ε * unitCirclePoint₂ s)) ∧
      ∃ R ∈ P (mk a) (mk b), R * z = profinitePathMap mk (cls γ) * R := by
  have hq : ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ s, Function.Injective (f (r * unitCirclePoint₂ s)) := fun r r0 r1 s => by
    have : ‖(r : ℂ) * unitCirclePoint₂ s‖ = r := by
      rw [norm_mul, norm_unitCirclePoint, mul_one, Complex.norm_real, Real.norm_of_nonneg r0.le]
    refine hi _ (by rw [mem_closedBall_zero_iff, this]; exact r1) fun h => ?_
    rw [h, norm_zero] at this
    exact r0.ne this
  have cc := continuous_unitCirclePoint
  let F : ℝ → ℝ → N → ℂ := fun r s => f (((1 - (1 - ε) * r : ℝ) : ℂ) * unitCirclePoint₂ s)
  have hF : ∀ (r : unitInterval) (s : ℝ), Function.Injective (F r s) := fun r s =>
    hq _ (by nlinarith [r.2.1, r.2.2]) (by nlinarith [r.2.1, r.2.2]) s
  let b : PlaneConfiguration N := ⟨f (ε * unitCirclePoint₂ 0), hq ε h0 h1 0⟩
  let γ : Path b b :=
    { toFun := fun s => ⟨f (ε * unitCirclePoint₂ s), hq ε h0 h1 s⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := rfl
      target' := Subtype.ext (by simp [b, circle_param_zero, circle_param_one]) }
  obtain ⟨R, hR⟩ := exists_curve_class (fun r => F r 0) (by simp only [F]; fun_prop) fun r => hF r 0
  have hγ : Cv (fun s => f (ε * unitCirclePoint₂ s)) (profinitePathMap mk (cls γ)) :=
    ⟨mk.comp γ.toContinuousMap, fun s => ⟨γ s, rfl, rfl⟩, by
      rw [gmap_cls_eq_cls_map]; exact pathClass_eq_curveClass _ _ fun _ => rfl⟩
  refine ⟨b, γ, fun _ => rfl, R, curve_class_mem_paths hR _ _ (by simp [ha, F, circle_param_zero]) (by simp [b, F]), ?_⟩
  exact curve_class_square_comm F (by simp only [F]; fun_prop) (fun r s => hF r s) hz hγ hR hR
    (fun s => by simp [F]) (fun s => by simp [F]) (fun _ => rfl)
    (fun s => by simp [F, circle_param_zero, circle_param_one])

theorem fa_holds₂ : FamilyLoopConjugation := by
  intro H I T _ _ k τ w hA a z ha hz y hy hc h1 h2
  have : Finite I := Finite.of_injective k k.injective
  let f : ℂ → Option T → ℂ := fun z o => o.elim (w z) (τ z)
  have cf : Continuous f := continuous_pi fun o => by
    cases o with
    | none => exact hA.ct.2
    | some t => exact (continuous_apply t).comp hA.ct.1
  have hn : ∀ t, w 0 ≠ τ 0 t := fun t h => by
    obtain ⟨i, hi⟩ := hA.rg t
    exact absurd (@hA.inj0 none (some i) (h.trans hi)) (by simp)
  have asy := asy_of_hasDerivAt_sub_ne_zero f cf (by
    rintro (_ | i) (_ | j) hij h
    · exact (hij rfl).elim
    · exact (hn j h).elim
    · exact (hn i h.symm).elim
    · exact hA.ord i j (fun e => hij (congrArg some e)) h)
  obtain ⟨L, lam, hv, rp, sib⟩ := exists_lam_cnt_rp_sib k.optionMap (f 0)
    (by
      have : (fun j => f 0 (k.optionMap j)) = fun o : Option I => o.elim (w 0) (τ 0 ∘ k) := by
        funext o; cases o <;> rfl
      rw [this]; exact hA.inj0)
    (by
      rintro (_ | t)
      · exact ⟨none, rfl⟩
      · obtain ⟨i, hi⟩ := hA.rg t
        exact ⟨some i, hi⟩)
  obtain ⟨o, ho⟩ := ((H.ord _).1 L lam).1
  obtain ⟨ε, e0, hε⟩ := H.arc _ f _ asy
  have r0 : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  obtain ⟨b, γ, hγ, R, hR, e⟩ := exists_small_circle_loop_conj f cf hA.inj _ r0 (min_le_right _ _) a ha z hz
  obtain ⟨g, tor', hg⟩ := (hε _ b γ (Complex.ofReal_ne_zero.2 r0.ne') (by
    rw [Complex.norm_real, Real.norm_of_nonneg r0.le]
    exact (min_le_left _ _).trans_lt (by linarith)) hγ).1 o L 0 lam ho fun i j _ => hv i j
  rw [hg] at e
  have hy' : R * y * R⁻¹ ∈ ProfiniteFundamentalGroup (mk b) := mem_Pi.2 (P.mul (P.mul hR (mem_Pi.1 hy)) (P.inv hR))
  have hd : R * y * R⁻¹ ∈ dec L (mk b) g := by
    refine (H.tw _ o L _ g tor').2 1 one_pos _ hy' ?_
    have e' : multiTwist L g = R * z * R⁻¹ := by rw [e]; group
    have : R * y * R⁻¹ * multiTwist L g ^ 1 * (R * y * R⁻¹)⁻¹ = multiTwist L g := by
      rw [e']
      calc _ = R * (y * z) * y⁻¹ * R⁻¹ := by group
        _ = _ := by rw [hc.eq]; group
    rw [this]
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
    exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨A, hA, rfl⟩)
  have hp : R * y * R⁻¹ ∈ PointPushingSubgroup none (mk b) := by
    rw [← ((H.on _ (mk b) (mk b)).2 T .some).2 none (by
      ext x; cases x <;> simp)]
    refine ⟨hy', ?_⟩
    change profinitePathMap (fg .some) _ = 1
    rw [map_mul, map_mul, h1, map_inv]; group
  have fx := (H.fx _ _ o L _ g _ k.optionMap none tor' rp (by
    rintro (_ | t) h
    · rfl
    · exact (hn t (sib _ _ h).symm).elim)).1 (by
      have := Finite.one_lt_card (α := I)
      rw [Finite.card_option]; omega)
  have := fx.injOn (x₁ := R * y * R⁻¹) ⟨hd, hp⟩ (Subgroup.one_mem _) (by
    rw [map_mul, map_mul, h2, map_inv, map_one]; group)
  simpa using this

end PadicSections.GrothendieckTeichmullerTheory.X.D
