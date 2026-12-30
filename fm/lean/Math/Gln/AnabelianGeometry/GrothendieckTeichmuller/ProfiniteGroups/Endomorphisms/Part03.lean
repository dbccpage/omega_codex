import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
open Polynomial

theorem b3_holds : B3 := by
  intro K T _ _ g A D Z z Δ h e he
  have cop : ∀ {a b U V : K[X][X]}, U * a + V * b = C Δ → IsCoprime (a.map e) (b.map e) := by
    intro a b U V H
    have := congrArg (Polynomial.map e) H
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C] at this
    refine ⟨C (e Δ)⁻¹ * U.map e, C (e Δ)⁻¹ * V.map e, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, this, ← C_mul, inv_mul_cancel₀ he, C_1]
  obtain ⟨U, V, H⟩ := h.cop
  have co := cop H
  refine ⟨?_, co, fun w hw => ?_⟩
  · obtain ⟨U, V, H⟩ := h.sep
    have := cop H
    rwa [← derivative_map] at this
  have ld : e D.leadingCoeff ≠ 0 := fun t => he (by obtain ⟨k, hk⟩ := h.lead; rw [hk, map_mul, t, zero_mul])
  have dD : (D.map e).degree = D.degree := degree_map_eq_of_leadingCoeff_ne_zero _ ld
  obtain ⟨t, ht⟩ := h.inf
  have dg : (A.map e - C w * D.map e).degree = D.degree := by
    have e1 : A.map e - C w * D.map e = (A - C (Z t) * D).map e + C (e (Z t) - w) * D.map e := by
      simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, C_sub]; ring
    have e2 : (C (e (Z t) - w) * D.map e).degree = D.degree := by
      rw [degree_C_mul (sub_ne_zero.2 (hw t).symm), dD]
    rw [e1, degree_add_eq_right_of_degree_lt (e2 ▸ degree_map_le.trans_lt ht), e2]
  refine ⟨natDegree_eq_of_degree_eq dg, ?_⟩
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).2 fun y => ?_
  by_contra! n
  obtain ⟨n1, n2⟩ := n
  simp only [coe_aeval_eq_eval, derivative_sub, derivative_mul, derivative_C, eval_sub, eval_mul, eval_C,
    zero_mul, zero_add, sub_eq_zero] at n1 n2
  obtain ⟨N, W, H⟩ := h.crit
  have := congrArg (fun p => (Polynomial.map e p).eval y) H
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sub, map_C, eval_mul, eval_pow,
    eval_prod, eval_sub, eval_C, ← derivative_map, n1, n2] at this
  have d0 : (D.map e).eval y ≠ 0 := fun t => by
    rcases aeval_ne_zero_of_isCoprime co y with k | k
    · exact k (by rw [coe_aeval_eq_eval, n1, t, mul_zero])
    · exact k t
  refine mul_ne_zero he (pow_ne_zero N (mul_ne_zero d0 (Finset.prod_ne_zero_iff.2 fun t _ => ?_)))
    (this.trans (by ring))
  rw [← sub_mul]; exact mul_ne_zero (sub_ne_zero.2 (hw t)) d0

section
variable {K T I : Type} [Field K] [Fintype T] (ρ : K →+* ℂ) (Z : T ↪ K) (a d : K[X])

theorem rationalMapCover_eval_ne_zero_and_eq_div (co : IsCoprime a d) (x : RationalMapCover (cf ρ Z) (a.map ρ) (d.map ρ)) :
    (d * ∏ t, (a - C (Z t) * d)).eval₂ ρ x.1.2 ≠ 0 ∧ x.1.1.1 = a.eval₂ ρ x.1.2 / d.eval₂ ρ x.1.2 := by
  have h := x.2
  rw [eval_sub, eval_mul, eval_C, eval_map, eval_map, sub_eq_zero] at h
  have d0 : d.eval₂ ρ x.1.2 ≠ 0 := fun t => by
    obtain ⟨u, v, e⟩ := co
    have := congrArg (eval₂ ρ x.1.2) e
    simp [eval₂_add, eval₂_mul, h, t] at this
  refine ⟨?_, by rw [h, mul_div_cancel_right₀ _ d0]⟩
  rw [eval₂_mul, eval₂_finsetProd]
  refine mul_ne_zero d0 (Finset.prod_ne_zero_iff.2 fun t _ k => x.1.1.2 ⟨t, ?_⟩)
  rw [eval₂_sub, eval₂_mul, eval₂_C, h, sub_eq_zero] at k
  exact (mul_right_cancel₀ d0 k).symm

theorem exists_lift_rationalMapCover_rep (S : I ↪ K) (hS : ∀ y : PuncturedLine (cf ρ S), (d * ∏ t, (a - C (Z t) * d)).eval₂ ρ y.1 ≠ 0) :
    ∃ k : C(PuncturedLine (cf ρ S), RationalMapCover (cf ρ Z) (a.map ρ) (d.map ρ)), (∀ y, (k y).1.2 = y.1) ∧
      Rep (((inc _).comp (RationalMapCover.pr _ _ _)).comp k)
        fun y o => (o.elim a fun t => C (Z t) * d : K[X]).eval₂ ρ y.1 := by
  simp only [eval₂_mul, eval₂_finsetProd, mul_ne_zero_iff, Finset.prod_ne_zero_iff, eval₂_sub, eval₂_C] at hS
  have ce : ∀ p : K[X], Continuous fun x : PuncturedLine (cf ρ S) => p.eval₂ ρ x.1 := fun p =>
    (Polynomial.continuous_eval₂ p ρ).comp continuous_subtype_val
  have n0 : ∀ y : PuncturedLine (cf ρ S), a.eval₂ ρ y.1 / d.eval₂ ρ y.1 ∉ Set.range (cf ρ Z).1 := by
    rintro y ⟨t, e⟩
    have e' : ρ (Z t) = _ := e
    exact (hS y).2 t (Finset.mem_univ _) (by rw [e', div_mul_cancel₀ _ (hS y).1, sub_self])
  have r0 : ∀ y : PuncturedLine (cf ρ S), (a.map ρ - C (a.eval₂ ρ y.1 / d.eval₂ ρ y.1) * d.map ρ).eval y.1 = 0 := fun y => by
    rw [eval_sub, eval_mul, eval_C, eval_map, eval_map, div_mul_cancel₀ _ (hS y).1, sub_self]
  refine ⟨⟨fun y => ⟨(⟨_, n0 y⟩, y.1), r0 y⟩, Continuous.subtype_mk ((((ce a).div (ce d) fun y => (hS y).1).subtype_mk
    _).prodMk continuous_subtype_val) _⟩, fun _ => rfl, fun y => ?_⟩
  have e : (fun o : Option T => (o.elim a fun t => C (Z t) * d : K[X]).eval₂ ρ y.1) =
      fun o => d.eval₂ ρ y.1 * (lineToConf (cf ρ Z) ⟨_, n0 y⟩).1 o + 0 := by
    funext o; cases o with
    | none => exact ((add_zero _).trans (mul_div_cancel₀ _ (hS y).1)).symm
    | some t => exact (eval₂_mul _ _).trans (by rw [eval₂_C, mul_comm, add_zero]; rfl)
  refine ⟨⟨_, ?_⟩, rfl, Quotient.sound ⟨_, 0, (hS y).1, congrFun e⟩⟩
  rw [e]
  exact fun o o' k => (lineToConf (cf ρ Z) ⟨_, n0 y⟩).2 (mul_left_cancel₀ (hS y).1 (add_right_cancel k))
end

theorem f1_holds : F1 := by
  classical
  intro Bs kit B K _ _ ι σ E pre hQ T _ _ Z a d co x y x' y' r s c1 c2 c3 c4
  have : CharZero K := ι.charZero
  have := Fintype.ofFinite T
  set N := d * ∏ t, (a - C (Z t) * d) with hN
  have ext : ∀ (ρ : K →+* ℂ) (u v : RationalMapCover (cf ρ Z) (a.map ρ) (d.map ρ)), u.1.2 = v.1.2 → u = v := fun ρ u v e =>
    Subtype.ext (Prod.ext (Subtype.ext (by rw [(rationalMapCover_eval_ne_zero_and_eq_div ρ Z a d co u).2, (rationalMapCover_eval_ne_zero_and_eq_div ρ Z a d co v).2, e])) e)
  have N0 : N ≠ 0 := fun e => (rationalMapCover_eval_ne_zero_and_eq_div ι Z a d co x).1 (by rw [← hN, e, eval₂_zero])
  have rt : ∀ (ρ : K →+* ℂ) z, N.eval₂ ρ z = 0 ↔ ∃ u ∈ N.roots.toFinset, ρ u = z := fun ρ z => by
    rw [← eval_map, ← IsRoot, ← mem_roots (Polynomial.map_ne_zero N0), (IsAlgClosed.splits N).roots_map]
    simp only [Multiset.mem_map, Multiset.mem_toFinset]
  obtain ⟨e1, h1⟩ := Infinite.exists_notMem_finset ({r, s} : Finset K)
  obtain ⟨e2, h2⟩ := Infinite.exists_notMem_finset ({e1, r, s} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
  let F : Finset K := insert e1 (insert e2 N.roots.toFinset)
  let S : F ↪ K := .subtype _
  have nt : Nontrivial F := ⟨⟨e2, by simp [F]⟩, ⟨e1, by simp [F]⟩, fun t => h2.1 (congrArg Subtype.val t)⟩
  let j : N.roots.toFinset ↪ F := ⟨fun u => ⟨u.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem u.2)⟩,
    fun _ _ t => Subtype.ext (congrArg (fun u : F => u.1) t)⟩
  have hR : ∀ (ρ : K →+* ℂ) (y : PuncturedLine (cf ρ (j.trans S))), N.eval₂ ρ y.1 ≠ 0 := fun ρ y t => by
    obtain ⟨u, hu, e⟩ := (rt ρ _).1 t
    exact y.2 ⟨⟨u, hu⟩, e⟩
  have off : ∀ (ρ : K →+* ℂ) (w : RationalMapCover (cf ρ Z) (a.map ρ) (d.map ρ)) (u : K), u = r ∨ u = s → w.1.2 = ρ u →
      w.1.2 ∉ Set.range (cf ρ S).1 := by
    rintro ρ w u hu e ⟨⟨v, hv⟩, e'⟩
    obtain rfl : v = u := ρ.injective (e'.trans e)
    simp only [F, Finset.mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · exact hu.elim h1.1 h1.2
    · exact hu.elim h2.2.1 h2.2.2
    · exact (rationalMapCover_eval_ne_zero_and_eq_div ρ Z a d co w).1 ((rt ρ _).2 ⟨v, hv, e'⟩)
  obtain ⟨k, k1, k2⟩ := exists_lift_rationalMapCover_rep ι Z a d (j.trans S) (hR ι)
  obtain ⟨k', k1', k2'⟩ := exists_lift_rationalMapCover_rep σ Z a d S fun y => hR σ (fill j _ y)
  let i : C(RationalMapCover (cf ι Z) (a.map ι) (d.map ι), PuncturedLine (cf ι (j.trans S))) :=
    ⟨fun w => ⟨w.1.2, fun ⟨u, e⟩ => (rationalMapCover_eval_ne_zero_and_eq_div ι Z a d co w).1 ((rt ι _).2 ⟨u.1, u.2, e⟩)⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  have ki : k.comp i = ContinuousMap.id _ := ContinuousMap.ext fun w => ext ι _ _ (k1 _)
  let X : PuncturedLine (cf ι S) := ⟨_, off ι x r (.inl rfl) c1⟩
  let Y : PuncturedLine (cf ι S) := ⟨_, off ι y s (.inr rfl) c3⟩
  let X' : PuncturedLine (cf σ S) := ⟨_, off σ x' r (.inl rfl) c2⟩
  let Y' : PuncturedLine (cf σ S) := ⟨_, off σ y' s (.inr rfl) c4⟩
  constructor
  · have := (Bs.cn _).2.2 (cf ι (j.trans S))
    have m := P.map k (cls_mem (PathConnectedSpace.somePath (i x) (i y)))
    rw [ext ι (k (i x)) x (k1 _), ext ι (k (i y)) y (k1 _)] at m
    exact ⟨_, m⟩
  intro p hp
  obtain ⟨q, hq, e⟩ := (Bs.fi _ _ j (cf ι S) X Y).1 (P.map i hp)
  obtain ⟨q', ⟨hq', e'⟩, -⟩ := (kit.pa Bs B K ι σ E pre _ S X Y X' Y' ⟨r, c1, c2⟩ ⟨s, c3, c4⟩).1 q hq
  have m := P.map k' hq'
  rw [ext σ (k' X') x' (k1' _), ext σ (k' Y') y' (k1' _)] at m
  refine ⟨_, m, ?_⟩
  let f : Option T → K[X] := fun o => o.elim a fun t => C (Z t) * d
  have := hQ (Finset.univ.sup fun o => (f o).natDegree) _ _ S f
    (fun o => Finset.le_sup (f := fun o => (f o).natDegree) (Finset.mem_univ o))
    ((((inc _).comp (RationalMapCover.pr _ _ _)).comp k).comp (fill j (cf ι S))) _ (fun z => k2 (fill j (cf ι S) z)) k2' r s X Y X' Y'
    c1 c3 c2 c4 q hq q' hq' e'
  have e3 : profinitePathMap k (profinitePathMap (fill j (cf ι S)) q) = p := by
    rw [← gmap_id_apply p, ← ki, profinitePathMap_comp]; exact congrArg _ e
  rw [← e3, ← profinitePathMap_comp _ k', ← this]
  exact congrArg _ ((profinitePathMap_comp _ k _).symm.trans (profinitePathMap_comp _ (fill j (cf ι S)) q).symm)

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
