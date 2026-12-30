import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial Topology Filter

private lemma nrm_sub {A I : Type} [CommRing A] (R : Subring A) (T : Finset I) (y : I → A)
    (h : ∀ i ∈ T, y i ∈ R) (n : ℕ) : (∏ i ∈ T, (X - C (y i))).coeff n ∈ R := by
  have : (∏ i ∈ T, (X - C (y i))) ∈ liftsRing R.subtype :=
    Subring.prod_mem _ fun i hi => ⟨X - C ⟨y i, h i hi⟩, by simp⟩
  obtain ⟨q, hq⟩ := this
  rw [← hq]
  simp

private lemma nrm_fun {W I : Type} (R : Subring (W → ℂ)) (T : Finset I) (y : I → W → ℂ)
    (h : ∀ i ∈ T, y i ∈ R) (n : ℕ) :
    (fun x => (∏ i ∈ T, (X - C (y i x))).coeff n) ∈ R := by
  convert nrm_sub R T y h n using 1
  funext x
  have : (∏ i ∈ T, (X - C (y i x))) = (∏ i ∈ T, (X - C (y i))).map (Pi.evalRingHom _ x) := by
    simp [Polynomial.map_prod]
  rw [this, coeff_map]
  rfl

private lemma nrm_loc {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y] (p : C(Y, Z))
    (hp : IsFiniteCovering p) (U : Set Y) (hU : IsClopen U) (F : Z → Finset Y)
    (hF : ∀ x r, r ∈ F x ↔ r ∈ U ∧ p r = x) (x0 : Z) :
    ∃ (V : Set Z) (h0 : x0 ∈ V), IsOpen V ∧ ∃ (I : Type) (T : Finset I) (s : V → I ↪ Y),
      (∀ i, Continuous fun x => s x i) ∧ ∀ᶠ x in 𝓝 (⟨x0, h0⟩ : V), F x.1 = T.map (s x) := by
  classical
  obtain ⟨_, V, h0, hV, -, H, hH⟩ := hp.1 x0
  have : Finite (p ⁻¹' {x0}) := hp.2 x0
  have := Fintype.ofFinite (p ⁻¹' {x0})
  let s : V → (p ⁻¹' {x0}) ↪ Y := fun x => ⟨fun i => (H.symm (x, i)).1, fun i j hij => by
    have := H.symm.injective (Subtype.ext hij)
    exact (Prod.ext_iff.1 this).2⟩
  have hs : ∀ i, Continuous fun x => s x i := fun i => by
    show Continuous fun x : V => (H.symm (x, i)).1
    fun_prop
  refine ⟨V, h0, hV, _, Finset.univ.filter (fun i => s ⟨x0, h0⟩ i ∈ U), s, hs, ?_⟩
  have : ∀ᶠ x in 𝓝 (⟨x0, h0⟩ : V), ∀ i, (s x i ∈ U ↔ s ⟨x0, h0⟩ i ∈ U) := by
    rw [eventually_all]
    intro i
    by_cases hi : s ⟨x0, h0⟩ i ∈ U
    · have := (hs i).continuousAt.eventually_mem (hU.isOpen.mem_nhds hi)
      exact this.mono fun x hx => by simp [hi, hx]
    · have := (hs i).continuousAt.eventually_mem (hU.isClosed.isOpen_compl.mem_nhds hi)
      exact this.mono fun x hx => iff_of_false hx hi
  refine this.mono fun x hx => ?_
  ext r
  rw [hF, Finset.mem_map]
  constructor
  · rintro ⟨hr, hx'⟩
    have hrV : r ∈ p ⁻¹' V := by
      show p r ∈ V
      rw [hx']; exact x.2
    have e : s x (H ⟨r, hrV⟩).2 = r := by
      show (H.symm (x, (H ⟨r, hrV⟩).2)).1 = r
      have : x = (H ⟨r, hrV⟩).1 := Subtype.ext (by rw [hH]; exact hx'.symm)
      rw [this]
      simp
    refine ⟨_, ?_, e⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hx, e]; exact hr
  · rintro ⟨i, hi, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨(hx i).2 hi, ?_⟩
    have := hH (H.symm (x, i))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm

private lemma nrm_cont {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y] (p : C(Y, Z))
    (hp : IsFiniteCovering p) (U : Set Y) (hU : IsClopen U) (F : Z → Finset Y)
    (hF : ∀ x r, r ∈ F x ↔ r ∈ U ∧ p r = x) (f : C(Y, ℂ)) :
    (Continuous fun x => (F x).card) ∧
      ∀ n, Continuous fun x => (∏ r ∈ F x, (X - C (f r))).coeff n := by
  refine ⟨continuous_iff_continuousAt.2 fun x0 => ?_,
    fun n => continuous_iff_continuousAt.2 fun x0 => ?_⟩
  · obtain ⟨V, h0, hV, I, T, s, hs, he⟩ := nrm_loc p hp U hU F hF x0
    refine (hV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x0, h0⟩)).1 ?_
    refine (continuousAt_const (y := T.card)).congr (he.mono fun x hx => ?_)
    simp [hx]
  · obtain ⟨V, h0, hV, I, T, s, hs, he⟩ := nrm_loc p hp U hU F hF x0
    refine (hV.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x0, h0⟩)).1 ?_
    have : Continuous _ := nrm_fun (continuousSubring V ℂ) T (fun i x => f (s x i))
      (fun i _ => f.continuous.comp (hs i)) n
    refine this.continuousAt.congr (he.mono fun x hx => ?_)
    simp [hx]

private lemma nrm_int {W I : Type} (c : W → ℂ) (T : Finset I) (y : I → W → ℂ) (q : ℂ[X][X])
    (hq : q.Monic) (h : ∀ i x, q.evalEval (c x) (y i x) = 0) (n : ℕ) :
    ∃ P : ℂ[X][X], P.Monic ∧
      ∀ x, P.evalEval (c x) ((∏ i ∈ T, (X - C (y i x))).coeff n) = 0 := by
  let _ : Algebra ℂ[X] (W → ℂ) := (RingHom.pi fun x => evalRingHom (c x)).toAlgebra
  have key : ∀ (P : ℂ[X][X]) (g : W → ℂ) (x : W),
      (P.eval₂ (algebraMap ℂ[X] (W → ℂ)) g) x = P.evalEval (c x) (g x) := by
    intro P g x
    have := hom_eval₂ P (algebraMap ℂ[X] (W → ℂ)) (Pi.evalRingHom _ x) g
    rw [← eval₂_evalRingHom]
    exact this
  obtain ⟨P, hP, h0⟩ := nrm_fun (integralClosure ℂ[X] (W → ℂ)).toSubring T y
    (fun i _ => ⟨q, hq, funext fun x => by rw [key, h]; rfl⟩) n
  exact ⟨P, hP, fun x => (key P _ x).symm.trans (congrFun h0 x)⟩

private lemma nrm_frac {S : Set ℂ} {f : C(Lf S, ℂ)} (hf : f ∈ LineFunctionAlgebra S) :
    ∃ a b : ℂ[X], ∀ z : Lf S, b.eval z.1 ≠ 0 ∧ b.eval z.1 * f z = a.eval z.1 := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with hf | ⟨s, hs, hf⟩
    · exact ⟨X, 1, fun z => by simp [hf]⟩
    · refine ⟨1, X - C s, fun z => ⟨?_, ?_⟩⟩
      · simpa using right_ne_zero_of_mul_eq_one (hf z)
      · simpa [mul_comm] using hf z
  | algebraMap r => exact ⟨C r, 1, fun z => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨a, b, h⟩ := hf
    obtain ⟨a', b', h'⟩ := hg
    refine ⟨a * b' + a' * b, b * b', fun z => ⟨by simp [(h z).1, (h' z).1], ?_⟩⟩
    simp only [eval_mul, eval_add, ContinuousMap.add_apply, ← (h z).2, ← (h' z).2]
    ring
  | mul f g _ _ hf hg =>
    obtain ⟨a, b, h⟩ := hf
    obtain ⟨a', b', h'⟩ := hg
    refine ⟨a * a', b * b', fun z => ⟨by simp [(h z).1, (h' z).1], ?_⟩⟩
    simp only [eval_mul, ContinuousMap.mul_apply, ← (h z).2, ← (h' z).2]
    ring

private lemma nrm_ext {S : Set ℂ} (hS : S.Finite) {a b : ℂ[X]}
    (h : ∀ z : Lf S, a.eval z.1 = b.eval z.1) : a = b :=
  eq_of_infinite_eval_eq _ _ (hS.infinite_compl.mono fun z hz => h ⟨z, hz⟩)

private lemma nrm_poly (h0 : R0) (h1 : V1) {S : Set ℂ} (hS : S.Finite) (f : C(Lf S, ℂ))
    (P : ℂ[X][X]) (hP : P.Monic) (h : ∀ x : Lf S, P.evalEval x.1 (f x) = 0) :
    ∃ c : ℂ[X], ∀ x : Lf S, c.eval x.1 = f x := by
  have hf : f ∈ LineFunctionAlgebra S := by
    have := (h0 (Lf S) (LineFunctionAlgebra S) (h1 S hS)).1
    show f ∈ (LineFunctionAlgebra S : Set C(Lf S, ℂ))
    rw [← this]
    let t : C(Lf S, ℂ) := ⟨fun z => z.1, continuous_subtype_val⟩
    have ht : t ∈ LineFunctionAlgebra S := Algebra.subset_adjoin (Or.inl fun _ => rfl)
    refine ⟨P.natDegree, fun i => aeval t (P.coeff i), fun i => ?_, fun x => ?_⟩
    · exact (Algebra.adjoin_le (S := LineFunctionAlgebra S) (Set.singleton_subset_iff.2 ht))
        (aeval_mem_adjoin_singleton ℂ t)
    · have := h x
      rw [hP.as_sum] at this
      simp only [evalEval_add, evalEval_pow, evalEval_X, evalEval_finsetSum, evalEval_mul,
        evalEval_C] at this
      rw [← this, ← Fin.sum_univ_eq_sum_range (fun i => (P.coeff i).eval x.1 * f x ^ i)]
      simp [t]
  obtain ⟨a, b, hab⟩ := nrm_frac hf
  have hb : b ≠ 0 := by
    obtain ⟨z, hz⟩ := hS.infinite_compl.nonempty
    rintro rfl
    exact (hab ⟨z, hz⟩).1 (by simp)
  have h2 : (P.scaleRoots b).eval a = 0 := by
    refine nrm_ext hS fun z => ?_
    have e := scaleRoots_eval₂_mul (p := P) (evalRingHom z.1) (f z) b
    rw [eval₂_evalRingHom, h, coe_evalRingHom, (hab z).2, mul_zero] at e
    have e2 := hom_eval₂ (P.scaleRoots b) (RingHom.id _) (evalRingHom z.1) a
    rw [eval₂_id, RingHom.comp_id, eval₂_evalRingHom] at e2
    rw [eval_zero, ← e]
    exact e2
  let K := RatFunc ℂ
  have hbK : algebraMap ℂ[X] K b ≠ 0 := by simpa using hb
  have hint : IsIntegral ℂ[X] (algebraMap ℂ[X] K a / algebraMap ℂ[X] K b) := by
    refine ⟨P, hP, ?_⟩
    have e := scaleRoots_eval₂_mul (p := P) (algebraMap ℂ[X] K)
      (algebraMap ℂ[X] K a / algebraMap ℂ[X] K b) b
    rw [mul_div_cancel₀ _ hbK, eval₂_at_apply, h2, map_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ hbK)
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hc' : c * b = a := by
    apply IsFractionRing.injective ℂ[X] K
    rw [map_mul, hc, div_mul_cancel₀ _ hbK]
  refine ⟨c, fun x => mul_left_cancel₀ (hab x).1 ?_⟩
  rw [(hab x).2, ← hc', eval_mul, mul_comm]

private lemma nrm_interp (k : Subfield ℂ) {S : Set ℂ} (hS : S.Finite) (c : ℂ[X])
    (h : ∀ x : Lf S, x.1 ∈ k → c.eval x.1 ∈ k) (j : ℕ) : c.coeff j ∈ k := by
  classical
  have hinf : {x : k | x.1 ∉ S}.Infinite :=
    (hS.preimage Subtype.val_injective.injOn).infinite_compl
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq (c.natDegree + 1)
  let v : k → k := fun x => if hx : x.1 ∉ S then ⟨c.eval x.1, h ⟨x.1, hx⟩ x.2⟩ else 0
  let c' : k[X] := Lagrange.interpolate s id v
  have e : c = c'.map k.subtype := by
    refine eq_of_degrees_lt_of_eval_index_eq s (v := fun x : k => x.1)
      Subtype.val_injective.injOn ?_ ?_ fun x hx => ?_
    · rw [hcard]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
    · exact degree_map_le.trans_lt (Lagrange.degree_interpolate_lt _ (Set.injOn_id _))
    · have h1 : c'.eval x = v x := Lagrange.eval_interpolate_at_node v (Set.injOn_id _) hx
      have h2 : (c'.map k.subtype).eval (k.subtype x) = k.subtype (c'.eval x) := by
        rw [eval_map, eval₂_at_apply]
      have hx' : x.1 ∉ S := hs hx
      rw [h1] at h2
      simp only [v, dif_pos hx'] at h2
      exact h2.symm
  rw [e, coeff_map]
  exact (c'.coeff j).2

private lemma nrm_alg (q : ℂ[X][X]) (hq : q.Monic) (hk : BivariateSubfieldCondition kk q) (x y : ℂ) (hx : x ∈ kk)
    (h : q.evalEval x y = 0) : y ∈ kk := by
  let L := algebraicClosure ℚ ℂ
  have hl : q.map (evalRingHom x) ∈ lifts (algebraMap L ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨(q.coeff n).eval x, ?_⟩, by simp⟩
    show _ ∈ kk
    rw [eval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (hk n i) (pow_mem hx i)
  obtain ⟨r, hr, -, hm⟩ := lifts_and_degree_eq_and_monic hl (hq.map _)
  have hi : IsIntegral L y := ⟨r, hm, by rw [← eval_map, hr, map_evalRingHom_eval, h]⟩
  have : Algebra.IsIntegral ℚ L := ⟨fun z =>
    (isIntegral_algHom_iff L.val Subtype.val_injective).1 (mem_algebraicClosure_iff'.1 z.2)⟩
  have : IsIntegral ℚ y := isIntegral_trans y hi
  exact mem_algebraicClosure_iff'.2 this

theorem b1_normalityImplication : normalityImplication := by
  intro hNL h0 h1 S Y _ p hS hp k hk f ⟨q, hq, hqk, hqf⟩ U hU
  classical
  let F : Lf S → Finset Y := fun x => (hp.2 x).toFinset.filter (· ∈ U)
  have hF : ∀ x r, r ∈ F x ↔ r ∈ U ∧ p r = x := fun x r => by simp [F, and_comm]
  obtain ⟨hc, he⟩ := nrm_cont p hp U hU F hF f
  have := (hNL S hS).2
  obtain ⟨x0⟩ : Nonempty (Lf S) := inferInstance
  set d := (F x0).card
  have hd : ∀ x, (F x).card = d := fun x =>
    (IsLocallyConstant.iff_continuous _).2 hc |>.apply_eq_of_preconnectedSpace x x0
  let en : ∀ x, F x ≃ Fin d := fun x => Finset.equivFinOfCardEq (hd x)
  have hprod : ∀ x, ∏ i : Fin d, (X - C (f ((en x).symm i))) = ∏ r ∈ F x, (X - C (f r)) := by
    intro x
    rw [← Finset.prod_coe_sort (F x)]
    exact (en x).symm.prod_comp (fun r => X - C (f r.1))
  have polarization_condition : ∀ n, ∃ c : ℂ[X], ∀ x : Lf S, c.eval x.1 = (∏ r ∈ F x, (X - C (f r))).coeff n := by
    intro n
    obtain ⟨P, hP, hP0⟩ := nrm_int (fun x : Lf S => x.1) Finset.univ
      (fun i x => f ((en x).symm i)) q hq (fun i x => by
        have h2 := hqf ((en x).symm i).1
        rwa [((hF _ _).1 ((en x).symm i).2).2] at h2) n
    exact nrm_poly h0 h1 hS ⟨_, he n⟩ P hP fun x => by
      have h2 := hP0 x
      rw [hprod] at h2
      exact h2
  choose c hcc using polarization_condition
  have hck : ∀ n j, (c n).coeff j ∈ k := by
    intro n j
    rcases hk with rfl | rfl
    · trivial
    · refine nrm_interp kk hS _ (fun x hx => ?_) j
      rw [hcc]
      refine nrm_sub kk.toSubring _ _ (fun r hr => ?_) n
      have h2 := hqf r
      rw [((hF _ _).1 hr).2] at h2
      exact nrm_alg q hq hqk _ _ hx h2
  refine ⟨X ^ d + ∑ i : Fin d, C (c i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _),
    fun i j => ?_, fun x F' hF' => ?_⟩
  · simp only [coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow]
    refine add_mem ?_ (sum_mem fun l _ => ?_)
    · split_ifs
      · rw [coeff_one]; split_ifs; exacts [one_mem _, zero_mem _]
      · simp
    · split_ifs
      · exact hck _ _
      · simp
  · obtain rfl : F' = F x := Finset.ext fun r => by rw [hF, hF']
    have hm : (∏ r ∈ F x, (X - C (f r))).Monic := monic_prod_X_sub_C _ _
    have hn : (∏ r ∈ F x, (X - C (f r))).natDegree = d := by
      rw [natDegree_finsetProd_X_sub_C_eq_card, hd]
    rw [hm.as_sum, hn, Finset.sum_range]
    simp [Polynomial.map_sum, hcc]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
