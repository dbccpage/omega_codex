import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence MvPolynomial
open scoped Classical

theorem exists_mvPolynomial_symplectic_ne_zero {D : Type} [Field D] {h : ℕ} (N : Finset (Ix h → D)) (hN : 0 ∉ N) :
    ∃ R : MvPolynomial (Ix h) D, R ≠ 0 ∧ ∀ a, eval a R ≠ 0 → ∀ n ∈ N, sy n a ≠ 0 := by
  have ev : ∀ (n a : Ix h → D), eval a (sy (C ∘ n) X) = sy n a := fun n a => by simp [sy]
  refine ⟨∏ n ∈ N, sy (C ∘ n) X, Finset.prod_ne_zero_iff.mpr fun n hn h0 => hN ?_, fun a ha n hn => ?_⟩
  · have : n = 0 := by
      funext i
      rcases i with i | i
      · have := ev n (Pi.single (.inr i) 1)
        rw [h0] at this
        simpa [sy, Pi.single_apply] using this.symm
      · have := ev n (Pi.single (.inl i) 1)
        rw [h0] at this
        simpa [sy, Pi.single_apply] using this.symm
    exact this ▸ hn
  · rw [map_prod, Finset.prod_ne_zero_iff] at ha
    exact ev n a ▸ ha n hn

theorem eq_zero_of_vanishes_on_generic_pencils {D : Type} [Field D] [Infinite D] {h : ℕ} {S : Set (Ix h → D)} (hS : VectorSetCondition S) (P : MvPolynomial (Ix h) D)
    (hP : ∀ a ∈ S, eval a P = 0) : P = 0 := by
  obtain ⟨N, hN, H⟩ := hS
  obtain ⟨R, hR, hR'⟩ := exists_mvPolynomial_symplectic_ne_zero N hN
  obtain ⟨b, hb⟩ : ∃ b, eval b R ≠ 0 := by
    by_contra! hc
    exact hR (MvPolynomial.funext fun b => by simpa using hc b)
  obtain ⟨N', hN', H'⟩ := H b (hR' b hb)
  obtain ⟨R', hR1, hR2⟩ := exists_mvPolynomial_symplectic_ne_zero N' hN'
  refine (mul_eq_zero.mp (MvPolynomial.funext fun a => ?_ : P * R' = 0)).resolve_right hR1
  rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro ha
  have h1 := H' a (hR2 a ha)
  set T : Polynomial D := aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) P with hT
  have e : ∀ t, T.eval t = eval (a + t • b) P := fun t => by
    rw [hT, ← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval, aeval_eq_eval]
    congr 2
    funext i
    simp [mul_comm t]
  have : T = 0 := Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_of_finite_compl h1).mono fun t ht => by
    simpa [e] using hP _ ht)
  simpa [this] using (e 0).symm

theorem exists_matrix_rep_of_span_stable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G] {h : ℕ} (T : G → V →ₗ[k] V) (h1 : ∀ w, T 1 w = w)
    (hm : ∀ a b w, T (a * b) w = T a (T b w)) {ω : Fin h → V} (li : LinearIndependent k ω) (hT : ∀ a i, T a (ω i) ∈ Submodule.span k (Set.range ω)) :
    ∃ ρ : G →* Matrix (Fin h) (Fin h) k, ∀ a i, T a (ω i) = ∑ j, ρ a j i • ω j := by
  choose c hc using fun a i => (Submodule.mem_span_range_iff_exists_fun k).mp (hT a i)
  have inj := Fintype.linearIndependent_iffₛ.mp li
  refine ⟨⟨⟨fun a => Matrix.of fun j i => c a i j, ?_⟩, fun a b => ?_⟩, fun a i => (hc a i).symm⟩
  · ext j i
    refine inj (c 1 i) (fun j => (1 : Matrix _ _ k) j i) ?_ j
    simp [hc, h1, Matrix.one_apply]
  · ext j i
    refine inj (c (a * b) i) (fun j => ∑ l, c a l j * c b i l) ?_ j
    rw [hc, hm, ← hc b i, map_sum]
    simp only [map_smul, ← hc a, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {X : NodalCurve k} {B : Finset k} {h : ℕ}

theorem not_node_and_lo_eq_ord_of_off_branch (ad : X.IsAdmissibleNodalCurve B h) {z : X.Pt} (hz : CoordinatisedFunctionField.LiesOutside z.2 B) : z ∉ Set.range X.nd ∧ ∀ f : X.Fn, f z.1 ≠ 0 → NodalCurve.lo f z = ord z.2 (f z.1) := by
  have h1 : z ∉ Set.range X.nd := by
    rintro ⟨η, rfl⟩
    obtain ⟨b, hb, e⟩ := ad.2.2.2.2.2 η
    exact hz.2 (((xp_eq_some_iff_mem_and_ev_eq _ _).mp e).2 ▸ hb)
  refine ⟨h1, fun f hf => ?_⟩
  have h2 := ordw_one_of_xp_eq_some ((xp_eq_some_iff_mem_and_ev_eq z.2 _).mpr ⟨hz.1, rfl⟩)
  rw [ad.2.2.2.2.1 _ _ hz] at h2
  have h3 := ordw_mul_eq_ord_add_ordw z.2 hf one_ne_zero
  rw [mul_one] at h3
  unfold NodalCurve.lo
  rw [if_neg h1]
  omega

theorem regular_and_zr_iff_ev_eq_zero (ad : X.IsAdmissibleNodalCurve B h) {z : X.Pt} (hz : CoordinatisedFunctionField.LiesOutside z.2 B) {f : X.Fn} (hf : f ∈ X.W) : f z.1 ∈ z.2.1 ∧ (NodalCurve.NodalVanishesAt f z ↔ NodalCurve.ev f z = 0) := by
  by_cases h0 : f z.1 = 0
  · simp [NodalCurve.NodalVanishesAt, NodalCurve.ev, h0, place_ev_zero₂]
  have e := (not_node_and_lo_eq_ord_of_off_branch ad hz).2 f h0
  have hm : f z.1 ∈ z.2.1 := (mem_place_iff_ord_nonneg₂ _ _).mpr (e ▸ hf.1 z)
  refine ⟨hm, ?_⟩
  rw [NodalCurve.NodalVanishesAt, NodalCurve.ev, place_ev_eq_zero_iff _ hm, valuation_lt_one_iff_ord_pos₂, e]

omit [CharZero k] [IsAlgClosed k] in
theorem sum_smul_basis_mem_forms {ω : Fin h → X.Fn} (bs : NodalCurve.FormTupleCondition ω) (a : Fin h → k) : ∑ j, a j • ω j ∈ X.W :=
  bs.2 ▸ (Submodule.mem_span_range_iff_exists_fun k).mpr ⟨a, rfl⟩

def isProductFormOffBranch (B : Finset k) (ω : Fin h → X.Fn) (F : MvPolynomial (Fin h ⊕ Fin h) k) : Prop := ∀ a (z : Fin (2 * h - 2) → X.Pt), z.Injective → (∀ v, (∑ j, a j • ω j) v ≠ 0) →
  (∀ l, CoordinatisedFunctionField.LiesOutside (z l).2 B ∧ NodalCurve.ev (∑ j, a j • ω j) (z l) = 0) → ∃ c, ∀ b, e2 F a b = c * ∏ l, NodalCurve.ev (∑ j, b j • ω j) (z l)

theorem isProductFormOffBranch_of_chowForm (hA : ReductionCombinedStatement) (ad : X.IsAdmissibleNodalCurve B h) (h2 : 2 ≤ h) {ω : Fin h → X.Fn} (bs : NodalCurve.FormTupleCondition ω) {F} (ch : NodalCurve.IsChowForm₂ ω F) : isProductFormOffBranch B ω F := by
  intro a z zi h0 hz
  have hw := sum_smul_basis_mem_forms bs a
  have zr := fun l => (regular_and_zr_iff_ev_eq_zero ad (hz l).1 hw).2.mpr (hz l).2
  obtain ⟨c, -, hc⟩ := ch.2.2 a z zi (fun w => ⟨hA k X _ z _ hw ad.1 ad.2.1 (by rw [ad.2.2.1]; omega) (by omega) zi
    (fun l => ⟨h0 _, zr l, (not_node_and_lo_eq_ord_of_off_branch ad (hz l).1).1⟩) w, by rintro ⟨l, rfl⟩; exact zr l⟩) fun l => ⟨(not_node_and_lo_eq_ord_of_off_branch ad (hz l).1).1, by
      rw [(not_node_and_lo_eq_ord_of_off_branch ad (hz l).1).2 1 one_ne_zero]
      exact ((place_ev_ne_zero_iff (z l).2 1).mp (by rw [place_ev_one]; exact one_ne_zero)).2⟩
  exact ⟨c, hc⟩

theorem finite_setOf_not_off_branch (X : NodalCurve k) (B : Finset k) : {z : X.Pt | ¬ CoordinatisedFunctionField.LiesOutside z.2 B}.Finite := by
  refine (Set.finite_iUnion fun v : X.V => ((Set.Finite.biUnion (insert none (B.image some)).finite_toSet fun x _ =>
    finite_places_over_point (M := X.C v) x).image (Sigma.mk v))).subset ?_
  rintro ⟨v, P⟩ hz
  refine Set.mem_iUnion.mpr ⟨v, P, Set.mem_biUnion (x := CoordinatisedFunctionField.xp P) ?_ rfl, rfl⟩
  by_cases hx : (X.C v).x ∈ P.1
  · rw [(xp_eq_some_iff_mem_and_ev_eq P _).mpr ⟨hx, rfl⟩]
    have : CoordinatisedFunctionField.ev P (X.C v).x ∈ B := by_contra fun hc => hz ⟨hx, hc⟩
    simp [this]
  · simp [(xp_eq_none_iff_x_not_mem P).mpr hx]

omit [CharZero k] [IsAlgClosed k] in
theorem sum_finsum_indicator_range_eq_card {n : ℕ} {z : Fin n → X.Pt} (zi : z.Injective) : ∑ v, ∑ᶠ P, (if (⟨v, P⟩ : X.Pt) ∈ Set.range z then (1 : ℤ) else 0) = n := by
  have e : ∀ w : X.Pt, (if w ∈ Set.range z then (1 : ℤ) else 0) = ∑ j, if w = z j then 1 else 0 := fun w => by
    split_ifs with hw
    · obtain ⟨j, rfl⟩ := hw
      simp [zi.eq_iff]
    · exact (Finset.sum_eq_zero fun j _ => if_neg fun e => hw ⟨j, e.symm⟩).symm
  have e2 : ∀ (w : X.Pt) v, (Function.support fun P => if (⟨v, P⟩ : X.Pt) = w then (1 : ℤ) else 0).Finite := fun w v =>
    ((Set.finite_singleton w).preimage sigma_mk_injective.injOn).subset fun P hP => by simpa using hP
  simp only [e]
  rw [Finset.sum_congr rfl fun v _ => finsum_sum_comm _ _ fun j _ => e2 (z j) v, Finset.sum_comm]
  rw [Finset.sum_congr rfl (g := fun _ => 1) fun j _ => ?_]
  · simp
  generalize z j = w
  obtain ⟨v, P⟩ := w
  rw [Finset.sum_eq_single v (fun u _ hu => by simp [hu]) (by simp), finsum_eq_single _ P fun P' hP => by simp [hP]]
  simp

omit [CharZero k] [IsAlgClosed k] in
theorem chowForm_smul {ω : Fin h → X.Fn} {F} (ch : NodalCurve.IsChowForm₂ ω F) {c : k} (hc : c ≠ 0) (bi : IsSymmetricBihomogeneous (2 * h - 2) (c • F)) : NodalCurve.IsChowForm₂ ω (c • F) := by
  have e : ∀ a b, e2 (c • F) a b = c * e2 F a b := fun a b => by simp [e2]
  refine ⟨bi, fun a b => by rw [e, ← ch.2.1]; simp [hc], fun a z h1 h2 h3 => ?_⟩
  obtain ⟨d, hd, H⟩ := ch.2.2 a z h1 h2 h3
  exact ⟨c * d, mul_ne_zero hc hd, fun b => by rw [e, H, mul_assoc]⟩

theorem dc6_ch (hG : DualisingSheafSections) (hA : ReductionCombinedStatement) (hU : FormUniquenessStatement) (hP : PencilStatement) (hS : GraphSumStatement) (hC : ChowFormExists₂) (ad : X.IsAdmissibleNodalCurve B h) (cq : X.G.IsConnectedWithoutBridges) (h2 : 2 ≤ h) {ω : Fin h → X.Fn}
    (bs : NodalCurve.FormTupleCondition ω) {F} (bi : IsSymmetricBihomogeneous (2 * h - 2) F) (pw : isProductFormOffBranch B ω F) : NodalCurve.IsChowForm₂ ω F := by
  obtain ⟨F₀, ch⟩ := hC k X h ω ad.1 cq h2 bs ad.2.1
  have pw₀ := isProductFormOffBranch_of_chowForm hA ad h2 bs ch
  have nb := ((hS X.G).2 ad.1 cq (by rw [ad.2.2.1]; omega)).2 ad.2.1
  have lv : ∀ v, X.G.GraphVertexCondition v := fun v => ((hS X.G).1 v).mpr (by simpa [GenusWeightedGraph.dp, GenusWeightedGraph.dg, nb] using ad.2.1 v)
  have li : LinearIndependent k fun j : Fin h => (Pi.single (.inl j) 1 : Ix h → k) :=
    (Pi.linearIndependent_single_one (Ix h) k).comp Sum.inl Sum.inl_injective
  have ge := hP k X h ω ad.1 cq h2 bs _ _ li (finite_setOf_not_off_branch X B)
  have es : ∀ (α : Ix h → k) j, sy (Pi.single (.inl j) 1) α = α (.inr j) := fun α j => by simp [sy, Pi.single_apply]
  simp only [es] at ge
  obtain ⟨c, hc, rfl⟩ := hU k _ _ F F₀ bi ch.1 fun a b b' => by
    let T : MvPolynomial (Fin h ⊕ Fin h) k → (Fin h → k) → MvPolynomial (Ix h) k := fun F b => aeval (Sum.elim (MvPolynomial.X ∘ Sum.inr) (C ∘ b)) F
    have e : ∀ F b α, eval α (T F b) = e2 F (α ∘ Sum.inr) b := fun F b α => by
      rw [← coe_aeval_eq_eval, e2, ← coe_aeval_eq_eval]
      change aeval α (aeval _ F) = aeval _ F
      rw [← AlgHom.comp_apply, comp_aeval]
      congr 2
      funext i
      rcases i with i | i <;> simp
    have := eq_zero_of_vanishes_on_generic_pencils ge (T F b * T F₀ b' - T F b' * T F₀ b) ?_
    · have := congr(eval (Sum.elim a a) $this)
      simp only [map_sub, map_mul, e, map_zero, Sum.elim_comp_inr] at this
      exact sub_eq_zero.mp this
    rintro α ⟨n, z, gf, hz⟩
    simp only [map_sub, map_mul, e]
    have hw := sum_smul_basis_mem_forms bs (α ∘ Sum.inr)
    change NodalCurve.HasSimpleOrdinaryZeros (∑ j, (α ∘ Sum.inr) j • ω j) z at gf
    generalize hf : ∑ j, (α ∘ Sum.inr) j • ω j = f at gf hw
    have lo : ∀ w, NodalCurve.lo f w = if w ∈ Set.range z then 1 else 0 := fun w => by
      unfold NodalCurve.lo
      rw [(gf.2.2 w (lv _)).2]
      by_cases h1 : w ∈ Set.range z
      · obtain ⟨j, rfl⟩ := h1
        simp [(gf.2.1 j).2.1]
      · have : (∃ η, X.nd η = w ∧ ¬ X.G.Br η) ↔ w ∈ Set.range X.nd := ⟨fun ⟨η, e, _⟩ => ⟨η, e⟩, fun ⟨η, e⟩ => ⟨η, e, nb η⟩⟩
        simp only [h1, this, if_false]
        split_ifs <;> rfl
    have h0 : ∀ v, f v ≠ 0 := fun v => by
      have := infinite_places₂ (M := X.C v)
      exact (gf.2.2 ⟨v, Classical.arbitrary _⟩ (lv _)).1
    have hn : (n : ℤ) = 2 * h - 2 := by
      rw [← sum_finsum_indicator_range_eq_card gf.1, ← ad.2.2.1]
      exact Finset.sum_congr rfl fun v _ => by rw [← (hG k X).2.2.2.1 f v (h0 v)]; simp only [lo]
    obtain rfl : n = 2 * h - 2 := by omega
    have hz' : ∀ l, CoordinatisedFunctionField.LiesOutside (z l).2 B ∧ NodalCurve.ev f (z l) = 0 := fun l =>
      ⟨not_not.mp (hz l), (regular_and_zr_iff_ev_eq_zero ad (not_not.mp (hz l)) hw).2.mp (.inr (by rw [lo]; simp))⟩
    subst hf
    obtain ⟨c, H⟩ := pw _ z gf.1 h0 hz'
    obtain ⟨c', H'⟩ := pw₀ _ z gf.1 h0 hz'
    rw [H, H, H', H']
    ring
  exact chowForm_smul ch hc bi
end ProPGrothendieck.NodalCurveReduction
