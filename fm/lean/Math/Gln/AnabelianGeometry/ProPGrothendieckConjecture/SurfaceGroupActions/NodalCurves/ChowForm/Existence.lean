import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.LeastOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.GenusNodes

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {X : NodalCurve k}

theorem finite_support_local_order (f : X.Fn) (v : X.V) : (Function.support fun P : (X.C v).FunctionFieldPlace => NodalCurve.lo f ⟨v, P⟩).Finite := by
  refine ((finite_support_ordw (k := k) (f v)).union (componentNodes X v).finite_toSet).subset fun P hP => ?_
  by_contra h
  simp only [Set.mem_union, not_or, Function.mem_support, not_not, Finset.mem_coe, mem_componentNodes] at h
  apply hP
  simp only [NodalCurve.lo]
  rw [if_neg h.2, h.1, add_zero]

theorem card_zeros_le_component_degree (hG : DualisingSheafSections) {f : X.Fn} (hf : f ∈ X.W) {v : X.V} (h0 : f v ≠ 0) {ι : Type} [Fintype ι] (z : ι → (X.C v).FunctionFieldPlace) (hz : z.Injective)
    (h : ∀ i, NodalCurve.NodalVanishesAt f ⟨v, z i⟩) : (Fintype.card ι : ℤ) ≤ X.G.dg v := by
  rw [← (hG k X).2.2.2.1 f v h0, finsum_eq_sum _ (finite_support_local_order f v)]
  calc (Fintype.card ι : ℤ) ≤ ((finite_support_local_order f v).toFinset.card : ℤ) := by
        rw [← Finset.card_univ]
        exact Int.ofNat_le.mpr (Finset.card_le_card_of_injOn z (fun i _ => (finite_support_local_order f v).mem_toFinset.mpr ((h i).resolve_left h0).ne') hz.injOn)
    _ = ∑ P ∈ (finite_support_local_order f v).toFinset, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun P hP => by
        have h1 : NodalCurve.lo f ⟨v, P⟩ ≠ 0 := (finite_support_local_order f v).mem_toFinset.mp hP
        have h2 : 0 ≤ NodalCurve.lo f ⟨v, P⟩ := (hf.1 ⟨v, P⟩).resolve_left h0
        omega

theorem exists_common_zero_of_degree_pos (hG : DualisingSheafSections) (hC : X.G.IsConnectedGraph) (he : 0 < X.G.eu) {f g : X.Fn} (hf : f ∈ X.W) (hg : g ∈ X.W) (h : ∃ z, NodalCurve.NodalVanishesAt f z ∧ NodalCurve.NodalVanishesAt g z) :
    ∃ v, 0 < X.G.dg v ∧ ∃ P, NodalCurve.NodalVanishesAt f ⟨v, P⟩ ∧ NodalCurve.NodalVanishesAt g ⟨v, P⟩ := by
  by_contra hn
  have key : ∀ z : X.Pt, NodalCurve.NodalVanishesAt f z → NodalCurve.NodalVanishesAt g z → f z.1 = 0 ∧ g z.1 = 0 := fun z a b => by
    have : ∀ u ∈ X.W, NodalCurve.NodalVanishesAt u z → u z.1 = 0 := fun u hu c => by_contra fun h0 => hn ⟨z.1, Int.lt_of_lt_of_le Int.one_pos <| by
      simpa using card_zeros_le_component_degree hG hu h0 (fun _ : Unit => z.2) (fun _ _ _ => rfl) fun _ => c, z.2, a, b⟩
    exact ⟨this f hf a, this g hg b⟩
  obtain ⟨z, a, b⟩ := h
  obtain ⟨v, -, hv⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : X.V => (0 : ℤ)) (g := X.G.dg) (by rw [Finset.sum_const_zero]; exact he)
  have h3 := (hG k X).2.2.1
  have sp : ∀ u ∈ X.W, ∀ η, u (X.nd η).1 = 0 → NodalCurve.NodalVanishesAt u (X.nd (X.ι η)) := fun u hu η c => (h3 u hu _).2 (by rw [hu.2, (h3 u hu η).1 (.inl c), neg_zero])
  have := hC.2 (fun v => f v = 0 ∧ g v = 0) (fun (η : X.H) c => key _ (sp f hf η c.1) (sp g hg η c.2)) _ v (key z a b)
  obtain ⟨P⟩ : Nonempty (X.C v).FunctionFieldPlace := exists_place
  exact hn ⟨v, hv, P, .inl this.1, .inl this.2⟩

theorem exists_combination_not_vanishing_at_points (hF : FlowExistence) (hG : DualisingSheafSections) (hB : NoBasePoint) {h : ℕ} {ω : Fin h → X.Fn} (hω : NodalCurve.FormTupleCondition ω) (hl : ∀ v, X.G.GraphVertexCondition v) (hb : ∀ η, ¬ X.G.Br η) {ι : Type} [Finite ι] (z : ι → X.Pt) :
    ∃ a : Fin h → k, ∀ i, ¬ NodalCurve.NodalVanishesAt (∑ j, a j • ω j) (z i) := by
  choose l l0 l1 using fun i => exists_linearForm_leastSectionOrderAt hF hG hB hω (z i) (hl _)
  obtain ⟨a, ha⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists (fun i => dotProductBilin k k (l i)) fun i => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (l0 i)
    exact ⟨Pi.single j 1, by simpa using hj⟩
  refine ⟨a, fun i c => ?_⟩
  obtain ⟨c0, c1⟩ := (l1 i a).1 (ha i)
  have := c.resolve_left c0
  rw [NodalCurve.lo, c1, leastSectionOrderAt] at this
  by_cases q : z i ∈ Set.range X.nd
  · rw [if_pos q, if_pos (q.imp fun η e => ⟨e, hb η⟩)] at this; omega
  · rw [if_neg q, if_neg fun ⟨η, e, _⟩ => q ⟨η, e⟩] at this; omega

theorem exists_chowForm_eq_mul_prod_ev (h1 : ComponentChowForm) {h : ℕ} {ω : Fin h → X.Fn} (hω : NodalCurve.FormTupleCondition ω) (v : X.V) (m : ℕ) (hm : X.G.dg v = m) : ∃ F : MvPolynomial (Fin h ⊕ Fin h) k,
    F.IsWeightedHomogeneous (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) (m, m) ∧ MvPolynomial.rename Sum.swap F = (-1) ^ m * F ∧
    (∀ a b, e2 F a b = 0 ↔ 0 < X.G.dg v ∧ ∃ P, NodalCurve.NodalVanishesAt (∑ j, a j • ω j) ⟨v, P⟩ ∧ NodalCurve.NodalVanishesAt (∑ j, b j • ω j) ⟨v, P⟩) ∧
    ∀ (a : Fin h → k) (ι : Type) [Fintype ι] (z : ι → (X.C v).FunctionFieldPlace), Fintype.card ι = m → z.Injective → (∀ P, NodalCurve.NodalVanishesAt (∑ j, a j • ω j) ⟨v, P⟩ ↔ P ∈ Set.range z) →
      (∀ l, (⟨v, z l⟩ : X.Pt) ∉ Set.range X.nd ∧ NodalCurve.lo 1 (⟨v, z l⟩ : X.Pt) = 0) → ∃ c ≠ 0, ∀ b, e2 F a b = c * ∏ l, NodalCurve.ev (∑ j, b j • ω j) ⟨v, z l⟩ := by
  rcases Nat.eq_zero_or_pos m with rfl | m0
  · refine ⟨1, MvPolynomial.isWeightedHomogeneous_one _ _, by simp, fun a b => by simp [e2, hm], fun a ι _ z c _ _ _ => ⟨1, one_ne_zero, fun b => ?_⟩⟩
    have := Fintype.card_eq_zero_iff.1 c
    simp [e2]
  have hd : ∀ S : Finset (X.C v).FunctionFieldPlace, deg (-negSumPlacesDivisor S) = S.card := fun S => by
    rw [negSumPlacesDivisor, neg_neg]
    induction S using Finset.induction_on with
    | empty => simpa using deg_zero
    | insert a s ha ih => rw [Finset.sum_insert ha, deg_add, deg_single, ih, Finset.card_insert_of_notMem ha]; push_cast; ring
  have sa : ∀ a : Fin h → k, (∑ j, a j • ω j) v = ∑ j, a j • ω j v := fun a => by simp
  obtain ⟨F, f1, f2, f3, f4⟩ := h1 k (X.C v) (-negSumPlacesDivisor (componentNodes X v)) h m (ω · v) (fun a P => NodalCurve.NodalVanishesAt (∑ j, a j • ω j) ⟨v, P⟩) m0 (by rw [hd, ← degree_eq_genus_add_card_componentNodes, hm])
    (fun j => by
      have : ω j ∈ X.W := by rw [← hω.2]; exact Submodule.subset_span ⟨j, rfl⟩
      rw [neg_neg]; exact (mem_formSubspaceOfDivisor_iff _ _).1 ((gen_lo X _).1 this.1 v))
    (fun a P => by
      simp only [NodalCurve.NodalVanishesAt, NodalCurve.lo, sa, Finsupp.neg_apply, neg_neg, negSumPlacesDivisor_apply, mem_componentNodes]
      refine or_congr_right ?_
      split_ifs <;> omega)
  refine ⟨F, f1, f2, fun a b => by rw [f3, hm]; simp [m0], fun a ι _ z c zi zr zn => ?_⟩
  let e := (Fintype.equivFinOfCardEq c).symm
  obtain ⟨c, c0, c1⟩ := f4 a (z ∘ e) (zi.comp e.injective) (fun P => by rw [zr, e.surjective.range_comp]) fun l => by
    obtain ⟨p1, p2⟩ := zn (e l)
    rw [NodalCurve.lo, if_neg p1, add_zero] at p2
    refine ⟨?_, p2⟩
    rw [Finsupp.neg_apply, negSumPlacesDivisor_apply, Function.comp_apply, if_neg (mt (mem_componentNodes X v _).1 p1), neg_zero]
  exact ⟨c, c0, fun b => by rw [c1, ← e.prod_comp, ← sa]; rfl⟩

theorem chx_of_noBasePoint_ch1 : FunctionAndNormValues₂ → FlowExistence → GraphSumStatement → DualisingSheafSections → NoBasePoint → ComponentChowForm → ChowFormExists₂ := by
  intro _ hF hS hG hB h1 k _ _ _ X h ω hC hQ h2 hω ss
  have eu : X.G.eu = 2 * h - 2 := ((hG k X).2.2.2.2 hC h).2 ⟨ω, hω⟩
  have e0 : 0 < X.G.eu := by omega
  have hb := ((hS X.G).2 hC hQ e0).2 ss
  have hl : ∀ v, X.G.GraphVertexCondition v := fun v => ((hS X.G).1 v).2 (by simpa [GenusWeightedGraph.dp, GenusWeightedGraph.dg, hb] using ss v)
  have hW : ∀ a : Fin h → k, ∑ j, a j • ω j ∈ X.W := fun a => (mem_sections_iff_exists_combination hω _).2 ⟨a, rfl⟩
  choose m hm using fun v : X.V => Int.eq_ofNat_of_zero_le (ss v)
  have sm : ∑ v, m v = 2 * h - 2 := by
    have : ((∑ v, m v : ℕ) : ℤ) = X.G.eu := by rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun v _ => (hm v).symm
    omega
  choose F f1 f2 f3 f4 using fun v => exists_chowForm_eq_mul_prod_ev h1 hω v (m v) (hm v)
  have ev : ∀ a b, e2 (∏ v, F v) a b = ∏ v, e2 (F v) a b := fun a b => map_prod _ _ _
  have zr : ∀ a b, e2 (∏ v, F v) a b = 0 ↔ ∃ z, NodalCurve.NodalVanishesAt (∑ j, a j • ω j) z ∧ NodalCurve.NodalVanishesAt (∑ j, b j • ω j) z := fun a b => by
    rw [ev, Finset.prod_eq_zero_iff]
    refine ⟨fun ⟨v, _, c⟩ => ((f3 v a b).1 c).2.elim fun P c => ⟨_, c⟩, fun c => ?_⟩
    obtain ⟨v, c⟩ := exists_common_zero_of_degree_pos hG hC e0 (hW a) (hW b) c
    exact ⟨v, Finset.mem_univ _, (f3 v a b).2 c⟩
  refine ⟨∏ v, F v, ⟨fun c => ?_, ?_, ?_⟩, zr, fun a z zi za zn => ?_⟩
  · obtain ⟨a, ha⟩ := exists_combination_not_vanishing_at_points hF hG hB hω hl hb fun v : X.V => ⟨v, Classical.choice exists_place⟩
    have := fun v => (finite_support_local_order (∑ j, a j • ω j) v).to_subtype
    obtain ⟨b, hb⟩ := exists_combination_not_vanishing_at_points hF hG hB hω hl hb fun i : Σ v, Function.support fun P : (X.C v).FunctionFieldPlace => NodalCurve.lo (∑ j, a j • ω j) ⟨v, P⟩ => ⟨i.1, i.2⟩
    obtain ⟨z, p1, p2⟩ := (zr a b).1 (by rw [c]; exact map_zero _)
    exact hb ⟨z.1, z.2, (p1.resolve_left fun q => ha z.1 (.inl q)).ne'⟩ p2
  · convert MvPolynomial.IsWeightedHomogeneous.prod Finset.univ F _ fun v _ => f1 v using 1
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, sm]
  · rw [map_prod]
    simp only [f2]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sm, Even.neg_one_pow ⟨h - 1, by omega⟩, one_mul]
  · have : ∀ v (l : {l // (z l).1 = v}), ∃ P : (X.C v).FunctionFieldPlace, (⟨v, P⟩ : X.Pt) = z l := by
      rintro v ⟨l, rfl⟩; exact ⟨_, rfl⟩
    choose y hy using this
    have yi : ∀ v, (y v).Injective := fun v l l' c => Subtype.ext (zi (by rw [← hy, ← hy, c]))
    have yr : ∀ v P, NodalCurve.NodalVanishesAt (∑ j, a j • ω j) ⟨v, P⟩ ↔ P ∈ Set.range (y v) := fun v P => by
      rw [za]
      refine ⟨fun ⟨l, c⟩ => ⟨⟨l, congrArg Sigma.fst c⟩, sigma_mk_injective (β := fun v => (X.C v).FunctionFieldPlace) ((hy v _).trans c)⟩, ?_⟩
      rintro ⟨l, rfl⟩; exact ⟨l, (hy v l).symm⟩
    have le : ∀ v, Fintype.card {l // (z l).1 = v} ≤ m v := fun v => by
      have n0 : (∑ j, a j • ω j) v ≠ 0 := fun c => by
        have := infinite_places₂ (M := X.C v)
        exact Set.infinite_univ ((Set.finite_range (y v)).subset fun P _ => (yr v P).1 (.inl c))
      have := card_zeros_le_component_degree hG (hW a) n0 (y v) (yi v) fun l => (yr v _).2 ⟨l, rfl⟩
      rw [hm] at this
      exact_mod_cast this
    have eq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun v _ => le v).1 (by
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv fun l => (z l).1), sm, Fintype.card_fin])
    choose c c0 c1 using fun v => f4 v a _ (y v) (eq v (Finset.mem_univ _)) (yi v) (yr v) fun l => by rw [hy]; exact zn l
    refine ⟨∏ v, c v, Finset.prod_ne_zero_iff.2 fun v _ => c0 v, fun b => ?_⟩
    rw [ev, ← Fintype.prod_fiberwise fun l => (z l).1, ← Finset.prod_mul_distrib]
    simp only [c1, hy]
end ProPGrothendieck.NodalCurveReduction
