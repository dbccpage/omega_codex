import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.ConnectingClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Filter Submodule Module Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {L : LayerData p} {I : Type} [Fintype I] {g : I → L.U → Br p (I → L.U)} {S : Finset I}
variable (g S) in
def IntervalSectionProperty (Ψ : ContinuousCharacterPoint p (I → L.U)) : Prop := ∀ d (b : ∀ i, L.U → Icc ({i} : Finset I) S → ℂ_[p]), (∀ i o, ∃ M, IsInvariantSectionGraph (mt (co Ψ.1 ·) (vl Ψ ∘ g ·) _) L.N ⟨{i}, o⟩ (L.Y (co Ψ.1 i)) M ∧ b i ∈ M ∧ (b i · ⟨_, o⟩) = d • vl Ψ ∘ g i) →
  dd (vl Ψ ∘ g ·) S d b ∈ MatrixCoboundaries₂ (mt (co Ψ.1 ·) (vl Ψ ∘ g ·) _)
theorem mem_submodule_of_singleton_mem_Icc_imp {A U : Type} [CommRing A] {i : I} {P : Submodule A (U → Icc {i} S → A)} {b} (h : {i} ∈ Icc {i} S → b ∈ P) : b ∈ P := by
  by_cases o : {i} ∈ Icc {i} S
  exacts [h o, (funext₂ fun _ T => (o (mem_Icc.2 ⟨le_rfl, (mem_Icc.1 T.2).elim le_trans⟩)).elim : b = 0) ▸ zero_mem _]
set_option maxHeartbeats 1000000 in
theorem connectingCocycle_mem_matrixCoboundaries (si : ProductSliceStatement) (G : IsFactorSections L g) {M : ∀ i : I, Submodule (Br p (I → L.U)) (L.U → Icc ({i} : Finset I) S → Br p (I → L.U))} (F : ∀ i o, FractionFieldSection (mt (th p L.U ·) g (Icc {i} S)) L.N ⟨{i}, o⟩ (FamilySectionsAlong (th p L.U i) L.Y) (M i)) (Φ : ContinuousCharacterPoint p _) (t : Φ.1 ∈ FiniteOrderCharacters₂ p _) (k : ∀ i ∈ S, IsGoodPointOfFamily L.N L.Y (co Φ.1 i))
    (h : ∀ T ⊆ S, T ≠ S ∨ ∏ i ∈ S, co Φ.1 i ≠ 1 → ∀ R, HoldsOffThinSet R → ∃ Ψ : ContinuousCharacterPoint p _, Ψ.1 ∈ FiniteOrderCharacters₂ p _ ∧ R Ψ.1 ∧ IntervalSectionProperty g T Ψ) (d) (b : ∀ i : I, L.U → Icc ({i} : Finset I) S → ℂ_[p]) (m : ∀ (i : I) (o : {i} ∈ Icc {i} S), b i ∈ vm (vl Φ) (M i) ∧ (b i · ⟨_, o⟩) = d • vl Φ ∘ g i) :
    dd (vl Φ ∘ g ·) S d b ∈ MatrixCoboundaries₂ (mt (co Φ.1 ·) (vl Φ ∘ g ·) _) := by
  have a := fun i o Ψ t k => (G.a o).2 _ (F i o) Ψ t k
  have io : ∀ {i} {S : Finset I}, {i} ∈ Icc {i} S ↔ i ∈ S := by simp
  choose e e0 e1 using fun i : S => (a i (io.2 i.2) Φ t (k _ i.2)).1
  choose β b1 using fun i => show ∃ β, ∀ o : {i} ∈ Icc {i} S, β ∈ M i ∧ (β · ⟨_, o⟩) = (∏ i, e i) • g i from (em (i ∈ S)).elim (fun o => (dvd_prod_of_mem e (mem_univ ⟨i, o⟩)).elim fun c w =>
    (e1 ⟨i, o⟩ _ (smul_mem _ c (mem_familySectionsAlong_iff.2 fun Ψ => L.gn.2.2.1 _ (G i Ψ).1))).imp fun β u _ => ⟨u.1, by rw [w, mul_smul]; exact u.2⟩) fun n => ⟨0, fun o => (n (io.1 o)).elim⟩
  replace e0 : vl Φ (∏ i, e i) ≠ 0 := by rw [map_prod]; exact prod_ne_zero_iff.2 fun i _ => e0 i
  generalize ∏ i, e i = e at e0 b1
  have b2 : ∀ Ψ i o, (fun x => vl Ψ (β i x ⟨_, o⟩)) = vl Ψ e • vl Ψ ∘ g i := fun Ψ i o => funext fun x => (congrArg (vl Ψ) (congrFun (b1 i o).2 x)).trans (map_mul ..)
  obtain ⟨-, _, x, -, nt, -, tf⟩ := L.pk.2.2 I
  replace tf := fun T => (tf g G.z).1 (Ioc ∅ T) empty_notMem_Ioc_empty Icc_subset_Ioc_empty
  have z := connectingCocycle_mem_matrixCocycles G.z e fun i => mem_submodule_of_singleton_mem_Icc_imp fun o => (F i o).zr (b1 i o).1
  have f : ∀ T ⊆ S, T ≠ S ∨ ∏ i ∈ S, co Φ.1 i ≠ 1 → tr _ _ ∘ dd g S e β ∈ MatrixCoboundaries₂ (mt (th p L.U ·) g (Ioc ∅ T)) := fun T u v => (tf T).bd (linearMap_comp_mem_matrixCocycles _ (tr_o u) z) fun f n => by
    obtain ⟨Ψ, c, ⟨r, r'⟩, y⟩ := h T u v _ (Th_and_of_isDomain ((Th_iff_exists_ne_zero_function (R := fun ψ => ∀ Ψ : ContinuousCharacterPoint p _, Ψ.1 = ψ → vl Ψ f ≠ 0)).2 ⟨f, n, fun Ψ n Ψ' e => by rwa [show Ψ' = Ψ from Subtype.ext e]⟩)
      (holdsOffThinSet_forall_finite (Set.finite_univ (α := I)) fun i _ => ((si p _ L.pk.1 I ∅ 1 .univ (.const 1) (by simp)).2 i (by simp)).1 _ L.gn.2.2.2.1.1))
    refine ⟨Ψ, r Ψ rfl, ?_⟩
    rw [truncation_comp_connectingCocycle u, map_connectingCocycle, pv_value_mt]
    exact y _ _ fun i o => ⟨_, isInvariantSectionGraph_map_truncation u o (Icc_subset_Icc_right u o) (a i _ Ψ c (r' i trivial)).2.1, ⟨_, comp_mem_vm _ (b1 i (Icc_subset_Icc_right u o)).1, funext₂ fun x K => by simp [tr_a, apply_dite (vl Ψ)]⟩,
      .trans (funext fun x => congrArg (vl Ψ) (show tr _ (Icc {i} T) (β i x) ⟨_, o⟩ = _ by rw [tr_a, dif_pos (Icc_subset_Icc_right u o)])) (b2 Ψ i (Icc_subset_Icc_right u o))⟩
  have q : (vl Φ ∘ dd g S e β ·) ∈ MatrixCoboundaries₂ (pv (vl Φ) (mt (th p L.U ·) g (Ioc ∅ S))) := by
    by_cases n : ∏ i ∈ S, co Φ.1 i = 1
    swap; · exact map_mem_matrixCoboundaries _ (by convert f S subset_rfl (.inr n) using 1; ext x K; simp [tr_a])
    obtain ⟨c, u, v⟩ := tri_ind (tf S).tr (.id _) {b | ∀ T ⊂ S, tr _ _ ∘ b ∈ MatrixCoboundaries₂ (mt (th p L.U ·) g (Ioc ∅ T))} (fun b u c v T w => by convert sub_mem (u T w) (linearMap_comp_mem_matrixCoboundaries _ (tr_o w.le) v) using 1; ext; simp) (S.card - 1)
      (fun T l b u v => (tri_top (tf T).tr (fun K => by_contra fun n => (tf T).g0.elim fun Ψ i => ((tf T).ne (((RingHom.injective_iff_ker_eq_bot _).1 i.1).trans Ideal.span_singleton_zero.symm) K).elim fun j w =>
        n ⟨x j, fun e => w ((congrArg _ (((tf T).dg ..).symm.trans e)).trans (map_one _))⟩) (u T ((mem_Ioc.1 T.2).2.lt_of_ne fun e => l.ne (by rw [e]))) ⟨T, mem_Ioc.2 ⟨(mem_Ioc.1 T.2).1, le_rfl⟩⟩
        fun y J w => by rw [Function.comp, tr_a, dif_pos (Ioc_subset_Ioc_right (mem_Ioc.1 T.2).2 J.2)]; exact v y _ w).imp fun a w y => Eq.trans (by rw [Function.comp, tr_a, dif_pos T.2]; rfl) (w y)) _ fun T u => f T u.le (.inl u.ne)
    convert map_mem_matrixCoboundaries (vl Φ) u using 1
    ext y ⟨K, w⟩
    refine sub_eq_zero.1 ((map_sub ..).symm.trans ?_)
    obtain rfl | l := (mem_Ioc.1 w).2.eq_or_lt
    · exact congrFun (nt K (mem_Ioc.1 w).1.ne' _ (coord_mem_cocycles_of_triangular (tf K).tr (sub_mem z ((tf K).rp.bo u)) ((tf K).dg · ⟨K, w⟩) v) Φ n) y
    exact (congrArg _ (v y ⟨K, w⟩ (by have := card_lt_card l; have := card_lt_card (mem_Ioc.1 w).1; dsimp only; omega))).trans (map_zero _)
  rw [map_connectingCocycle, pv_value_mt] at q
  refine (sub_mem_iff_left _ (smul_mem _ (d / vl Φ e) q)).1 ?_
  convert dd_sub_mem_matrixCoboundaries (d := d) (b := b) (b' := fun i => (d / vl Φ e) • fun x => vl Φ ∘ β i x) fun i => mem_submodule_of_singleton_mem_Icc_imp fun o => ((a i o Φ t (k i (io.1 o))).2.1.2.2.2 _ (sub_mem (m i o).1 (smul_mem _ _ (comp_mem_vm _ (b1 i o).1)))).1
    (sub_eq_zero.2 ((m i o).2.trans (funext fun x => by simp [congrFun (b2 Φ i o) x, ← mul_assoc, e0]))) using 2
  ext; simp [dd, mul_sub, mul_sum, ← mul_assoc, e0]
variable (si : ProductSliceStatement) (av : AV') (cr : CocycleTransferStatement) (jd : DerivativesAtPoint) (ba : LimitCocycleContinuous) {C : Set (LayerData p)} (cl : ∀ L ∈ C, ∀ ψ ∈ FiniteOrderCharacters₂ p L.U, ∃ L' ∈ C, Cv L L' ψ)
include si av cr jd ba cl
theorem exists_fractionFieldSection_family (c : L ∈ C) (G : IsFactorSections L g) (S : Finset I) : ∃ M : ∀ i, Submodule (Br p (I → L.U)) (L.U → Icc ({i} : Finset I) S → Br p (I → L.U)), ∀ i o, FractionFieldSection (mt (th p L.U ·) g (Icc {i} S)) L.N ⟨{i}, o⟩ (FamilySectionsAlong (th p L.U i) L.Y) (M i) := by
  choose M h using fun i => xa_all si av cr jd ba cl i S L c g G
  exact ⟨fun i => if o : _ then M i o else ⊥, fun i o => by simpa only [dif_pos o] using h i o⟩
set_option maxHeartbeats 1000000 in
theorem exists_finiteOrder_intervalSectionProperty (S : Finset I) : ∀ L ∈ C, ∀ g, IsFactorSections L g → ∀ R, HoldsOffThinSet R → ∃ Ψ : ContinuousCharacterPoint p (I → L.U), Ψ.1 ∈ FiniteOrderCharacters₂ p _ ∧ R Ψ.1 ∧ IntervalSectionProperty g S Ψ := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro L c g G R r
    obtain ⟨P, p1, p2⟩ := L.two si (Th_and_of_isDomain r G.ne)
    by_cases h : ∃ i, S = {i}
    · obtain ⟨i, rfl⟩ := h
      obtain ⟨_, rfl, -, r, -⟩ := exists_point_of_holdsOffThinSubset (p2 {P.1} rfl)
      refine ⟨P, p1, r, fun d b m => (funext₂ fun x ⟨K, w⟩ => ?_ : dd _ _ d b = 0) ▸ zero_mem _⟩
      obtain rfl := (subset_singleton_iff.1 (mem_Ioc.1 w).2).resolve_left (mem_Ioc.1 w).1.ne'
      simpa [dd, tr_a, sub_eq_zero] using congrFun (m i (by simp)).choose_spec.2.2 x
    push Not at h
    obtain ⟨L', c', j, N, n1, je, j1, ng, -, n3, n4⟩ := cl L c (∏ i ∈ S, co P.1 i) (prod_induction _ (· ∈ FiniteOrderCharacters₂ p L.U) (fun _ _ a b => IsLocallyConstant.mul a b) (.const 1) fun i _ => p1.comp_continuous (continuous_mulSingle (A := fun _ => L.U) i))
    obtain ⟨⟨F, _, f1, f2⟩, f3⟩ := si p _ L.pk.1 I S P.1 _ p1 rfl
    obtain ⟨Ψ, ⟨⟨t, e⟩, r, ne⟩, cv⟩ := ((f1.and (f2 _ (p2 _ rfl))).and (eventually_all.2 fun l => (f2 _ ((f3 l (h l)).1 _ n4)).and ((f2 _ ((f3 l (h l)).1 _ ng.1)).and
      (eventually_all.2 fun T : {T : Finset I // T.erase l ≠ ∅ ∧ T.erase l ≠ S.erase l} => f2 _ ((f3 l (h l)).2 T _ T.2.1 T.2.2 ng.2))))).exists
    simp only [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr, Set.mem_ofPred_eq] at e cv
    rw [← e] at j1 n3
    refine ⟨Ψ, t, r, fun d b m => ?_⟩
    obtain ⟨Φ, t', u⟩ := exists_finiteOrder_coordinate_eq_comp j je.continuous Ψ t
    obtain ⟨g', G', v⟩ := exists_Gs_value_comp_eq L' av Φ t' (fun l => (vl Ψ ∘ g l) ∘ j) fun l => ⟨u l ▸ (cv l).1.2.2.2 _ (G l Ψ).1, fun _ => (av p _ (L.pk.2.2 I).1 Ψ t).1 _⟩
    obtain ⟨M, w⟩ := exists_fractionFieldSection_family si av cr jd ba cl c' G' S
    have ok := fun l => (u l).symm ▸ (cv l).1.2.1
    have a := fun i o => ((G'.a o).2 _ (w i o) Φ t' (ok i)).2.1
    have y := connectingCocycle_mem_matrixCoboundaries si G' w Φ t' (fun l _ => ok l) (fun T s n => ih T (s.ssubset_of_ne (n.resolve_right fun n => n (MonoidHom.ext fun y => by simpa [u] using DFunLike.congr_fun j1 y))) L' c' g' G') d
    have q : ∀ D, mt (co Φ.1 ·) (vl Φ ∘ g' ·) D = mt (co Ψ.1 ·) (vl Ψ ∘ g ·) D ∘ j := fun D => mt_congr₂ (χ' := fun l => co Ψ.1 l ∘ j) (g' := fun l => (vl Ψ ∘ g l) ∘ j) fun _ _ => ⟨fun l _ => congrArg DFunLike.coe (u l), fun _ _ l _ => v l⟩
    simp only [q] at a y
    simp only [u, v] at a y
    obtain ⟨K, _, κ, ρ, γ, nat⟩ := transfer_natural_mod_coboundaries (p := p) je
    obtain ⟨τ, t0, t1, -⟩ := nat _ _ (G.rp Ψ (Icc_subset_Ioc_empty (S := S)))
    choose σ s0 s1 s2 using fun i => nat _ _ (G.rp Ψ (Icc_subset_Icc_of_mem_Icc (A := {i}) (S := S)))
    have := j.range.quotient_finite_of_isOpen je.isOpen_range
    have := j.range.finiteIndex_of_finite_quotient
    have gy := fun i => smul_mem _ d (L.gn.2.2.1 _ (G i Ψ).1)
    choose β b1 using fun i => show ∃ β, ∀ o : {i} ∈ Icc {i} S, β ∈ vm (vl Φ) (M i) ∧ (β · ⟨_, o⟩) = (d • vl Ψ ∘ g i) ∘ j from (em ({i} ∈ Icc {i} S)).elim (fun o => (((a i o).2.2.1 _).1 ((cv i).1.2.2.1 _ (gy i))).imp fun _ h _ => h) fun n => ⟨0, fun o => (n o).elim⟩
    obtain ⟨α, y⟩ := y β b1
    have y1 : τ (dd (fun l => (vl Ψ ∘ g l) ∘ j) S d β) ∈ MatrixCoboundaries₂ (mt (co Ψ.1 ·) (vl Ψ ∘ g ·) (Ioc ∅ S)) := by
      rw [← y]; exact (sub_mem_iff_left _ (LinearMap.mem_range_self _ α)).1 (t1 _ ((G.rp Ψ Icc_subset_Ioc_empty).bo ⟨α, rfl⟩))
    have y2 := t1 _ (connectingCocycle_mem_matrixCocycles (S := S) (fun i => (sat_b L.gn.2.1 (co_c Ψ i)).2 (G i Ψ).1) d fun _ => zero_mem _)
    refine (sub_mem_iff_left _ ?_).1 (dd_sub_mem_matrixCoboundaries (b' := fun i => σ i (β i)) fun i => mem_submodule_of_singleton_mem_Icc_imp fun o => ?_)
    · convert sub_mem y1 y2 using 1
      rw [sub_sub_eq_add_sub, add_sub_right_comm, ← map_sub, show dd _ S d β - _ ∘ j = ∑ i ∈ S, tr _ _ ∘ β i by ext; simp [dd], map_sum, sum_congr rfl fun i _ =>
        show τ (tr _ _ ∘ β i) = tr _ _ ∘ σ i (β i) from funext fun x => by simp only [t0, s0, Function.comp, map_smul, map_sum, tr_x, map_sub]]
      ext; simp [dd, sub_eq_add_neg]
    obtain ⟨M₀, m, m1, m2⟩ := m i o
    have dg := fun x => (mt_diagonal (χ := co Ψ.1) (g := (vl Ψ ∘ g ·)) x ⟨_, o⟩).trans (DFunLike.congr_fun (prod_singleton ..) x)
    have sb := sat_b L.gn.1 (co_c Ψ i)
    have rk := fun k a => (G.k (Icc {i} S) (k := k) (n1 a)).2 Ψ
    have s3 := fun b u y s => (s2 i b ((a i o).2.1 u)).2.2 _ _ y (sb.2 s) (tri_r (mt_triangular empty_notMem_Icc_singleton) rfl dg)
    refine mem_matrixCoboundaries_of_entry_mem (mt_triangular empty_notMem_Icc_singleton) rfl dg m.1 (fun b u => (m.2.2.2 b u).1) (sub_mem m1 (isInvariantSectionGraph_le (θ := fun T => ∏ l ∈ T.1, co Ψ.1 l) (mt_triangular empty_notMem_Icc_singleton) mt_diagonal (fun T => ne T fun e => empty_notMem_Icc_singleton (e ▸ T.2)) (fun T n => ?_) rfl rk
      (transfer_coboundaries_and_Ms (G.rp Ψ Icc_subset_Icc_of_mem_Icc) (mt_triangular empty_notMem_Icc_singleton) rfl dg sb.1 (s1 i) (vm (vl Φ) (M i) ⊓ ((L.Y (co Ψ.1 i)).map (.funLeft _ _ j)).comap (bt _ _ ⟨_, o⟩)) (fun b u => s3 b u.1)
        (fun y s => (((a i o).2.2.1 _).1 ((cv i).1.2.2.1 _ s)).imp fun b u => ⟨⟨u.1, y, s, u.2.symm⟩, u.2⟩) (fun b ⟨u, y, s, e⟩ => ⟨(s2 i b ((a i o).2.1 u)).1, ⟨y, s, e.symm, fun f => mem_matrixCoboundaries_of_entry_mem (θ := (co Ψ.1 i).comp j) (fun x => mt_triangular empty_notMem_Icc_singleton (j x)) rfl (fun x => dg _)
          (a i o).1 (fun b u => ((a i o).2.2.2 b u).1) u (mem_coboundaries_iff_exists_mul_sub_one.2 ((mem_coboundaries_iff_exists_mul_sub_one.1 f).imp fun _ f x => (congrFun e x).symm.trans (f _)))⟩, fun k f => ?_⟩) rk).2 ⟨m.1, m.2.1, m.2.2.1, fun b u => ⟨(m.2.2.2 b u).1, fun k f => (m.2.2.2 b u).2 k (n1 f)⟩⟩
      (mem_sup_left (mem_map_of_mem ⟨(b1 i o).1, _, gy i, (b1 i o).2.symm⟩)))) (by convert neg_mem (s3 _ (b1 i o).1 _ (gy i) (b1 i o).2) using 1; ext x; simp [congrFun m2 x])
    · have b : i ∈ T.1 := (mem_Icc.1 T.2).1 (by simp)
      simp only [prod_singleton]
      by_cases q : T.1.erase i = S.erase i
      · rw [← insert_erase b, q, insert_erase ((mem_Icc.1 T.2).2 b)]; exact hasNoInvariantMap_of_trivial_action (cv i).2.1.2.1 fun k f => (n3 k f).2
      exact (cv i).2.2 ⟨T, fun e => n (Subtype.ext (by rw [← insert_erase b, e]; rfl)), q⟩
    obtain ⟨k', e', l⟩ := (n3 k f).1
    obtain ⟨f', ⟨κ, rfl, -⟩, -⟩ := L.gn.2.2.2.2.1 k (n1 f)
    exact ⟨b ∘ k', ⟨((a i o).2.2.2 b u).2 k' e', y ∘ κ, L.yk (co_c Ψ i) (n1 f) y s, (congrArg (y ∘ ·) l.symm).trans (congrArg (· ∘ k') e)⟩, (s2 i b ((a i o).2.1 u)).2.1 κ k' f' l (rk _ f)⟩
omit cl
set_option maxHeartbeats 1000000 in
theorem aux_of_layerClassClosedUnderCoverings (lb : LayerClassClosedUnderCoverings) : FamilySectionsRegularAtGoodPoints := by
  intro p _ Q _ _ _ _ _ _ γ a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ k1 k2 U₀ k3 k4 Y m pe ym tt X n px xl U le o
  refine ev_mono₃ (lb p Q γ a b G₀ h1 h2 h3 h4 h5 E κ k1 k2 U₀ k3 k4 Y m pe ym tt X n px xl U le o) fun N ⟨C, _, u, v, c, cl⟩ I _ s θ g h S => ?_
  obtain rfl : θ = th p U := funext fun i => (h i).2.1
  have G : IsFactorSections ⟨U, N, Y U, X U, u, v⟩ g := fun i Ψ => ⟨(h i).2.2 Ψ ⟨_, co_c Ψ i⟩ rfl ▸ mem_familySectionsAlong_iff.1 (h i).1 ⟨_, co_c Ψ i⟩, fun Ψ' e => ((h i).2.2 Ψ' ⟨_, co_c Ψ i⟩ e.symm).trans ((h i).2.2 Ψ _ rfl).symm⟩
  refine (exists_fractionFieldSection_family si av cr jd ba cl c G S).imp fun M F Ψ t M' e => ?_
  obtain rfl : M' = fun i => vm (vl Ψ) (M i) := funext e
  refine ⟨by rintro i ⟨_, o⟩ rfl; exact ⟨(F i o).zr, fun k => ((G.a o).2 _ (F i o) Ψ t k).2.1⟩, fun β k => ?_⟩
  convert connectingCocycle_mem_matrixCoboundaries si G F Ψ t (fun i w => (k i ⟨{i}, by simpa⟩ rfl).1) (fun T _ _ => exists_finiteOrder_intervalSectionProperty si av cr jd ba cl T _ c g G) 1 (β · |>.1) fun i o => ⟨(β i).2, (k i ⟨_, o⟩ rfl).2.trans (one_smul ..).symm⟩ using 1
  ext x T
  simp only [dd, tr_a, Pi.sub_apply, Finset.sum_apply, one_smul, Function.comp]
  congr! 2
  split_ifs with w
  exacts [Subtype.val_injective.extend_apply _ _ ⟨_, w⟩, Function.extend_apply' _ _ _ fun ⟨y, e⟩ => w (e ▸ y.2)]
end ProPGrothendieck.VirtuallySolubleAction
