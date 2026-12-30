import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GenericRepresentations
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.TwistsAndDuals
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Statement
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.JacquetModulePairing
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GelfandKazhdanLemma
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SortedCuspidalProduct
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.LinkedSegments
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL (reidx SCusp IsDual rhoB reindexToFin SC IsSeg InD IsSegmentQuotientFamily)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Ref fl exists_blocks_refinement emb_le le_of le_iso one_blk sq_iso sum_card exists_sub emb_of BlockInducedRepresentation IsCentralExponent IsGenericRepresentation W1 IsGLWhittakerFunctional)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
open ClassTwistDual (twistClass twistClass_cl twistClass_twistClass twistClass_zero)
theorem mem_top {Δ : AutomorphicRepresentationsGL.Sg x.v} {b c : Cl x} {m : ℕ} (e : twistClass (cl Δ.σ) (Δ.k / 2) = twistClass b (-m)) :
    c ∈ pts Δ ↔ ∃ j : ℕ, m ≤ j ∧ j ≤ m + Δ.k ∧ c = twistClass b (-j) := by
  have k : ∀ i j : ℕ, i + j = m + Δ.k → cl (Δ.σ.tw ((i : ℕ) - Δ.k / 2)) = twistClass b (-j) := fun i j h => by
    have h : (i : ℝ) + j = m + Δ.k := by exact_mod_cast h
    rw [show (i - Δ.k / 2 : ℂ) = ((Δ.k / 2 + (i - Δ.k) : ℝ) : ℂ) by push_cast; ring, ← twistClass_cl, ← twistClass_twistClass, e, twistClass_twistClass]
    congr 1; linarith
  simp only [pts, List.mem_ofFn]
  exact ⟨fun ⟨i, h⟩ => ⟨m + Δ.k - i, by omega, by omega, h ▸ k _ _ (by omega)⟩,
    fun ⟨j, a, b, h⟩ => ⟨⟨m + Δ.k - j, by omega⟩, h ▸ k _ _ (by simp only; omega)⟩⟩
theorem linked_of {Δ Δ' : AutomorphicRepresentationsGL.Sg x.v} {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ Δ'.k + 1) (h3 : Δ'.k < m + Δ.k)
    (e : twistClass (cl Δ.σ) (Δ.k / 2) = twistClass (twistClass (cl Δ'.σ) (Δ'.k / 2)) (-m)) : Δ.Linked Δ' := by
  set b := twistClass (cl Δ'.σ) (Δ'.k / 2) with hb
  have cb : ClassTwistDual.Cu b := ClassTwistDual.Cu.tw _ ⟨_, _, Δ'.sc, rfl⟩
  have inj : ∀ i j : ℕ, twistClass b (-i) = twistClass b (-j) → i = j := fun i j h => by
    have := congrArg ClassTwistDual.ex h
    rw [ClassTwistDual.ex_tw cb, ClassTwistDual.ex_tw cb] at this
    simpa using this
  have e' : twistClass (cl Δ'.σ) (Δ'.k / 2) = twistClass b (-(0 : ℕ)) := by simp [twistClass_zero, hb]
  let U : AutomorphicRepresentationsGL.Sg x.v := ⟨_, Δ'.σ.tw ((Δ'.k / 2 - (m + Δ.k : ℕ) / 2 : ℝ) : ℂ), m + Δ.k, AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw Δ'.sc _⟩
  have eU : twistClass (cl U.σ) (U.k / 2) = twistClass b (-(0 : ℕ)) := by
    rw [← e', ← twistClass_cl, twistClass_twistClass]; simp [U]
  refine ⟨fun s => ?_, fun s => ?_, U, fun d τ => ?_⟩
  · obtain ⟨j, -, a, k⟩ := (mem_top e').1 (sub_iff.1 s ((mem_top e).2 ⟨m + Δ.k, by omega, le_rfl, rfl⟩))
    have := inj _ _ k; omega
  · obtain ⟨j, a, -, k⟩ := (mem_top e).1 (sub_iff.1 s ((mem_top e').2 ⟨0, le_rfl, by omega, rfl⟩))
    have := inj _ _ k; omega
  · simp only [mem_pts, mem_top e, mem_top e', mem_top eU]
    refine ⟨fun ⟨j, _, a, k⟩ => ?_, fun h => h.elim (fun ⟨j, _, a, k⟩ => ⟨j, by omega, by simpa [U] using a, k⟩)
      fun ⟨j, _, a, k⟩ => ⟨j, by omega, by simp only [U]; omega, k⟩⟩
    simp only [U] at a
    by_cases c : m ≤ j
    exacts [.inl ⟨j, c, by omega, k⟩, .inr ⟨j, by omega, by omega, k⟩]
end LocalHarmonicAnalysis.LinkedSegments
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.ClassTwistDual
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA IsSubquotientOfQuotient
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL (reidx SCusp IsDual rhoB reindexToFin SC IsSeg InD IsSegmentQuotientFamily)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Ref fl exists_blocks_refinement emb_le le_of le_iso one_blk sq_iso sum_card exists_sub emb_of BlockInducedRepresentation IsCentralExponent IsGenericRepresentation W1 IsGLWhittakerFunctional)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl cl_eq class_reindex cl_eq_of_rIso iso_of_class_eq₂ good_cl dm cl_out dm_class_eq_card cl_surj Dat ClassProductRelation ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ exists_dat exists_class_embeds_product self_aux forall2_embeds_singleton fam)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {β β' : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} {L M M' A B : List (Cl x)} {φ φ' c d a b : Cl x} {s t K : ℝ}
open LocalHarmonicAnalysis.LinkedSegments (IsGenericClass generic_iff_isGenericClass exists_isGenericClass_subquotient isGenericClass_embedding_unique comp_ne sub_quo)
variable {ψ : AddChar x.K Circle} {k N : ℕ} {p q r : Sg x} {l T R : List (Sg x)} (H : RankOneResults x ψ)
theorem pairwise_add_length_le_size (l : List (Sg x)) : l.Pairwise fun p q => p.2 + q.2 + l.length ≤ sz l := by
  suffices l.Pairwise fun p q => p.2 + q.2 ≤ (l.map Prod.snd).sum from this.imp fun h => by unfold sz; omega
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    refine .cons (fun b hb => ?_) (ih.imp fun h => by simp only [List.map_cons, List.sum_cons]; omega)
    have := List.single_le_sum (l := l.map Prod.snd) (by simp) _ (List.mem_map_of_mem hb)
    simp only [List.map_cons, List.sum_cons]; omega
theorem le_of_emb {G X X' : Type} [Group G] [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    {P : Submodule ℂ (G → X)} {P' : Submodule ℂ (G → X')} (h : IsRightInvariantSpace P) : Emb P' (AutomorphicComparison.invariantSubrepresentation P h) → EmbedsEquivariantly₂ P P' := fun ⟨T, a, b, c⟩ => by
  obtain ⟨r, hr⟩ := P.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  let S : (G → X) →ₗ[ℂ] (G → X') := LinearMap.pi fun g => LinearMap.proj 1 ∘ₗ T ∘ₗ r ∘ₗ LinearMap.funLeft ℂ X (· * g)
  have hS : ∀ f (hf : f ∈ P), S f = T ⟨f, hf⟩ := fun f hf => funext fun g =>
    (congrArg (fun y => T y 1) (LinearMap.congr_fun hr ⟨_, h g f hf⟩)).trans ((congrFun (c g ⟨f, hf⟩) 1).trans (by simp [rt]))
  exact ⟨S, fun f hf => hS f hf ▸ b _, fun f hf e => congrArg Subtype.val (a ((hS f hf).symm.trans (e.trans (map_zero T).symm))),
    fun g f => funext fun u => congrArg (fun y => T (r y) 1) (funext fun w => congrArg f (mul_assoc w u g))⟩
include H
section
variable (hN : UnlinkedBoundedSizeProperty ψ N)
include hN
theorem lemT (o : IsUnlinkedSegmentList (T ++ R)) (ne : T ≠ []) (hT : ∀ p ∈ T, ex p.1 = K) (hR : ∀ p ∈ R, ex p.1 < K) (z : sz (T ++ R) ≤ N + 1)
    (z' : T.Pairwise fun p _ => p.2 + 2 ≤ N) : AllSubmodulesGeneric ψ (T ++ R) := fun φ e => by
  have cT := fun p hp => o.1 p (List.mem_append_left R hp)
  have cR := fun p hp => o.1 p (List.mem_append_right T hp)
  obtain ⟨P, a, b, c⟩ := extract H hN (fun p hp => ⟨cT p hp, hT p hp⟩) z' (B := R.map (Q ψ)) [] (by simpa using e)
  have m : ∀ t ∈ T.flatMap tl, Cu t.1 ∧ ex t.1 = K - 1 := fun t ht =>
    let ⟨p, hp, k⟩ := List.mem_flatMap.1 ht; hT p hp ▸ isCuspidalClass_exponent_of_mem_tail (cT p hp) t k
  have o2 := List.pairwise_append.1 o.2
  refine finish H hN a (fun e => ne (List.length_eq_zero_iff.1 (by simp [← b, e]))) (l := T.flatMap tl ++ R)
    ⟨List.forall_mem_append.2 ⟨fun t ht => (m t ht).1, cR⟩, List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun t ht u hu =>
      unlinked_of_exponent_eq (m t ht).1 (m u hu).1 ((m t ht).2.trans (m u hu).2.symm), o2.2.1, fun t ht r hr =>
      let ⟨p, hp, k⟩ := List.mem_flatMap.1 ht; un_of_mem_tl (cT p hp) (cR r hr) (o2.2.2 p hp r hr) (hT p hp ▸ hR r hr) t k⟩⟩
    (List.forall_mem_append.2 ⟨fun t ht => by linarith [(m t ht).2], hR⟩) (by have := size_flatMap_tail_add_length T; rw [sz_app] at z ⊢; omega) (by simpa using c)
theorem two1 (hp : Cu p.1) (hq : Cu q.1) (u : Un p q) (z : p.2 + q.2 + 1 ≤ N) (h : ex q.1 < ex p.1 ∨ 1 ≤ q.2 ∧ (ex p.1 = ex q.1 ∨
    ex p.1 < ex q.1 ∧ (ex p.1 + 1 ≠ ex q.1 ∨ ex p.1 - p.2 < ex q.1 - q.2))) : AllSubmodulesGeneric ψ [p, q] := by
  have o : IsUnlinkedSegmentList [p, q] := ⟨by simp [hp, hq], by simp [u]⟩
  rcases h with h | ⟨k, h | ⟨h, h'⟩⟩
  · exact lemT H hN (T := [p]) (R := [q]) (K := ex p.1) o (by simp) (by simp) (by simpa) (by simp [sz]; omega) (by simp)
  · exact lemT H hN (T := [p, q]) (R := []) (K := ex p.1) o (by simp) (by simp [h]) (by simp) (by simp [sz]; omega) (by simp; omega)
  intro φ e
  have u' : Un p (q.1, 0) := ⟨fun ⟨m, a, b, c, e⟩ => by
    obtain rfl : m = 1 := by simp at b; omega
    have e1 : ex p.1 + 1 = ex q.1 := by rw [e, ex_tw hq]; simp
    refine u.1 ⟨1, a, by omega, ?_, e⟩
    have := h'.resolve_left fun z => z e1
    exact_mod_cast (show (q.2 : ℝ) < 1 + p.2 by linarith), fun k => by have := k.lt hp; simp at this; linarith⟩
  have e1 := LinkedSegments.ClassEmbedsInProduct.ins (A := [Q ψ p]) (B := []) e (Q_split H hq)
  have e2 := sw H hN (p := p) (q := (q.1, 0)) ⟨hp, hq, u', by simp; omega⟩ (φ := φ) (A := []) (B := (tl q).map (Q ψ))
    (by simpa [Q_zero H hq] using e1)
  have s := size_flatMap_tail_add_length [q]
  refine finish H hN (P := [q.1]) (K := ex q.1) (by simpa) (by simp) (l := p :: tl q) ⟨List.forall_mem_cons.2 ⟨hp, fun t k => (isCuspidalClass_exponent_of_mem_tail hq t k).1⟩,
    .cons (fun t k => (un_of_mem_tl hq hp u.symm h t k).symm) (List.pairwise_of_forall_mem_list fun t k t' k' =>
      unlinked_of_exponent_eq (isCuspidalClass_exponent_of_mem_tail hq t k).1 (isCuspidalClass_exponent_of_mem_tail hq t' k').1 ((isCuspidalClass_exponent_of_mem_tail hq t k).2.trans (isCuspidalClass_exponent_of_mem_tail hq t' k').2.symm))⟩
    (List.forall_mem_cons.2 ⟨h, fun t k => by linarith [(isCuspidalClass_exponent_of_mem_tail hq t k).2]⟩) (by simp [sz] at s ⊢; omega) (by simpa [Q_zero H hq] using e2)
theorem two (hp : Cu p.1) (hq : Cu q.1) (u : Un p q) (z : p.2 + q.2 + 1 ≤ N) : AllSubmodulesGeneric ψ [p, q] := by
  have m := fun h => mirror H hp hq (two1 H hN (cu_mi hq) (cu_mi hp) u.symm.mi (by simp [mi]; omega) h)
  rw [exponent_mirror_segment hp, exponent_mirror_segment hq] at m
  simp only [mi] at m
  have t := two1 H hN hp hq u z
  have cl := close H hp hq
  rw [abs_lt] at cl
  obtain ⟨c, i⟩ := p; obtain ⟨d, j⟩ := q
  simp only at *
  rcases lt_trichotomy (ex d) (ex c) with a | a | a
  · exact t (.inl a)
  · rcases j with _ | j
    · rcases i with _ | _ | i
      · exact cl (by constructor <;> simp [a])
      · exact cl (by constructor <;> simp [a] <;> linarith)
      · have := i.cast_nonneg (α := ℝ)
        exact m (.inr ⟨by omega, .inr ⟨by push_cast; linarith, .inl (by push_cast; linarith)⟩⟩)
    · exact t (.inr ⟨by omega, .inl a.symm⟩)
  rcases lt_trichotomy (ex d - j) (ex c - i) with b | b | b
  · exact m (.inl (by linarith))
  · rcases i with _ | i
    · rcases j with _ | _ | j
      · simp at b; linarith
      · exact cl (by constructor <;> simp at b ⊢ <;> linarith)
      · have := j.cast_nonneg (α := ℝ)
        exact t (.inr ⟨by omega, .inr ⟨a, .inl (by push_cast at b; linarith)⟩⟩)
    · exact m (.inr ⟨by omega, .inl (by linarith)⟩)
  rcases j with _ | j
  · rcases i with _ | i
    · intro φ e
      rw [List.map_cons, List.map_singleton, Q_zero H hp, Q_zero H hq] at e
      exact (isIrreducibleProduct_cuspidal_pair H.C hp hq (fun k => u.1 ⟨1, le_rfl, le_rfl, one_pos, by simp [← k, twistClass_twistClass, twistClass_zero]⟩)
        fun k => u.2 ⟨1, le_rfl, le_rfl, one_pos, by simp [← k, twistClass_twistClass, twistClass_zero]⟩).gp H.G
        (by simp [LinkedSegments.Cu.gp H.G hp, LinkedSegments.Cu.gp H.G hq]) e.sq
    · exact m (.inr ⟨by omega, .inr ⟨by linarith, .inr (by linarith)⟩⟩)
  · exact t (.inr ⟨by omega, .inr ⟨a, .inr b⟩⟩)
end
theorem hn (N : ℕ) : UnlinkedBoundedSizeProperty ψ N := by
  classical
  have nil : AllSubmodulesGeneric ψ ([] : List (Sg x)) := fun φ e => genericProduct_pts H (K := 0) (by simp [AllCuspidalClasses]) (by simp) e
  induction N with
  | zero => intro l _ z; rwa [show l = [] from List.length_eq_zero_iff.1 (by unfold sz at z; omega)]
  | succ N ih =>
  intro l o z
  match l, o, z with
  | [], _, _ => exact nil
  | [p], o, _ => exact fun φ e => (self_aux (Q_pos H (o.1 p (by simp)))).2 _ e.sq ▸ (segmentClass_spec H (o.1 p (by simp))).2.1
  | [p, q], o, z => exact two H ih (o.1 p (by simp)) (o.1 q (by simp)) (by simpa using o.2) (by simp [sz] at z; omega)
  | p :: q :: r :: t, o, z =>
    have l3 : 3 ≤ (p :: q :: r :: t).length := by simp
    generalize p :: q :: r :: t = l at *
    have cm : l.Pairwise (IsUnlinkedPairBounded N) := (List.Pairwise.and_mem.1 (o.2.and (pairwise_add_length_le_size l))).imp fun h =>
      ⟨o.1 _ h.1, o.1 _ h.2.1, h.2.2.1, by have := h.2.2.2; omega⟩
    obtain ⟨m, m1, m2⟩ := l.toFinset.exists_max_image (fun p => ex p.1) (by simp; rintro rfl; simp at l3)
    have pm := (List.filter_append_perm (fun p => decide (ex p.1 = ex m.1)) l).symm
    have cm' := (pm.pairwise_iff fun h => ⟨h.2.1, h.1, h.2.2.1.symm, by have := h.2.2.2; omega⟩).1 cm
    refine fun φ e => lemT H ih (K := ex m.1) ⟨fun p hp => o.1 p (pm.mem_iff.2 hp), cm'.imp fun h => h.2.2.1⟩
      (List.ne_nil_of_mem (a := m) (by simpa using m1)) (by simp) (fun p hp => ?_) ?_
      ((List.pairwise_append.1 cm').1.imp fun h => by have := h.2.2.2; omega) φ (embeds_of_perm_of_pairwise_unlinked H ih pm cm [] e)
    · simp at hp; exact (m2 p (by simp [hp.1])).lt_of_ne hp.2
    · rwa [sz, ← (pm.map _).sum_eq, ← pm.length_eq]
theorem isIrreducibleProduct_of_unlinked (o : IsUnlinkedSegmentList l) : IsIrreducibleProduct (l.map (Q ψ)) := ir H (hn H _) o le_rfl
theorem exists_unlinked_list_of_isQ {Δ} (h : IsSegmentQuotientFamily β π Δ) (u : ∀ i j, ¬ (Δ i).Linked (Δ j)) : ∃ l, IsUnlinkedSegmentList l ∧ Dat β π (l.map (Q ψ)) := by
  have cu : ∀ i, Cu (twistClass (cl (Δ i).σ) ((Δ i).k / 2)) := fun i => Cu.tw _ ⟨_, _, (Δ i).sc, rfl⟩
  refine ⟨List.ofFn fun i => (twistClass (cl (Δ i).σ) ((Δ i).k / 2), (Δ i).k), ⟨List.forall_mem_ofFn_iff.2 cu, List.pairwise_ofFn.2 fun i j _ =>
    ⟨fun ⟨m, a, b, c, e⟩ => u i j (LinkedSegments.linked_of a b c e), fun ⟨m, a, b, c, e⟩ => u j i (LinkedSegments.linked_of a b c e)⟩⟩,
    fun i => AutomorphicRepresentationsGL.Lt.good_fin (h i).2.1, ?_⟩
  rw [List.map_ofFn]
  refine congrArg _ (funext fun i => ?_)
  obtain ⟨a, -, b, -⟩ := seg_cl H.G (h i)
  rw [reindexToFin, cl_rx'] at a b
  exact Q_eq H (cu i) b (sup_eq a.sq (cus_dsc (cu i)))
omit H
theorem unlinkedSegmentsIrreducible_of_cuspIrr (C : DescendingProductExponents.CuspIrr) (K : GKg) : AutomorphicRepresentationsGL.UnlinkedSegmentsIrreducible := fun x n β π Δ h u =>
  let ⟨_, G⟩ := DescendingProductExponents.psi x; let ⟨_, o, d⟩ := exists_unlinked_list_of_isQ ⟨G, C, K⟩ h u; BernsteinZelevinskyTheory.irr_fn.2 (isIrreducibleProduct_of_unlinked ⟨G, C, K⟩ o n β π d)
theorem comm_of (C : DescendingProductExponents.CuspIrr) (K : GKg) : Comm := fun x n β β' π π' Δ s h u pb => by
  obtain ⟨ψ, G⟩ := DescendingProductExponents.psi x
  have H : RankOneResults x ψ := ⟨G, C, K⟩
  obtain ⟨l, o, d⟩ := exists_unlinked_list_of_isQ H h u
  have g' : ∀ j, (π' j).Good := fun j => by
    obtain ⟨i, rfl⟩ := s.surjective j
    exact good_cl (cl_eq.2 (pb i)) (d.1 i)
  have pm : (l.map (Q ψ)).Perm (List.ofFn fun j => cl (π' j)) := Multiset.coe_eq_coe.1 (by
    rw [← d.2, ← Fin.univ_val_map, ← Fin.univ_val_map, ← Multiset.map_univ_val_equiv s, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => cl_eq.2 (pb i))
  obtain ⟨l', p1, p2⟩ := List.perm_comp_forall₂ pm.symm (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun _ _ => rfl) :
    List.Forall₂ (fun a p => a = Q ψ p) _ l)
  have e' : List.ofFn (fun j => cl (π' j)) = l'.map (Q ψ) := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff]; exact p1
  have gi : (AutomorphicRepresentationsGL.parabolicProduct β π).Good := ⟨smooth_induced_rep, isIrreducibleProduct_of_unlinked H o n β π d⟩
  have e : ClassEmbedsInProduct (cl (AutomorphicRepresentationsGL.parabolicProduct β π)) (l.map (Q ψ)) :=
    ⟨n, _, β, π, gi, rfl, d, (emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace β π 0)).2 ⟨LinearMap.id, fun _ _ _ => rfl, Function.injective_id⟩⟩
  have cm : l.Pairwise (IsUnlinkedPairBounded (sz l + 2)) := (List.Pairwise.and_mem.1 (o.2.and (pairwise_add_length_le_size l))).imp fun h =>
    ⟨o.1 _ h.1, o.1 _ h.2.1, h.2.2.1, by have := h.2.2.2; omega⟩
  exact le_of_emb _ (LinkedSegments.ClassEmbedsInProduct.any gi (⟨g', e'⟩ : Dat β' π' _) (embeds_of_perm_of_pairwise_unlinked H (hn H _) p2.symm cm [] e))
theorem gelfand_kazhdan_generic_holds : GKg := fun _ _ _ _ _ => DescendingProductExponents.gelfand_kazhdan_generic_dual
theorem hy (G : GoodPsi x ψ) : RankOneResults x ψ := ⟨G, DescendingProductExponents.cuspIrr, gelfand_kazhdan_generic_holds⟩
theorem comm_all : Comm := comm_of DescendingProductExponents.cuspIrr gelfand_kazhdan_generic_holds
end LocalHarmonicAnalysis.ClassTwistDual
namespace LocalHarmonicAnalysis
theorem unlinkedSegmentsIrreducible₂ : AutomorphicRepresentationsGL.UnlinkedSegmentsIrreducible := ClassTwistDual.unlinkedSegmentsIrreducible_of_cuspIrr DescendingProductExponents.cuspIrr ClassTwistDual.gelfand_kazhdan_generic_holds
end LocalHarmonicAnalysis
end
end
section
namespace LocalHarmonicAnalysis
theorem quasiSquareIntegrableIffSegment₂ : AutomorphicRepresentationsGL.QuasiSquareIntegrableIffSegment := LinkedSegments.quasiSquareIntegrableIffSegment_of_unlinkedIrreducible unlinkedSegmentsIrreducible₂
theorem LinkedSegments.genericEqUnlinkedSegmentProduct_holds : AutomorphicRepresentationsGL.GenericEqUnlinkedSegmentProduct := LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible unlinkedSegmentsIrreducible₂
end LocalHarmonicAnalysis
end
