import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.HilbertSyzygy

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Word
open RamanujanBound Variety Cut
open KGroup (of twist)
variable {k σ E L F : Type} [Field k] [Fintype σ] [DecidableEq σ] [Fintype E] [LinearOrder L]

theorem eq_zero_of_triangular {K B : Type*} [AddCommGroup K] [AddCommGroup B] (r : E → L) (U : E → Prop) (t : E → K) (φ : E → K →+ B)
    (h : ∀ e, U e → φ e (∑ e, t e) = 0) (diag : ∀ e, U e → φ e (t e) = 0 → t e = 0)
    (off : ∀ e e', U e → e' ≠ e → φ e (t e') ≠ 0 → U e' ∧ r e < r e') : ∀ e, U e → t e = 0 := by
  by_contra! no
  obtain ⟨e, ⟨u, ne⟩, top⟩ := Set.exists_max_image {e | U e ∧ t e ≠ 0} r (Set.toFinite _) no
  refine ne (diag e u (.trans (Fintype.sum_eq_single (f := fun e' => φ e (t e')) e fun e' ne => by_contra fun z => ?_).symm ((map_sum ..).symm.trans (h e u))))
  exact (off e e' u ne z).elim fun u l => l.not_ge (top e' ⟨u, fun q => z (by simp [q])⟩)

def Cube.cell {X : Variety k} (Q : Cube σ X) (wt : X.G →+ ℤ) (c : ℤˣ) : X.Point := Q.face {j | c • wt (Q.coord j).deg < 0}

variable [AddCommGroup L] [IsOrderedAddMonoid L] [Field F] [Algebra ℂ F]

variable (σ E L F) in
structure AttractingCellPaving (T : Scaling k) where
  cube : E → Cube σ T.stack
  closed (e) : IsMax (T.point (cube e).pt)
  wt : E → T.stack.G →+ ℤ
  wt_mk (e n) : wt e (0, n) = n
  wt_ne (e j) : wt e ((cube e).coord j).deg ≠ 0
  nonneg {e c} {s : T.stack.Form} : s.val ∉ ((cube e).cell (wt e) c).ideal → 0 ≤ c • wt e s.deg
  cover (c y) : ∃ e, (cube e).cell (wt e) c ≤ y ∧ y ≤ (cube e).pt
  rank : E → L
  lt {c e e'} : (cube e).cell (wt e) c ≤ (cube e').pt → e ≠ e' → c • rank e' < c • rank e
  χ : AddChar ℤ F
  independent : LinearIndependent ℂ χ
  term : E → T.stack.Mod → F
  rule (e) : KGroup.IsRule {(cube e).pt} (term e)
  term_twist (e g) {V : T.stack.Mod} : V.IsCoherentSupportedIn .univ → term e (V.twist g) = χ (wt e g) * term e V
  term_pt (e) : term e (cube e).pt.sheaf ≠ 0

namespace AttractingCellPaving
section
variable {T : Scaling k} [T.B.Projective] (Z : AttractingCellPaving σ E L F T) {S : Set T.stack.Point} {e e' : E} (c : ℤˣ)

instance : IsNoetherianRing T.stack.A := inferInstanceAs (IsNoetherianRing T.B.A)

abbrev pt (e : E) := (Z.cube e).pt
abbrev cell (e : E) := (Z.cube e).cell (Z.wt e) c

theorem wt_eq_zero {s : T.stack.Form} (h : s.val ∉ (Z.pt e).ideal) : Z.wt e s.deg = 0 :=
  have this (c) := Z.nonneg (c := c) (mt ((Z.cube e).le_pt _ ·) h)
  le_antisymm (by simpa using this (-1)) (by simpa using this 1)

theorem exists_units (e) (g : T.stack.G) : ∃ s t : T.stack.Form, s.val ∉ (Z.pt e).ideal ∧ t.val ∉ (Z.pt e).ideal ∧ s.deg + g = t.deg + (0, Z.wt e g) := by
  have lift {g} (h : g ∈ (T.point (Z.pt e)).cone) : ∃ s : T.stack.Form, s.val ∉ (Z.pt e).ideal ∧ s.deg.1 = g := by
    obtain ⟨a, m, no⟩ := h
    by_contra! all
    refine no (T.B.O.proj_of_mem m ▸ T.stack.O.induction (P := fun a => T.B.O.proj g a ∈ (T.point (Z.pt e)).ideal) (fun l b m => ?_)
      (fun a b p q => ((T.point (Z.pt e)).ideal.restrictScalars k |>.comap (T.B.O.proj g)).add_mem p q) a)
    rw [T.B.O.proj_eq_ite (T.part_le l m)]
    split_ifs with q
    exacts [by_contra fun no => all ⟨l, b, m⟩ no q, zero_mem _]
  obtain ⟨l, a, b⟩ := (T.point (Z.pt e)).exists_add_mem_cone g.1
  obtain ⟨⟨s, p, rfl⟩, t, q, r⟩ := And.intro (lift a) (lift b)
  obtain ⟨n, eq⟩ : ∃ n, s.deg + g = t.deg + (0, n) := ⟨_, Prod.ext (((add_zero _).trans (r.trans (add_comm ..))).symm) (add_sub_cancel ..).symm⟩
  have := congr(Z.wt e $eq)
  rw [map_add, map_add, Z.wt_eq_zero p, Z.wt_eq_zero q, Z.wt_mk, add_right_inj] at this
  exact ⟨s, t, p, q, this ▸ eq⟩

variable (S) in
def line (e : E) : Submodule ℂ (KGroup T.stack S) := .span ℂ (.range fun n : ℤ => twist (X := T.stack) (0, n) (of S (Z.cell c e).sheaf))

theorem mem_iSup (t : KGroup T.stack S) : t ∈ ⨆ e, Z.line S c e := by
  let l (V) := (⨆ e, Z.line S c e).mkQ (of S V)
  have h : IsAdditive .univ l := (KGroup.isAdditive_of S).map _
  suffices ∀ e, ∀ y ≥ Z.cell c e, ∀ g, l (y.sheaf.twist g) = 0 from
    KGroup.mem_of_sheaf (fun y g => (Z.cover c y).elim fun e p => (Submodule.Quotient.mk_eq_zero _).1 (this e y p.1 g)) t
  by_contra no
  obtain ⟨e, no, low⟩ := Set.exists_min_image {e | _} (c • Z.rank ·) (Set.toFinite _) (not_forall.1 no)
  have off (V : T.stack.Mod) (o : V.IsCoherentSupportedIn (.Ici (Z.cell c e))) (n : Z.pt e ∉ T.stack.supp V) : l V = 0 := h.mem (o.mono (Set.subset_univ _)) ⊥ fun y m g =>
    have ⟨e', p, q⟩ := Z.cover c y
    by_contra fun z => (low e' fun all => z (all y p g)).not_gt (Z.lt ((o.2 m).trans q) fun eq => n (eq ▸ mem_supp_of_le m q))
  have unit {s : T.stack.Form} (n : s.val ∉ (Z.pt e).ideal) (g) : l ((Z.cell c e).sheaf.twist (s.deg + g)) = l ((Z.cell c e).sheaf.twist g) := by
    have o := (Z.cell c e).over.on.twist g
    have := h.ker_sub_coker (on_univ _) (on_univ _) (((Z.cell c e).sheaf.twist g).mul s)
    rwa [off _ (o.sub _) (Stack.supp_ker_mul _ s n), off _ ((o.twist _).quot _) (Stack.supp_coker_mul _ s n), h.twist_twist (on_univ _), sub_self, eq_comm, sub_eq_zero, eq_comm] at this
  refine no fun y le g => (Z.cube e).eq_zero h off (fun g => ?_) ((y.over.mono le).twist g)
  obtain ⟨s, t, p, q, eq⟩ := Z.exists_units e g
  refine (unit p g).symm.trans ?_
  rw [eq, unit q]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem e (Submodule.subset_span ⟨_, KGroup.twist_of (on_univ _).1 _⟩))

theorem term_face (J) : Z.term e ((Z.cube e).face J).sheaf ≠ 0 := by
  induction J using WellFoundedGT.induction with | _ J ih
  by_cases! all : ∀ j, j ∈ J
  · exact Finset.eq_univ_of_forall all ▸ Z.term_pt e
  obtain ⟨j, no⟩ := all
  refine fun z => ih _ (Finset.ssubset_insert no) ?_
  have := (Z.cube e).rule_step (Z.rule e) no
  rwa [Z.term_twist _ _ (on_univ _), Z.term_twist _ _ (on_univ _), z, mul_zero, zero_add, eq_comm, (Z.χ.val_isUnit _).mul_right_eq_zero] at this

theorem lift_of (h : Z.pt e ∈ S) {V : T.stack.Mod} (o : T.stack.Coherent V) : KGroup.lift (Z.term e) (of S V) = Z.term e V :=
  KGroup.IsRule.lift_of ⟨(Z.rule e).1, fun o d => (Z.rule e).off o (d.mono_left (by simpa))⟩ o

theorem lift_twist (h : Z.pt e ∈ S) (V : T.stack.Mod) [Module.Finite T.stack.A V] (g) : KGroup.lift (Z.term e) (twist g (of S V)) = Z.χ (Z.wt e g) * Z.term e V := by
  rw [KGroup.twist_of (on_univ V).1, Z.lift_of h (on_univ _).1, Z.term_twist _ _ (on_univ _)]

theorem mem_of_term (U : E → Prop) (sub : ∀ e, U e → Z.pt e ∈ S) (opn : ∀ e e', U e → Z.cell c e' ≤ Z.pt e → U e') {t : KGroup T.stack S}
    (h : ∀ e, U e → KGroup.lift (Z.term e) t = 0) {P} (le : ∀ e, ¬U e → Z.line S c e ≤ P) : t ∈ P := by
  obtain ⟨t, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (Z.line S c) t).1 (by simpa using Z.mem_iSup c t)
  refine sum_mem fun e _ => (em (U e)).elim (fun u => Set.mem_of_eq_of_mem ?_ P.zero_mem) fun u => le e u (t e).2
  refine eq_zero_of_triangular (c • Z.rank ·) U (t · |>.1) (fun e => (KGroup.lift (Z.term e)).toAddMonoidHom) h (fun e u => ?_) (fun e e' u ne z => ?_) e u
  · refine Submodule.disjoint_def.1 (Submodule.range_ker_disjoint (f := KGroup.lift (Z.term e)) ?_) _ (t e).2
    simpa [Function.comp_def, Z.lift_twist (sub e u), Z.wt_mk] using Z.independent.map' (.mulRight ℂ (Z.term e (Z.cell c e).sheaf))
      (LinearMap.ker_eq_bot.2 (mul_left_injective₀ (Z.term_face _)))
  have : Z.cell c e' ≤ Z.pt e := by_contra fun no => z <| (Submodule.span_le (p := (KGroup.lift (Z.term e)).ker)).2 (Set.range_subset_iff.2 fun n =>
    (Z.lift_twist (sub e u) ..).trans (mul_eq_zero_of_right _ ((Z.rule e).off (on_univ _).1 (Set.disjoint_singleton_left.2 (mt ((Point.over _).on.2 ·) no))))) (t e').2
  exact ⟨opn e e' u this, Z.lt this ne⟩

theorem lift_sum (h : Z.pt e ∈ S) {f : T.stack.G →₀ ℂ} (z : f.mapDomain (Z.wt e) = 0) : KGroup.lift (Z.term e) (f.sum fun g a => a • twist g (of S T.stack.O)) = 0 := by
  have := congr(Finsupp.linearCombination ℂ (Z.χ · * Z.term e T.stack.O) $z)
  rw [Finsupp.linearCombination_mapDomain, map_zero] at this
  simp only [map_finsuppSum, map_smul, Z.lift_twist h]; exact this

theorem eq_of_meet {y : T.B.Point} (p : T.point (Z.cell 1 e') ≤ y) (q : T.point (Z.cell (-1) e) ≤ y) (l : Z.rank e' ≤ Z.rank e) : e' = e ∧ T.point (Z.pt e) = y := by
  have up {x : T.stack.Point} : x ≤ T.forget.pt y ↔ T.point x ≤ y := T.forget.le_pt.trans Ideal.map_le_iff_le_comap
  rw [← up] at p q
  obtain ⟨x, -, le⟩ := Z.cover 1 (T.forget.pt y)
  have a := Z.lt (p.trans le); have b := Z.lt (q.trans le)
  simp only [Units.neg_smul, one_smul, neg_lt_neg_iff] at a b
  obtain ⟨rfl, rfl⟩ : e' = x ∧ e = x := by grind
  refine ⟨rfl, (Z.closed e).eq_of_le (up.1 ((Z.cube e).face_le le fun j _ => ?_))⟩
  exact (Z.wt_ne e j).lt_or_gt.elim (fun l => p ((Z.cube e).mem (by simpa))) fun l => q ((Z.cube e).mem (by simpa))

def plain (e : E) : Cube σ T.B :=
  ⟨fun J => T.point ((Z.cube e).face J), fun j => T.forget.form ((Z.cube e).coord j), Z.closed e, (Z.cube e).notMem, (Z.cube e).mem_iff⟩

theorem chi_pos (e) : 0 < chi (T.point (Z.cell (-1) e)) (T.point (Z.cell 1 e)).sheaf := by
  let f := T.B.cutMap (T.point (Z.cell (-1) e)).ideal
  set V := (T.point (Z.cell 1 e)).sheaf
  obtain ⟨x, p⟩ := Map.Onto.exists_pt f (x := T.point (Z.pt e)) (Ideal.mk_ker.trans_le ((Z.plain e).le_pt _))
  have only (y) (m : f.pt y ∈ T.B.supp V) : y = x := Map.Onto.pt_injective f (p.trans (Z.eq_of_meet ((Point.over _).on.2 m) (le_pt_cut y) le_rfl).2).symm
  have a : f.Acyclic .univ V := RightExact.Acyclic.generise ((Z.plain e).acyclic p (Finset.disjoint_filter.2 (by simp +contextual [le_of_lt])))
    fun y _ m => ⟨x, rfl, (only y m).le⟩
  have d : x.dim = 0 := Point.dim_eq_zero.2 ((Map.Onto.isMax_pt f).1 (p ▸ Z.closed e))
  rw [chi, altSum_eq_first fun i => euler_null (a.null i)]
  refine (on_univ (f.pull V)).1.fwdDiff_euler_pos [] nofun (fun y m => only y (f.supp_pull_subset V m) ▸ d.le) ⟨x, ?_, d⟩ 0
  rw [f.supp_pull, Set.mem_preimage, p]
  exact supp_quot_ring.ge ((Z.plain e).le_pt _)

end

variable {T : Cone k} (Z : AttractingCellPaving σ E L F T.toScaling) {e : E}

theorem exists_π (e l) : ∃ s : T.stack.Form, s.val = T.π l ∧ Z.wt e T.θ.deg < Z.wt e s.deg := by
  obtain ⟨w, le, m⟩ := T.π_mem l
  refine ⟨⟨T.θ.deg + (0, (w : ℤ)), T.π l, by convert m; exact congrArg T.part (Prod.ext (add_zero _) rfl)⟩, rfl, ?_⟩
  have := T.unit_pos
  rw [map_add, Z.wt_mk]; omega

theorem θ_mem (h : T.θ.val ∈ (Z.pt e).ideal) : T.θ.val ∈ (Z.cell 1 e).ideal := by_contra fun no =>
  have ⟨l, n⟩ := T.proper (T.point (Z.pt e)) h
  have ⟨_, q, lt⟩ := Z.exists_π e l
  (lt.trans_eq (Z.wt_eq_zero (q ▸ n))).not_ge (by simpa using Z.nonneg no)

theorem π_mem (h : T.θ.val ∉ (Z.pt e).ideal) (l) : T.π l ∈ (Z.cell (-1) e).ideal := by_contra fun no =>
  have ⟨s, q, lt⟩ := Z.exists_π e l
  ((Z.wt_eq_zero h).ge.trans_lt lt).not_ge (by simpa using Z.nonneg (e := e) (c := -1) (s := s) (q ▸ no))

theorem of_cell (h : T.θ.val ∈ (Z.pt e).ideal) : (of _ (Z.cell 1 e).sheaf : T.K) = 0 :=
  KGroup.of_eq_zero (Set.disjoint_left.2 fun _ no m => no ((Point.over _).on.2 m (Z.θ_mem h)))

theorem eq_zero {t : T.K} (h : ∀ e, T.θ.val ∉ (Z.pt e).ideal → KGroup.lift (Z.term e) t = 0) : t = 0 :=
  Z.mem_of_term (S := {y | T.θ.val ∉ y.ideal}) 1 (fun e => T.θ.val ∉ (Z.pt e).ideal) (fun _ => id) (fun _ _ no le m => no (le (Z.θ_mem m))) h (P := ⊥) fun e m => by simp [line, Z.of_cell (not_not.1 m)]

theorem dual (probes : ∀ e, T.θ.val ∉ (Z.pt e).ideal → Z.cell (-1) e ∈ T.probes) : T.Dual where
  injective := (injective_iff_map_eq_zero _).2 fun t z => Z.eq_zero fun e no => by
    have : KGroup.lift (Z.term e) ∘ₗ T.hbar = (1 - Z.χ 1) • KGroup.lift (Z.term e) := KGroup.hom_ext fun V o => by
      simp [Cone.hbar, KGroup.twist_of o, Z.lift_of (S := {y | T.θ.val ∉ y.ideal}) no, o, Z.term_twist e _ ⟨o, Set.subset_univ _⟩, Z.wt_mk, sub_mul]
    exact (mul_eq_zero.1 (congr($this t).symm.trans (by simp [z]))).resolve_left (sub_ne_zero.2 (by simpa using Z.independent.injective.ne zero_ne_one))
  detect t z := by
    let b (e) : T.K := of _ (Z.cell 1 e).sheaf
    have step (n : ℤ) (t : T.K) : T.hbar.range.mkQ (twist (X := T.stack) (0, n) t) = T.hbar.range.mkQ t := by
      have (n : ℤ) : T.hbar.range.mkQ (twist (X := T.stack) (0, n) t) = T.hbar.range.mkQ (twist (X := T.stack) (0, n + 1) t) :=
        (Submodule.Quotient.eq _).2 ⟨twist (X := T.stack) (0, n) t, congrArg (_ - ·) ((KGroup.twist_twist ..).trans (congrArg (twist · t) (Prod.ext (add_zero _) (add_comm ..))))⟩
      induction n with
      | zero => exact congr(T.hbar.range.mkQ ($KGroup.twist_zero t))
      | succ n ih => rwa [← this]
      | pred n ih => rwa [this, sub_add_cancel]
    have le : ⨆ e, Z.line _ 1 e ≤ (Submodule.span ℂ (.range fun e => T.hbar.range.mkQ (b e))).comap T.hbar.range.mkQ :=
      iSup_le fun e => Submodule.span_le.2 (Set.range_subset_iff.2 fun n => Submodule.subset_span ⟨e, (step ..).symm⟩)
    obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (le (Z.mem_iSup 1 t))
    obtain ⟨s, eq⟩ := (Submodule.Quotient.eq T.hbar.range (x := t) (y := ∑ e, c e • b e)).1 (eq.symm.trans (by simp [← Submodule.mkQ_apply]))
    have deg {e} (no) (e') : T.degree (Z.cell (-1) e) (b e') = chi (T.point (Z.cell (-1) e)) (T.point (Z.cell 1 e')).sheaf :=
      (Cone.degree_of (T.memIdealOfMemInvariantSubvarieties (probes e no)) (on_univ _).1).trans <| congrArg _ <| (Stack.like_pull_quot T.forget (Z.cell 1 e').ideal (T.point (Z.cell 1 e')).ideal
        (Ideal.map_le_iff_le_comap.2 le_rfl) fun _ a m => ⟨1, Ideal.one_notMem _, Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem T.forget.ring m)⟩).apply_eq (Cone.isAdditive_chi _) (on_univ _)
    have := eq_zero_of_triangular Z.rank (fun e => T.θ.val ∉ (Z.pt e).ideal) (fun e => c e • b e) (fun e => (T.degree (Z.cell (-1) e)).toAddMonoidHom)
      (fun e no => ?_) (fun e no z => ?_) fun e e' no ne z => ?_
    · exact ⟨s, eq.trans (sub_eq_self.2 (Finset.sum_eq_zero fun e _ => (em _).elim (fun m => smul_eq_zero_of_right _ (Z.of_cell m)) (this e)))⟩
    · simpa [Cone.hbar, Cone.degree_twist (T.memIdealOfMemInvariantSubvarieties (probes e no)), z _ (probes e no)] using congr(T.degree (Z.cell (-1) e) $eq)
    · simp [show c e = 0 by simpa [deg no, (Z.chi_pos e).ne'] using z]
    refine ⟨fun m => z (by simp [b, Z.of_cell m]), not_le.1 fun l => z ?_⟩
    simp [deg no, chi_eq_zero (V := (T.point (Z.cell 1 e')).sheaf) fun y p q => ne (Z.eq_of_meet ((Point.over _).on.2 q) p l).1]

end AttractingCellPaving
end ArthurParameters.Word
