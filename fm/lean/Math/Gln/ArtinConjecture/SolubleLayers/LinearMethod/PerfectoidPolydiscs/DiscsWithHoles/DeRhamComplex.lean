import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DiscsWithHoles.DlogClass
open Filter Topology
open scoped Polynomial
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces.Hole
open Form
open AnalyticGerms₂ (val germs forms IsClosedGerm IsExactGerm)
variable {p : ℕ} [Fact p.Prime] {k : ℤ}

section
variable {I : Type} {l : Filter (I → ℂ_[p])} {ω η : Form ℂ_[p] I} {F : CylinderFunction ℂ_[p] I}

theorem gen_le {N : Submodule ℂ_[p] (CylinderFunction ℂ_[p] I)} {P : Submodule ℂ_[p] (Form ℂ_[p] I)} (h : ω ∈ deg k) (c : ω ∈ coeffIn N)
    (gen : ∀ F ∈ N, ∀ l : List I, l.length = k → fn F * (l.map dX).prod ∈ P) : ω ∈ P := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend (LinearMap.id (R := ℂ_[p]) (M := N))
  obtain ⟨T, hT⟩ : ∃ T : Form ℂ_[p] I →ₗ[ℂ_[p]] Form ℂ_[p] I, ∀ F e, T (fn F * ofExt e) = fn (π F).1 * ofExt e :=
    ⟨tensor.symm.toLinearMap ∘ₗ (N.subtype ∘ₗ π).rTensor _ ∘ₗ tensor.toLinearMap, fun F e => by simp [← tensor_symm]⟩
  rw [← show T ω = ω from over_le (P := LinearMap.eqLocus T .id) (fun F m e => (hT F e).trans congr(fn ($hπ ⟨F, m⟩).1 * ofExt e)) c]
  refine (Submodule.span_le (p := P.comap T)).2 ?_ h
  rintro _ ⟨F, l, hl, rfl⟩
  obtain ⟨e, (he : ofExt e = _)⟩ : (l.map dX).prod ∈ (ofExt (𝕜 := ℂ_[p])).range := list_prod_mem (List.forall_mem_map.2 fun _ _ => ⟨_, rfl⟩)
  simpa [← he, hT] using gen _ (π F).2 l hl

variable (l) in
def anC : Submodule ℂ_[p] (CylinderFunction ℂ_[p] I) := (germs l).toSubmodule.comap (σ₁₂ := .id ℂ_[p]) ⟨⟨(⇑), fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (l) in
def nlC : Submodule ℂ_[p] (CylinderFunction ℂ_[p] I) where
  carrier := {F | ∀ᶠ u in l, F u = 0}
  zero_mem' := by simp
  add_mem' a b := (Eventually.and a b).mono (by simp +contextual)
  smul_mem' _ _ a := Eventually.mono a (by simp +contextual)

variable (l) in
abbrev NullFormGerms : Submodule ℂ_[p] (Form ℂ_[p] I) := coeffIn (nlC l)
variable (l k) in
abbrev AnalyticFormGerms : Submodule ℂ_[p] (Form ℂ_[p] I) := deg k ⊓ coeffIn (anC l)
variable (l k) in
abbrev ClosedFormGerms : Submodule ℂ_[p] (Form ℂ_[p] I) := AnalyticFormGerms k l ⊓ (NullFormGerms l).comap d
variable (l k) in
def BoundaryFormGerms : Submodule ℂ_[p] (Form ℂ_[p] I) := (AnalyticFormGerms (k - 1) l).map d ⊔ NullFormGerms l

theorem mem_Bs_iff : ω ∈ BoundaryFormGerms k l ↔ ∃ η ∈ AnalyticFormGerms (k - 1) l, ω - d η ∈ NullFormGerms l := by
  simp only [BoundaryFormGerms, Submodule.mem_sup, Submodule.mem_map, ← eq_sub_iff_add_eq', exists_eq_right, exists_exists_and_eq_and]
theorem cl_iff : IsClosedGerm l k ω ↔ ω ∈ ClosedFormGerms k l :=
  ⟨fun h => ⟨⟨h.1, AnalyticGerms₂.mem_forms.1 h.2⟩, AnalyticGerms₂.null_iff.1 h.3⟩, fun h => ⟨h.1.1, AnalyticGerms₂.mem_forms.2 h.1.2, AnalyticGerms₂.null_iff.2 h.2⟩⟩
theorem ex_iff : IsExactGerm l k ω ↔ ω ∈ BoundaryFormGerms k l := by
  simp only [mem_Bs_iff, IsExactGerm, ← sub_eq_zero (a := val _ ω), ← map_sub, AnalyticGerms₂.null_iff, AnalyticGerms₂.mem_forms, ← and_assoc]; rfl

theorem analyticFormGerms_mul {i j} (a : ω ∈ AnalyticFormGerms i l) (b : η ∈ AnalyticFormGerms j l) (e : i + j = k := by omega) : ω * η ∈ AnalyticFormGerms k l :=
  ⟨e ▸ deg_mul a.1 b.1, over_mul (fun _ a _ b => (germs l).mul_mem a b) a.2 b.2⟩
theorem fn_mem_analyticFormGerms (h : F ∈ anC l) : fn F ∈ AnalyticFormGerms 0 l := ⟨fn_deg _, fn_over.2 h⟩
theorem fn_mul_ofExt_mem_analyticFormGerms (h : F ∈ anC l) {e} (he : ofExt e ∈ deg k) : fn F * ofExt e ∈ AnalyticFormGerms k l := ⟨zero_add k ▸ deg_mul (fn_deg _) he, mk_over _ h⟩
theorem mul_mem_null_of_left (h : ω ∈ NullFormGerms l) : ω * η ∈ NullFormGerms l := over_mul (N' := ⊤) (fun _ a _ _ => Eventually.mono a (by simp +contextual)) h fun _ => trivial

theorem d_mem_Nl_of_mem_Bs (T : AnalyticGerms₂.Thick l) (h : ω ∈ BoundaryFormGerms k l) : d ω ∈ NullFormGerms l := by
  classical
  obtain ⟨η, -, h⟩ := mem_Bs_iff.1 h
  suffices d (ω - d η) ∈ NullFormGerms l by simpa
  refine over_d (fun F h i => ?_) h
  obtain ⟨N, m, le, s, δ, S⟩ := T.sat _ h
  exact eventually_of_mem m fun u m => (F.hasDerivAt_partialDeriv i u).unique ((hasDerivAt_const _ 0).congr_of_eventuallyEq
    ((eventually_norm_sub_lt _ S.pos).mono fun t h => le (S.mem u m _ fun j _ => by by_cases e : j = i <;> simp [e, h, S.pos])))

def jE : Ext ℂ_[p] I →ₐ[ℂ_[p]] Ext ℂ_[p] (Option I) := ExteriorAlgebra.map (Finsupp.lmapDomain _ _ some)
def rE : Ext ℂ_[p] (Option I) →ₐ[ℂ_[p]] Ext ℂ_[p] I := ExteriorAlgebra.map (Finsupp.lcomapDomain some (Option.some_injective I))
def ct : Ext ℂ_[p] (Option I) →ₗ[ℂ_[p]] Ext ℂ_[p] (Option I) := CliffordAlgebra.contractLeft (Finsupp.lapply none)

variable (e : Ext ℂ_[p] I)
theorem rename_ext : rename some (ofExt e) = ofExt (jE e) := rename_ofExt ..
@[simp] theorem exterior_retraction_leftInverse : rE (jE e) = e := ExteriorAlgebra.leftInverse_map_iff.2 (Finsupp.leftInverse_lcomapDomain_mapDomain _ _) e
@[simp] theorem rE_val_dX_none (w : Option I → ℂ_[p]) : rE (val w (dX none)) = 0 := by simp [dX, rE]
@[simp] theorem ct_jE_eq_zero : ct (jE e) = 0 := by
  induction e using CliffordAlgebra.left_induction with
  | algebraMap c => simp [ct]
  | add _ _ a b => simp [a, b]
  | ι_mul x m h => unfold ct at *; rw [map_mul, jE, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul, ← jE, h]; simp [Finsupp.mapDomain_notin_range]

theorem coeff_ct_fn_mul_dFn_mul (c) (G F : CylinderFunction ℂ_[p] (Option I)) : coeff (c ∘ₗ ct) (fn G * (dFn F * ofExt (jE e))) = c (jE e) • (G * F.pd none) := by
  classical
  obtain ⟨s, h, le⟩ := ((AnalyticGerms₂.dFn_ev (F := F)).and (eventually_ge_atTop {none})).exists
  have (m : Option I →₀ ℂ_[p]) : ct (ExteriorAlgebra.ι ℂ_[p] m * jE e) = m none • jE e := by rw [ct, CliffordAlgebra.contractLeft_ι_mul, ← ct]; simp
  simp only [h, Finset.sum_mul, Finset.mul_sum, dX, mul_assoc, ← map_mul]
  simp only [← mul_assoc, ← map_mul, map_sum, coeff_mk]
  simp [this, Finsupp.single_apply, apply_ite c, Finset.singleton_subset_iff.1 le]

theorem coeff_ct_rename_eq_zero (c) : coeff (c ∘ₗ ct) (rename some ω) = 0 := ind_ext ω (by simp [rename_ext]) (by simp +contextual)

theorem split_prod (l : List (Option I)) : ∃ e : Ext ℂ_[p] I, ofExt e ∈ deg l.length ∧ (l.map dX).prod = ofExt (jE e) ∨
    ofExt e ∈ deg (l.length - 1) ∧ (l.map dX).prod = dX none * ofExt (jE e) := by
  simp only [← rename_ext]
  induction l with
  | nil => exact ⟨1, .inl (by simpa using fn_deg (1 : CylinderFunction ℂ_[p] I))⟩
  | cons i l ih =>
    obtain ⟨e, ⟨a, b⟩ | ⟨a, b⟩⟩ := ih <;> obtain _ | i := i
    · exact ⟨e, .inr (by simp [a, b])⟩
    · exact ⟨.ι _ (.single i 1) * e, .inl (by rw [map_mul, ← dX]; simpa [b, add_comm] using deg_mul (dX_mem_deg_one i) a)⟩
    · exact ⟨0, .inl (by simp [b, ← mul_assoc])⟩
    · exact ⟨-(.ι _ (.single i 1) * e), .inr (by rw [map_neg, map_mul, ← dX]; simpa [b, ← mul_assoc, dX_mul_anticomm (some i) none] using deg_mul (dX_mem_deg_one i) a)⟩

theorem dz_partialDeriv_none (G : CylinderFunction ℂ_[p] (Option I)) (w) : HasPartialDerivX G (G.pd none w) w :=
  (G.hasDerivAt_partialDeriv none w).congr_of_eventuallyEq (.of_forall fun t => congrArg G (by ext (_ | _) <;> simp [pr]))
end

variable {H : Type} [NormedField H] [NormedAlgebra ℂ_[p] H] [IsUltrametricDist H] [IsAlgClosed H] {y : Pt p H[X]} {a b : H} {A : Set H}
  {ω η α : Form ℂ_[p] (Option H)} {φ ψ : Form ℂ_[p] H} {F G : CylinderFunction ℂ_[p] (Option H)}

theorem Over.an (h : Over y) {c} (m : c ∈ anC (base p H).near) : c.rename some ∈ anC (ln y) :=
  let ⟨_, n, a⟩ := AnalyticGerms₂.mem_germs.1 m
  AnalyticGerms₂.mem_germs.2 ⟨_, h.tendsto n, comp_poly a (· ∘ some) (fun j => ⟨.X (some j), by simp⟩) fun _ m => m⟩

theorem Over.fm (h : Over y) (m : φ ∈ AnalyticFormGerms k (base p H).near) : rename some φ ∈ AnalyticFormGerms k (ln y) := ⟨deg_rename _ m.1, over_rename _ (fun _ => h.an) m.2⟩

theorem Over.nl (h : Over y) : rename some φ ∈ NullFormGerms (ln y) ↔ φ ∈ NullFormGerms (base p H).near := by
  refine ⟨fun n c => ?_, over_rename _ fun _ m => h.tendsto m⟩
  obtain ⟨A, hA, -⟩ := exists_reps y 0
  obtain ⟨s, -, N, hN, b, C, _, -, out, -⟩ := h.expand hA (zero_mem _) (n (c ∘ₗ rE.toLinearMap)) ∅
  rw [show coeff (c ∘ₗ rE.toLinearMap) (rename some φ) = (coeff c φ).rename some from ind_ext φ (by simp [rename_ext]) (by simp +contextual)] at out
  exact eventually_of_mem hN fun u m => out.mem u m (C + u b) (by simp)

variable (p) in
def lin (a : H) : CylinderFunction ℂ_[p] (Option H) := .X none - .X (some a)
@[simp] theorem partialDeriv_lin_eq_one : (lin p a).pd none = 1 := by simp [lin, CylinderFunction.partialDeriv_X]
variable (y) in
abbrev iv (a : H) : CylinderFunction ℂ_[p] (Option H) := cutoffInverse (ds y a / 2) (lin p a)
theorem inv_mem_anC (h : 0 < ds y a) : iv y a ∈ anC (ln y) := cinv_mem_germs (F := lin p a) (lin_mem y a) (tendsto_norm_sub_dist y a) (half_pos h) (half_lt_self h)
theorem eventually_iv_eq_inv_sub (h : 0 < ds y a) : ∀ᶠ w in ln y, iv y a w = (w none - w a)⁻¹ :=
  ((tendsto_norm_sub_dist y a).eventually (lt_mem_nhds (half_lt_self h))).mono fun _ => cutoffInverse_apply (F := lin p a) (half_pos h)
theorem IsReps.pos (h : IsReps y A) (j : A) : 0 < Hole.ds y j := (h.ds j j.2).2.trans_le (rad_le _)

theorem dlog_mem_closedFormGerms (h : 0 < ds y a) : dl (ds y a / 2) (lin p a) ∈ ClosedFormGerms 1 (ln y) :=
  ⟨analyticFormGerms_mul (fn_mem_analyticFormGerms (inv_mem_anC h)) ⟨dFn_deg _, d_fn (lin p a) ▸ over_d (N := anC (ln y)) (fun _ => (AnalyticGerms₂.thick_nearTo _).pd) (fn_over.2 (lin_mem y a))⟩, by simp⟩

variable (y) in
def lg (a : H) : Form ℂ_[p] H →ₗ[ℂ_[p]] Form ℂ_[p] (Option H) := .mulRight _ (dl (ds y a / 2) (lin p a)) ∘ₗ (rename some).toLinearMap
theorem lg_eq_rename_mul_dlog : lg y a ψ = rename some ψ * dl (ds y a / 2) (lin p a) := rfl
@[simp] theorem d_lg_eq_lg_d : d (lg y a ψ) = lg y a (d ψ) := by simp [lg_eq_rename_mul_dlog, d_mul, d_rename]

theorem lg_sign_fn_mul_ofExt (c e) : lg y a (sign (fn c * ofExt e)) = fn (c.rename some * iv y a) * (dFn (lin p a) * ofExt (jE e)) := by
  simp only [lg_eq_rename_mul_dlog, dl, dFn_comm, map_mul, sign_fn, rename_fn, rename_sign, rename_ext, mul_assoc]
  rw [(fn_comm (iv y a) _).left_comm]

variable (y k) in
def HorizontalForms : Submodule ℂ_[p] (Form ℂ_[p] (Option H)) := .span _ {α | ∃ F ∈ anC (ln y), ∃ e, ofExt e ∈ deg k ∧ fn F * ofExt (jE e) = α}

theorem horizontalForms_spec (h : α ∈ HorizontalForms k y) : α ∈ AnalyticFormGerms k (ln y) ∧ (∀ w, jE (rE (val w α)) = val w α) ∧ ∀ c, coeff (c ∘ₗ ct) (d α) = (coeff c α).pd none := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, by simp [a.2, b.2]⟩
  | smul c _ _ a => exact ⟨Submodule.smul_mem _ c a.1, by simp [a.2]⟩
  | mem _ h =>
    obtain ⟨F, a, e, m, rfl⟩ := h
    exact ⟨fn_mul_ofExt_mem_analyticFormGerms a (rename_ext e ▸ deg_rename _ m), by simp, fun c => by simpa [d_mk] using coeff_ct_fn_mul_dFn_mul e c 1 F⟩

theorem fn_mul_dFn_sub_mem_horizontalForms (hG : G ∈ anC (ln y)) (hF : F ∈ anC (ln y)) {e} (he : ofExt e ∈ deg (k - 1)) :
    fn G * (dFn F * ofExt (jE e)) - fn (G * F.pd none) * (dX none * ofExt (jE e)) ∈ HorizontalForms k y := by
  classical
  obtain ⟨s, h, le⟩ := ((AnalyticGerms₂.dFn_ev (F := F)).and (eventually_ge_atTop {none})).exists
  simp only [h, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
  rw [← Finset.add_sum_erase _ _ (Finset.singleton_subset_iff.1 le), add_sub_cancel_left]
  refine sum_mem ?_
  rintro (_ | i) m
  · simp at m
  refine Submodule.subset_span ⟨G * F.pd (some i), (germs _).mul_mem hG ((AnalyticGerms₂.thick_nearTo _).pd hF _), .ι _ (.single i 1) * e, ?_⟩
  rw [← rename_ext, map_mul ofExt, ← dX]; simpa [mul_assoc, rename_ext] using deg_mul (dX_mem_deg_one i) he

theorem Over.normal (h : Over y) (hA : IsReps y A) (m : η ∈ AnalyticFormGerms k (ln y)) : ∃ α ∈ HorizontalForms k y, ∃ χ : A →₀ Form ℂ_[p] H,
    (∀ j, χ j ∈ AnalyticFormGerms (k - 1) (base p H).near) ∧ η - α - ∑ j ∈ χ.support, lg y j (χ j) ∈ BoundaryFormGerms k (ln y) := by
  obtain ⟨P, hP⟩ : ∃ P, HorizontalForms k y ⊔ ((Finsupp.submodule fun _ : A => AnalyticFormGerms (k - 1) (base p H).near).map (Finsupp.lsum ℂ_[p] fun j : A => lg y j.1) ⊔ BoundaryFormGerms k (ln y)) = P := ⟨_, rfl⟩
  suffices η ∈ P by
    simp only [← hP, Submodule.mem_sup] at this
    obtain ⟨α, a, _, ⟨_, ⟨χ, b, rfl⟩, β, c, rfl⟩, rfl⟩ := this
    exact ⟨α, a, χ, b, by simpa [Finsupp.sum]⟩
  obtain ⟨P1, P2, P3⟩ := (sup_le_iff.1 hP.le).imp_right sup_le_iff.1
  refine gen_le m.1 m.2 fun F hF l hl => ?_
  obtain ⟨e, ⟨a, b⟩ | ⟨a, b⟩⟩ := split_prod (p := p) l <;> rw [b] <;> rw [hl] at a
  · exact P1 (Submodule.subset_span ⟨F, hF, e, a, rfl⟩)
  obtain ⟨s, c, hc, g, hg, dz⟩ := h.coker hA (F := F) hF
  choose! C hC using fun j m => (base p H).thick.exists_cylinderFunction_of_mem_germs (hc j m)
  obtain ⟨G, hG⟩ := (AnalyticGerms₂.thick_nearTo _).exists_cylinderFunction_of_mem_germs hg
  have aG : G ∈ anC (ln y) := AnalyticGerms₂.germs_congr hg hG
  have aC (j) (m : j ∈ s) : C j ∈ anC (base p H).near := AnalyticGerms₂.germs_congr (hc j m) (hC j m)
  rw [← sub_add_cancel F (1 * G.pd none + ∑ j ∈ s, (C j).rename some * iv y j * (lin p j.1).pd none)]
  simp only [map_add, map_sum, add_mul, Finset.sum_mul]
  refine add_mem (P3 (Submodule.mem_sup_right (mul_mem_null_of_left (fn_over.2 ?_)))) (add_mem
    ((P.sub_mem_iff_right (P3 (mem_Bs_iff.2 ⟨_, fn_mul_ofExt_mem_analyticFormGerms aG (rename_ext e ▸ deg_rename some a :), by simp [d_mk]⟩))).1 (P1 (fn_mul_dFn_sub_mem_horizontalForms (G := 1) (germs _).one_mem aG a)))
    (sum_mem fun j m => (P.sub_mem_iff_right (P2 ⟨.single j (sign (fn (C j) * ofExt e)), fun i => ?_, by rw [Finsupp.lsum_single, lg_sign_fn_mul_ofExt]⟩)).1
      (P1 (fn_mul_dFn_sub_mem_horizontalForms (G := (C j).rename some * iv y j) (F := lin p j.1) ((germs _).mul_mem (h.an (aC j m)) (inv_mem_anC (hA.pos j))) (lin_mem y j) a))))
  · obtain ⟨N, m, le, t, δ, S⟩ := (AnalyticGerms₂.thick_nearTo _).sat _ hG
    change ∀ᶠ w in ln y, _
    filter_upwards [m, dz, s.eventually_all.2 fun j m => (h.tendsto.eventually (hC j m)).and (eventually_iv_eq_inv_sub (hA.pos j))] with w m dz e
    have := (dz_partialDeriv_none G w).unique (dz.congr_of_eventuallyEq ((eventually_norm_sub_lt _ S.pos).mono fun t h =>
      Eq.symm (le (S.mem w m (pr (w ∘ some) t) fun j _ => by cases j <;> simp [pr, h, S.pos]))))
    rw [← CylinderFunction.ev_apply, map_sub, map_add, map_sum]; simp +contextual [this, e]
  · classical
    rw [Finsupp.single_apply]; split_ifs
    exacts [⟨deg_sign (fn_mul_ofExt_mem_analyticFormGerms (aC j m) a).1, over_sign (fn_mul_ofExt_mem_analyticFormGerms (aC j m) a).2⟩, zero_mem _]

variable (y a) in
def Far : AddSubgroup (Form ℂ_[p] (Option H)) where
  carrier := {ω | ∀ c, ∃ F ∈ noRes y a, coeff (c ∘ₗ ct) ω =ᶠ[ln y] F}
  zero_mem' c := ⟨0, zero_mem _, by rw [map_zero]; rfl⟩
  add_mem' h k c := let ⟨_, a, b⟩ := h c; let ⟨_, a', b'⟩ := k c; ⟨_, add_mem a a', by rw [map_add]; exact b.add b'⟩
  neg_mem' h c := let ⟨_, a, b⟩ := h c; ⟨_, neg_mem a, by rw [map_neg]; exact b.neg⟩

theorem coeff_ct_lg (c w) : coeff (c ∘ₗ ct) (lg y a ψ) w = coeff (c ∘ₗ jE.toLinearMap) (sign ψ) (w ∘ some) * iv y a w := by
  nth_rw 1 [← sign_sign ψ]
  exact ind_ext (sign ψ) (fun F e => by rw [lg_sign_fn_mul_ofExt, coeff_ct_fn_mul_dFn_mul]; simp [mul_assoc]) (by simp +contextual [add_mul])

theorem mem_far_of_mem_null (h : ω ∈ NullFormGerms (ln y)) : ω ∈ Far y a := fun _ => ⟨0, zero_mem _, h _⟩
theorem far_rename : rename some φ ∈ Far y a := fun _ => ⟨0, zero_mem _, by rw [coeff_ct_rename_eq_zero]; rfl⟩
theorem lg_mem_far (pos : 0 < rad y) (h : rad y ≤ ‖b - a‖) : lg y b ψ ∈ Far y a := fun c =>
  ⟨_, mem_noRes (coeff (c ∘ₗ jE.toLinearMap) (sign ψ)) h, (eventually_iv_eq_inv_sub (pos.trans_le (rad_le b))).mono fun w e => by rw [coeff_ct_lg, e]⟩

theorem Over.res (h : Over y) (hA : IsReps y A) (j : A) (m : α ∈ HorizontalForms k y) {χ : A →₀ Form ℂ_[p] H}
    (b : η - α - ∑ j ∈ χ.support, lg y j (χ j) ∈ BoundaryFormGerms k (ln y)) (f : d η - lg y j ψ ∈ Far y j.1) : ψ - d (χ j) ∈ NullFormGerms (base p H).near := by
  classical
  have g : ∑ i ∈ χ.support, lg y i (d (χ i)) - lg y j (d (χ j)) ∈ Far y j.1 := by
    rw [Finset.sum_eq_add_sum_sdiff_singleton j _ (by simp +contextual), add_sub_cancel_left]
    exact sum_mem fun i m => lg_mem_far (hA.ds j j.2).2 (hA.sep i.2 j.2 (Subtype.coe_ne_coe.2 (by simpa using (Finset.mem_sdiff.1 m).2)))
  replace f : d α - lg y j (ψ - d (χ j)) ∈ Far y j.1 := by
    convert sub_mem (sub_mem f g) (mem_far_of_mem_null (d_mem_Nl_of_mem_Bs (AnalyticGerms₂.thick_nearTo _) b)) using 1; simp only [map_sub, map_sum, d_lg_eq_lg_d]; abel
  generalize ψ - d (χ j) = ψ at f
  refine sign_sign ψ ▸ over_sign fun c => ?_
  obtain ⟨c, rfl⟩ : ∃ c', c' ∘ₗ jE.toLinearMap = c := ⟨c ∘ₗ rE.toLinearMap, LinearMap.ext (by simp)⟩
  obtain ⟨F, hF, e⟩ := f c
  refine h.residue hA j.2 (G := coeff c α) ((horizontalForms_spec m).1.2 c) hF ?_
  filter_upwards [e, eventually_iv_eq_inv_sub (hA.pos j)] with w e i
  rw [← e, map_sub, CylinderFunction.sub_apply, coeff_ct_lg, i, add_sub_cancel, (horizontalForms_spec m).2.2]; exact dz_partialDeriv_none ..

theorem Over.res_exact (h : Over y) (e : ds y a = rad y) (pos : 0 < rad y) (f : ω ∈ Far y a) (b : ω + lg y a ψ ∈ BoundaryFormGerms k (ln y)) :
    ψ ∈ BoundaryFormGerms (k - 1) (base p H).near := by
  obtain ⟨A, hA, ha⟩ := exists_reps y a
  obtain ⟨η, m, n⟩ := mem_Bs_iff.1 b
  obtain ⟨α, m, χ, hχ, b⟩ := h.normal hA m
  exact mem_Bs_iff.2 ⟨_, hχ _, h.res hA ⟨a, ha e pos⟩ m b (by convert sub_mem f (mem_far_of_mem_null n) using 1; dsimp only; abel)⟩

theorem Over.pull (h : Over y) (hA : IsReps y A) (m : η ∈ AnalyticFormGerms k (ln y)) (n : rename some ψ - d η ∈ NullFormGerms (ln y)) :
    ∃ φ ∈ AnalyticFormGerms k (base p H).near, ψ - d φ ∈ NullFormGerms (base p H).near ∧ ∃ χ : A →₀ Form ℂ_[p] H, (∀ j, χ j ∈ ClosedFormGerms (k - 1) (base p H).near) ∧
      η - rename some φ - ∑ j ∈ χ.support, lg y j (χ j) ∈ BoundaryFormGerms k (ln y) := by
  obtain ⟨α, m, χ, hχ, b⟩ := h.normal hA m
  have cl (j) : d (χ j) ∈ NullFormGerms (base p H).near := by
    simpa using h.res (ψ := 0) hA j m b (by simpa using sub_mem (far_rename (φ := ψ) (a := j.1)) (mem_far_of_mem_null n))
  replace n : rename some ψ - d α ∈ NullFormGerms (ln y) := by
    convert add_mem (add_mem n (d_mem_Nl_of_mem_Bs (AnalyticGerms₂.thick_nearTo _) b)) (sum_mem (t := χ.support) (f := fun j : A => lg y j (d (χ j))) fun j _ => mul_mem_null_of_left (h.nl.2 (cl j))) using 1
    simp only [map_sub, map_sum, d_lg_eq_lg_d]; abel
  obtain ⟨m1, m2, m3⟩ := horizontalForms_spec m
  have : α ∈ (AnalyticFormGerms k (base p H).near).map (rename some).toLinearMap ⊔ ⨅ c, (nlC (ln y)).comap (coeff (c ∘ₗ rE.toLinearMap)) := by
    refine gen_le (N := anC (ln y) ⊓ (nlC (ln y)).comap (CylinderFunction.pd none)) m1.1 (fun c => ⟨m1.2 c, by simpa [coeff_ct_rename_eq_zero, m3] using n (c ∘ₗ ct)⟩) fun F hF l hl => ?_
    obtain ⟨e, ⟨a, b⟩ | ⟨-, b⟩⟩ := split_prod (p := p) l <;> rw [b]
    · obtain ⟨c, hc, eq⟩ := h.kernel (G := F) hF.1 (Eventually.mono hF.2 fun w e => (dz_partialDeriv_none F w).congr_deriv e)
      obtain ⟨C, hC⟩ := (base p H).thick.exists_cylinderFunction_of_mem_germs hc
      exact Submodule.mem_sup.2 ⟨_, ⟨_, fn_mul_ofExt_mem_analyticFormGerms (F := C) (AnalyticGerms₂.germs_congr hc hC) (hl ▸ a :), rfl⟩, _, (Submodule.mem_iInf _).2 fun c =>
        (eq.and (h.tendsto.eventually hC)).mono fun w h => by simp [rename_ext, h], add_sub_cancel _ _⟩
    · exact Submodule.mem_sup_right ((Submodule.mem_iInf _).2 fun c => Eventually.of_forall (by simp [AnalyticGerms₂.coeff_apply]))
  obtain ⟨_, ⟨φ, hφ, rfl⟩, β, z, (e : rename some φ + β = α)⟩ := Submodule.mem_sup.1 this
  have fx (w) : jE (rE (val w (rename some φ))) = val w (rename some φ) := ind_ext φ (by simp [rename_ext]) (by simp +contextual)
  replace z : β ∈ BoundaryFormGerms k (ln y) := Submodule.mem_sup_right fun c => Eventually.mono ((Submodule.mem_iInf _).1 z (c ∘ₗ jE.toLinearMap)) fun w => by
    simp [eq_sub_of_add_eq' e, AnalyticGerms₂.coeff_apply, m2, fx]
  subst e
  exact ⟨φ, hφ, h.nl.1 (by convert add_mem n (d_mem_Nl_of_mem_Bs (AnalyticGerms₂.thick_nearTo _) z) using 1; simp only [map_sub, map_add, d_rename]; abel), χ, fun j => ⟨hχ j, cl j⟩,
    by convert add_mem b z using 1; abel⟩

end ArtinSoluble.L.BerkovichSpaces.Hole
