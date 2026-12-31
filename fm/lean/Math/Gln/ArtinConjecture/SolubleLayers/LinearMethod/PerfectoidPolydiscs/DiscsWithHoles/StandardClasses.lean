import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DiscsWithHoles.DeRhamComplex
open Filter Topology
open Polynomial (X CAlgHom)
open scoped Polynomial
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces.Hole
variable {p : ℕ} [Fact p.Prime] {k : ℤ} {ε ε' r : ℝ}

section
variable {R : Type} [CommRing R] [Algebra ℂ_[p] R] {K K' : Set (Pt p R)} {ω η : AlexanderSpanierDeRhamCochain p R} {f : R}

theorem closedIn_of (c : IsCompact K') (le : K' ⊆ K) : ClosedIn K' K := ⟨_, c.isClosed, (Set.inter_eq_right.2 le).symm⟩
theorem ex_of (h : deRhamComplex.Exact K k ω) (e : ω = η := by abel) : deRhamComplex.Exact K k η := e ▸ h
theorem chain_of (c : IsCompact K) (h : ω ∈ deRhamComplex.deg k) (r : ∀ x ∈ K, ω ∈ deRhamComplex.reg x) : deRhamComplex.Chain K k ω := ⟨h, r, K, le_rfl, c, fun _ h => (h.2 h.1).elim⟩

theorem dlog_cyc (h : ∀ y ∈ K, ε < y f) : deRhamComplex.Cocycle K 1 (AlexanderSpanierDeRhamCochain.dlog ε f) :=
  ⟨by rw [dlog_eq_form_dlog_X]; exact AlexanderSpanierDeRhamCochain.deg_form dlog_mem_deg_one, fun y m => AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_inv (h y m)) (AlexanderSpanierDeRhamCochain.reg_D (AlexanderSpanierDeRhamCochain.reg_var f)),
    fun y _ => by rw [show deRhamComplex.d _ = _ from AlexanderSpanierDeRhamCochain.D_dlog ε f]; exact zero_mem _⟩

theorem cl_dlog (c : IsCompact K) (h : deRhamComplex.Closed K (k - 1) ω) (l : ∀ y ∈ K, ε < y f) : deRhamComplex.Closed K k (ω * AlexanderSpanierDeRhamCochain.dlog ε f) := by
  have := Cx.Cocycle.mul ⟨h.deg, h.reg, h.closed⟩ (dlog_cyc l)
  rw [sub_add_cancel] at this; exact ⟨chain_of c this.1 this.2, this.3⟩

theorem ex_dlog (h : deRhamComplex.Exact K (k - 1) ω) (l : ∀ y ∈ K, ε < y f) : deRhamComplex.Exact K k (ω * AlexanderSpanierDeRhamCochain.dlog ε f) := by
  rw [dlog_eq_form_dlog_X, AlexanderSpanierDeRhamCochain.mul_form h.deg dlog_mem_deg_one, ← dlog_eq_form_dlog_X]; exact .smul (by simpa using (dlog_cyc l).mul_exact h) _
end

variable {H : Type} [NormedField H] [NormedAlgebra ℂ_[p] H] [IsUltrametricDist H] {y : Pt p H[X]} {a b : H} {K K' : Set (Pt p H[X])}
  {ω η : AlexanderSpanierDeRhamCochain p H[X]} {φ ψ : AlexanderSpanierDeRhamCochain p H}

theorem over_iff : Over y ↔ y.comap CAlgHom = base p H := ⟨fun h => Pt.ext h, fun h => DFunLike.congr_fun h⟩

structure Fib (K : Set (Pt p H[X])) : Prop where
  cpt : IsCompact K
  forallOver : ∀ y ∈ K, Over y

theorem Over.fib (h : Over y) : Fib {y} := ⟨isCompact_singleton, by simpa⟩
theorem Fib.proper (h : Fib K) : IsProper CAlgHom K {base p H} :=
  ⟨fun y m => over_iff.1 (h.2 y m), fun _ _ c => h.1.inter_right (c.isClosed.preimage (Pt.continuous_comap _))⟩

theorem Fib.mul_sub (h : Fib K) (c : deRhamComplex.Closed {base p H} (k - 1) ψ) (e : deRhamComplex.Exact K 1 (ω - η)) :
    deRhamComplex.Exact K k (AlexanderSpanierDeRhamCochain.map CAlgHom ψ * ω - AlexanderSpanierDeRhamCochain.map CAlgHom ψ * η) := by
  have c := c.map h.proper
  simpa only [sub_add_cancel, _root_.mul_sub] using Cx.Cocycle.mul_exact ⟨c.deg, c.reg, c.closed⟩ e

theorem Fib.near (h : Fib K) (c : deRhamComplex.Closed {base p H} (k - 1) ψ) {f g : H[X]} (e0 : 0 < ε) (e0' : 0 < ε')
    (l : ∀ y ∈ K, y (f - g) < y f ∧ ε < y f ∧ ε' < y f) : deRhamComplex.Exact K k (AlexanderSpanierDeRhamCochain.map CAlgHom ψ * AlexanderSpanierDeRhamCochain.dlog ε f - AlexanderSpanierDeRhamCochain.map CAlgHom ψ * AlexanderSpanierDeRhamCochain.dlog ε' g) := by
  simp only [dlog_eq_form_dlog_X]
  exact h.mul_sub c (exact_dlog_sub_dlog h.1 e0 e0' fun y m => ⟨y.isAnalytic_coord f, y.isAnalytic_coord g, _, _, y.tendsto_coord f, by simpa using y.tendsto_eval (.X f - .X g), l y m⟩)

abbrev lo (ε : ℝ) (a : H) (ψ : AlexanderSpanierDeRhamCochain p H) : AlexanderSpanierDeRhamCochain p H[X] := AlexanderSpanierDeRhamCochain.map CAlgHom ψ * AlexanderSpanierDeRhamCochain.dlog ε (X - Polynomial.C a)

theorem Over.iso (h : Over y) (a b : H) : (‖b - a‖ ≤ ds y b ∨ ‖b - a‖ ≤ ds y a) ∧ (ds y a ≤ ds y b ∨ ds y a ≤ ‖b - a‖) ∧ (ds y b ≤ ds y a ∨ ds y b ≤ ‖b - a‖) :=
  ⟨le_max_iff.1 (h.norm_le b a), le_max_iff.1 (h.dist_le_max a b), le_max_iff.1 (norm_sub_rev a b ▸ h.dist_le_max b a)⟩

theorem Fib.inner (h : Fib K) (c : deRhamComplex.Closed {base p H} (k - 1) ψ) (e0 : 0 < ε) (l : ∀ y ∈ K, ε < ds y b) (lt : ‖b - a‖ < r)
    (le : ∀ y ∈ K, r ≤ ds y a) : deRhamComplex.Exact K k (lo ε b ψ - lo (r / 2) a ψ) :=
  have r0 := (norm_nonneg _).trans_lt lt
  h.near c e0 (half_pos r0) fun y m =>
    have le := (le_max_iff.1 ((le y m).trans ((h.2 y m).dist_le_max a b))).resolve_right lt.not_ge
    ⟨by rw [sub_sub_sub_cancel_left, ← map_sub, h.2 y m, norm_sub_rev]; exact lt.trans_le le, l y m, (half_lt_self r0).trans_le le⟩

theorem Fib.outer (h : Fib K) (c : deRhamComplex.Closed {base p H} (k - 1) ψ) (e0 : 0 < ε) (l : ∀ y ∈ K, ε < ds y b) (r0 : 0 < r) (lt : r < ‖b - a‖)
    (le : ∀ y ∈ K, ds y a ≤ r) : ∃ φ, deRhamComplex.Closed {base p H} k φ ∧ deRhamComplex.Exact K k (lo ε b ψ - AlexanderSpanierDeRhamCochain.map CAlgHom φ) := by
  refine ⟨ψ * AlexanderSpanierDeRhamCochain.dlog r (a - b), cl_dlog isCompact_singleton c (by simpa [base, norm_sub_rev] using lt), ?_⟩
  rw [map_mul, AlexanderSpanierDeRhamCochain.map_dlog]
  refine h.near c e0 r0 fun y m => ?_
  have lt := (lt_max_iff.1 (lt.trans_le ((h.2 y m).norm_le b a))).resolve_right (le y m).not_gt
  exact ⟨by rw [Polynomial.CAlgHom_apply, map_sub Polynomial.C, sub_sub_sub_cancel_right]; exact (le y m).trans_lt lt, l y m, lt⟩

inductive Good (K : Set (Pt p H[X])) (k : ℤ) : AlexanderSpanierDeRhamCochain p H[X] → Prop
  | pure {φ : AlexanderSpanierDeRhamCochain p H} : deRhamComplex.Closed {base p H} k φ → Good K k (AlexanderSpanierDeRhamCochain.map CAlgHom φ)
  | log {ψ : AlexanderSpanierDeRhamCochain p H} {ε : ℝ} (b : H) : deRhamComplex.Closed {base p H} (k - 1) ψ → 0 < ε → (∀ y ∈ K, ε < ds y b) → Good K k (lo ε b ψ)
  | ex {ω : AlexanderSpanierDeRhamCochain p H[X]} : deRhamComplex.Exact K k ω → Good K k ω
  | add {ω η : AlexanderSpanierDeRhamCochain p H[X]} : Good K k ω → Good K k η → Good K k (ω + η)

theorem Good.of (h : Good K k η) (e : deRhamComplex.Exact K k (ω - η)) : Good K k ω := by simpa using h.add (.ex e)

theorem Good.neg (h : Good K k ω) : Good K k (-ω) := by
  induction h with
  | pure c => simpa using Good.pure (K := K) c.neg
  | log b c e0 l => simpa [lo] using Good.log b c.neg e0 l
  | ex e => exact .ex e.neg
  | add _ _ a b => simpa using b.add a

theorem Good.closed (h : Good K k ω) (f : Fib K) : deRhamComplex.Closed K k ω := by
  induction h with
  | pure c => exact c.map f.proper
  | log b c _ l => exact cl_dlog f.1 (c.map f.proper) l
  | ex e => exact isSoft_deRham.closed e
  | add _ _ a b => exact a.add b

theorem Good.mono (h : Good K k ω) (c : IsCompact K') (le : K' ⊆ K) : Good K' k ω := by
  induction h with
  | pure c => exact .pure c
  | log b c e0 l => exact .log b c e0 fun y m => l y (le m)
  | ex e => exact .ex (e.restrict (closedIn_of c le))
  | add _ _ a b => exact a.add b

theorem Good.nhds (h : Good {y} k ω) : ∀ᶠ K in (𝓝 y).smallSets, IsCompact K → Good K k ω := by
  induction h with
  | pure c => exact .of_forall fun _ _ => .pure c
  | log b c e0 l => exact (((Pt.continuous_val _).tendsto y).eventually (lt_mem_nhds (l y rfl))).smallSets.mono fun _ l _ => .log b c e0 l
  | add _ _ a b => exact (a.and b).mono fun _ h c => (h.1 c).add (h.2 c)
  | ex e =>
    obtain ⟨d, b, c, n⟩ := e
    filter_upwards [((isSoft_deRham.isOpen_reg _ _ c.deg).eventually_mem (c.reg y rfl)).smallSets,
      ((isSoft_deRham.isOpen_null _ _ (sub_mem d (sub_add_cancel k 1 ▸ isSoft_deRham.d_deg _ _ c.deg :))).eventually_mem (n y rfl)).smallSets] with K r n cK
    exact .ex ⟨d, b, chain_of cK c.deg r, n⟩

variable [IsAlgClosed H] {α β : Form ℂ_[p] (Option H)}

theorem gen_variables (y : Pt p H[X]) : AnalyticGerms₂.Gen y vr := AnalyticGerms₂.gen_of_adjoin <| Algebra.eq_top_iff.2 fun P => P.induction_on
  (fun a => Algebra.subset_adjoin ⟨some a, rfl⟩) (fun _ _ => add_mem)
  fun _ a _ => mul_mem (Algebra.subset_adjoin ⟨some a, rfl⟩) (pow_mem (Algebra.subset_adjoin (Set.mem_range_self (f := vr) none)) _)

def Rep (y : Pt p H[X]) (k : ℤ) : AddSubgroup (AlexanderSpanierDeRhamCochain p H[X] × Form ℂ_[p] (Option H)) where
  carrier := {q | q.2 ∈ ClosedFormGerms k (ln y) ∧ deRhamComplex.Exact {y} k (q.1 - AlexanderSpanierDeRhamCochain.form (q.2.rename vr))}
  zero_mem' := ⟨zero_mem _, ex_of .zero (by simp)⟩
  add_mem' a b := ⟨add_mem a.1 b.1, ex_of (a.2.add b.2) (by simp; abel)⟩
  neg_mem' a := ⟨neg_mem a.1, ex_of a.2.neg (by simp; abel)⟩

theorem rep_iff {q} (h : q ∈ Rep y k) : deRhamComplex.Exact {y} k q.1 ↔ q.2 ∈ BoundaryFormGerms k (ln y) :=
  have c := cl_iff.2 h.1
  .trans ⟨fun e => ex_of (e.sub h.2), fun e => ex_of (h.2.add e)⟩ ((AnalyticGerms₂.exact_iff c.rename.form).trans (((gen_variables y).ex_iff c).trans ex_iff))

theorem Over.rep_pure (h : Over y) (c : deRhamComplex.Closed {base p H} k φ) : (AlexanderSpanierDeRhamCochain.map CAlgHom φ, (φ.val (base p H) []).rename some) ∈ Rep y k :=
  have z := cl_iff.1 (AnalyticGerms₂.cl_val c)
  ⟨⟨h.fm z.1, by simpa [Form.d_rename] using h.nl.2 z.2⟩, ex_of ((AlexanderSpanierDeRhamCochain.exact_point c).map h.fib.proper) (by rw [map_sub, AlexanderSpanierDeRhamCochain.map_form, Form.rename_rename]; rfl)⟩

theorem Over.rep_log (h : Over y) (c : deRhamComplex.Closed {base p H} (k - 1) ψ) (e0 : 0 < ε) (l : ε < ds y a) : (lo ε a ψ, lg y a (ψ.val (base p H) [])) ∈ Rep y k := by
  have pos := e0.trans l
  obtain ⟨z, e⟩ := h.rep_pure c
  refine ⟨⟨analyticFormGerms_mul z.1 (dlog_mem_closedFormGerms pos).1, show Form.d (lg y a _) ∈ NullFormGerms _ by rw [d_lg_eq_lg_d, lg_eq_rename_mul_dlog, ← Form.d_rename]; exact mul_mem_null_of_left z.2⟩, ex_of
    ((ex_dlog (ε := ε) (f := X - Polynomial.C a) e (by simpa)).add (h.fib.mul_sub (AnalyticGerms₂.cl_val c).form
      (exact_dlog_sub_dlog (F := .X (X - Polynomial.C a)) (G := (lin p a).rename vr) isCompact_singleton e0 (half_pos pos) ?_))) ?_⟩
  · rintro y rfl
    exact ⟨y.isAnalytic_coord _, Pt.isAnalytic_iff_mem_germs.2 (sub_mem (y.thick.coord X) (y.thick.coord (.C a))), _, _, y.tendsto_coord (X - Polynomial.C a),
      ((y.tendsto_eval (.X (X - Polynomial.C a) - (.X X - .X (.C a)))).congr (by simp [lin, vr])).mono_right
        (congrArg 𝓝 ((congrArg y (by simp only [map_sub, MvPolynomial.aeval_X]; exact sub_self _)).trans (map_zero y))).le, pos, l, half_lt_self pos⟩
  · simp only [lo, lg_eq_rename_mul_dlog, map_mul, sub_mul, dlog_eq_form_dlog_X, rename_dlog, AlexanderSpanierDeRhamCochain.map_form, Form.rename_rename]; exact sub_add_sub_cancel _ _ _

theorem Over.good (h : Over y) (c : deRhamComplex.Closed {y} k ω) : Good {y} k ω := by
  obtain ⟨η, z, e⟩ := (gen_variables y).surj (AnalyticGerms₂.cl_val c)
  have r : (ω, η) ∈ Rep y k := ⟨cl_iff.1 z, ex_of ((AlexanderSpanierDeRhamCochain.exact_point c).add ((AnalyticGerms₂.exact_iff ((AnalyticGerms₂.cl_val c).form.sub z.rename.form)).2 e)) (sub_add_sub_cancel ..)⟩
  obtain ⟨A, hA, -⟩ := exists_reps y 0
  obtain ⟨φ, m, n, χ, hχ, b⟩ := h.pull (ψ := 0) hA r.1.1 (by simpa using r.1.2)
  have c0 := (cl_iff.2 ⟨m, by simpa using n⟩).form
  have c1 (j) := (cl_iff.2 (hχ j)).form
  have := rep_iff (sub_mem (sub_mem r (h.rep_pure c0)) (sum_mem (t := χ.support) fun j _ => h.rep_log (c1 j) (half_pos (hA.pos j)) (half_lt_self (hA.pos j))))
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum] at this
  refine .of (.add (.pure c0) ?_) (ex_of (this.2 b) (sub_sub ..))
  exact Finset.sum_induction _ (Good {y} k) (fun _ _ => .add) (.ex .zero) fun j _ => .log _ (c1 j) (half_pos (hA.pos j)) (by simpa using hA.pos j)

theorem Over.inj_pure (h : Over y) (c : deRhamComplex.Closed {base p H} k φ) (e : deRhamComplex.Exact {y} k (AlexanderSpanierDeRhamCochain.map CAlgHom φ)) : deRhamComplex.Exact {base p H} k φ := by
  obtain ⟨A, hA, -⟩ := exists_reps y 0
  obtain ⟨η, m, n⟩ := mem_Bs_iff.1 ((rep_iff (h.rep_pure c)).1 e)
  obtain ⟨φ, m, n, -⟩ := h.pull hA m n
  exact (AnalyticGerms₂.exact_iff c).2 (ex_iff.2 (mem_Bs_iff.2 ⟨φ, m, n⟩))

variable (p) in
theorem exists_gauss (a : H) (r0 : 0 < r) : ∃ y : Pt p H[X], Over y ∧ ds y a = r ∧ rad y = r := by
  obtain ⟨v, e, na⟩ : ∃ v : AbsoluteValue H ℝ, (∀ x, v x = ‖x‖) ∧ IsNonarchimedean v :=
    ⟨NormedField.toAbsoluteValue H, fun _ => rfl, IsUltrametricDist.norm_add_le_max⟩
  obtain ⟨y, h⟩ : ∃ y : Pt p H[X], ∀ P, y P = (P.comp (X + Polynomial.C a)).gaussNorm v r :=
    ⟨⟨fun P => (P.comp (X + Polynomial.C a)).gaussNorm v r, fun _ => Polynomial.gaussNorm_nonneg _ _ r0.le, by simp [Polynomial.gaussNorm_mul na r0],
      fun P Q => by rw [Polynomial.add_comp]; exact Polynomial.isNonarchimedean_gaussNorm v na r0.le _ _, by simp [e]⟩, fun _ => rfl⟩
  have : ds y a = r := by simpa [ds, h, Polynomial.monomial_one_one_eq_X, -Polynomial.gaussNorm_monomial] using Polynomial.gaussNorm_monomial v r 1 1
  exact ⟨y, fun _ => by simp [h, e], this, ((rad_le a).trans this.le).antisymm (le_ciInf fun b =>
    le_trans (by simp) ((Polynomial.le_gaussNorm v _ r0.le 1).trans (h _).ge))⟩

variable (p) in
theorem exists_pt (b : H) : ∃ y : Pt p H[X], Over y ∧ ∀ a, ds y a = ‖b - a‖ :=
  ⟨.of ((Polynomial.aeval (R := H) b).restrictScalars ℂ_[p]), fun _ => by simp, by simp [ds]⟩

theorem Fib.inj (h : Fib K) (ne : K.Nonempty) {ι : Type} [Fintype ι] {a : ι → H} {r : ι → ℝ} {ψ : ι → AlexanderSpanierDeRhamCochain p H} (r0 : ∀ j, 0 < r j)
    (lt : ∀ j, ∀ y ∈ K, r j / 2 < ds y (a j)) (sep : ∀ i j, i ≠ j → r j ≤ ‖a i - a j‖) (mem : ∀ j y, Over y → ds y (a j) = r j → rad y = r j → y ∈ K)
    (e : deRhamComplex.Exact K k (holeSum a r φ ψ)) (c0 : deRhamComplex.Closed {base p H} k φ) (c1 : ∀ j, deRhamComplex.Closed {base p H} (k - 1) (ψ j)) :
    deRhamComplex.Exact {base p H} k φ ∧ ∀ j, deRhamComplex.Exact {base p H} (k - 1) (ψ j) := by
  classical
  have key (j : ι) : deRhamComplex.Exact {base p H} (k - 1) (ψ j) := by
    obtain ⟨y, o, d, ra⟩ := exists_gauss p (a j) (r0 j)
    have pos := (r0 j).trans_eq ra.symm
    have := rep_iff (add_mem (o.rep_pure c0) (sum_mem (t := .univ) fun i _ => o.rep_log (c1 i) (half_pos (r0 i)) (lt i y (mem j y o d ra))))
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum] at this
    have b := this.1 (e.restrict (closedIn_of isCompact_singleton (by simpa using mem j y o d ra)))
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ← add_assoc] at b
    exact (AnalyticGerms₂.exact_iff (c1 j)).2 (ex_iff.2 (o.res_exact (d.trans ra.symm) pos
      (add_mem far_rename (sum_mem fun i m => lg_mem_far pos (ra.trans_le (sep i j (Finset.ne_of_mem_erase m))))) b))
  obtain ⟨y, m⟩ := ne
  exact ⟨(h.2 y m).inj_pure c0 ((ex_of (e.sub (Finset.sum_induction _ (deRhamComplex.Exact K k) (fun _ _ => .add) .zero fun j _ => ex_dlog ((key j).map h.proper) (lt j)))
    (add_sub_cancel_right ..)).restrict (closedIn_of isCompact_singleton (by simpa))), key⟩

end ArtinSoluble.L.BerkovichSpaces.Hole
