import Gln.GaussianModel.Arakelov.Currents.ModelCurrent
import Gln.GaussianModel.Arakelov.Currents.Fubini
import Gln.GaussianModel.Arakelov.Currents.CycleModels.MeanVolumes
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.ExteriorDerivative

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Current
open Filter Function Finset GaussianVarieties Hodge Locus ComplexConjugate
open MvPolynomial hiding funext funext_iff
variable {S T T' : Blocks} [Nonempty S.ι] [Nonempty T.ι] [Nonempty T'.ι] {F : AmbientAffineSpace S → AmbientAffineSpace T} {f u : AmbientAffineSpace T → ℝ}

theorem Nice.pull (s : Nice f) (h : IsMap id F) : Nice (f ∘ F) := h.smooth_comp s

theorem pull_gen (h : IsMap id F) (an : ∀ x, AnalyticAt ℂ F x) (t : Nice u) : h.pull (gen f u) = gen (f ∘ F) (u ∘ F) := (h.pull_res).trans <| res_congr fun x m => by
  rw [nilpotentExp_eq (pow_eq_zero_of_le (le_max_left _ (Module.finrank ℂ (Ext (AmbientAffineSpace S)))) theta_pow),
    nilpotentExp_eq (a := theta (u ∘ F)) (pow_eq_zero_of_le (le_max_right (Module.finrank ℂ (Ext (AmbientAffineSpace T))) _) theta_pow)]
  simp [pull_theta (an x) (t.smooth (h.maps x m).1), fn_apply]

def toMap (g : T.Var → S.Poly ℂ) (d : (T.ι → ℚ) →ₗ[ℚ] S.ι → ℚ) (val : ∀ x t, F x t = eval x (g t)) (h : IsMap id F) (maps : ∀ v : S.locus.sphere, F v ∈ T.locus.sphere)
    (mem : ∀ t, g t ∈ S.locus.forms (d (Pi.single t.1 1))) (nonneg : ∀ a, 0 ≤ a → 0 ≤ d a) (le : d 1 ≤ 1) : S.locus.Map T.locus :=
  have e x (f : T.Poly ℂ) : eval x (aeval g f) = eval (F x) f := (comp_aeval_apply g (aeval x) f).trans (congrArg (eval · f) (funext (val x)).symm)
  { fn := F, maps, deg := d, nonneg := nonneg _, le
    ring := T.locus.reduce.liftOfSurjective T.locus.surjective (S.locus.reduce.comp (aeval g)) fun f z => S.locus.reduce_eq_zero.2 fun x m =>
      (e x f).trans (T.locus.reduce_eq_zero.1 z _ (h.maps x m).1)
    ev' v := T.locus.surjective.forall.2 fun f => by rw [AlgHom.liftOfSurjective_apply, AlgHom.comp_apply, ev_reduce, ev_reduce, e]
    mem := by
      rintro a _ ⟨f, k, rfl⟩
      refine ⟨aeval g f, ?_, .symm (AlgHom.liftOfSurjective_apply ..)⟩
      rw [f.as_sum, map_sum]
      refine sum_mem fun m i => ?_
      rw [aeval_monomial, ← k (mem_support_iff.1 i), Finsupp.weight_apply, map_finsuppSum]
      exact (IsWeightedHomogeneous.prod _ _ _ fun t _ => by dsimp only; rw [map_nsmul]; exact IsWeightedHomogeneous.pow (mem t) _).C_mul _ }

variable (T S) in
structure Part where
  block : T.ι ↪ S.ι
  factor (i) : S.factor (block i) = T.factor i

namespace Part
variable (p : Part S T)

abbrev fst (S T : Blocks) : Part (S.prod T) S := ⟨.inl, fun _ => rfl⟩

abbrev snd (S T : Blocks) : Part (S.prod T) T := ⟨.inr, fun _ => rfl⟩

def var (v : T.Var) : S.Var := ⟨p.block v.1, v.2.cast (by rw [p.factor])⟩

theorem transport {α β : Type} (P : ∀ X : Factor, (X.Var → α) → β) (x : S.Var → α) (i) : P (T.factor i) (x <| p.var ⟨i, ·⟩) = P _ (x ⟨p.block i, ·⟩) := by
  suffices ∀ X (e : S.factor (p.block i) = X), P X (fun j => x ⟨p.block i, j.cast (by rw [e])⟩) = P _ (x ⟨p.block i, ·⟩) from this _ (p.factor i)
  rintro _ rfl; rfl

theorem mem_sphere {x} : x ∈ S.locus.sphere ↔ ∀ i, (∀ f ∈ (S.factor i).eqs, aeval (x ⟨i, ·⟩) f = 0) ∧ ∑ j, ‖x ⟨i, j⟩‖ ^ 2 = 1 := by
  have e i : S.locus.square x i = ∑ j, ‖x ⟨i, j⟩‖ ^ 2 := by rw [Locus.square, sum_filter, Fintype.sum_sigma, Fintype.sum_eq_single i] <;> simp +contextual
  have k : (∀ f ∈ S.ideal ℂ, eval x f = 0) ↔ ∀ i, ∀ f ∈ (S.factor i).eqs, aeval (x ⟨i, ·⟩) f = 0 := (Ideal.span_le (I := RingHom.ker ((aeval (R := ℂ) x).restrictScalars ℤ))).trans <| by
    simp only [Set.iUnion_subset_iff, Set.image_subset_iff]; simp only [Set.subset_def, Set.mem_preimage, SetLike.mem_coe, RingHom.mem_ker, comp_aeval_apply]; simp
  simp only [forall_and, ← k, ← e]
  exact and_congr_left fun h => and_iff_right fun i => by simpa using (square_pos (Y := S.locus)).1 (one_pos.trans_eq (h i).symm)

theorem isMap : IsMap id (· ∘ p.var : AmbientAffineSpace S → AmbientAffineSpace T) := (isMap_rename p.var p.block (fun _ => rfl) · fun x m i => (p.transport (fun _ x => ∃ j, x j ≠ 0) x i).mpr (m _)) <| Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <|
  Set.iUnion_subset fun i => Set.image_subset_iff.2 fun f m => Ideal.subset_span <| Set.mem_iUnion_of_mem (p.block i) <|
    (p.transport (fun X x => aeval x '' X.eqs) (X (R := ℂ)) i).le ⟨f, m, .symm ((comp_aeval_apply _ ((rename (R := ℂ) p.var).restrictScalars ℤ) f).trans (by simp))⟩

def deg : (T.ι → ℚ) →ₗ[ℚ] S.ι → ℚ := ExtendByZero.linearMap ℚ p.block

theorem deg_block (a i) : p.deg a (p.block i) = a i := p.block.injective.extend_apply ..

theorem deg_out {i} (h : ¬∃ j, p.block j = i) (a) : p.deg a i = 0 := extend_apply' _ _ _ h

theorem deg_single (i) : p.deg (Pi.single i 1) = Pi.single (p.block i) 1 := funext fun j => by
  obtain ⟨j, rfl⟩ | n := em (∃ i, p.block i = j)
  exacts [by simp [deg_block, Pi.single_apply], by simp [p.deg_out n, not_exists.1 n i]]

def map : S.locus.Map T.locus := toMap (X ∘ p.var) p.deg (by simp) p.isMap
  (fun v => mem_sphere.2 fun i => (p.transport (fun X x => (∀ f ∈ X.eqs, aeval x f = 0) ∧ ∑ j, ‖x j‖ ^ 2 = 1) v.1 i).mpr (mem_sphere.1 v.2 _))
  (fun t => p.deg_single _ ▸ isWeightedHomogeneous_X ..) (fun a l j => by obtain ⟨j, rfl⟩ | n := em (∃ i, p.block i = j); exacts [(l j).trans (p.deg_block ..).ge, (p.deg_out n _).ge])
  fun j => by obtain ⟨j, rfl⟩ | n := em (∃ i, p.block i = j); exacts [(p.deg_block ..).le, (p.deg_out n _).trans_le zero_le_one]

theorem ring_reduce (f) : p.map.ring (T.locus.reduce f) = S.locus.reduce (rename p.var f) := (AlgHom.liftOfSurjective_apply ..).trans (by rw [rename_eq_aeval]; rfl)

theorem analytic (x) : AnalyticAt ℂ (· ∘ p.var : AmbientAffineSpace S → AmbientAffineSpace T) x := (LinearMap.funLeft ℂ ℂ p.var).toContinuousLinearMap.analyticAt x

theorem smooth : p.map.Smooth := fun h => ⟨fun {v w} ⟨t, n, e⟩ => h.same (v := p.map.pt v) (w := p.map.pt w) ⟨t ∘ p.block, fun _ => n _, congr($e ∘ p.var)⟩,
  fun v => (h.diff (p.map.pt v)).comp v.1 ((p.analytic v).contDiffAt.restrict_scalars ℝ)⟩

variable {p} {q : Part S T'}

theorem splits (h : Bijective (Sum.elim p.block q.block)) : Splits p.map q.map := by
  have var : Bijective (Sum.elim p.var q.var) := by
    refine ⟨?_, fun ⟨i, j⟩ => ?_⟩
    · rintro (⟨i, _⟩ | ⟨i, _⟩) (⟨j, _⟩ | ⟨j, _⟩) e <;> have k := congr(($e).2.1) <;>
        [cases @h.1 (.inl i) (.inl j) congr(($e).1); cases @h.1 (.inl i) (.inr j) congr(($e).1); cases @h.1 (.inr i) (.inl j) congr(($e).1); cases @h.1 (.inr i) (.inr j) congr(($e).1)] <;>
        congr 2 <;> exact Fin.ext k
    obtain ⟨i | i, rfl⟩ := h.2 i
    exacts [⟨.inl ⟨i, j.cast (by rw [← p.factor]; rfl)⟩, rfl⟩, ⟨.inr ⟨i, j.cast (by rw [← q.factor]; rfl)⟩, rfl⟩]
  have deg a b : (p.deg a + q.deg b) ∘ Sum.elim p.block q.block = Sum.elim a b := by
    have n i j : p.block i ≠ q.block j := h.1.ne (Sum.inl_ne_inr (a := i) (b := j))
    ext (i | i) <;> simp [deg_block] <;> exact deg_out _ (by simp [n, (n _ _).symm]) _
  refine ⟨fun a b => ?_, h.2.injective_comp_right ((deg 1 1).trans (by simp)), fun c => ⟨_, _, h.2.injective_comp_right ((deg ..).trans (Sum.comp_elim c ..).symm)⟩, ?_⟩
  · obtain ⟨x, e, one⟩ := var.comp_right.existsUnique (Sum.elim a.1 b.1)
    simp only [Sum.comp_elim, Sum.elim_eq_iff] at e one
    refine ⟨⟨x, mem_sphere.2 (h.2.forall.2 ?_)⟩, ⟨Subtype.ext e.1, Subtype.ext e.2⟩, fun y e => Subtype.ext (one _ ⟨congrArg Subtype.val e.1, congrArg Subtype.val e.2⟩)⟩
    rintro (i | i)
    exacts [(p.transport (fun X x => (∀ f ∈ X.eqs, aeval x f = 0) ∧ ∑ j, ‖x j‖ ^ 2 = 1) x i).mp (mem_sphere.1 (Set.mem_of_eq_of_mem e.1 a.2) i),
      (q.transport (fun X x => (∀ f ∈ X.eqs, aeval x f = 0) ∧ ∑ j, ‖x j‖ ^ 2 = 1) x i).mp (mem_sphere.1 (Set.mem_of_eq_of_mem e.2 b.2) i)]
  rintro a b _ ⟨f, k, rfl⟩
  rw [f.as_sum, map_sum]
  refine sum_mem fun m i => ?_
  have mem {T : Blocks} (m : T.Var → ℕ) : ∏ t, X t ^ m t ∈ T.locus.forms (∑ t, m t • Pi.single t.1 1) := IsWeightedHomogeneous.prod _ _ _ fun t _ => (isWeightedHomogeneous_X ..).pow _
  have e : p.deg (∑ t, m (p.var t) • Pi.single t.1 1) + q.deg (∑ t, m (q.var t) • Pi.single t.1 1) = p.deg a + q.deg b := .trans (by
    rw [Finsupp.weight_apply, m.sum_fintype _ (by simp), ← var.sum_comp, Fintype.sum_sum_type]; simp only [map_sum, map_nsmul, deg_single]; rfl) (k (mem_support_iff.1 i))
  obtain ⟨rfl, rfl⟩ := Sum.elim_eq_iff.1 ((deg ..).symm.trans (e ▸ deg a b))
  rw [monomial_eq, C_mul', map_smul, m.prod_pow, ← var.prod_comp, Fintype.prod_sum_type, AlgHom.toLinearMap_apply, map_mul]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul ⟨_, ⟨_, mem _, rfl⟩, (p.ring_reduce _).trans (by simp)⟩ ⟨_, ⟨_, mem _, rfl⟩, (q.ring_reduce _).trans (by simp)⟩)

theorem splits_prod (S T : Blocks) [Nonempty S.ι] [Nonempty T.ι] : Splits (fst S T).map (snd S T).map := splits (Sum.elim_inl_inr ▸ bijective_id)

end Part

def Computes (p q : S.locus.Probe) (a : Form S) : Prop := ∀ {v ρ} (h : S.locus.IsVolume v ρ), current h a = p.sum v + Complex.I * q.sum v

theorem exists_computes (h : IsMap id F) (an : ∀ x, AnalyticAt ℂ F x) {a} (b : a ∈ closed T) (z : a ∈ charge T 0) : ∃ p q p' q', Computes p q (h.pull a) ∧ Computes p' q' a ∧
    ∀ v, p.sum v = p'.sum (fun D => v (0, D.2 ∘ F)) ∧ q.sum v = q'.sum fun D => v (0, D.2 ∘ F) := by
  obtain ⟨N, ⟨l, H⟩, l', H'⟩ := (((eventually_gt_atTop (Module.finrank ℂ (Ext (AmbientAffineSpace S)))).and (IsVolume.eventually_rate S.locus)).and
    ((eventually_gt_atTop (Module.finrank ℂ (Ext (AmbientAffineSpace T)))).and (IsVolume.eventually_rate T.locus))).exists
  obtain ⟨n, c, g, e⟩ := Submodule.mem_span_set'.1 <| mem_span (Q := fun u => (0, u) ∈ T.locus.ball (2 * N + 1)⁻¹ ∧ (0, u ∘ F) ∈ S.locus.ball (2 * N + 1)⁻¹)
    (fun u s => .and s.narrow (s.pull h).narrow) (b.imp fun _ => .imp_left And.left) z
  choose f u k eq using fun k => (g k).2
  simp only [← eq] at e
  have real (c : Fin n → ℝ) (b : ∑ j, (c j : ℂ) • gen (f j) (u j) ∈ closed T) : ∃ (p : S.locus.Probe) (p' : T.locus.Probe), (∀ v, p.sum v = p'.sum fun D => v (0, D.2 ∘ F)) ∧
      (∀ {v ρ} (m : S.locus.IsVolume v ρ), ∑ j, c j * current m (h.pull (gen (f j) (u j))) = p.sum v) ∧ ∀ {v ρ} (m : T.locus.IsVolume v ρ), ∑ j, c j * current m (gen (f j) (u j)) = p'.sum v := by
    have nice j (i : ℕ) := (k j).2.1.add ((k j).1.rat i)
    refine ⟨⟨fun p : Fin n × range (N + 1) => c p.1 * rate N p.2, fun p => u p.1 ∘ F + (p.2 : ℚ) • f p.1 ∘ F, fun p => ((nice ..).pull h).locus, fun p => ray_mem (k _).2.2.2.2 (k _).2.2.1.2 p.2.2,
        by simpa using cancels_gen (c := (c ·)) l (k · |>.1.pull h) (k · |>.2.1.pull h) (by simpa only [map_sum, map_smul, pull_gen h an (k _).2.1] using h.pull_closed b)⟩,
      ⟨fun p : Fin n × range (N + 1) => c p.1 * rate N p.2, _, fun p => (nice p.1 p.2).locus, fun p => ray_mem (k _).2.2.2.1 (k _).2.2.1.1 p.2.2,
        by simpa using cancels_gen l' (k · |>.1) (k · |>.2.1) b⟩, fun _ => rfl, fun m => ?_, fun m => ?_⟩ <;>
      rw [Probe.sum, Fintype.sum_prod_type, Complex.ofReal_sum] <;> refine sum_congr rfl fun j _ => ?_
    · have b : (0, u j ∘ F) ∈ S.locus.ball 1 := by simpa using ray_mem (j := 0) (k j).2.2.2.2 (k j).2.2.1.2
      rw [pull_gen h an (k _).2.1, current_gen m ((k j).1.pull h) ((k j).2.1.pull h) b,
        tendsto_nhds_unique (m.tendsto (ball_inner b) ((k j).1.pull h).locus) (by simpa using H m _ (ball_inner b) _ (k j).2.2.1.2 1), ← sum_coe_sort]
      simp [mul_sum, mul_assoc, mul_comm (rate _ _ : ℂ)]
    · have b : (0, u j) ∈ T.locus.ball 1 := by simpa using ray_mem (j := 0) (k j).2.2.2.1 (k j).2.2.1.1
      rw [current_gen m (k j).1 (k j).2.1 b, tendsto_nhds_unique (m.tendsto (ball_inner b) (k j).1.locus) (by simpa using H' m _ (ball_inner b) _ (k j).2.2.1.1 1), ← sum_coe_sort]
      simp [mul_sum, mul_assoc, mul_comm (rate _ _ : ℂ)]
  have real (t : ℂ) := real (fun j => (t * c j).re) <| by
    convert Subalgebra.smul_mem _ (add_mem (Subalgebra.smul_mem _ b t) (bar_closed (Subalgebra.smul_mem _ b t))) 2⁻¹
    simp only [← e, Complex.re_eq_add_conj, smul_sum, map_sum, map_smulₛₗ, bar_gen (k _).2.1, ← sum_add_distrib, map_mul]; congr! 1; module
  obtain ⟨⟨p, p', x, y, z⟩, q, q', x', y', z'⟩ := real 1, real (-.I)
  refine ⟨p, q, p', q', fun m => ?_, fun m => ?_, fun v => ⟨x v, x' v⟩⟩ <;> [rw [← y m, ← y' m]; rw [← z m, ← z' m]] <;>
    simp [← e, mul_sum, ← sum_add_distrib, ← mul_assoc, ← add_mul, mul_comm Complex.I (Complex.ofReal _)]

end Arakelov.Current
