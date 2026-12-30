import Gln.GaussianModel.Cohomology.State.Restriction.Syzygy
import Gln.GaussianModel.Cohomology.Window.Ray.Defs

noncomputable section
namespace GaussianCohomology.State.Restrict
open RamanujanBound Angles Window Function Module Finset PowerSeries
variable {k R B : Type} [Field k] [Ring R] [Algebra k R] [Ring B] [Algebra k B] {r : ℕ} {T : Variety k} {c : Chart T B} [Fintype c.idx] {s L : ℤ}

variable (r c) in
structure Over where
  deg : c.idx → ℕ
  poly {i j} : c.Arrow i j → Poly k r
  mem {i j} (a : c.Arrow i j) : poly a ∈ forms k r (deg j - deg i)
  complete : CompleteOrthogonalIdempotents c.e
  span (H : Submodule k B) : (∀ i j (a : c.Arrow i j), c.e i * c.op a ∈ H) → ∀ b, b ∈ H

variable {Y Z : WindowAlgebraModule k R (Poly k r)} {o : Over r c} {C : Complexes k r}

variable (o C) in
structure Cuts (s : ℤ) (g : Grading Z) (V : WindowAlgebraModule k R B) (f : c.idx → Z →ₗ[R] V) : Prop where
  ker {i z} : z ∈ g.deg (s + o.deg i + C.F.twist C.b) → (f i z = 0 ↔ g.Bounds C.F (s + o.deg i) fun _ : C.F.ι 0 => z)
  range (i) : (g.deg (s + o.deg i + C.F.twist C.b)).map (f i) = (V.act (c.e i)).range
  act {i j z} (a : c.Arrow i j) : z ∈ g.deg (s + o.deg i + C.F.twist C.b) → V.act (c.op a) (f i z) = f j (Z.act (o.poly a) z)

namespace Cuts
variable {g : Grading Z} {g' : Grading Y} {V V' : WindowAlgebraModule k R B} {f : c.idx → Z →ₗ[R] V} {f' : c.idx → Y →ₗ[R] V'}

open Classical in
theorem act_e (h : Cuts o C s g V f) {i z} (m : z ∈ g.deg (s + o.deg i + C.F.twist C.b)) (j) : V.act (c.e j) (f i z) = if i = j then f i z else 0 := by
  obtain ⟨v, e⟩ := (h.range i).le ⟨z, m, rfl⟩
  rw [← e, ← V.act_mul, o.complete.mul_eq]; split_ifs <;> simp

@[elab_as_elim] theorem induction (h : Cuts o C s g V f) {P : V → Prop} (v) (part : ∀ i, ∀ z ∈ g.deg (s + o.deg i + C.F.twist C.b), P (f i z)) (zero : P 0)
    (add : ∀ u v, P u → P v → P (u + v)) : P v := by
  rw [← V.act_one v, ← o.complete.complete, map_sum, LinearMap.sum_apply]
  exact sum_induction _ P add zero fun i _ => let ⟨z, m, e⟩ := (h.range i).ge ⟨v, rfl⟩; e ▸ part i z m

variable [Norm R] [Neumann R] {π : Y →ₗ[R] Z}

theorem exists_hom [Projective R V'] (h' : Cuts o C s g' V' f') (h : Cuts o C s g V f) (p : g'.Covers g π L) (l : ∀ i, s + o.deg i + C.D ≤ L) :
    ∃ φ, V'.IsHom V φ ∧ ∀ i, ∀ z ∈ g'.deg (s + o.deg i + C.F.twist C.b), φ (f' i z) = f i (π z) := by
  choose σ e using fun i => exists_quasi (f' i ∘ₗ (g'.deg (s + o.deg i + C.F.twist C.b)).subtype)
  obtain ⟨φ, e⟩ : ∃ φ : V' →ₗ[R] V, ∀ i, ∀ z ∈ g'.deg (s + o.deg i + C.F.twist C.b), φ (f' i z) = f i (π z) := by
    refine ⟨∑ i, f i ∘ₗ π ∘ₗ Submodule.subtype _ ∘ₗ σ i ∘ₗ V'.act (c.e i), fun i z m => ?_⟩
    rw [LinearMap.sum_apply, Fintype.sum_eq_single i fun j n => by simp [h'.act_e m, n.symm]]
    have d := sub_mem (σ i (f' i z)).2 m
    have map {n} (a : C.F.ι n) := p.map (t := s + o.deg i + C.F.twist a) (by have := l i; have := C.F.twist_le a; omega)
    obtain ⟨w, a, b⟩ := (h'.ker d).1 (by rw [map_sub]; exact sub_eq_zero.2 (e i ⟨z, m⟩))
    simpa [h'.act_e m, sub_eq_zero] using (h.ker ((map _).le ⟨_, d, rfl⟩)).2 ⟨fun a => π (w a), fun j => (map j).le ⟨_, a j, rfl⟩, by ext; rw [← p.hom.mat, b]⟩
  refine ⟨φ, fun b v => h'.induction v (fun i z m => ?_) (by simp) fun _ _ a b => by simp [a, b], e⟩
  refine o.span (LinearMap.eqLocus (φ.restrictScalars k ∘ₗ LinearMap.applyₗ' k (f' i z) ∘ₗ V'.act) (LinearMap.applyₗ' k (φ (f' i z)) ∘ₗ V.act)) (fun j _ a => ?_) b
  have m' := (p.map (by have := l i; have := C.F.twist_le C.b; omega)).le ⟨z, m, rfl⟩
  change φ (V'.act _ _) = V.act _ _
  rw [V.act_mul, V'.act_mul, e i z m, h'.act_e m, h.act_e m']
  split_ifs with q
  · subst q; rw [h'.act a m, h.act a m', e _ _ (g'.act_mem (o.mem a) m (by ring)), p.hom]
  · simp

theorem exists_short [Projective R Z] [Projective R V] [Projective R V'] [Module.Finite R V'] (h' : Cuts o C s g' V' f') (h : Cuts o C s g V f) (p : g'.Covers g π L)
    (l : ∀ i, s + o.deg i + C.D ≤ L) (tor : ∀ i, g.Exact C.F 0 (s + o.deg i)) :
    ∃ (U : WindowAlgebraModule k R B) (u φ f : _), Module.Finite R U ∧ Projective R U ∧ U.Short V' V u φ ∧ Cuts o C s (g'.ker p.hom) U f := by
  obtain ⟨φ, hom, e⟩ := h'.exists_hom h p l
  obtain ⟨σ, q⟩ := exists_retraction φ.ker
  have val {i z} (m : z ∈ (g'.ker p.hom).deg (s + o.deg i + C.F.twist C.b)) : (σ (f' i z)).1 = f' i z :=
    congrArg Subtype.val (q ⟨_, by simp [e i z m.1, show π z = 0 from m.2]⟩)
  have map (i) := p.map (t := s + o.deg i + C.F.twist C.b) (by have := l i; have := C.F.twist_le C.b; omega)
  refine ⟨V'.sub _ hom.ker, φ.ker.subtype, φ, fun i => σ ∘ₗ f' i, inferInstance, inferInstance,
    ⟨fun _ _ => rfl, hom, Subtype.val_injective, φ.exact_subtype_ker_map, fun v => ?_⟩, fun {i z} m => ?_, fun i => le_antisymm ?_ ?_, fun a m => Subtype.ext ?_⟩
  · exact h.induction (P := (· ∈ φ.range)) v (fun i z m => let ⟨y, m, b⟩ := (map i).ge m; ⟨_, b ▸ e i y m⟩) (zero_mem _) fun _ _ => add_mem
  · rw [LinearMap.comp_apply, ← Submodule.coe_eq_zero, val m, h'.ker m.1]
    exact ⟨fun b => p.bounds (l i) b (fun _ => m.2) (tor i), fun ⟨w, a, b⟩ => ⟨w, fun j => (a j).1, b⟩⟩
  · rintro _ ⟨z, m, rfl⟩
    exact ⟨σ (f' i z), Subtype.ext (by simp [val m, h'.act_e m.1])⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨z, m, b⟩ := (h'.range i).ge ⟨v.1, rfl⟩
    obtain ⟨w, a', d⟩ := (h.ker ((map i).le ⟨z, m, rfl⟩)).1 (by rw [← e i z m, b]; exact hom.ker _ _ v.2)
    obtain ⟨y, a, rfl⟩ := p.lift (l i) a'
    have m : z - Y.mat (C.F.d 0) y C.b ∈ (g'.ker p.hom).deg _ := ⟨sub_mem m (a.mat C.b), by simp [p.hom.mat, d]⟩
    refine ⟨_, m, Subtype.ext ((val m).trans ?_)⟩
    rw [map_sub, (h'.ker (a.mat C.b)).2 ⟨y, a, funext fun j => by rw [C.one j]⟩, sub_zero, b]; rfl
  · exact ((congrArg _ (val m)).trans (h'.act a m.1)).trans (val (Grading.act_mem _ (o.mem a) m (by ring))).symm

theorem value {E : Type*} [AddCommGroup E] [Module ℝ E] (d : Test B) (μ : WindowAlgebraModule k R B → E) (γ : ℕ → E) {M : ℕ} (top : M ≤ L) (l : ∀ i, s + o.deg i + C.D ≤ L)
    (add : ∀ (U V W : WindowAlgebraModule k R B) [Module.Finite R U] [Module.Finite R V] [Projective R V] u v, U.Short V W u v → d.Regular U → d.Regular V → μ V = μ U + μ W)
    (free : ∀ m < M, ∀ (U : Type) [AddCommGroup U] [Module R U] [Module k U] [IsScalarTower k R U] [Module.Finite R U] [Projective R U],
      ∃ (V : WindowAlgebraModule k R B) (f : _), Module.Finite R V ∧ Projective R V ∧ Cuts o C s (freeDeg k R r U m) V f ∧ d.Regular V ∧ μ V = rdim R U • γ m)
    {m N : ℕ} [Projective R Z] [Module.Finite R V] [Projective R V] (nice : g.Nice C s L m N) (le : m + N ≤ M) (h : Cuts o C s g V f) {w : ℝ⟦X⟧}
    (e : ∀ t < M, (w * (invOneSubPow ℝ (r + 1)).1).coeff t = rdim R (g.deg t)) : d.Regular V ∧ μ V = ∑ j ∈ Finset.range M, w.coeff j • γ j := by
  induction N generalizing Z V m w with
  | zero =>
    have z (v : V) : v = 0 := h.induction v (fun i => by simp [nice.eq_bot (t := s + o.deg i + C.F.twist C.b) (by have := l i; have := C.F.twist_le C.b; omega)]) rfl (by simp +contextual)
    have := subsingleton_of_forall_eq 0 z
    have reg : d.Regular V := fun _ _ => ⟨0, Subsingleton.elim ..⟩
    have : X ^ M ∣ w := (Units.dvd_mul_right (u := invOneSubPow ℝ (r + 1))).1 (X_pow_dvd_iff.2 fun t a => (e t a).trans (by rw [nice.eq_bot (by omega)]; exact realDim_of_subsingleton))
    rw [sum_eq_zero fun j a => by rw [X_pow_dvd_iff.1 this j (mem_range.1 a), zero_smul]]
    exact ⟨reg, left_eq_add.1 (add V V V .id .id ⟨fun _ _ => rfl, fun _ _ => rfl, injective_id, fun v => by simpa using (z v).symm, surjective_id⟩ reg reg)⟩
  | succ N ih =>
    obtain ⟨V', f', _, _, h', reg, val⟩ := free m (by omega) (g.deg m)
    obtain ⟨U, u, φ, _, _, _, short, cuts⟩ := h'.exists_short h nice.covers l fun i => nice.flat _ _ (l i) (by omega)
    obtain ⟨a, b⟩ := ih (m := m + 1) nice.ker (by omega) cuts (w := rdim R (g.deg m) • X ^ m - w) fun t a => by
      rw [sub_mul, map_sub, e t a, smul_mul_assoc, map_smul, smul_eq_mul, ← rdim_freeDeg_eq_mul_coeff (k := k), ← nice.covers.map (t := t) (by omega)]
      have := (freeDeg k R r (g.deg m) m).finite t
      exact (eq_sub_of_add_eq (realModuleDim_inf_ker_add_map ..)).symm
    refine ⟨short.regular₃ a reg, ?_⟩
    rw [eq_sub_of_add_eq' (add _ _ _ _ _ short a reg).symm, val, b]
    simp [sub_smul, coeff_X_pow, show m < M by omega]

end Cuts
end GaussianCohomology.State.Restrict
