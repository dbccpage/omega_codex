import Gln.GaussianModel.Arakelov.IntegralModels.MorphismFormula
import Gln.GaussianModel.Arakelov.IntegralModels.MultihomogeneousForms
import Gln.GaussianModel.Varieties.WeilCohomology.MapsDefinedByForms
import Gln.GaussianModel.Varieties.PointCounts.IntegralModel
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

noncomputable section
namespace Arakelov.Flag
open MvPolynomial Finset GaussianVarieties GaussianVarieties.Weil Module
variable {σ τ K : Type} [Field K] [Algebra ℤ K]

def ev (Φ : τ → MvPolynomial σ ℤ) (x : σ → K) (j : τ) : K := aeval x (Φ j)

variable (K) in
def cone (S : Set (MvPolynomial σ ℤ)) : Set (σ → K) := {x | ∀ f ∈ S, aeval x f = 0}

theorem aeval_ev (Φ : τ → MvPolynomial σ ℤ) (x : σ → K) (f : MvPolynomial τ ℤ) : aeval x (aeval Φ f) = aeval (ev Φ x) f := comp_aeval_apply ..

structure Retract (S : Set (MvPolynomial σ ℤ)) (T : Set (MvPolynomial τ ℤ)) (m : ℕ) (Φ : τ → MvPolynomial σ ℤ) (Ψ : σ → MvPolynomial τ ℤ) : Prop where
  pos : 0 < m
  homogeneous (j) : (Φ j).IsHomogeneous m
  maps : ∀ x ∈ cone Qbar S, x ≠ 0 → ev Φ x ∈ cone Qbar T ∧ ∃ t : Qbar, ev Ψ (ev Φ x) = t • x

variable [Fintype σ] [Fintype τ] {S : Set (MvPolynomial σ ℤ)} {T : Set (MvPolynomial τ ℤ)} {m n : ℕ} {Φ : τ → MvPolynomial σ ℤ} {Ψ : σ → MvPolynomial τ ℤ}
  {v : σ → Qbar} {g : MvPolynomial σ Qbar} {t : Qbar}

local notation "↟" => MvPolynomial.map (algebraMap ℤ Qbar)

def grad (v : σ → Qbar) : MvPolynomial σ Qbar →ₗ[Qbar] σ → Qbar := .pi fun j => (aeval v).toLinearMap ∘ₗ (pderiv j).toLinearMap

theorem grad_apply (j) : grad v g j = eval v (pderiv j g) := rfl

@[simp] theorem grad_mul (f g) : grad v (f * g) = eval v f • grad v g + eval v g • grad v f := by ext; simp [grad_apply]

@[simp] theorem grad_C : grad v (C t) = 0 := by ext; simp [grad_apply]

@[simp] theorem grad_X [DecidableEq σ] (j) : grad v (X j) = Pi.single j 1 := by ext; simp [grad_apply, Pi.single_apply, eq_comm]

theorem eval_aeval (y : τ → MvPolynomial σ Qbar) (f : MvPolynomial τ Qbar) : eval v (aeval y f) = eval (eval v <| y ·) f := comp_aeval_apply y (aeval v) f

theorem grad_aeval (y : τ → MvPolynomial σ Qbar) (f) : grad v (aeval y f) = ∑ j, grad (eval v <| y ·) f j • grad v (y j) := by
  ext; simp only [grad_apply, derivation_aeval, map_sum, map_mul, eval_aeval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem grad_scale (h : g.IsHomogeneous n) : grad (t • v) g = t ^ (n - 1) • grad v g := funext fun j => by
  simpa only [aeval_eq_eval] using! aeval_smul (h.pderiv (i := j)) t v

def equations (S : Set (MvPolynomial σ ℤ)) := {f : MvPolynomial σ ℤ | (∃ n, f.IsHomogeneous n) ∧ ∀ x ∈ cone Qbar S, aeval x f = 0}

def ideal (S : Set (MvPolynomial σ ℤ)) := Ideal.span (↟ '' equations S)

def conormal (S : Set (MvPolynomial σ ℤ)) (v : σ → Qbar) := Submodule.span Qbar (.range fun f : equations S => grad v (↟ f))

def Smooth (S : Set (MvPolynomial σ ℤ)) (v : σ → Qbar) : Prop := ∀ n, ∀ g ∈ ideal S, g.IsHomogeneous n → grad v g = 0 → g ∈ RingHom.ker (eval v) * ideal S

theorem eval_int (f : MvPolynomial σ ℤ) : eval v (↟ f) = aeval v f := eval_map ..

theorem eval_ideal (h : v ∈ cone Qbar S) (m : g ∈ ideal S) : eval v g = 0 :=
  Ideal.span_le (I := RingHom.ker (eval v)) |>.2 (Set.forall_mem_image.2 fun f k => (eval_int f).trans (k.2 v h)) m

theorem grad_mem (h : v ∈ cone Qbar S) (m : g ∈ ideal S) : grad v g ∈ conormal S v := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨f, m, rfl⟩ := m; exact Submodule.subset_span ⟨⟨f, m⟩, rfl⟩
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul _ _ m a => simp [eval_ideal h m, Submodule.smul_mem, a]

theorem mem_ideal (h : v ∈ cone Qbar S) (z : v ≠ 0) {f : MvPolynomial σ ℤ} (d : f.IsHomogeneous n) (e : ∀ x ∈ cone Qbar S, x ≠ 0 → aeval x f = 0) : ↟ f ∈ ideal S :=
  Ideal.subset_span ⟨f, ⟨⟨n, d⟩, fun x m => (ne_or_eq x 0).elim (e x m) fun k => by simpa [k, e v h z] using aeval_smul d 0 v⟩, rfl⟩

theorem conormal_le : conormal S (t • v) ≤ conormal S v := Submodule.span_le.2 <| Set.range_subset_iff.2 fun f =>
  grad_scale (f.2.1.choose_spec.map _) ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩)

namespace Retract
variable (r : Retract S T m Φ Ψ) (s : Retract T S n Ψ Φ) (h : v ∈ cone Qbar S) (z : v ≠ 0)
include r h z

theorem ideal_le : (ideal T).map (aeval (R := Qbar) (↟ <| Φ ·)) ≤ ideal S := Ideal.map_le_iff_le_comap.2 <| Ideal.span_le.2 <| Set.forall_mem_image.2 fun f ⟨⟨_, d⟩, e⟩ =>
  Set.mem_of_eq_of_mem (s := (ideal S : Set _)) (map_bind₁ (algebraMap ℤ Qbar) Φ f).symm (mem_ideal h z (d.aeval Φ r.homogeneous) fun x m n => (aeval_ev ..).trans (e _ (r.maps x m n).1))

include s

theorem minor (j l) : X l * aeval (↟ <| Φ ·) (↟ (Ψ j)) - aeval (↟ <| Φ ·) (↟ (Ψ l)) * X j ∈ ideal S := by
  have d (j l) := (isHomogeneous_X ℤ l).mul ((s.homogeneous j).aeval Φ r.homogeneous)
  simpa [map_bind₁, mul_comm] using mem_ideal h z ((d j l).sub (d l j)) fun x m n => by
    obtain ⟨t, e⟩ := (r.maps x m n).2
    simp only [map_sub, map_mul, aeval_X, aeval_ev, show ∀ j, aeval (ev Φ x) (Ψ j) = t * x j from congrFun e]; ring

variable (e : ev Ψ (ev Φ v) = t • v) (u : t ≠ 0)
include e u

theorem ne_zero : ev Φ v ≠ 0 := fun k => smul_ne_zero u z <| e ▸ k ▸ funext fun j => by simpa [ev, s.pos.ne'] using aeval_smul (s.homogeneous j) (0 : Qbar) 0

theorem smooth (k : Smooth T (ev Φ v)) : Smooth S v := fun a g i d p => by
  classical
  obtain ⟨l, q⟩ := Function.ne_iff.1 z
  let Θ (j) := aeval (↟ <| Φ ·) (↟ (Ψ j))
  have val (j) : eval v (Θ j) = t * v j := by simp only [Θ, eval_aeval, eval_int]; exact congrFun e j
  have A : aeval Θ g ∈ RingHom.ker (eval v) * ideal S := by
    rw [← comp_aeval_apply]
    refine ((Ideal.map_mul ..).trans_le (Ideal.mul_mono (Ideal.map_le_iff_le_comap.2 fun f m => ?_) (r.ideal_le h z))) (Ideal.mem_map_of_mem _
      (k _ _ (s.ideal_le (r.maps v h z).1 (r.ne_zero s h z e u) (Ideal.mem_map_of_mem _ i)) (d.aeval _ fun j => (s.homogeneous j).map _) ?_))
    · simpa only [Ideal.mem_comap, RingHom.mem_ker, eval_aeval, eval_int] using! m
    simp only [grad_aeval, eval_int, show (fun j => aeval (ev Φ v) (Ψ j)) = _ from e, grad_scale d, p]; simp
  have taylor {y y' : σ → MvPolynomial σ Qbar} (m : ∀ j, y j - y' j ∈ ideal S) (g) :
      aeval y g - aeval y' g - ∑ j, grad (eval v <| y' ·) g j • (y j - y' j) ∈ RingHom.ker (eval v) * ideal S := by
    induction g using MvPolynomial.induction_on with
    | C => simp
    | add _ _ a b => convert add_mem a b; simp only [map_add, Pi.add_apply, add_smul, sum_add_distrib]; ring
    | mul_X g j a =>
      have c (f : MvPolynomial σ Qbar) : f - C (eval v f) ∈ RingHom.ker (eval v) := by simp
      convert add_mem (add_mem (Ideal.mul_mem_left _ (y j) a) (Ideal.mul_mem_mul (c (aeval y' g)) (m j)))
        (Ideal.mul_mem_mul (c (y j)) (sum_mem (t := univ) fun l _ => Submodule.smul_of_tower_mem _ (grad (eval v <| y' ·) g l) (m l)))
      simp only [grad_mul, grad_X, Pi.add_apply, add_smul, sum_add_distrib, Pi.smul_apply, smul_assoc, ← smul_sum, eval_aeval, sub_eq_zero.1 (map_sub (eval v) .. ▸ eval_ideal h (m j))]
      simp [Pi.single_apply, smul_eq_C_mul, -aeval_eq_bind₁]; ring
  have B := taylor (y := (X l * Θ ·)) (y' := (Θ l * X ·)) (r.minor s h z · l) g
  simp only [aeval_smul d, map_mul, eval_X, show grad (fun j => eval v (Θ l) * v j) g = _ from grad_scale d, p, smul_zero, Pi.zero_apply, zero_smul, sum_const_zero, sub_zero,
    aeval_X_left_apply] at B
  refine ((RingHom.ker (eval v) * ideal S).restrictScalars Qbar).smul_mem_iff (pow_ne_zero a (mul_ne_zero u q)) |>.1 (Set.mem_of_eq_of_mem ?_
    (sub_mem (sub_mem (Ideal.mul_mem_left _ (X l ^ a) A) B) (Ideal.mul_mem_mul (r := Θ l ^ a - C ((t * v l) ^ a)) (by simp [val]) i)))
  rw [smul_eq_C_mul]; ring

theorem finrank_le : finrank Qbar (_ ⧸ conormal S v) ≤ finrank Qbar (_ ⧸ conormal T (ev Φ v)) := by
  classical
  let D := Fintype.linearCombination Qbar fun j => grad v (↟ (Φ j))
  have chain (f) : grad v (aeval (↟ <| Φ ·) f) = D (grad (ev Φ v) f) := by simp only [grad_aeval, eval_int]; rfl
  have le : conormal T (ev Φ v) ≤ (conormal S v).comap D := Submodule.span_le.2 <| Set.range_subset_iff.2 fun f =>
    (chain _ ▸ grad_mem h (r.ideal_le h z (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨f, f.2, rfl⟩))) :)
  refine LinearMap.finrank_le_finrank_of_surjective (f := Submodule.mapQ _ _ D le) (LinearMap.range_eq_top.1 ?_)
  rw [Submodule.range_mapQ, Submodule.map_mkQ_eq_top]
  obtain ⟨l, p⟩ := Function.ne_iff.1 z
  obtain ⟨i, q⟩ := Function.ne_iff.1 (r.ne_zero s h z e u)
  have a (j) : v j • Pi.single l 1 - v l • Pi.single j 1 ∈ conormal S v ⊔ D.range := by
    refine (Submodule.smul_mem_iff _ u).1 (Set.mem_of_eq_of_mem ?_ (Submodule.add_mem_sup (grad_mem h (r.minor s h z j l))
      (D.mem_range_self (v j • grad (ev Φ v) (↟ (Ψ l)) - v l • grad (ev Φ v) (↟ (Ψ j))))))
    simp only [map_sub, grad_mul, chain, eval_aeval, eval_int, eval_X, grad_X, map_smul, show ∀ j, aeval (fun i => aeval v (Φ i)) (Ψ j) = t * v j from congrFun e]; module
  have b (w : σ → Qbar) : (∑ j, w j * v j) • Pi.single l 1 - v l • w ∈ conormal S v ⊔ D.range := by
    convert sum_mem (t := univ) fun j _ => Submodule.smul_mem _ (w j) (a j)
    ext; simp [Pi.single_apply, mul_sub, mul_comm]
  have euler : ∑ j, grad v (↟ (Φ i)) j * v j = m * ev Φ v i := by
    simpa [grad_apply, mul_comm, ev, ← eval_int] using congrArg (eval v) ((r.homogeneous i).map (algebraMap ℤ Qbar)).sum_X_mul_pderiv
  have := (Submodule.sub_mem_iff_left _ (Submodule.mem_sup_right (T := D.range) ⟨Pi.single i (v l), by simp [D]⟩)).1 (b (grad v (↟ (Φ i))))
  rw [euler, Submodule.smul_mem_iff _ (mul_ne_zero (mod_cast r.pos.ne') q)] at this
  exact top_unique fun w _ => (Submodule.smul_mem_iff _ p).1 ((Submodule.sub_mem_iff_right _ (Submodule.smul_mem _ _ this)).1 (b w))

end Retract

theorem mem_of_cone {Y : Factor} (V : RamanujanBound.Variety Qbar) [e : Embedded V Y.blocks] {f} (h : f ∈ equations Y.eqs) : aeval (e.system ()).val f = 0 := by
  obtain ⟨⟨_, d⟩, z⟩ := h
  refine eq_of_coords (aeval_map_algebraMap Qbar (e.system ()).val f ▸ Weil.aeval_mem (e.system ()).mem (d.map _)) (zero_mem _) fun v => ?_
  rw [Weil.map_aeval_int v.eval, map_zero]
  exact z _ fun p m => by rw [← Weil.map_aeval_int v.eval, e.aeval_system () p m, map_zero]

theorem ideal_le (Y : Factor) : ideal Y.eqs ≤ .span (↟ '' Y.eqs) := Ideal.span_le.2 <| Set.forall_mem_image.2 fun f h => by
  let φ := rename (R := Qbar) (τ := Y.Var) fun s : Y.blocks.Var => s.2
  have q (f : MvPolynomial Y.Var ℤ) : φ (aeval (fun j => (X ⟨(), j⟩ : Y.blocks.Poly Qbar)) f) = ↟ f := by
    induction f using MvPolynomial.induction_on <;> simp_all [φ]
  have : Y.blocks.ideal Qbar ≤ (Ideal.span (↟ '' Y.eqs)).comap φ :=
    Ideal.span_le.2 (Set.iUnion_subset fun _ => Set.forall_mem_image.2 fun f m => Ideal.subset_span ⟨f, m, (q f).symm⟩)
  rw [← q]
  exact this ((Y.blocks.embedded Qbar).reduce_eq_zero.1 (by rw [Weil.map_aeval_int]; exact mem_of_cone _ h))

theorem grad_rat (f : MvPolynomial σ ℤ) (j) : aeval v (pderiv j (map (Int.castRingHom ℚ) f)) = grad v (↟ f) j := by
  simp only [grad_apply, pderiv_map, eval_int, aeval_rat]

theorem map_rat (f : MvPolynomial σ ℤ) : map (algebraMap ℚ Qbar) (map (Int.castRingHom ℚ) f) = ↟ f := by rw [MvPolynomial.map_map]; congr 2

theorem smooth_factor (Y : Factor) {v} (h : v ∈ cone Qbar Y.eqs) (z : v ≠ 0) : Smooth Y.eqs v ∧ finrank Qbar (_ ⧸ conormal Y.eqs v) = Y.d + 1 := by
  obtain ⟨F, m, l, gen⟩ := Y.smooth.jacobian v z (Set.forall_mem_image.2 fun f m => (aeval_rat ..).trans (h f m))
  choose f m e using m
  obtain rfl := funext e
  simp only [grad_rat] at l
  have mem (i) : ↟ (f i) ∈ ideal Y.eqs := Ideal.subset_span ⟨_, ⟨Y.homogeneous (m i), fun _ k => k _ (m i)⟩, rfl⟩
  have key {g} (k : g ∈ ideal Y.eqs) : ∃ (c : _ → Qbar), g - ∑ i, c i • ↟ (f i) ∈ RingHom.ker (eval v) * ideal Y.eqs := by
    have red (a) {g} (k : g ∈ ideal Y.eqs) : a * g - eval v a • g ∈ RingHom.ker (eval v) * ideal Y.eqs := by
      rw [smul_eq_C_mul, ← sub_mul]; exact Ideal.mul_mem_mul (by simp) k
    have le : Ideal.span (↟ '' Y.eqs) ≤ ideal Y.eqs := Ideal.span_mono (Set.image_mono fun f m => ⟨Y.homogeneous m, fun _ k => k f m⟩)
    replace k := ideal_le Y k
    induction k using Submodule.span_induction with
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ a b => exact ⟨a.choose + b.choose, by simpa [add_smul, sum_add_distrib, sub_add_sub_comm] using add_mem a.choose_spec b.choose_spec⟩
    | smul a _ k b => exact ⟨eval v a • b.choose, by simpa [smul_sub, mul_smul, smul_sum] using add_mem (red a (le k)) (Submodule.smul_of_tower_mem _ (eval v a) b.choose_spec)⟩
    | mem _ k =>
      obtain ⟨g, i, rfl⟩ := id k
      obtain ⟨u, n, s⟩ := gen _ ⟨g, i, rfl⟩
      obtain ⟨a, s⟩ := Ideal.mem_span_range_iff_exists_fun.1 s
      replace s := congrArg (map (algebraMap ℚ Qbar)) s
      simp only [map_sum, map_mul, map_rat] at s
      refine ⟨fun i => (aeval v u)⁻¹ * aeval v (a i), Set.mem_of_eq_of_mem ?_ (Submodule.smul_of_tower_mem _ (aeval v u)⁻¹
        (sub_mem (sum_mem (t := univ) fun i _ => red (map (algebraMap ..) (a i)) (mem i)) (red (map (algebraMap ..) u) (le (Ideal.subset_span k)))))⟩
      simp only [sum_sub_distrib, s, sub_sub_sub_cancel_left, eval_map, ← aeval_def, smul_sub, inv_smul_smul₀ n, mul_smul, smul_sum]
  have zero {g} (k : g ∈ RingHom.ker (eval v) * ideal Y.eqs) : grad v g = 0 :=
    Submodule.mul_induction_on k (fun _ (a : _ = _) _ b => by simp [a, eval_ideal h b]) (by simp +contextual)
  refine ⟨fun _ g k _ e => ?_, ?_⟩
  · obtain ⟨c, k⟩ := key k
    simpa [Fintype.linearIndependent_iff.1 l c (by simpa [e] using zero k)] using k
  have : conormal Y.eqs v = .span Qbar (.range fun i => grad v (↟ (f i))) := by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => grad_mem h (mem i)))
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ((key (Ideal.subset_span ⟨g, g.2, rfl⟩)).imp fun c k => .symm (by simpa [sub_eq_zero] using zero k))
  rw [Submodule.finrank_quotient, this, finrank_span_eq_card l]; simp; omega

theorem smoothEquations {c} (hom : ∀ f ∈ S, ∃ n, f.IsHomogeneous n) (h : ∀ v ∈ cone Qbar S, v ≠ 0 → Smooth S v ∧ finrank Qbar (conormal S v) = c) :
    GaussianCohomology.Weil.SmoothEquations (map (Int.castRingHom ℚ) '' equations S) c := by
  refine ⟨Set.forall_mem_image.2 fun _ m => m.1.imp fun _ => (·.map _), fun v z e => ?_⟩
  have m : v ∈ cone Qbar S := fun f m => (aeval_rat ..).symm.trans (e _ ⟨f, ⟨hom f m, fun _ k => k f m⟩, rfl⟩)
  obtain ⟨s, rfl⟩ := h v m z
  obtain ⟨l, n⟩ := Function.ne_iff.1 z
  obtain ⟨w, k, span, free⟩ := Submodule.exists_fun_fin_finrank_span_eq Qbar (.range fun f : equations S => grad v (↟ f))
  choose f k using k
  obtain rfl := funext k
  choose d p using fun i => (f i).2.1
  refine ⟨fun i => map (Int.castRingHom ℚ) (f i), fun i => ⟨_, (f i).2, rfl⟩, by simpa only [grad_rat], Set.forall_mem_image.2 fun g k => ?_⟩
  obtain ⟨u, one, le⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := RingHom.ker (eval v)) (N := Ideal.span (.range fun i => ↟ (f i).1))
    (IsNoetherian.noetherian (ideal S)) le_rfl <| Ideal.span_le.2 <| Set.forall_mem_image.2 fun g k => by
      obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (span.ge (Submodule.subset_span ⟨⟨g, k⟩, rfl⟩))
      obtain ⟨b, q⟩ := k.1
      obtain ⟨N, lb, ld⟩ := ((Filter.eventually_ge_atTop b).and (Filter.eventually_all.2 fun i => Filter.eventually_ge_atTop (d i))).exists
      let x := C (v l)⁻¹ * X l
      have val : eval v x = 1 := by simpa [x] using inv_mul_cancel₀ n
      have deg {f : MvPolynomial σ ℤ} {b} (h : f.IsHomogeneous b) (l : b ≤ N) : x ^ (N - b) * ↟ f ∈ homogeneousSubmodule σ Qbar N := by
        simpa [l] using ((isHomogeneous_C_mul_X ..).pow (N - b) : (x ^ _).IsHomogeneous _).mul (h.map (algebraMap ℤ Qbar))
      have mem (f : equations S) : ↟ f.1 ∈ ideal S := Ideal.subset_span ⟨f, f.2, rfl⟩
      have := s N (x ^ (N - b) * ↟ g - ∑ i, a i • (x ^ (N - d i) * ↟ (f i).1))
        (sub_mem (Ideal.mul_mem_left _ _ (mem ⟨g, k⟩)) (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_left _ _ (mem _))))
        (sub_mem (deg q lb) (sum_mem fun i _ => Submodule.smul_mem _ _ (deg (p i) (ld i))))
        (by simp only [map_sub, map_sum, map_smul, grad_mul, map_pow, val, eval_ideal m (mem _), eval_ideal m (mem ⟨g, k⟩), one_pow, one_smul, zero_smul, add_zero, e, sub_self])
      exact Set.mem_of_eq_of_mem (by ring) (Submodule.add_mem_sup
        (sum_mem (t := univ) fun i _ => Submodule.smul_of_tower_mem _ (a i) (Ideal.mul_mem_left _ (x ^ (N - d i)) (Ideal.subset_span ⟨i, rfl⟩)))
        (add_mem this (Ideal.mul_mem_mul (r := 1 - x ^ (N - b)) (by simp [val]) (mem ⟨g, k⟩))))
  obtain ⟨a, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (le (Submodule.smul_mem_pointwise_smul _ u _ (Ideal.subset_span ⟨g, k, rfl⟩)))
  let _ := MvPolynomial.algebraMvPolynomial (R := ℚ) (S := Qbar) (σ := σ)
  let B := ((Free.chooseBasis ℚ Qbar).baseChange (MvPolynomial σ ℚ)).map (Algebra.IsPushout.equiv ℚ _ Qbar (MvPolynomial σ Qbar)).toLinearEquiv
  obtain ⟨j, n⟩ : ∃ j, aeval v (B.repr u j) ≠ 0 := by
    by_contra! h
    rw [← B.linearCombination_repr u] at one
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def, ← aeval_def, h, -Basis.linearCombination_repr] at one
  refine ⟨_, n, Ideal.mem_span_range_iff_exists_fun.2 ⟨fun i => B.repr (a i) j, ?_⟩⟩
  have (a : MvPolynomial σ Qbar) (f : MvPolynomial σ ℤ) : B.repr (a * ↟ f) j = B.repr a j * map (Int.castRingHom ℚ) f := by
    rw [← map_rat, mul_comm, mul_comm (B.repr a j)]; exact congr($(B.repr.map_smul (map (Int.castRingHom ℚ) f) a) j)
  simpa only [map_sum, Finsupp.finsetSum_apply, this, smul_eq_mul] using! congr(B.repr $e j)

structure Linear (S : Set (MvPolynomial σ ℤ)) (T : Set (MvPolynomial τ ℤ)) (c : ℤ) (Φ : τ → MvPolynomial σ ℤ) (Ψ : σ → MvPolynomial τ ℤ) : Prop where
  ne_zero : c ≠ 0
  homogeneous (j) : (Φ j).IsHomogeneous 1
  maps : ∀ x ∈ cone Qbar S, x ≠ 0 → ev Φ x ∈ cone Qbar T ∧ ev Ψ (ev Φ x) = (c : Qbar) • x

theorem exists_factor {n d} {S : Set (MvPolynomial (Fin n) ℤ)} (hom : ∀ f ∈ S, ∃ n, f.IsHomogeneous n)
    (h : ∀ v ∈ cone Qbar S, v ≠ 0 → ∃ (Y : Factor) (a b Φ Ψ : _), Y.d = d ∧ Retract S Y.eqs a Φ Ψ ∧ Retract Y.eqs S b Ψ Φ ∧ ev Ψ (ev Φ v) ≠ 0) :
    ∃ (Z : Factor) (c Φ Ψ : _), Z.d = d ∧ Linear S Z.eqs c Φ Ψ ∧ Linear Z.eqs S c Ψ Φ := by
  by_cases! e : ∀ v ∈ cone Qbar S, v = 0
  · exact ⟨⟨d, 0, {1}, by simp, ⟨by simpa using ⟨_, isHomogeneous_one ..⟩, by simp⟩, by simp⟩, 1, 0, 0, rfl,
      ⟨one_ne_zero, fun _ => isHomogeneous_zero .., fun x m n => (n (e x m)).elim⟩, one_ne_zero, fun _ => isHomogeneous_zero .., by simp [cone]⟩
  have key (v) (m : v ∈ cone Qbar S) (z : v ≠ 0) : Smooth S v ∧ n - finrank Qbar (conormal S v) = d + 1 := by
    obtain ⟨Y, a, b, Φ, Ψ, rfl, r, s, u⟩ := h v m z
    obtain ⟨k, t, e⟩ := r.maps v m z
    replace u := left_ne_zero_of_smul (e ▸ u)
    have n := r.ne_zero s m z e u
    obtain ⟨p, q⟩ := smooth_factor Y k n
    have x := r.finrank_le s m z e u
    have y := s.finrank_le r k n (t := t ^ a) (e ▸ funext fun j => aeval_smul (r.homogeneous j) t v) (pow_ne_zero _ u)
    have := Submodule.finrank_mono (conormal_le (S := S) (v := t • v) (t := t⁻¹))
    rw [inv_smul_smul₀ u] at this
    rw [e] at y
    simp only [Submodule.finrank_quotient, finrank_fin_fun] at x y q
    exact ⟨r.smooth s m z e u p, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n = d + c + 1 := have ⟨v, m, z⟩ := e; have := (key v m z).2; ⟨n - d - 1, by omega⟩
  let V := Fin (d + c + 1)
  obtain ⟨E, g, z, fin, sm, reg, eq⟩ := Count.exists_factor (smoothEquations (c := c) hom fun v m z => (key v m z).imp_right (by omega))
  have val (g : Matrix V V ℤ) (x : V → Qbar) : ev (fun i => ∑ j, g i j • X j) x = (g.map (Int.castRingHom _)).mulVec x := by
    ext; simp [ev, Matrix.mulVec, dotProduct]
  have lin (g : Matrix V V ℤ) (i) : ∑ j, g i j • X j ∈ homogeneousSubmodule _ ℤ 1 := sum_mem fun _ _ => zsmul_mem (isHomogeneous_X ..) _
  have inv {a b : Matrix V V ℤ} (e : a * b = g.det • 1) (x : V → Qbar) :
      (a.map (Int.castRingHom _)).mulVec ((b.map (Int.castRingHom _)).mulVec x) = (g.det : Qbar) • x := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, e]; ext; simp [Matrix.smul_one_eq_diagonal, Matrix.mulVec_diagonal, -zsmul_eq_mul]
  have B (x : _ → Qbar) (f) : aeval x (Count.subst (g.map ((↑) : ℤ → ℚ)) (map (Int.castRingHom ℚ) f)) = aeval ((g.map (Int.castRingHom _)).mulVec x) f := by
    simp [Count.aeval_subst, Function.comp_def, aeval_rat]
  refine ⟨⟨d, c, E, fin, sm, reg⟩, _, _, _, rfl, ⟨z, lin g.adjugate, fun x m n => ?_⟩, z, lin g, fun x m n => ?_⟩ <;> rw [val, val]
  · refine ⟨fun f k => (aeval_rat ..).symm.trans (Count.aeval_near ?_ (Count.sat_le (fun e => ?_) _ (eq.le (Ideal.subset_span ⟨f, k, rfl⟩)))), inv g.mul_adjugate x⟩
    · rintro _ ⟨_, ⟨f, ⟨⟨_, d⟩, k⟩, rfl⟩, rfl⟩
      rw [B, inv g.mul_adjugate]; exact (aeval_smul d (g.det : Qbar) x).trans (by rw [k x m, mul_zero])
    exact smul_ne_zero (Int.cast_ne_zero (α := Qbar).2 z) n (by rw [← inv g.mul_adjugate, e, Matrix.mulVec_zero])
  exact ⟨fun f k => (B x f).symm.trans (Count.aeval_near (Set.forall_mem_image.2 fun f k => (aeval_rat ..).trans (m f k))
    (Count.sat_le n _ (Count.le_sat _ (eq.ge (Count.le_sat _ (Ideal.subset_span ⟨_, ⟨f, ⟨hom f k, fun _ m => m f k⟩, rfl⟩, rfl⟩)))))), inv g.adjugate_mul x⟩

end Arakelov.Flag
