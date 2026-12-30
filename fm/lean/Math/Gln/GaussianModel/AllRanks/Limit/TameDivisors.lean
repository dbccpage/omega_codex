import Gln.GaussianModel.AllRanks.Limit.DivisorNorms
import Gln.GaussianModel.AllRanks.Limit.DivisorSizes

namespace Grand.Limit

open RCLike ComplexConjugate

variable {P 𝕜 : Type} [Divisors P] [RCLike 𝕜] {ι κ J V W : Type*} [NormedAddCommGroup V] [Module ℝ V] [NormedAddCommGroup W] [Module ℝ W] {R R' : ι → ℝ}

private theorem linear_eq (l : ℝ →ₗ[ℝ] ℝ) (x : ℝ) : l 1 * x = l x := by simpa [mul_comm] using (l.map_smul x 1).symm

theorem tame_iff {u : P → ℝ} : Tame u ↔ ∀ k, ∃ M, TameLE k u M :=
  ⟨fun h => h .id, fun h l k => let ⟨_, a⟩ := h k; ⟨_, (a.const_mul (l 1)).congr fun _ => linear_eq ..⟩⟩

theorem boundedTame_iff {u : ι → P → ℝ} : BoundedTame R u ↔ ∀ k, ∃ M, Bounded R M ∧ ∀ i, TameLE k (u i) (M i) :=
  ⟨fun h => h .id, fun h l k => let ⟨_, a, b⟩ := h k; ⟨_, (Bounded.const _).mul a, fun i => ((b i).const_mul (l 1)).congr fun _ => linear_eq ..⟩⟩

theorem Tame.bounded {u : P → V} (h : Tame u) : BoundedTame R fun _ p => u p := fun l k => let ⟨M, a⟩ := h l k; ⟨_, .const M, fun _ => a⟩

namespace BoundedTame

section
variable {u v : ι → P → V}

theorem tame (h : BoundedTame R u) (i : ι) : Tame (u i) := fun l k => let ⟨_, _, b⟩ := h l k; ⟨_, b i⟩
protected theorem congr (h : BoundedTame R u) (e : ∀ i p, u i p = v i p) : BoundedTame R v := funext₂ e ▸ h
theorem comp (h : BoundedTame R u) (e : κ → ι) : BoundedTame (fun k => R (e k)) fun k => u (e k) := fun l k =>
  let ⟨_, a, b⟩ := h l k; ⟨_, a.comp e, fun _ => b _⟩
protected theorem trans (h : BoundedTame R' u) (hR : Bounded R R') : BoundedTame R u := fun l k => let ⟨M, a, b⟩ := h l k; ⟨M, a.trans hR, b⟩
protected theorem map (h : BoundedTame R u) (L : V →ₗ[ℝ] W) : BoundedTame R fun i p => L (u i p) := fun l => h (l ∘ₗ L)
protected theorem neg (h : BoundedTame R u) : BoundedTame R fun i p => -u i p := h.map (-.id)
protected theorem add (h : BoundedTame R u) (h' : BoundedTame R v) : BoundedTame R fun i p => u i p + v i p := fun l k =>
  let ⟨_, a, b⟩ := h l k; let ⟨_, a', b'⟩ := h' l k; ⟨_, a.add a', fun i => ((b i).add (b' i)).congr fun _ => (map_add ..).symm⟩
protected theorem sub (h : BoundedTame R u) (h' : BoundedTame R v) : BoundedTame R fun i p => u i p - v i p := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
protected theorem smul {c : ι → ℝ} (h : BoundedTame R u) (hc : Bounded R c) : BoundedTame R fun i p => c i • u i p := fun l k =>
  let ⟨_, a, b⟩ := h l k; ⟨_, hc.abs.mul a, fun i => ((b i).const_mul (c i)).congr fun _ => (l.map_smul ..).symm⟩
protected theorem zero : BoundedTame R fun _ (_ : P) => (0 : V) := fun l k => ⟨_, .const 0, fun _ => by simpa using (DominatedSizeLE.zero (P := P) le_rfl).tameLE k⟩

protected theorem sum {s : Finset κ} {u : κ → ι → P → V} (h : ∀ a ∈ s, BoundedTame R (u a)) : BoundedTame R fun i p => ∑ a ∈ s, u a i p := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons k s hk ih => simpa only [Finset.sum_cons] using (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem exists_uniform {u : κ → P → ℝ} (e : κ → ι) (h : BoundedTame (fun a => R (e a)) u) (k : ℕ) :
    ∃ M : ι → ℝ, Bounded R M ∧ (∀ i, 1 ≤ M i) ∧ ∀ a, TameLE k (u a) (M (e a)) :=
  let ⟨_, a, b⟩ := h .id k; let ⟨M, a, o, c⟩ := a.exists_uniform e; ⟨M, a, o, fun x => (b x).mono ((le_abs_self _).trans (c x))⟩

theorem sum_finset {A : ι → Type*} {s : ∀ i, Finset (A i)} {u : ∀ i, A i → P → V} (hs : Bounded R fun i => ((s i).card : ℝ))
    (h : BoundedTame (fun x : Σ i, s i => R x.1) fun x => u x.1 x.2) : BoundedTame R fun i p => ∑ a ∈ s i, u i a p := fun l k => by
  obtain ⟨M, a, -, b⟩ := (h.map l).exists_uniform Sigma.fst k
  exact ⟨_, hs.mul a, fun i => by simpa using TameLE.sum (u := fun a p => l (u i a p)) (M := fun _ => M i) fun a ha => b ⟨i, a, ha⟩⟩

theorem sum_many {A : ι → Type*} [∀ i, Fintype (A i)] {u : ∀ i, A i → P → V} (hs : Bounded R fun i => (Fintype.card (A i) : ℝ))
    (h : BoundedTame (fun x : Σ i, A i => R x.1) fun x => u x.1 x.2) : BoundedTame R fun i p => ∑ a, u i a p :=
  sum_finset hs (h.comp fun x : Σ i, (Finset.univ : Finset (A i)) => ⟨x.1, x.2⟩)

protected theorem by_cases (q : ι → Prop) (h : BoundedTame (fun i : {i // q i} => R i) fun i => u i)
    (h' : BoundedTame (fun i : {i // ¬q i} => R i) fun i => u i) : BoundedTame R u := fun l k => by
  obtain ⟨M, a, -, b⟩ := (h.map l).exists_uniform Subtype.val k
  obtain ⟨M', a', -, b'⟩ := (h'.map l).exists_uniform Subtype.val k
  exact ⟨_, a.max a', fun i => (em (q i)).elim (fun hi => (b ⟨i, hi⟩).mono (le_max_left ..)) fun hi => (b' ⟨i, hi⟩).mono (le_max_right ..)⟩

end

section Real
variable {u v H w : ι → P → ℝ}

protected theorem max (h : BoundedTame R u) (h' : BoundedTame R v) : BoundedTame R fun i p => max (u i p) (v i p) := boundedTame_iff.2 fun k =>
  let ⟨_, a, b⟩ := h .id k; let ⟨_, a', b'⟩ := h' .id k; ⟨_, (Bounded.const 3).mul (a.add a'), fun i => (b i).max (b' i)⟩
protected theorem min (h : BoundedTame R u) (h' : BoundedTame R v) : BoundedTame R fun i p => min (u i p) (v i p) :=
  (h.neg.max h'.neg).neg.congr fun _ _ => by rw [max_neg_neg, neg_neg]
protected theorem abs (h : BoundedTame R u) : BoundedTame R fun i p => |u i p| := h.max h.neg
protected theorem clip (h : BoundedTame R u) (h' : BoundedTame R v) : BoundedTame R fun i p => clip (u i p) (v i p) := h.neg.max (h'.min h)
protected theorem ofReal (h : BoundedTame R u) : BoundedTame R fun i p => (u i p : ℂ) := h.map Complex.ofRealCLM.toLinearMap

theorem of_dominatedSizeLE {M : ι → ℝ} (hM : Bounded R M) (h : ∀ i, DominatedSizeLE (u i) (M i)) : BoundedTame R u := boundedTame_iff.2 fun k => ⟨M, hM, fun i => (h i).tameLE k⟩

theorem of_dominates (h : ∀ i, Dominates (H i) (u i)) (hH : BoundedSize R H) (hu : BoundedSize R u) : BoundedTame R u :=
  let ⟨_, a, b⟩ := hH; let ⟨_, a', b'⟩ := hu; .of_dominatedSizeLE (a.max a') fun i => ⟨(b' i).mono (le_max_right ..), _, (b i).mono (le_max_left ..), h i⟩

theorem of_convex (h : ∀ i, IsConvex (u i)) (hu : BoundedSize R u) : BoundedTame R u := .of_dominates (fun i => (h i).dominates) hu hu

theorem of_approx (C : ℕ) (h : ∀ K : ℕ, ∃ M, ∀ i, ∀ S ≥ M * big (R i), 1 ≤ S → ∃ v, DominatedSizeLE v (M * S ^ C) ∧ SizeLE (fun p => u i p - v p) (M / S ^ K)) :
    BoundedTame R u := boundedTame_iff.2 fun k => by
  obtain ⟨M, hM⟩ := h ((C + 1) * k)
  refine ⟨fun i => big M * big (M * big (R i)) ^ (C + 1), by bounded, fun i J hJ => ?_⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j, 1 ≤ j ∧ j ^ (C + 1) = J :=
    ⟨J ^ ((C + 1 : ℕ) : ℝ)⁻¹, Real.one_le_rpow hJ (by positivity), Real.rpow_inv_natCast_pow (by linarith) C.succ_ne_zero⟩
  have t := one_le_big (M * big (R i))
  have m := big_pos M
  have s := one_le_mul_of_one_le_of_one_le t hj
  obtain ⟨v, a, b⟩ := hM i _ ((le_big _).trans (le_mul_of_one_le_right (big_pos _).le hj)) s
  refine ⟨v, a.mono ?_, b.mono (div_le_div₀ (by positivity) ((le_big M).trans (le_mul_of_one_le_right m.le (one_le_pow₀ t))) (by positivity) ?_)⟩
  · rw [mul_assoc, ← mul_pow]; exact mul_le_mul (le_big M) (pow_le_pow_right₀ s C.le_succ) (by positivity) m.le
  · rw [← pow_mul]; exact pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) t) _

theorem operation_many {A : ι → Type*} [∀ i, Fintype (A i)] {u : ∀ i, A i → P → ℝ} {M : ι → ℝ} (hw : ∀ i, IsOperation (M i) (u i) (w i))
    (hM : Bounded R M) (hs : Bounded R fun i => (Fintype.card (A i) : ℝ)) (h : BoundedTame (fun x : Σ i, A i => R x.1) fun x => u x.1 x.2) :
    BoundedTame R w := boundedTame_iff.2 fun k => by
  obtain ⟨N, a, -, b⟩ := h.exists_uniform Sigma.fst k
  have hw' (i) : IsOperation |M i| (u i) (w i) := fun p => (hw i p).imp fun c hc => ⟨fun a => (hc.1 a).trans (le_abs_self _), hc.2⟩
  exact ⟨fun i => 3 * |M i| * (Fintype.card (A i) * N i), by bounded,
    fun i => by simpa using (hw' i).tameLE (N := fun _ => N i) (abs_nonneg _) fun a => b ⟨i, a⟩⟩

theorem operation {A : Type*} [Fintype A] {u : A → ι → P → ℝ} {M : ι → ℝ} (hw : ∀ i, IsOperation (M i) (fun a => u a i) (w i))
    (hM : Bounded R M) (h : ∀ a, BoundedTame R (u a)) : BoundedTame R w := boundedTame_iff.2 fun k => by
  choose N a b using fun a => boundedTame_iff.1 (h a) k
  have hw' (i) : IsOperation |M i| (fun a => u a i) (w i) := fun p => (hw i p).imp fun c hc => ⟨fun a => (hc.1 a).trans (le_abs_self _), hc.2⟩
  exact ⟨fun i => 3 * |M i| * ∑ a, N a i, by bounded, fun i => (hw' i).tameLE (abs_nonneg _) fun a => b a i⟩

end Real

variable {u : ι → P → 𝕜} {c : ι → 𝕜}

protected theorem mul (h : BoundedTame R u) (hc : Bounded R c) : BoundedTame R fun i p => c i * u i p :=
  ((h.smul (hc.mono fun i => norm_re_le_norm (c i))).add ((h.map (.mulLeft ℝ I)).smul (hc.mono fun i => norm_im_le_norm (c i)))).congr fun i p => by
    simp only [LinearMap.mulLeft_apply, real_smul_eq_coe_mul, ← mul_assoc, ← add_mul, re_add_im]

theorem mul_const (h : BoundedTame R u) (hc : Bounded R c) : BoundedTame R fun i p => u i p * c i := (h.mul hc).congr fun _ _ => mul_comm ..
protected theorem div (h : BoundedTame R u) (hc : Bounded R fun i => (c i)⁻¹) : BoundedTame R fun i p => u i p / c i := by
  simpa only [div_eq_mul_inv] using h.mul_const hc
protected theorem star (h : BoundedTame R u) : BoundedTame R fun i p => conj (u i p) := h.map conjAe.toLinearMap
protected theorem re {u : ι → P → ℂ} (h : BoundedTame R u) : BoundedTame R fun i p => (u i p).re := h.map Complex.reLm
protected theorem im {u : ι → P → ℂ} (h : BoundedTame R u) : BoundedTame R fun i p => (u i p).im := h.map Complex.imLm

theorem of_parts {u : ι → P → ℂ} (h : BoundedTame R fun i p => (u i p).re) (h' : BoundedTame R fun i p => (u i p).im) : BoundedTame R u :=
  (h.ofReal.add (h'.ofReal.mul_const (.const Complex.I))).congr fun _ _ => Complex.re_add_im _

theorem size (h : BoundedTame R u) : BoundedSize R u := by
  have key (l : 𝕜 →ₗ[ℝ] ℝ) : BoundedSize R fun i p => (l (u i p) : 𝕜) :=
    let ⟨_, a, b⟩ := h l 0; ⟨_, (Bounded.const 2).mul a, fun i => (b i).sizeLE.of_le fun _ => by simp⟩
  exact ((key reLm).add ((key imLm).mul (.const I))).congr fun i p => by simpa [mul_comm] using re_add_im (u i p)

end BoundedTame

namespace Tame

private theorem fam {u : P → V} (h : Tame u) : BoundedTame (fun _ : Unit => 0) fun _ p => u p := h.bounded

section
variable {u v : P → V}

protected theorem congr (h : Tame u) (e : ∀ p, u p = v p) : Tame v := funext e ▸ h
protected theorem map (h : Tame u) (L : V →ₗ[ℝ] W) : Tame fun p => L (u p) := fun l => h (l ∘ₗ L)
@[fun_prop] protected theorem zero : Tame fun _ : P => (0 : V) := (BoundedTame.zero (R := fun _ => 0)).tame ()
@[fun_prop] protected theorem neg (h : Tame u) : Tame fun p => -u p := h.fam.neg.tame ()
@[fun_prop] protected theorem add (h : Tame u) (h' : Tame v) : Tame fun p => u p + v p := (h.fam.add h'.fam).tame ()
@[fun_prop] protected theorem sub (h : Tame u) (h' : Tame v) : Tame fun p => u p - v p := (h.fam.sub h'.fam).tame ()
@[fun_prop] protected theorem smul (h : Tame u) (c : ℝ) : Tame fun p => c • u p := (h.fam.smul (.const c)).tame ()
@[fun_prop] protected theorem sum {s : Finset κ} {u : κ → P → V} (h : ∀ a ∈ s, Tame (u a)) : Tame fun p => ∑ a ∈ s, u a p :=
  (BoundedTame.sum fun a ha => (h a ha).fam).tame ()

end

section Real
variable {u v H w : P → ℝ}

@[fun_prop] protected theorem max (h : Tame u) (h' : Tame v) : Tame fun p => max (u p) (v p) := (h.fam.max h'.fam).tame ()
@[fun_prop] protected theorem min (h : Tame u) (h' : Tame v) : Tame fun p => min (u p) (v p) := (h.fam.min h'.fam).tame ()
@[fun_prop] protected theorem abs (h : Tame u) : Tame fun p => |u p| := h.max h.neg
@[fun_prop] protected theorem clip (h : Tame u) (h' : Tame v) : Tame fun p => clip (u p) (v p) := h.neg.max (h'.min h)
@[fun_prop] protected theorem ofReal (h : Tame u) : Tame fun p => (u p : ℂ) := h.fam.ofReal.tame ()

theorem operation {A : Type*} [Fintype A] {u : A → P → ℝ} {M : ℝ} (hw : IsOperation M u w) (h : ∀ a, Tame (u a)) : Tame w :=
  (BoundedTame.operation (fun _ => hw) (.const M) fun a => (h a).fam).tame ()

end Real

variable {u : P → 𝕜}

@[fun_prop] protected theorem mul (h : Tame u) (c : 𝕜) : Tame fun p => c * u p := (h.fam.mul (.const c)).tame ()
@[fun_prop] theorem mul_const (h : Tame u) (c : 𝕜) : Tame fun p => u p * c := (h.fam.mul_const (.const c)).tame ()
@[fun_prop] protected theorem div (h : Tame u) (c : 𝕜) : Tame fun p => u p / c := (h.fam.div (.const c⁻¹)).tame ()
protected theorem star (h : Tame u) : Tame fun p => conj (u p) := h.fam.star.tame ()
@[fun_prop] protected theorem re {u : P → ℂ} (h : Tame u) : Tame fun p => (u p).re := h.map Complex.reLm
@[fun_prop] protected theorem im {u : P → ℂ} (h : Tame u) : Tame fun p => (u p).im := h.map Complex.imLm
theorem of_parts {u : P → ℂ} (h : Tame fun p => (u p).re) (h' : Tame fun p => (u p).im) : Tame u := (BoundedTame.of_parts h.fam h'.fam).tame ()
theorem exists_size (h : Tame u) : ∃ M, SizeLE u M := let ⟨_, _, b⟩ := h.fam.size; ⟨_, b ()⟩

end Tame

theorem DominatedSizeLE.tame {u : P → ℝ} {M : ℝ} (h : DominatedSizeLE u M) : Tame u := tame_iff.2 fun k => ⟨M, h.tameLE k⟩
theorem Dominates.tame {H u : P → ℝ} (h : Dominates H u) : Tame u := let ⟨_, a⟩ := h.exists_dominatedSizeLE; a.tame
@[fun_prop] theorem IsConvex.tame {u : P → ℝ} (h : IsConvex u) : Tame u := h.dominates.tame
@[fun_prop] theorem tame_majorant : Tame (majorant : P → ℝ) := isConvex_majorant.tame

macro_rules | `(tactic| bounded) => `(tactic| first
  | with_reducible assumption | bounded_by BoundedTame.zero | bounded_by BoundedTame.add | bounded_by BoundedTame.sub | bounded_by BoundedTame.neg
  | bounded_by BoundedTame.mul | bounded_by BoundedTame.mul_const | bounded_by BoundedTame.div | bounded_by BoundedTame.max
  | bounded_by BoundedTame.min | bounded_by BoundedTame.abs | bounded_by BoundedTame.clip | bounded_by BoundedTame.ofReal
  | bounded_by BoundedTame.re | bounded_by BoundedTame.im | bounded_by BoundedTame.sum | (with_reducible_and_instances apply Tame.bounded) <;> fun_prop)

end Grand.Limit
