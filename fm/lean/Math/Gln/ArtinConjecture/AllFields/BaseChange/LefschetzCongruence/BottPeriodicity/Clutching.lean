import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.BottPeriodicity.LoopIndex
noncomputable section
namespace ArtinAllFields.ComplexKTheory.Bott
open Matrix unitInterval
open scoped Kronecker
variable {X Y n m k l : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] [Fintype l]

def IsClutching (E : X × S2 → Matrix k k ℂ) (u : X × Circle → Matrix n n ℂ) : Prop :=
  Continuous E ∧ ∃ (a : X × D → Matrix k n ℂ) (b : X × D → Matrix n k ℂ), Continuous a ∧ Continuous b ∧ (∀ y, b y * a y = 1) ∧
    (∀ x d, E (x, discCollapse d) = a (x, d) * b (x, d)) ∧ ∀ x z, u (x, z) = b (x, inc 1) * a (x, inc z)

variable {E : X × S2 → Matrix k k ℂ} {E' : X × S2 → Matrix l l ℂ} {u : X × Circle → Matrix n n ℂ} {v : X × Circle → Matrix m m ℂ}
theorem assoc {i j r : Type} [Fintype j] {a : Matrix i k ℂ} {b : Matrix k j ℂ} {c : Matrix i j ℂ} (h : a * b = c) (d : Matrix j r ℂ) :
    a * (b * d) = c * d := by rw [← Matrix.mul_assoc, h]

theorem IsClutching.pr (h : IsClutching E u) : IsIdempotentFamily E := by
  obtain ⟨c, a, b, _, _, h1, h2, -⟩ := h
  refine ⟨c, fun ⟨x, s⟩ => ?_⟩
  obtain ⟨d, rfl⟩ := discCollapse_surj s
  rw [h2, Matrix.mul_assoc, assoc (h1 _), Matrix.one_mul]
theorem IsClutching.sum (h : IsClutching E u) (h' : IsClutching E' v) : IsClutching (fun y => fromBlocks (E y) 0 0 (E' y)) fun y => fromBlocks (u y) 0 0 (v y) := by
  obtain ⟨_, a, b, _, _, h1, h2, h3⟩ := h
  obtain ⟨_, a', b', _, _, k1, k2, k3⟩ := h'
  refine ⟨by fun_prop, fun y => fromBlocks (a y) 0 0 (a' y), fun y => fromBlocks (b y) 0 0 (b' y), by fun_prop, by fun_prop, ?_⟩
  simp [fromBlocks_multiply, h1, h2, h3, k1, k2, k3]
variable (X n) in
theorem cl_one : IsClutching (X := X) (fun _ => (1 : Matrix n n ℂ)) fun _ => (1 : Matrix n n ℂ) :=
  ⟨continuous_const, 1, 1, continuous_const, continuous_const, by simp⟩
theorem IsClutching.comap (h : IsClutching E u) (g : Y → X) (hg : Continuous g) : IsClutching (fun y => E (g y.1, y.2)) fun y => u (g y.1, y.2) := by
  obtain ⟨_, a, b, _, _, h1, h2, h3⟩ := h
  exact ⟨by fun_prop, fun y => a (g y.1, y.2), fun y => b (g y.1, y.2), by fun_prop, by fun_prop, fun _ => h1 _, fun y => h2 (g y), fun y => h3 (g y)⟩

variable [CompactSpace X] [T2Space X]
theorem IsClutching.unique (h : IsClutching E u) (h' : IsClutching E' u) : kc E = kc E' := by
  obtain ⟨_, a, b, _, _, h1, h2, h3⟩ := id h
  obtain ⟨_, a', b', _, _, k1, k2, k3⟩ := id h'
  have key {k l : Type} [Fintype k] [Fintype l] {a A : Matrix k n ℂ} {b B : Matrix n k ℂ} {a' A' : Matrix l n ℂ} {b' B' : Matrix n l ℂ}
      (i : b * a = 1) (i' : B' * A' = 1) (e : A * B = a * b) (e' : a' * b' = A' * B') (c : B * a = B' * a') : a * b' = A * B' := by
    have := congrArg (A * · * b') c
    simpa only [Matrix.mul_assoc, assoc e, e', assoc i, assoc i', Matrix.one_mul, i, Matrix.mul_one] using this
  have p := fun x z => (h2 x _).symm.trans (discCollapse_inc z 1 ▸ h2 x (inc z))
  have p' := fun x z => (k2 x _).symm.trans (discCollapse_inc z 1 ▸ k2 x (inc z))
  have q := fun x z => key (h1 _) (k1 _) (p x z) (p' x z).symm ((h3 x z).symm.trans (k3 x z))
  have q' := fun x z => key (k1 _) (h1 _) (p' x z) (p x z).symm ((k3 x z).symm.trans (h3 x z))
  obtain ⟨f, cf, hf⟩ := descend (fun y => a y * b' y) (by fun_prop) fun x z w => (q x z).trans (q x w).symm
  obtain ⟨g, cg, hg⟩ := descend (fun y => a' y * b y) (by fun_prop) fun x z w => (q' x z).trans (q' x w).symm
  refine h.pr.kc_eq_of_mul_eq h'.pr f g cf cg ?_ ?_ <;> rintro ⟨x, s⟩ <;> obtain ⟨d, rfl⟩ := discCollapse_surj s <;>
    simp only [hf, hg, h2, k2, Matrix.mul_assoc, assoc (h1 _), assoc (k1 _), Matrix.one_mul]

theorem Loop.exists_cl (h : Loop u) : ∃ E : X × S2 → Matrix (n ⊕ n) (n ⊕ n) ℂ, IsClutching E u := by
  obtain ⟨U, _, hU⟩ := extend u h.1
  obtain ⟨V, _, hV⟩ := extend (fun y => (u y)⁻¹) (continuous_iff_continuousAt.2 fun y => (contAt_inv (h.2 y)).comp h.1.continuousAt)
  have i := fun y => nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (h.2 y))
  have j := fun y => mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (h.2 y))
  obtain ⟨E, c, e⟩ := descend (fun y => fromRows (U y) (1 - V y * U y) * fromCols (V y + (1 - V y * U y) * V y) (1 - V y * U y)) (by fun_prop)
    (by simp only [fromRows_mul_fromCols]; simp [hU, hV, i, j])
  exact ⟨E, c, fun y => fromRows (U y) (1 - V y * U y), fun y => fromCols (V y + (1 - V y * U y) * V y) (1 - V y * U y), by fun_prop, by fun_prop,
    fun y => by rw [fromCols_mul_fromRows]; noncomm_ring, e, by simp [fromCols_mul_fromRows, hU, hV, h.3]⟩

def bd (u : X × Circle → Matrix n n ℂ) : K (X × S2) :=
  Classical.epsilon fun ξ => ∃ (k : Type) (_ : Fintype k) (E : X × S2 → Matrix k k ℂ), IsClutching E u ∧ ξ = kc E
theorem IsClutching.bd (h : IsClutching E u) : bd u = kc E := by
  obtain ⟨l, _, E', h', e⟩ := Classical.epsilon_spec (p := fun ξ => ∃ (k : Type) (_ : Fintype k) (E : X × S2 → Matrix k k ℂ), IsClutching E u ∧ ξ = kc E)
    ⟨_, k, _, E, h, rfl⟩
  exact e.trans (h'.unique h)
theorem Loop.bd_sum (h : Loop u) (h' : Loop v) : (bd fun y => fromBlocks (u y) 0 0 (v y)) = bd u + bd v := by
  obtain ⟨E, c⟩ := h.exists_cl
  obtain ⟨E', c'⟩ := h'.exists_cl
  rw [(c.sum c').bd, c.bd, c'.bd, c.pr.kc_fromBlocks c'.pr]
theorem bd_ends (U : ℂ → X × Circle → Matrix n n ℂ) (c : Continuous fun a : ℂ × X × Circle => U a.1 a.2) (i : ∀ (t : I) y, IsUnit (U t.1 y))
    (b : ∀ t x, U t (x, 1) = 1) : bd (U 0) = bd (U 1) := by
  have : CompactSpace S2 := discCollapse_surj.compactSpace cont_discCollapse
  obtain ⟨E, h⟩ := Loop.exists_cl (u := fun y : (I × X) × Circle => U y.1.1.1 (y.1.2, y.2)) ⟨by fun_prop, fun _ => i _ _, fun _ => b _ _⟩
  have p := h.pr.comp ⟨fun y : I × X × S2 => ((y.1, y.2.1), y.2.2), by fun_prop⟩
  have e := fun t : I => (h.comap (fun x : X => (t, x)) (by fun_prop)).bd
  exact (e 0).trans ((((p.pull _).symm.trans (pull_ends _)).trans (p.pull _)).trans (e 1).symm)

def beta : K X →+ K (X × S2) := .mk' (fun x => pull .fst x * (pull .snd (hopf (Fin 2)) - 1)) (by simp [add_mul])

theorem IsIdempotentFamily.bd {f : X → Matrix n n ℂ} (h : IsIdempotentFamily f) : (bd fun y => pen (f y.1) y.2) = beta (kc f) + Fintype.card n := by
  have := h.1
  have p := h.comp (.fst : C(X × S2, X))
  have q := (isIdempotentFamily_hopf (Fin 2)).comp (.snd : C(X × S2, S2))
  obtain ⟨a, b, _, _, af, fb, ab, ba⟩ : ∃ (a : X × D → Matrix (n × Fin 2) n ℂ) (b : X × D → Matrix n (n × Fin 2) ℂ), Continuous a ∧ Continuous b ∧
      (∀ x d, a (x, d) * f x = a (x, d)) ∧ (∀ x d, f x * b (x, d) = b (x, d)) ∧
      (∀ x d, a (x, d) * b (x, d) = (f x * f x) ⊗ₖ (discCollapse d).1) ∧ ∀ x d d', b (x, d) * a (x, d') = (star (uv d) ⬝ᵥ uv d') • (f x * f x) := by
    have c := fun i j => (h.1.matrix_elem i j).fst' (Y := D)
    refine ⟨fun y => of fun i j => f y.1 i.1 j * uv y.2 i.2, fun y => of fun i j => f y.1 i j.1 * star (uv y.2 j.2),
      continuous_matrix fun i j => (c _ _).mul ((continuous_apply i.2).comp continuous_uv.snd'),
      continuous_matrix fun i j => (c _ _).mul ((continuous_apply j.2).comp continuous_uv.snd').star, fun x d => ?_, fun x d => ?_, fun x d => ?_, fun x d d' => ?_⟩
    · ext i j; simpa [Matrix.mul_apply, Finset.sum_mul, mul_right_comm _ (uv d i.2)] using congrArg (fun A : Matrix n n ℂ => A i.1 j * uv d i.2) (h.2 x)
    · ext i j; simpa [Matrix.mul_apply, Finset.sum_mul, mul_assoc] using congrArg (fun A : Matrix n n ℂ => A i j.1 * star (uv d j.2)) (h.2 x)
    · ext i j; simp [Matrix.mul_apply, discCollapse, vecMulVec_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · ext i j; simp [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  rw [IsClutching.bd ⟨((p.kron q).sum p.compl).1, fun y => fromRows (a y) (1 - f y.1), fun y => fromCols (b y) (1 - f y.1), by fun_prop, by fun_prop,
    fun ⟨x, d⟩ => by rw [fromCols_mul_fromRows, ba, star_uv_dotProduct_uv]; simp [h.2, h.compl.2], ?_, fun x z => ?_⟩]
  · rw [(p.kron q).kc_fromBlocks p.compl, p.kc_kronecker_eq_mul q, p.kc_one_sub, ← h.pull, ← (isIdempotentFamily_hopf _).pull, ← hopf_eq]
    simp only [beta, AddMonoidHom.mk'_apply]; ring
  · intro x d
    rw [fromRows_mul_fromCols]; simp [ab, Matrix.mul_sub, Matrix.sub_mul, h.2, af, fb]
  · rw [fromCols_mul_fromRows, ba]; simp [h.2, h.compl.2, uv_inc_eq, pen, vecHead]; module

theorem loop_pen_of_hyp {T : X → Matrix n n ℂ} (c : Continuous T) (h : ∀ x, Hyp (T x)) : Loop fun y => pen (T y.1) y.2 :=
  ⟨by fun_prop, fun _ => h _ _, by simp⟩
theorem bd_pen_eq_beta_add_card {T : X → Matrix n n ℂ} (c : Continuous T) (h : ∀ x, Hyp (T x)) : (bd fun y => pen (T y.1) y.2) = beta (idx T) + Fintype.card n := by
  have p := isIdempotentFamily_riesz c h
  have := bd_ends (fun t y => pen (T y.1 + t • ((⟨_, p.1⟩ : C(X, _)) y.1 - T y.1)) y.2) (by generalize ContinuousMap.mk _ p.1 = r; fun_prop)
    (fun t y => (h _).segment t _) (by simp)
  exact Eq.trans (by simpa using this) p.bd

theorem Loop.exists_beta (hu : Loop u) : ∃ ξ : K X, bd u = beta ξ + Fintype.card n := by
  obtain ⟨w, ⟨k, _, _, T, B, C, V, h, E, F⟩, s⟩ := hu.approx
  simp only [F] at s
  have := hu.1
  have V1 : ∀ x, V (x, 1) = 0 := fun x => by simpa using E x 1
  have L : Loop fun y => 1 + C y.1 * V y := ⟨by fun_prop, fun y => by simpa using s 1 y, by simp [V1]⟩
  have h' : ∀ x, Hyp (T x + B x * C x) := fun x z => (h x).add (E x z) (L.2 (x, z))
  have a : bd u = bd fun y => 1 + C y.1 * V y := by
    simpa using bd_ends (fun t y => u y + t • (1 + C y.1 * V y - u y)) (by fun_prop) s (by simp [V1, hu.3])
  have b : (bd fun y => fromBlocks (pen (T y.1) y.2) 0 0 (1 + C y.1 * V y)) =
      bd fun y => fromBlocks (pen (T y.1 + B y.1 * C y.1) y.2) 0 0 (1 : Matrix n n ℂ) := by
    convert bd_ends (fun t y => @fromBlocks k n k n ℂ (pen (T y.1) y.2) 0 0 1 * (@fromBlocks k n k n ℂ 1 (t • V y) 0 1 *
      @fromBlocks k n k n ℂ 1 0 (t • C y.1) (1 + C y.1 * V y) * @fromBlocks k n k n ℂ 1 (-(t • V y)) 0 1 * @fromBlocks k n k n ℂ 1 0 (-(t • C y.1)) 1))
      (by fun_prop) (fun t y => by
        refine .mul ?_ (.mul (.mul (.mul ?_ ?_) ?_) ?_) <;> simp [h _ _, L.2 y]) (by simp [V1, fromBlocks_multiply]) using 3 with y y
    · simp [fromBlocks_multiply]
    · have : -((1 + V y * C y.1) * V y) + V y * (1 + C y.1 * V y) = 0 := by
        rw [neg_add_eq_zero]; simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      simp [fromBlocks_multiply, pen_add_mul (E _ _), this]
  rw [(loop_pen_of_hyp T.continuous h).bd_sum L, (loop_pen_of_hyp (by fun_prop) h').bd_sum ⟨continuous_const, by simp, by simp⟩, bd_pen_eq_beta_add_card T.continuous h,
    bd_pen_eq_beta_add_card (by fun_prop) h', (cl_one X n).bd, kc_one_eq_card] at b
  exact ⟨(idx fun x => T x + B x * C x) - idx T, by rw [_root_.map_sub]; linear_combination a + b⟩

theorem surj (ξ : K (X × S2)) : ∃ x y, pull .fst x + beta y = ξ := by
  let q : C(X × D, X × S2) := ⟨fun y => (y.1, discCollapse y.2), by fun_prop⟩
  obtain ⟨η, e⟩ : ∃ η, pull q (ξ - pull .fst η) = 0 := by
    refine ⟨pull ⟨fun x => (x, discCollapse (inc 1)), by fun_prop⟩ ξ, ?_⟩
    rw [_root_.map_sub, sub_eq_zero, pull_pull, pull_pull, eq_comm]
    exact RingHom.congr_fun (pull_homotopic ⟨⟨⟨fun a : I × X × D => (a.2.1, discCollapse (shrink (a.1, a.2.2))), by fun_prop⟩, by simp [q], by simp [q]⟩⟩) ξ
  obtain ⟨n, m, E, p, h⟩ := exists_eq_kc_sub_natCast (ξ - pull .fst η)
  obtain ⟨k, a, b, ca, cb, ab, ba⟩ := (p.comp q).stable (isIdempotentFamily_one _ (Fin m)) (by
    rw [h, _root_.map_sub, sub_eq_zero, p.pull] at e; simpa using e)
  rw [fromBlocks_one] at ba
  have c : IsClutching _ fun y => b (y.1, inc 1) * a (y.1, inc y.2) :=
    ⟨(p.sum (isIdempotentFamily_one _ (Fin k))).1, a, b, ca, cb, ba, fun x d => (ab (x, d)).symm, fun _ _ => rfl⟩
  obtain ⟨y, hy⟩ := Loop.exists_beta (u := fun y => b (y.1, inc 1) * a (y.1, inc y.2)) ⟨by fun_prop,
    fun y => .of_mul_eq_one (b (y.1, inc y.2) * a (y.1, inc 1)) (by
      have : a (y.1, inc y.2) * b (y.1, inc y.2) = a (y.1, inc 1) * b (y.1, inc 1) := by simp [ab, q, discCollapse_inc y.2 1]
      simp [Matrix.mul_assoc, assoc this, ba]), fun _ => ba _⟩
  rw [c.bd, p.kc_fromBlocks (isIdempotentFamily_one _ _)] at hy
  exact ⟨η, y, by simp at hy; linear_combination -hy - h⟩

theorem kc_eq_of_iso {e : X → Matrix n n ℂ} {f : X → Matrix m m ℂ} (he : IsIdempotentFamily e) (hf : IsIdempotentFamily f) (h : IsClutching E fun y => pen (e y.1) y.2)
    (h' : IsClutching E' fun y => pen (f y.1) y.2) {α : X × S2 → Matrix k l ℂ} {β : X × S2 → Matrix l k ℂ} (cα : Continuous α) (cβ : Continuous β)
    (i : ∀ y, α y * β y = E y) (j : ∀ y, β y * α y = E' y) : kc f = kc e := by
  obtain ⟨g, g', _, _, r, r', s⟩ : ∃ (g : X × D → Matrix m n ℂ) (g' : X × D → Matrix n m ℂ), Continuous g ∧ Continuous g' ∧ (∀ y, g y * g' y = 1) ∧
      (∀ y, g' y * g y = 1) ∧ ∀ x z, g' (x, inc 1) * pen (f x) z * g (x, inc z) = pen (e x) z := by
    obtain ⟨_, a, b, _, _, h1, h2, h3⟩ := h
    obtain ⟨_, a', b', _, _, k1, k2, k3⟩ := h'
    have A : ∀ x d, α (x, discCollapse d) * (β (x, discCollapse d) * a (x, d)) = a (x, d) := fun x d => by rw [assoc (i _), h2, Matrix.mul_assoc, h1, Matrix.mul_one]
    have A' : ∀ x d, β (x, discCollapse d) * (α (x, discCollapse d) * a' (x, d)) = a' (x, d) := fun x d => by rw [assoc (j _), k2, Matrix.mul_assoc, k1, Matrix.mul_one]
    simp only [← i, ← j] at h2 k2 h3 k3
    refine ⟨fun y => b' y * β (y.1, discCollapse y.2) * a y, fun y => b y * α (y.1, discCollapse y.2) * a' y, by fun_prop, by fun_prop, fun ⟨x, d⟩ => ?_,
      fun ⟨x, d⟩ => ?_, fun x z => ?_⟩
    · simp only [Matrix.mul_assoc, assoc (h2 _ _).symm, A', k1]
    · simp only [Matrix.mul_assoc, assoc (k2 _ _).symm, A, h1]
    · simp only [h3, k3, Matrix.mul_assoc, assoc (k2 _ _).symm, discCollapse_inc 1 z, A]
  have := hf.1
  have p : IsIdempotentFamily fun x => g' (x, inc 1) * f x * g (x, inc 1) := ⟨by fun_prop, by simp [Matrix.mul_assoc, assoc (r _), assoc (hf.2 _)]⟩
  rw [hf.kc_eq_of_mul_eq p (fun x => f x * g (x, inc 1)) (fun x => g' (x, inc 1)) (by fun_prop) (by fun_prop) (by simp [Matrix.mul_assoc, r]) (by simp [Matrix.mul_assoc])]
  refine kc_eq_of_homotopy p he (fun y => g' (y.1.2, inc 1) * pen (f y.1.2) y.2 * g (y.1.2, shrink (y.1.1, inc y.2))) ⟨by fun_prop, fun y => ?_, by simp [r']⟩
    (by simp [pen, Matrix.mul_add, Matrix.add_mul, r']) (by simpa using s)
  obtain ⟨w, hw⟩ := (hyp_idem (hf.2 y.1.2) y.2).exists_right_inv
  exact .of_mul_eq_one (g' (y.1.2, shrink (y.1.1, inc y.2)) * w * g (y.1.2, inc 1)) (by simp [Matrix.mul_assoc, assoc (r _), assoc hw, r'])

theorem beta_inj : Function.Injective (beta (X := X)) := (injective_iff_map_eq_zero _).2 fun ξ h => by
  obtain ⟨n, _, _, e, f, he, hf, rfl⟩ : ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (e f : X → Matrix n n ℂ), IsIdempotentFamily e ∧ IsIdempotentFamily f ∧ ξ = kc e - kc f := by
    obtain ⟨n, m, e, p, rfl⟩ := exists_eq_kc_sub_natCast ξ
    exact ⟨_, _, inferInstance, _, _, p.sum (isIdempotentFamily_zero X (Fin m)), (isIdempotentFamily_zero X (Fin n)).sum (isIdempotentFamily_one X (Fin m)), by
      rw [p.kc_fromBlocks (isIdempotentFamily_zero X _), (isIdempotentFamily_zero X _).kc_fromBlocks (isIdempotentFamily_one X _)]; simp⟩
  obtain ⟨E, c⟩ := (loop_pen_of_hyp he.1 fun _ => hyp_idem (he.2 _)).exists_cl
  obtain ⟨E', c'⟩ := (loop_pen_of_hyp hf.1 fun _ => hyp_idem (hf.2 _)).exists_cl
  rw [_root_.map_sub, sub_eq_zero] at h
  obtain ⟨k, α, β, cα, cβ, i, j⟩ := c.pr.stable c'.pr (by rw [← c.bd, ← c'.bd, he.bd, hf.bd, h])
  have z := isIdempotentFamily_zero X (Fin k)
  have := kc_eq_of_iso (he.sum z) (hf.sum z) (by simpa [pen_fromBlocks] using c.sum (cl_one X (Fin k)))
    (by simpa [pen_fromBlocks] using c'.sum (cl_one X (Fin k))) cα cβ i j
  rw [he.kc_fromBlocks z, hf.kc_fromBlocks z] at this
  linear_combination -this

theorem beta_base (ξ : K X) : pull ⟨fun x : X => (x, discCollapse (inc 1)), by fun_prop⟩ (beta ξ) = 0 := by
  have : pull (.const X (discCollapse (inc 1))) (hopf (Fin 2)) = 1 := by
    rw [hopf_eq, (isIdempotentFamily_hopf _).pull, ((isIdempotentFamily_hopf _).comp _).kc_eq_of_mul_eq (isIdempotentFamily_one X Unit) (fun _ => replicateCol Unit (uv (inc 1)))
      (fun _ => replicateRow Unit (star (uv (inc 1)))) continuous_const continuous_const (fun _ => (vecMulVec_eq Unit _ _).symm)
      fun _ => by ext; exact star_uv_dotProduct_uv _]
    simp
  simp [beta, pull_pull, show ContinuousMap.snd.comp ⟨fun x : X => (x, discCollapse (inc 1)), by fun_prop⟩ = .const X (discCollapse (inc 1)) from rfl, this]

theorem bijective : Function.Bijective fun x : K X × K X => pull .fst x.1 + beta x.2 := by
  refine ⟨fun x y h => ?_, fun ξ => Prod.exists.2 (surj ξ)⟩
  have := congrArg (pull ⟨fun x : X => (x, discCollapse (inc 1)), by fun_prop⟩) h
  simp only [_root_.map_add, beta_base, add_zero, pull_pull] at this
  have e : x.1 = y.1 := (pull_id _).symm.trans (this.trans (pull_id _))
  exact Prod.ext e (beta_inj (by simpa [e] using h))
end ArtinAllFields.ComplexKTheory.Bott
