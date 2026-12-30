import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.SlantProduct

noncomputable section
namespace Arakelov.Hodge
open GaussianVarieties Form ComplexConjugate
variable {S T : Blocks} {m n : ℤ} {α : Ambient S} {β : Ambient T} {B : Form (S.prod T) →ₗ[ℂ] ℂ} {a : Form S} {b : Form T} {δ : Form (S.prod T)}

@[elab_as_elim] theorem basic_induction {P : Form S → Prop} (h : a ∈ basic S) (add : ∀ a b, P a → P b → P (a + b)) (pure : ∀ m, ∀ a ∈ basic S, a ∈ charge S m → P a) : P a :=
  Submodule.iSup_induction (motive := P) _ (basic_le h) (fun _ a h => pure _ a h.1 (type_le_charge h.2)) (pure 0 0 (zero_mem _) (zero_mem _)) add

theorem Basic.mem (h : Basic α) : res α ∈ basic S := ⟨α, h, rfl⟩

theorem Basic.d_mem (h : Basic α) : res (d α) ∈ basic S := by
  induction h with
  | fn h => exact ⟨_, Basic.df h, res_congr fun _ m => (d_fn (h.smooth m).diff).symm⟩
  | df h => exact ⟨_, Basic.zero, res_congr fun _ m => (d_d (h.smooth m)).symm⟩
  | add a b h k => exact a.d_add b ▸ add_mem h k
  | mul a b h k => exact a.d_mul b ▸ add_mem (mul_mem h b.mem) (mul_mem a.par.mem k)

@[simp] theorem add_box (a') : box (a + a') b = box a b + box a' b := by simp [box, add_mul]
@[simp] theorem box_add (b') : box a (b + b') = box a b + box a b' := by simp [box, mul_add]
@[simp] theorem smul_box (c : ℂ) : box (c • a) b = c • box a b := by simp [box]
@[simp] theorem box_smul (c : ℂ) : box a (c • b) = c • box a b := by simp [box]
@[simp] theorem scale_box (z) : scale z (box a b) = box (scale z a) (scale z b) := by simp [box]
theorem box_basic (h : a ∈ basic S) (k : b ∈ basic T) : box a b ∈ basic _ := mul_mem (IsMap.pull_basic _ h) (IsMap.pull_basic _ k)
theorem box_closed (h : a ∈ closed S) (k : b ∈ closed T) : box a b ∈ closed _ := mul_mem (IsMap.pull_closed _ h) (IsMap.pull_closed _ k)
theorem box_charge (h : a ∈ charge S m) (k : b ∈ charge T n) : box a b ∈ charge _ (m + n) := charge_mul (IsMap.pull_charge _ h) (IsMap.pull_charge _ k)

theorem fn_comm (f) : Commute (res (fn f)) a := by induction a; exact .map (funext (by simp [fn_apply])) res

theorem fn_box (f) : box (res (fn f) * a) b = res (fn (f ∘ left)) * box a b := by rw [box, map_mul, IsMap.pull_res, pull_fn, mul_assoc]; rfl
theorem box_fn (f) : box a (res (fn f) * b) = res (fn (f ∘ right)) * box a b := by rw [box, map_mul, IsMap.pull_res, pull_fn, ← (fn_comm _).left_comm]; rfl

theorem box_exact (h : Basic α) (k : Basic β) : box (res (d α)) (res β) + box (scale (-1) (res α)) (res (d β)) ∈ exact _ := by
  obtain ⟨_, a, e⟩ := (isMap_fst S T).exists_basic h
  obtain ⟨_, b, f⟩ := (isMap_snd S T).exists_basic k
  exact ⟨_, a.mul b, by simp [a.d_mul b, ← scale_res, e, f, box]⟩

def Bounded (c : Form S →ₗ[ℂ] ℂ) : Prop := ∀ a ∈ basic S, IsMeasure (against c a)

theorem IsMeasure.add {μ ν : (AmbientAffineSpace S → ℂ) →ₗ[ℂ] ℂ} : IsMeasure μ → IsMeasure ν → IsMeasure (μ + ν) := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, fun f s l => norm_add_le_of_le (h f s l) (k f s l)⟩

variable (S) in
def bounded : Submodule ℂ (Form S →ₗ[ℂ] ℂ) where
  carrier := {c | Bounded c}
  zero_mem' _ _ := ⟨0, by simp [against]⟩
  add_mem' h k a m := (h a m).add (k a m)
  smul_mem' c _ h a m := let ⟨_, h⟩ := h a m; ⟨_, fun f s l => norm_mul_le_of_le (le_refl ‖c‖) (h f s l)⟩

theorem exists_torus {x y : AmbientAffineSpace S} (n : y ∈ opens S) (e : ∀ f, Smooth f → f x = f y) : ∃ t, y = torus t x := ((frame S).line x y).imp fun _ h => by
  simpa only [fun k => Complex.ofReal_injective (e _ ((frame S).smooth k)), (frame S).self y n] using h

theorem IsMeasure.of_products {μ : (AmbientAffineSpace (S.prod T) → ℂ) →ₗ[ℂ] ℂ} (h : IsMeasure μ) (z : ∀ f g, Smooth f → Smooth g → μ (f ∘ left * g ∘ right) = 0) {f} (s : Smooth f) : μ f = 0 := by
  let M : Submonoid (AmbientAffineSpace (S.prod T) → ℂ) :=
    { carrier := {h | ∃ f g, Smooth f ∧ Smooth g ∧ f ∘ left * g ∘ right = h}
      one_mem' := ⟨1, 1, .const 1, .const 1, by simp⟩
      mul_mem' := by rintro _ _ ⟨_, _, a, b, rfl⟩ ⟨_, _, c, d, rfl⟩; exact ⟨_, _, a.mul c, b.mul d, by ext; simp; ring⟩ }
  refine h.eq_zero (A := StarAlgebra.adjoin ℂ M) (StarAlgebra.adjoin_le ?_) (fun g m => ?_) s fun x m y n e => ?_
  · rintro _ ⟨_, _, a, b, rfl⟩; exact ((isMap_fst S T).smooth_comp a).mul ((isMap_snd S T).smooth_comp b)
  · refine (Submodule.span_le (p := μ.ker)).2 (fun g m => ?_) ((StarAlgebra.adjoin_eq_span (R := ℂ) _).le m)
    have le : star (M : Set (AmbientAffineSpace (S.prod T) → ℂ)) ⊆ M := fun h m => by
      obtain ⟨f, g, a, b, e⟩ : star h ∈ M := m
      exact ⟨conj ∘ f, conj ∘ g, a.comp Complex.conjCLE.toContinuousLinearMap, b.comp Complex.conjCLE.toContinuousLinearMap, funext fun x => by simpa using congrArg conj (congrFun e x)⟩
    rw [Set.union_eq_left.2 le, Submonoid.closure_eq] at m
    obtain ⟨_, _, a, b, rfl⟩ := m
    exact z _ _ a b
  obtain ⟨t, a⟩ := exists_torus (x := left x) (y := left y) (n.1 <| .inl ·) fun f s => e (f ∘ left) (StarAlgebra.subset_adjoin _ _ ⟨f, 1, s, .const 1, by simp⟩)
  obtain ⟨u, b⟩ := exists_torus (x := right x) (y := right y) (n.1 <| .inr ·) fun f s => e (f ∘ right) (StarAlgebra.subset_adjoin _ _ ⟨1, f, .const 1, s, by simp⟩)
  obtain rfl : y = torus (Sum.elim t u) x := by ext ⟨i | i, j⟩; exacts [congrFun a ⟨i, j⟩, congrFun b ⟨i, j⟩]
  exact (s.2 (fun i => (n.1 i).elim fun j h => by rw [torus_apply] at h; exact left_ne_zero_of_mul h) x).symm

theorem Bounded.ext (h : Bounded B) (z : ∀ a ∈ basic S, ∀ b ∈ basic T, B (box a b) = 0) (m : δ ∈ basic _) : B δ = 0 := by
  obtain ⟨δ, b, rfl⟩ := m
  refine Basic.box_induction (P := fun a _ => B a = 0) b (by simp +contextual) fun f α β s a b => ?_
  rw [res_term]
  refine (h _ (box_basic a.mem b.mem)).of_products (fun f g s t => ?_) s
  have := z _ (mul_mem (Basic.fn s).mem a.mem) _ (mul_mem (Basic.fn t).mem b.mem)
  rw [fn_box, box_fn] at this
  simpa [against, mul_assoc]

theorem exists_product {u : Form S →ₗ[ℂ] ℂ} {v : Form T →ₗ[ℂ] ℂ} (h : IsCurrent u) (k : IsCurrent v) (pure : ∀ n ≠ -m, ∀ b ∈ basic T, b ∈ charge T n → v b = 0)
    (z : ∀ a ∈ closed S, a ∈ charge S m → u a = 0) : ∃ P, Bounded P ∧ (∀ a b, P (box a b) = u a * v b) ∧ ∀ δ ∈ closed _, δ ∈ charge _ 0 → P δ = 0 := by
  obtain ⟨Φ, gen, cl⟩ := exists_slant (S := S) k
  refine ⟨u ∘ₗ Φ, ?_, fun a b => ?_, fun δ c n => z _ (cl δ c) (mem_charge.2 fun w one => ?_)⟩
  · rintro _ ⟨δ, b, rfl⟩
    refine Basic.box_induction (P := fun a _ => IsMeasure (against _ a)) b (fun _ _ _ _ a b => by convert a.add b; ext; simp [against, mul_add]) fun g α β s a b => ?_
    obtain ⟨C, p, left⟩ := IsMeasure.bound (μ := against u _) (h.bounded _ a.mem)
    obtain ⟨D, q, right⟩ := IsMeasure.bound (μ := against v _) (k.bounded _ b.mem)
    obtain ⟨M, r, le⟩ := (isCompact_sphere.image_of_continuousOn fun x m => (s.smooth m.1).continuousAt.continuousWithinAt).isBounded.exists_pos_norm_le
    refine ⟨_, fun f t l => le_of_eq_of_le ?_ (left _ _ (mul_pos r q) ((t.mul s).mean (μ := against v (res β)) (k.bounded _ b.mem)) fun x m => right _ M r
      (((t.mul s).family m.1).elim fun _ h => h.2.smooth h.1) fun y n => (norm_mul_le_of_le (l _ (join_mem m.1 n.1))
        (le _ ⟨_, ⟨join_mem m.1 n.1, Sum.rec m.2 n.2⟩, rfl⟩)).trans_eq (one_mul M))⟩
    exact congrArg (‖u ·‖) (.trans (congrArg Φ (by simp [res_term, mul_assoc])) (gen (f * g) (res α) (res β)))
  · simpa [show mean (S := S) (against v b) 1 = algebraMap ℂ _ (v b) from funext fun _ => by simp [mean, against, ← Pi.one_def], ← Algebra.smul_def, mul_comm] using congrArg u (gen 1 a b)
  have nz : w ≠ 0 := by rintro rfl; simp at one
  suffices scale w (Φ δ) = w ^ m • Φ (scale w δ) by simpa [mem_charge.1 n w one]
  obtain ⟨δ, b, rfl⟩ := c
  refine b.1.box_induction (P := fun δ _ => scale w (Φ δ) = w ^ m • Φ (scale w δ)) (by simp +contextual) fun g α β s _ b => ?_
  rw [res_term, gen, map_mul, map_mul, scale_fn, scale_fn, scale_box, gen, ← smul_mul_assoc, ← map_smul res, ← map_smul fn]
  refine congrArg (· * _) (res_congr fun x c => congrArg (algebraMap ℂ (Ext _)) ?_)
  have (b) (h : b ∈ basic T) : v b = w ^ m * v (scale w b) := basic_induction h (by simp +contextual [mul_add]) fun n b h k => by
    by_cases e : n = -m
    · simp [mem_charge.1 k w one, e, zpow_ne_zero _ nz]
    · simp [mem_charge.1 k w one, pure n e b h k]
  exact (this _ (mul_mem (Basic.fn ((s.family c).elim fun _ h => h.2.smooth h.1)).mem b.mem)).trans (by simp [mean, against])

structure Simple (j : ℤ) (B : Form (S.prod T) →ₗ[ℂ] ℂ) : Prop where
  current : IsCurrent B
  neutral : ∀ m ≠ 0, ∀ a ∈ basic _, a ∈ charge _ m → B a = 0
  swap : ∀ m, ∀ a ∈ (basic S).toSubmodule ⊓ charge S m, ∀ a' ∈ (basic S).toSubmodule ⊓ charge S m,
    ∀ b ∈ (basic T).toSubmodule ⊓ charge T (-m), ∀ b' ∈ (basic T).toSubmodule ⊓ charge T (-m), B (box a b) * B (box a' b') = (-1) ^ (m + j) * (B (box a b') * B (box a' b))

theorem Simple.kills {j} (h : Simple j B) (z : ∀ m, ∀ a ∈ closed S, ∀ b ∈ closed T, a ∈ charge S m → b ∈ charge T (-m) → B (box a b) = 0)
    (c : δ ∈ closed _) (zero : δ ∈ charge _ 0) : B δ = 0 := by
  obtain ⟨cur, neutral, swap⟩ := h
  have even {m n a b} (h : a ∈ basic S) (k : b ∈ basic T) (p : a ∈ charge S m) (q : b ∈ charge T n) : B (box a b) = 0 ∨ n = -m ∧ (-1 : ℂ) ^ (m + j) = 1 := or_iff_not_imp_left.2 fun nz => by
    obtain rfl := eq_neg_of_add_eq_zero_right (by_contra fun n => nz (neutral _ n _ (box_basic h k) (box_charge p q)))
    simpa [nz] using swap m a ⟨h, p⟩ a ⟨h, p⟩ b ⟨k, q⟩ b ⟨k, q⟩
  have par {a b} (h : a ∈ basic S) (k : b ∈ basic T) : B (box (scale (-1) a) b) = ((-1) ^ j)⁻¹ * B (box a b) :=
    basic_induction h (by simp +contextual [mul_add]) fun m a h p => basic_induction k (by simp +contextual [mul_add]) fun n b k q => by
      obtain e | ⟨-, e⟩ := even h k p q
      · simp [mem_charge.1 p (-1), e]
      · simp [mem_charge.1 p (-1), eq_inv_of_mul_eq_one_left ((zpow_add₀ (by simp) ..).symm.trans e)]
  have stokes {α : Ambient S} {β : Ambient T} (h : Basic α) (k : Basic β) : B (box (res (d α)) (res β)) = 0 ∧ B (box (res α) (res (d β))) = 0 := by
    have a := cur.closed _ (box_exact h k)
    have b := cur.closed _ (box_exact h.par k)
    rw [show res (d fun x => Ext.scale (-1) (α x)) = (-1 : ℂ) • scale (-1) (res (d α)) from .trans (res_congr fun x m => by
      simpa using congr(-$(scale_d (h.smooth m).diff (-1))).symm) (map_smul res _ fun x => Ext.scale (-1) (d α x)), ← scale_res] at b
    simp only [smul_box, map_add, map_smul, par h.d_mem k.mem, par h.mem k.d_mem, scale_scale, neg_mul_neg, mul_one, scale_one, smul_eq_mul] at a b
    have : (-1 : ℂ) ^ j = 1 ∨ (-1 : ℂ) ^ j = -1 := by rw [neg_one_zpow_eq_ite]; split <;> simp
    obtain e | e := this <;> simp [e] at a b <;> grind
  have all (m) : ∃ P ∈ bounded _, P δ = 0 ∧ ∀ n n', ∀ a ∈ basic S, ∀ b ∈ basic T, a ∈ charge S n → b ∈ charge T n' → P (box a b) = if n = m then B (box a b) else 0 := by
    by_cases! e : ∀ n, ∀ a ∈ basic S, ∀ b ∈ basic T, a ∈ charge S m → b ∈ charge T n → B (box a b) = 0
    · exact ⟨0, zero_mem _, rfl, fun n n' a h b k p q => (ite_eq_right_iff.2 fun r : n = m => e n' a h b k (r ▸ p) q).symm⟩
    obtain ⟨n, a, h, b, k, p, q, nz⟩ := e
    obtain ⟨rfl, one⟩ := (even h k p q).resolve_left nz
    let u : Form S →ₗ[ℂ] ℂ := ⟨⟨fun a => B (box a b), by simp⟩, by simp⟩
    let v : Form T →ₗ[ℂ] ℂ := ⟨⟨fun b => B (box a b), by simp⟩, by simp⟩
    have cu : IsCurrent u := ⟨fun _ ⟨_, h, e⟩ => let ⟨_, k, f⟩ := k; e ▸ show B _ = 0 from f ▸ (stokes h k).1, fun a h => (cur.bounded _ (box_basic h k)).imp fun _ H f s l =>
      le_of_eq_of_le (congrArg (‖B ·‖) (fn_box f)) (H _ ((isMap_fst S T).smooth_comp s) fun x m => l _ ((isMap_fst S T).maps x m).1)⟩
    have cv : IsCurrent v := ⟨fun _ ⟨_, k, e⟩ => let ⟨_, h, f⟩ := h; e ▸ show B _ = 0 from f ▸ (stokes h k).2, fun a k => (cur.bounded _ (box_basic h k)).imp fun _ H f s l =>
      le_of_eq_of_le (congrArg (‖B ·‖) (box_fn f)) (H _ ((isMap_snd S T).smooth_comp s) fun x m => l _ ((isMap_snd S T).maps x m).1)⟩
    have pu (n) (ne : n ≠ m) (a) (h : a ∈ basic S) (p : a ∈ charge S n) : u a = 0 := (even h k p q).resolve_right (by omega)
    have pv (n) (ne : n ≠ -m) (b) (k : b ∈ basic T) (q : b ∈ charge T n) : v b = 0 := (even h k p q).resolve_right (by omega)
    obtain ⟨P, bd, z, val⟩ : ∃ P ∈ bounded _, P δ = 0 ∧ ∀ n n', ∀ a ∈ basic S, ∀ b ∈ basic T, a ∈ charge S n → b ∈ charge T n' → P (box a b) = u a * v b := by
      by_cases! e : ∀ a ∈ closed S, a ∈ charge S m → u a = 0
      · exact (exists_product cu cv pv e).imp fun _ h => ⟨h.1, h.2.2 _ c zero, by simp [h.2.1]⟩
      obtain ⟨a', h', p', n : B (box a' b) ≠ 0⟩ := e
      obtain ⟨P, bd, val, z⟩ := exists_product (m := -m) cv cu (by simpa using pu) fun b' k' q' => by
        simpa [z m _ h' b' k' p' q', one, n] using! swap m a ⟨h, p⟩ a' ⟨h'.imp fun _ => .imp_left And.left, p'⟩ b ⟨k, q⟩ b' ⟨k'.imp fun _ => .imp_left And.left, q'⟩
      have s : IsMap id (fun z => join (right z, left z) : AmbientAffineSpace (T.prod S) → _) := by
        convert isMap_rename (S := S.prod T) (T := T.prod S) (fun | ⟨.inl i, j⟩ => ⟨.inr i, j⟩ | ⟨.inr i, j⟩ => ⟨.inl i, j⟩) Sum.swap (by rintro ⟨_ | _, _⟩ <;> rfl)
          ?_ fun _ h => Sum.rec (h <| .inr ·) (h <| .inl ·) using 1
        · ext _ ⟨_ | _, _⟩ <;> rfl
        simp only [Blocks.ideal_prod, Ideal.map_le_iff_le_comap, sup_le_iff]
        exact ⟨fun f m => Ideal.mem_sup_right (by simpa using! Ideal.mem_map_of_mem _ m), fun f m => Ideal.mem_sup_left (by simpa using! Ideal.mem_map_of_mem _ m)⟩
      refine ⟨((-1 : ℂ) ^ (m * -m))⁻¹ • P ∘ₗ s.pull.toLinearMap, Submodule.smul_mem _ _ fun a h => (bd _ (s.pull_basic h)).imp fun _ H f t l => by
        simpa [against, s.pull_res] using H _ (s.smooth_comp t) fun x m => l _ (s.maps x m).1,
        smul_eq_zero_of_right (_ : ℂ) (z _ (s.pull_closed c) (s.pull_charge zero)), fun n n' a h b k p q => ?_⟩
      have : s.pull (box a b) = (-1 : ℂ) ^ (n * n') • box b a := by
        rw [box, map_mul, IsMap.pull_pull, IsMap.pull_pull]; exact charge_comm ((isMap_snd T S).pull_charge p) ((isMap_fst T S).pull_charge q)
      obtain e | e := ne_or_eq n m
      · simp [this, val, pu n e a h p]
      obtain f | f := ne_or_eq n' (-m)
      · simp [this, val, pv n' f b k q]
      simp [this, val, e, f, zpow_ne_zero, mul_comm (v b)]
    refine ⟨(B (box a b))⁻¹ • P, Submodule.smul_mem _ _ bd, by simp [z], fun n n' a' h' b' k' p' q' => ?_⟩
    rw [LinearMap.smul_apply, val n n' a' h' b' k' p' q', inv_smul_eq_iff₀ nz]
    obtain e | rfl := ne_or_eq n m
    · simp [e, pu n e a' h' p']
    obtain e | rfl := ne_or_eq n' (-n)
    · simp [pv n' e b' k' q', (even h' k' p' q').resolve_right (by omega)]
    simpa [one, u, v, mul_comm] using (swap n a ⟨h, p⟩ a' ⟨h', p'⟩ b ⟨k, q⟩ b' ⟨k', q'⟩).symm
  choose P bd z val using all
  obtain ⟨M, le, -⟩ := exists_charges S
  simpa [z] using Bounded.ext (sub_mem (show B ∈ bounded _ from cur.bounded) (sum_mem (t := M) fun m _ => bd m)) (δ := δ) (fun a h b k =>
    basic_induction k (by simp +contextual only [box_add, map_add, add_zero, implies_true]) fun n b k q =>
      le.trans (c := LinearMap.ker ((B - ∑ m ∈ M, P m) ∘ₗ ⟨⟨(box · b), by simp⟩, by simp⟩)) (iSup₂_le fun m mem a h => by simp [val _ m n a h.1 b k h.2 q, mem]) h)
    (c.imp fun _ => .imp_left And.left)

end Arakelov.Hodge
