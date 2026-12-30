import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Basic

open Function Filter Topology Discrete CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X]
  [EntropyCone X] {Γ Δ Θ α : Type} [Finite Γ] [Finite Δ] [Finite Θ] [AddCommGroup Γ]
  {x x' y y' z u : CenteredFamily X Γ} {E E' D : SampleSpace → Γ} {Z : SampleSpace → α} {v : X}
      {ϱ : ℝ≥0} {δ δ' : ℝ}

section Nonempty

variable [Nonempty Δ] [Nonempty Θ]

def LeAlong (f : Δ → Γ) (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) (δ : ℝ := 0) : Prop :=
  ∀ ⦃E D⦄, Uniform (pair E D) → dist (x (E + f ∘ D) ∔ y D) (x E ∔ y D) ≤ δ

instance instLE : LE (CenteredFamily X Γ) := ⟨(LeAlong (AddMonoidHom.id Γ) · ·)⟩

section Along

variable {f f' : Δ → Γ} {y y' : CenteredFamily X Δ}

omit [Finite Γ] [Finite Δ] [Nonempty Δ] in
theorem bijective_shear (f : Δ → Γ) : Bijective fun q : Γ × Δ => (q.1 + f q.2, q.2) :=
  (Equiv.prodCongrLeft fun d => .addRight (f d)).bijective

omit [Finite Γ] [Finite Δ] [Nonempty Δ] in
theorem isBalanced_shear (f : Δ → Γ) : IsBalanced fun q : Γ × Δ => (q.1 + f q.2, q.2) :=
  .of_bijective (bijective_shear f)

theorem leAlong_iff_dist :
    LeAlong f x y δ ↔ dist ((x.prod y).comap _ (isBalanced_shear f)) (x.prod y) ≤ δ := by
  have eval {E D} (h : Uniform (pair E D)) : dist (x (E + f ∘ D) ∔ y D) (x E ∔ y D) =
      dist ((x.prod y).comap _ (isBalanced_shear f)) (x.prod y) := by
    rw [← dist_apply _ _ (pair E D), comap_apply _ _ _ h, prod_pair h]
    exact congrArg (dist · _) (prod_pair (h.shear f)).symm
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  exact ⟨fun le => (eval h).ge.trans (le h), fun le _ _ h => (eval h).le.trans le⟩

theorem leAlong_iff_comap_shear_prod_eq :
    LeAlong f x y ↔ (x.prod y).comap _ (isBalanced_shear f) = x.prod y :=
  leAlong_iff_dist.trans dist_le_zero

theorem isClosed_leAlong :
    IsClosed {q : CenteredFamily X Γ × CenteredFamily X Δ | LeAlong f q.1 q.2} := by
  simp only [leAlong_iff_comap_shear_prod_eq, prod]
  exact isClosed_eq (by fun_prop) (by fun_prop)

namespace LeAlong

theorem eq (h : LeAlong f x y) {E D} (hED : Uniform (pair E D)) : x (E + f ∘ D) ∔ y D = x E ∔ y D :=
  dist_le_zero.1 (h hED)

theorem zero : LeAlong 0 x y := fun _ _ _ => by simp

theorem zero_left : LeAlong f 0 y := fun _ _ _ => by simp

theorem sub (h : LeAlong f x y) (h' : LeAlong f' x y δ) : LeAlong (f - f') x y δ := by
  intro E D hED
  have back := h' (hED.shear (f - f'))
  rwa [Pi.sub_comp, add_assoc, sub_add_cancel, h.eq hED, dist_comm, ← Pi.sub_comp] at back

theorem neg (h : LeAlong f x y δ) : LeAlong (-f) x y δ := by simpa using zero.sub h

theorem add (h : LeAlong f x y) (h' : LeAlong f' x y δ) : LeAlong (f + f') x y δ := by
  simpa using h.sub h'.neg

theorem zsmul (h : LeAlong f x y) (m : ℤ) : LeAlong (m • f) x y :=
  (AddSubgroup.ofSub {f | LeAlong f x y} ⟨0, zero⟩ fun _ hf _ hf' => add hf (neg hf')).zsmul_mem h m

section

variable (h : LeAlong f x y δ)
include h

theorem nonneg : 0 ≤ δ := dist_nonneg.trans (leAlong_iff_dist.1 h)

theorem mono (le : δ ≤ δ') : LeAlong f x y δ' := fun _ _ hED => (h hED).trans le

theorem of_dist : LeAlong f x' y' (δ + 2 * (dist x x' + dist y y')) := by
  rw [leAlong_iff_dist] at *
  grw [dist_triangle4 _ ((x.prod y).comap _ (isBalanced_shear f)) (x.prod y), h, dist_comap,
    dist_comm, dist_prod_le]
  linarith

theorem congr (eq : ∀ d, f d = f' d) : LeAlong f' x y δ := funext eq ▸ h

theorem smul_mul (c : ℝ≥0) : LeAlong f (c • x) (c • y) (c * δ) := fun E D hED => by
  simp only [nnreal_smul_apply, ← smul_coneAdd]
  grw [dist_smul_smul, h hED]

theorem comap_right {π : Θ → Δ} (hπ : IsBalanced π) : LeAlong (f ∘ π) x (y.comap π hπ) δ :=
  fun E D hED => by
  rw [comap_apply _ _ _ hED.snd]
  exact h (hED.comp (isBalanced_id.prodMap hπ))

theorem comap_left {Γ' : Type} [Finite Γ'] [AddCommGroup Γ'] {F : Δ → Γ'} (π : Γ' →+ Γ)
    (hπ : IsBalanced π) (comm : π ∘ F = f) : LeAlong F (x.comap π hπ) y δ := fun E D hED => by
  rw [comap_apply _ _ _ (hED.shear F).fst, comap_apply _ _ _ hED.fst, map_comp_add,
    ← comp_assoc, comm]
  exact h (hED.comp (hπ.prodMap isBalanced_id))

theorem comap {Γ' : Type} [Finite Γ'] [AddCommGroup Γ'] {F : Θ → Γ'} {π' : Θ → Δ} (π : Γ' →+ Γ)
    (hπ : IsBalanced π) (hπ' : IsBalanced π') (comm : π ∘ F = f ∘ π') :
    LeAlong F (x.comap π hπ) (y.comap π' hπ') δ :=
  (h.comap_right hπ').comap_left π hπ comm

theorem coneAdd (h' : LeAlong f x' y' δ') : LeAlong f (x ∔ x') (y ∔ y') (δ + δ') := by
  rw [leAlong_iff_dist] at *
  grw [← prod_add_prod, comap_add, dist_coneAdd_coneAdd_le, h, h']

theorem leAlong_coneAdd (h' : LeAlong f x' y') : LeAlong f (x ∔ x') (y ∔ y') δ := by
  simpa using h.coneAdd h'

theorem coneAdd_right (y' : CenteredFamily X Δ) : LeAlong f x (y ∔ y') δ := by
  simpa using h.coneAdd zero_left

theorem coneAdd_left (y' : CenteredFamily X Δ) : LeAlong f x (y' ∔ y) δ :=
  coneAdd_comm y y' ▸ h.coneAdd_right y'

theorem prod_fst {w : CenteredFamily X Θ} :
    LeAlong (f ∘ Prod.fst) x (y.prod w) δ := (h.comap_right _).coneAdd_right _

theorem prod_snd {w : CenteredFamily X Θ} :
    LeAlong (f ∘ Prod.snd) x (w.prod y) δ := (h.comap_right _).coneAdd_left _

theorem map_left {Γ' : Type} [Finite Γ'] [AddCommGroup Γ'] (π : Γ →+ Γ') (hπ : IsBalanced π) :
    LeAlong (π ∘ f) (x.map π hπ) y δ := by
  grw [leAlong_iff_dist, ← map_prod,
    ← map_comap_comm_of_bijective (hf' := hπ.prodMap isBalanced_id) _ (isBalanced_shear f)
    (bijective_shear (π ∘ f)) (funext (by simp)), dist_map_le, leAlong_iff_dist.1 h]

end

theorem map_right {f : Θ → Γ} {π : Δ → Θ} {hπ : IsBalanced π} (h : LeAlong (f ∘ π) x y δ) :
    LeAlong f x (y.map π hπ) δ := by
  grw [leAlong_iff_dist, ← prod_map,
    ← map_comap_comm_of_bijective (hf' := isBalanced_id.prodMap hπ) _ (isBalanced_shear (f ∘ π))
    (bijective_shear f) (funext (by simp)), dist_map_le, leAlong_iff_dist.1 h]

theorem smul (h : LeAlong f x y) (c : ℝ≥0) : LeAlong f (c • x) (c • y) := by
  simpa using h.smul_mul c

end LeAlong

end Along

theorem zero_le (x : CenteredFamily X Γ) : 0 ≤ x := .zero_left

theorem one_leAlong_infoComp (κ : α → Γ) (ζ : Θ → α) : LeAlong (κ ∘ ζ) 1 (infoComp X ζ) :=
  fun E D hED => by
    simpa [hED.fst, (hED.shear _).fst, infoComp_apply _ hED.snd] using!
      info_add_comp_coneAdd_info hED.fst (hED.independent.comp id ζ) κ

theorem one_le_one : (1 : CenteredFamily X Γ) ≤ 1 := one_leAlong_infoComp id id

@[gcongr] theorem smul_le_smul (h : x ≤ y) (c : ℝ≥0) : c • x ≤ c • y := h.smul c

theorem leAlong_const_mul_of_le {q : ℕ} [NeZero q] {x y : CenteredFamily X (ZMod q)} (h : x ≤ y)
    (c : ZMod q) :
    LeAlong (c * ·) x y := by
  simpa [Pi.smul_def] using h.zsmul c.val

@[gcongr] theorem smul_mono {a b : ℝ≥0} (hab : a ≤ b) (h : x ≤ y) : a • x ≤ b • y := by
  obtain ⟨t, rfl⟩ := exists_add_of_le hab
  exact smul_coneAdd_smul a t y ▸ (h.smul a).coneAdd_right _

@[gcongr] theorem coneAdd_le_coneAdd (h : x ≤ y) (h' : x' ≤ y') : x ∔ x' ≤ y ∔ y' :=
  h.leAlong_coneAdd h'

end Nonempty

variable [AddCommGroup Δ] [Nonempty Θ]

@[gcongr] theorem comap_le_comap {x y : CenteredFamily X Δ} (h : x ≤ y) (f : Γ →+ Δ)
    (hf : IsBalanced f) :
    x.comap f hf ≤ y.comap f hf :=
  h.comap f hf hf rfl

section Prod

variable {y : CenteredFamily X Δ} {w : CenteredFamily X Θ} {f : Θ → Γ} {g : Θ → Δ}

theorem LeAlong.prod_left (h : LeAlong f x w) (h' : LeAlong g y w δ) :
    LeAlong (fun d => (f d, g d)) (x.prod y) w δ := by
  have left : LeAlong (f ·, 0) (x.prod y) (w ∔ 0) :=
    (h.comap_left (.fst Γ Δ) _ rfl).leAlong_coneAdd (zero.comap_left (.snd Γ Δ) _ rfl)
  have right : LeAlong (0, g ·) (x.prod y) (0 ∔ w) (0 + δ) :=
    (zero.comap_left (.fst Γ Δ) _ rfl).coneAdd (h'.comap_left (.snd Γ Δ) _ rfl)
  simp only [coneAdd_zero, zero_coneAdd, zero_add] at left right
  exact (left.add right).congr (by simp)

omit [AddCommGroup Δ] in
theorem LeAlong.prod_right [Nonempty Δ] {y : CenteredFamily X Δ} {g : Δ → Γ} (h : LeAlong g x y)
    (h' : LeAlong f x w) :
    LeAlong (fun d => g d.1 + f d.2) x (y.prod w) :=
  h.prod_fst.add h'.prod_snd

theorem LeAlong.prod {Θ' : Type} [Finite Θ'] [Nonempty Θ'] {w' : CenteredFamily X Θ'} {g : Θ' → Δ}
    (h : LeAlong f x w) (h' : LeAlong g y w') : LeAlong (Prod.map f g) (x.prod y) (w.prod w') :=
  h.prod_fst.prod_left h'.prod_snd

@[gcongr] theorem prod_le_prod {y' : CenteredFamily X Δ} (h : x ≤ x') (h' : y ≤ y') :
    x.prod y ≤ x'.prod y' :=
  (h.prod h' :)

end Prod

section

variable {y : CenteredFamily X Δ} {z : CenteredFamily X Θ} {g : Δ →+ Γ} {f : Θ → Δ}

omit [Finite Γ] [Finite Δ] in
theorem isBalanced_coprod (g : Δ →+ Γ) : IsBalanced ((AddMonoidHom.id Γ).coprod g) :=
  isBalanced_fst.comp (isBalanced_shear g)

variable (x y g) in
noncomputable def meetAlong : CenteredFamily X Γ := (x.prod y).map _ (isBalanced_coprod g)

theorem LeAlong.dist_meetAlong_le (h : LeAlong g x y δ) : dist x (x.meetAlong y g) ≤ δ := by
  have sheared : ((x.prod y).comap _ (isBalanced_shear g)).map _ (isBalanced_coprod g) = x :=
    (map_comp_comap isBalanced_fst (isBalanced_shear g)).trans mapFst_prod
  nth_rw 1 [← sheared]
  exact (dist_map_le ..).trans (leAlong_iff_dist.1 h)

theorem LeAlong.meetAlong (h : LeAlong f y z) : LeAlong (g ∘ f) (x.meetAlong y g) z :=
  ((zero.prod_left h).map_left _ _).congr (by simp)

theorem LeAlong.trans (h : LeAlong g x y) (h' : LeAlong f y z) : LeAlong (g ∘ f) x z :=
  dist_le_zero.1 h.dist_meetAlong_le ▸ h'.meetAlong

end

omit [AddCommGroup Δ] in
@[gcongr] theorem LeAlong.of_le_left {f : Θ → Γ} {w : CenteredFamily X Θ} (h : x ≤ y) :
    LeAlong f y w → LeAlong f x w :=
  LeAlong.trans (g := .id Γ) h

@[gcongr] theorem LeAlong.of_le_right {g : Γ →+ Δ} {w : CenteredFamily X Δ} (h : x ≤ y) :
    LeAlong g w x → LeAlong g w y :=
  (·.trans h)

@[gcongr] theorem le_trans (h : x ≤ y) : y ≤ z → x ≤ z := LeAlong.of_le_left h

@[gcongr] theorem le_trans' (h : y ≤ z) : x ≤ y → x ≤ z := (le_trans · h)

instance : IsTrans (CenteredFamily X Γ) (· ≤ ·) := ⟨fun _ _ _ => le_trans⟩

theorem leAlong_infoComp (h : x ≤ ϱ • 1) (κ : α → Γ) (ζ : Θ → α) :
    LeAlong (κ ∘ ζ) x (ϱ • infoComp X ζ) :=
  .of_le_left h ((one_leAlong_infoComp κ ζ).smul ϱ)

theorem leAlong_smul_one (h : x ≤ ϱ • 1) (κ : Θ → Γ) : LeAlong κ x (ϱ • 1) :=
  leAlong_infoComp h κ id

theorem LeAlong.inner_add_inner_le {f : Θ → Γ} {y : CenteredFamily X Θ} {p q : CenteredFamily X Γ}
    (h : LeAlong f x y)
    (le : p ≤ q) (bounded : q ≤ ϱ • 1) (hf : IsBalanced f) : ⟪x, q⟫ + ⟪y, p.comap f hf⟫ ≤
      ⟪x, p.comap Neg.neg (.of_bijective neg_bijective)⟫ + ⟪y, q.comap f hf⟫ := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Θ
  let A := f ∘ D
  let S := E + A
  have neg : IsBalanced (Neg.neg : Γ → Γ) := .of_bijective neg_bijective
  set p' := p.comap _ neg
  set n : CenteredFamily X Γ := ϱ • 1
  have hEA : Uniform (pair E A) := hED.comp (isBalanced_id.prodMap hf)
  have S_eq : S = A + E := add_comm E A
  have hES : Uniform (pair E S) := S_eq ▸ (hEA.swap.shear id).swap
  have move_p := calc p A ∔ q S
    _ = p (-E + S) ∔ q S := by rw [neg_add_cancel_left]
    _ = p (-E) ∔ q S := le.eq (hES.comp (neg.prodMap isBalanced_id))
    _ = p' E ∔ q S := congrArg (· ∔ q S) (comap_apply p _ neg hED.fst).symm
  have move_q : q (A + E) ∔ (p' ∔ n) E = q A ∔ (p' ∔ n) E := (bounded.coneAdd_left p').eq hEA.swap
  have moved := calc q S ∔ p A ∔ n E
    _ = p' E ∔ q S ∔ (n E ∔ 0) := by rw [coneAdd_comm (q S), move_p, coneAdd_zero]
    _ = (p' ∔ n) E ∔ (q S ∔ 0) :=
        p'.coneAdd_coneAdd n hED.fst hES.independent (q.dependsOnVar hES.snd) (.zero S)
    _ = (p' ∔ n) E ∔ q A := by rw [coneAdd_zero, coneAdd_comm _ (q S), S_eq, move_q, coneAdd_comm]
  have y_on_D : DependsOnVar (y D) D := y.dependsOnVar hED.snd
  have on_D (r : CenteredFamily X Γ) : DependsOnVar (r A) D :=
    comap_apply r f hf hED.snd ▸ (r.comap f hf).dependsOnVar hED.snd
  have inner_eq (r : CenteredFamily X Γ) : ⟪y D, r A⟫ = ⟪y, r.comap f hf⟫ := by
    rw [← comap_apply r f hf hED.snd, inner_apply]
  calc ⟪x, q⟫ + ⟪y, p.comap f hf⟫
    _ = ⟪x S ∔ y D, q S ∔ p A⟫ := by
        rw [x.inner_coneAdd_coneAdd q hES.snd (hED.shear f).independent y_on_D (on_D p), inner_eq]
    _ = ⟪x E ∔ y D, q S ∔ p A⟫ := by rw [h.eq hED]
    _ ≤ ⟪x, p'⟫ + ⟪y D, q A⟫ :=
        x.inner_le_of_coneAdd_smul_one_eq p' hED.fst hED.independent y_on_D (on_D q) moved
    _ = ⟪x, p'⟫ + ⟪y, q.comap f hf⟫ := by rw [inner_eq]

theorem LeAlong.inner_le_inner_comap {f : Θ → Γ} {y : CenteredFamily X Θ} (h : LeAlong f x y)
    (hu : u ≤ ϱ • 1) (hf : IsBalanced f) : ⟪u, x⟫ ≤ ⟪u.comap f hf, y⟫ := by
  simpa [inner_comm u, inner_comm _ y] using h.inner_add_inner_le (zero_le u) hu hf

end CenteredFamily

export CenteredFamily (LeAlong)

end ModP
