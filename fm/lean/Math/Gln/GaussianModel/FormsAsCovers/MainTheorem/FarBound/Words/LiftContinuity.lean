import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LengthZeroMaps

noncomputable section

namespace FormsAsCovers.Summit.Far.Words.Rule

open FormsAsCovers.Bound.Flat Function

variable {A B ι : Type} {V V' : Values} {η δ : ℝ} {C : NNReal} (R : Rule A B) {X Y : Ops A V} {U W : Submodule V.R Y.M}

def LiftContinuousAt (C η : ℝ) (t : System A → ℝ) : Prop := ∀ ⦃V V'⦄ ⦃X : Ops A V⦄ ⦃Y : Ops A V'⦄ ⦃δ N : ℝ⦄, 0 < N → Onto .univ 0 (N • t) Y.type → Near .univ δ X.type Y.type →
  R.len X ≤ R.len Y + C * (δ + N * η)

theorem len_prod (X Y : Ops A V) : R.len X + R.len Y ≤ R.len (X.prod Y) := by
  have key {W : Fin 3 → Ops A V} {f g p} (a : (W 0).IsHom (W 1) .univ f) (b : (W 1).IsHom (W 2) .univ g) (c : (W 1).IsHom (W 0) .univ p) (e : Exact f g) (o : Surjective g)
      (one : p ∘ₗ f = 1) : R.len (W 0) + R.len (W 2) ≤ R.len (W 1) := by
    obtain ⟨s, h⟩ := R.nonempty W
    have eq (i) : R.len (W i) = (s.obj i).space.len := by simpa using (R.len_eq h one_pos (one_smul ℝ (W i).type).symm).symm
    have x := codim_eq (s.map 1 2 g)
    have y := dim_map_le (s.map 1 0 p) (s.map 0 1 f).range
    rw [codim_onto _ (s.onto b o), (s.exact a b e o).linearMap_ker_eq] at x
    rw [← LinearMap.range_comp, ← s.map_comp a c, one, s.map_id, Module.End.one_eq_id, LinearMap.range_id, Mod.dim_top] at y
    linarith [eq 0, eq 1, eq 2]
  have a : X.IsHom (X.prod Y) .univ (.inl V.R X.M Y.M) := fun g _ _ => Prod.ext rfl (Y.op g).map_zero.symm
  have b : (X.prod Y).IsHom Y .univ (.snd V.R X.M Y.M) := fun _ _ _ => rfl
  have c : (X.prod Y).IsHom X .univ (.fst V.R X.M Y.M) := fun _ _ _ => rfl
  have e : Exact (LinearMap.inl V.R X.M Y.M) (LinearMap.snd V.R X.M Y.M) := .inl_snd
  exact key (W := ![X, X.prod Y, Y]) a b c e Prod.snd_surjective rfl

theorem _root_.FormsAsCovers.Summit.Far.Words.Ops.type_comap_smul {G : Type} {X : Ops G V} {Y : Ops G V'} {r : ℝ} (e : X.type = r • Y.type) (j : A → G) :
    (X.comap j).type = r • (Y.comap j).type := funext fun p => by
  rw [Pi.smul_apply, X.type_subst (.of <| j ·) (by simp), Y.type_subst (.of <| j ·) (by simp), e]; rfl

theorem len_pi {n} (Z : Fin n → Ops A V) : ∑ i, R.len (Z i) ≤ R.len (.pi Z) := by
  induction n with
  | zero => simpa using R.len_mem.1
  | succ n h =>
    grw [Fin.sum_univ_succ, h, R.len_prod]
    exact R.len_le_of_onto (X := .pi Z) (f := (Fin.consLinearEquiv V.R (Z · |>.M)).symm.toLinearMap) (fun _ _ _ => rfl) (LinearEquiv.surjective _)

theorem len_modular (u : Y.Stable U) (w : Y.Stable W) : R.len u.sub + R.len w.sub ≤ R.len (u.sup w).sub + R.len (u.inf w).sub := by
  let f : ↥(U ⊓ W) →ₗ[V.R] U × W := (Submodule.inclusion inf_le_left).prod (-Submodule.inclusion inf_le_right)
  let g : U × W →ₗ[V.R] ↥(U ⊔ W) := (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)
  have e : Exact f g := fun x => ⟨fun z => have z : x.1.1 + x.2.1 = 0 := congrArg Subtype.val z
    ⟨⟨x.1, x.1.2, eq_neg_of_add_eq_zero_left z ▸ neg_mem x.2.2⟩, Prod.ext rfl (Subtype.ext (neg_eq_of_add_eq_zero_right z))⟩, fun ⟨v, e⟩ => e ▸ Subtype.ext (add_neg_cancel v.1)⟩
  linarith [R.len_prod u.sub w.sub, (R.len_exact (X := (u.inf w).sub) (Y := u.sub.prod w.sub) (Z := (u.sup w).sub) (f := f) (g := g)
    (fun a _ v => Prod.ext rfl (Subtype.ext ((Y.op a).map_neg v.1).symm)) (fun a _ v => Subtype.ext ((Y.op a).map_add v.1.1 v.2.1).symm) e
    fun v => let ⟨a, p, b, q, e⟩ := Submodule.mem_sup.1 v.2; ⟨(⟨a, p⟩, ⟨b, q⟩), Subtype.ext e⟩).2]

theorem len_le_image {f} (h : X.IsHom Y .univ f) : R.len X ≤ R.len (Ops.Stable.top.map h).sub + R.C * X.space.dim f.ker := by
  have k : X.Stable f.ker := Ops.Stable.bot.comap h
  linarith! [(R.len_mem (X := k.sub)).2, (R.len_exact k.subtype (Z := (Ops.Stable.top.map h).sub) (g := f.codRestrict (.map f ⊤) fun x => ⟨x, trivial, rfl⟩)
    (fun a m v => Subtype.ext (h a m v)) (fun v => Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map f v)) fun ⟨_, x, _, e⟩ => ⟨x, Subtype.ext e⟩).2]

variable {R}

theorem liftContinuousAt_pi [Fintype ι] {Z : ι → Ops A V} (le : R.C ≤ C) (zero : ∀ ⦃V⦄ (Y : Ops A V), (∀ a x, Y.op a x = 0) → R.len Y = 0) (pos : 0 ≤ η)
    (h : ∀ i, R.LiftContinuousAt C η (Z i).type ∨ ∀ a, (Z i).op a = 0) : R.LiftContinuousAt (3 * C) (Fintype.card ι * η) (Ops.pi Z).type := fun _ _ X Y δ N p onto near => by
  classical
  have q := inv_pos.2 p
  obtain ⟨⟨_, X₁, x₁⟩, _, Y₁, y₁⟩ := And.intro (X.exists_scale q.le) (Y.exists_scale q.le)
  have hall {V V' δ} {X : Ops A V} {Y : Ops A V'} (h : Onto .univ δ X.type Y.type) (p) : X.type p ≤ Y.type p + (X.space.len - Y.space.len + δ) := by
    linarith [p.subst_univ ▸ h p, X.type_one, Y.type_one]
  obtain ⟨_, X₂, Y₂, f, x₂, y₂, hom, ker⟩ := X₁.exists_hom Y₁ (hall (x₁.type ▸ y₁.type ▸ near.onto.smul q.le))
  let M (i : Option ι) := i.elim (Ops.pi Z) Z
  let M' (b : Bool) := cond b X₂ Y₂
  obtain ⟨U, F, F', π, lin, small⟩ := exists_embed (M · |>.space) (M' · |>.space) (i := none) (k := false) (M none).op (M' false).op
    (hall (X := Ops.pi Z) (Y := Y₂) (δ := 0) (by simpa [y₂.type, y₁.type, p.ne'] using onto.smul q.le))
  have pass {I V} {M : I → Ops A V} (F : Embed U (M · |>.space)) {i j f} (h : (M i).IsHom (M j) .univ f) : (F.ops i (M i).op).IsHom (F.ops j (M j).op) .univ (F.map i j f) :=
    fun g m => LinearMap.congr_fun ((F.map_comp ((M i).op g) f).symm.trans ((congrArg _ (LinearMap.ext (h g m))).trans (F.map_comp f ((M j).op g))))
  let Y₃ := F'.ops false (M' false).op
  let g (i) := π ∘ₗ F.map (some i) none (.single V.R (Z · |>.M) i)
  have each (i) : (F.ops (some i) (M (some i)).op).IsHom Y₃ .univ (g i) := lin.comp (pass F (i := some i) (j := none) (Ops.isHom_single Z i))
  have y₃ : Y₃.Like 1 Y₂ := F'.like false (M' false).op
  have x₃ : (F'.ops true (M' true).op).Like 1 X₂ := F'.like true (M' true).op
  have key (s : Finset ι) : ∀ ⦃W⦄ (w : Y₃.Stable W), π.range ≤ W ⊔ ⨆ i ∈ s, .map (g i) ⊤ → R.len w.sub ≤ R.len Y₃ + C * (Y₃.space.len - Y₃.space.dim W + s.card * η) := by
    induction s using Finset.induction with
    | empty =>
      intro W w l
      have full : Y₃.space.dim W = Y₃.space.len := (Y₃.space.dim_le W).antisymm <| by
        linarith [Y₃.space.dim_mono (show π.range ≤ W by simpa using l), codim_eq π, codim.eq_1 π, y₃.len,
          show (F.obj none).len = 1 * (Ops.pi Z).space.len from (F.like none (M none).op).len]
      have := Ops.IsHom.type_eq (X := w.sub) (Y := Y₃) (f := W.subtype) w.subtype ⟨sub_nonpos.2 (full.ge.trans (Y₃.space.dim_mono W.range_subtype.ge)), full.le⟩
      simp [full, R.len_congr one_pos (this.trans (one_smul ..).symm)]
    | insert i s no ih =>
      intro W w l
      have u := Ops.Stable.top.map (each i)
      replace ih := ih (w.sup u) (by rwa [Finset.iSup_insert, ← sup_assoc] at l)
      have like : (F.ops (some i) (M (some i)).op).Like 1 (Z i) := F.like (some i) (M (some i)).op
      have less := sub_nonneg.2 (Y₃.space.dim_mono (inf_le_right (a := W) (b := .map (g i) ⊤)))
      suffices R.len (w.inf u).sub ≤ R.len u.sub + C * (Y₃.space.dim (.map (g i) ⊤) - Y₃.space.dim (W ⊓ .map (g i) ⊤) + 1 * η) by
        rw [Mod.dim_sup] at ih
        rw [Finset.card_insert_of_notMem no, Nat.cast_succ]; linarith [R.len_modular w u]
      obtain firm | z := h i
      · let j : (w.inf u).sub.M →ₗ[U.R] u.sub.M := Submodule.inclusion inf_le_right
        have k : (w.inf u).sub.space.dim j.ker = 0 := (congrArg _ (Submodule.ker_inclusion ..)).trans (Mod.dim_bot _)
        let e : (F.obj (some i)).M →ₗ[U.R] u.sub.M := (g i).codRestrict (.map (g i) ⊤) fun x => ⟨x, trivial, rfl⟩
        have o : Surjective e := fun ⟨_, x, _, e⟩ => ⟨x, Subtype.ext e⟩
        have : (F.ops (some i) (M (some i)).op).IsHom u.sub .univ e := fun a m v => Subtype.ext (each i a m v)
        refine firm one_pos (like.type ▸ this.onto.weaken (codim_onto e o).le)
          (Ops.IsHom.near (f := j) (fun _ _ _ => rfl) (k.trans_le less) ((codim_eq j).trans (by rw [k, add_zero]; rfl)).le)
      · rw [zero (w.inf u).sub]
        · have := (R.len_mem (X := u.sub)).1; positivity
        rintro a ⟨_, -, v, -, rfl⟩
        have := like.zero (.of a) (by simp [z])
        rw [Ops.act_of] at this
        exact Subtype.ext ((each i a trivial v).symm.trans (by rw [this]; exact (g i).map_zero))
  replace key := key .univ (Ops.Stable.top.map (pass F' (i := true) (j := false) hom)) <| le_sup_of_le_right <| by
    rintro _ ⟨v, rfl⟩
    have one : ∑ i, .single V.R (Z · |>.M) i ∘ₗ .proj (φ := (Z · |>.M)) i = 1 := LinearMap.ext (by simp [Finset.univ_sum_single])
    have sum : ∑ i, F.map (some i) none (.single V.R (Z · |>.M) i) ∘ₗ F.map none (some i) (.proj (φ := (Z · |>.M)) i) = 1 :=
      (Finset.sum_congr rfl fun i _ => (F.map_comp ..).symm).trans <| (map_sum ..).symm.trans <|
        .trans (congrArg (F.map none none) one) (F.map_id none)
    rw [← Module.End.one_apply (R := U.R) v, ← sum, LinearMap.sum_apply, map_sum]
    exact Submodule.sum_mem_biSup fun i _ => ⟨_, trivial, rfl⟩
  have first := (R.len_le_image (pass F' (i := true) (j := false) hom)).trans (add_le_add key (mul_le_mul_of_nonneg_right (NNReal.coe_mono le) (Mod.dim_nonneg ..)))
  have rk : Y₃.space.dim (F'.map true false f).range = Y₂.space.dim f.range := F'.rank (i := true) (j := false) f
  have size : Y₃.space.len - Y₃.space.dim (.map (F'.map true false f) ⊤) + (F'.obj true).dim (F'.map true false f).ker ≤ 3 * (N⁻¹ * δ) := by
    rw [Submodule.map_top]
    linarith [codim_eq f, codim.eq_1 f, codim_eq (F'.map true false f), codim.eq_1 (F'.map true false f), x₁.len, x₂.len, x₃.len, y₁.len, y₂.len, y₃.len,
      mul_le_mul_of_nonneg_left (show X.space.len ≤ Y.space.len + δ by simpa using near.len) q.le]
  rw [R.len_congr one_pos x₃.type, R.len_congr one_pos x₂.type, R.len_congr q x₁.type, R.len_congr one_pos y₃.type, R.len_congr one_pos y₂.type, R.len_congr q y₁.type] at first
  refine le_of_mul_le_mul_left ?_ q
  linarith! [mul_le_mul_of_nonneg_left size C.coe_nonneg, inv_mul_cancel_left₀ p.ne' (C * (Fintype.card ι * η)), show 0 ≤ C * (Fintype.card ι * η) by positivity]

theorem LiftContinuousAt.weaken {t} {C C' : ℝ} (h : R.LiftContinuousAt C η t) (p : 0 ≤ C) (z : 0 ≤ η) (a : C ≤ C') (b : η ≤ δ) : R.LiftContinuousAt C' δ t := fun _ _ X Y γ N pos onto near => by
  have : 0 ≤ γ := by linarith [near.onto.corank_le (one_mem _)]
  exact (h pos onto near).trans (by gcongr; linarith)

theorem LiftContinuousAt.len_le {X : Ops A V'} {C} (h : R.LiftContinuousAt C η Y.type) (near : Near .univ δ X.type Y.type) : R.len X ≤ R.len Y + C * (δ + η) := by
  simpa using h one_pos (by simpa using .refl) near

end FormsAsCovers.Summit.Far.Words.Rule
