import Gln.GaussianModel.Cohomology.Window.Test

namespace GaussianCohomology.Test
open Function TensorProduct WindowAlgebraModule
variable (k : Type) {Λ B B' : Type} [CommRing k] [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [Ring B'] [Algebra k B'] {l m n m' n' : Type}
  [Fintype l] [Fintype m] [Fintype m'] (d : Test B) {d' : Test B'} (b : Matrix l m B) (a : Matrix m n B) {a' : Matrix m' n' B'}

def Pure : Prop := ∀ ⦃Λ : Type⦄ [Ring Λ] [Algebra k Λ] ⦃U V : WindowAlgebraModule k Λ B⦄ ⦃f⦄, U.IsHom V f → Injective f → d.Regular U → d.Regular V →
  ∀ v u, (∀ j, V.mat a v j = f (u j)) → ∃ w, U.mat a w = u

def Resolves : Prop := ∀ ⦃Λ : Type⦄ [Ring Λ] [Algebra k Λ] ⦃V : WindowAlgebraModule k Λ B⦄, d.Regular V → Exact (V.mat b) (V.mat a)

def Flat : Prop := ∃ (l : Type) (_ : Fintype l) (b : Matrix l m B), d.Resolves k b a

def Resolved : Prop := ∃ (l : Type) (_ : Fintype l) (b : Matrix l m B), d.Resolves k b a ∧ d.Flat k b

variable {k d b a}

theorem Resolved.flat (h : d.Resolved k a) : d.Flat k a := let ⟨l, i, b, h, _⟩ := h; ⟨l, i, b, h⟩

theorem Resolves.pure_left (h : d.Resolves k b a) : d.Pure k b := fun _ _ _ U V f hf i hU hV v u e =>
  (h hU u).1 <| funext fun j => i <| by simp [hf.mat, ← e, (h hV).apply_apply_eq_zero]

theorem Flat.pure (h : d.Flat k a) : d.Pure k a := fun _ _ _ U V f hf i hU hV v u e => by
  obtain ⟨l, _, b, h⟩ := h
  obtain ⟨Q, g, s⟩ : ∃ Q g, Short U V Q f g := ⟨V.quot _ hf.range, _, hf, V.isHom_mkQ _ _, i, f.exact_map_mkQ_range, Submodule.mkQ_surjective _⟩
  obtain ⟨x, hx⟩ := (h (s.regular₃ hU hV) fun i => g (v i)).1 (by ext; simp [← s.right.mat, e, s.exact.apply_apply_eq_zero])
  choose y hy using fun i => s.surj (x i)
  choose w hw using fun i => (s.exact ((v - V.mat b y) i)).1 (by simp [s.right.mat, hy, hx])
  exact ⟨w, funext fun j => i (by simp only [hf.mat, hw]; change V.mat _ (_ - _) j = _; simp [(h hV).apply_apply_eq_zero, e])⟩

theorem Pure.exact (h : d.Pure k a) {V : WindowAlgebraModule k Λ B} (hV : d.Regular V) {δ : V →ₗ[Λ] V} (hδ : V.IsHom V δ) (e : Exact δ δ) (v : m → V)
    (z : ∀ j, δ (V.mat a v j) = 0) : ∃ w, ∀ j, δ (V.mat a w j) = V.mat a v j := by
  obtain ⟨w, hw⟩ := h (V.isHom_subtype _ hδ.range) Subtype.val_injective (hV.range hδ e) hV v (fun j => ⟨_, (e _).1 (z j)⟩) fun _ => rfl
  choose x hx using fun i => (w i).2
  exact ⟨x, fun j => by simpa [val_mat, hδ.mat, hx] using congr(($hw j).1)⟩

theorem Pure.regular_image (h : d.Pure k a) {V : WindowAlgebraModule k Λ (B ⊗[k] B')} (hV : d.Regular V.left) (hV' : d'.Regular V.right) : d'.Regular (V.image a) := by
  intro v z
  choose x hx using fun i => (v i).2
  have q (j) : (V.left.pow d'.idx).mat a (fun i p => x p i) j = fun p => (v p).1 j := by ext p; rw [mat_pi, hx]
  have r (v : d'.idx → V.image a) (p j) : ((V.image a).mat d'.mat v p).1 j = V.right.mat d'.mat (fun p => (v p).1 j) p := by rw [val_mat, mat_pi]
  obtain ⟨w, hw⟩ := h.exact (hV.pow _) (V.isHom_right d'.mat) (regular_iff_exact.1 hV') (fun i p => x p i) fun j => by ext p; rw [q, ← r, z]; rfl
  refine ⟨fun p => ⟨_, fun i => w i p, rfl⟩, ?_⟩
  ext p j
  simpa only [r, q, funext (mat_pi a (fun _ => V.left) w j)] using congrFun (hw j) p

theorem _root_.GaussianCohomology.WindowAlgebraModule.mat_comm (V : WindowAlgebraModule k Λ (B ⊗[k] B')) (a : Matrix m n B) (a' : Matrix m' n' B') (v : m → m' → V) (j j') :
    V.right.mat a' (fun i' => V.left.mat a (v · i') j) j' = V.left.mat a (fun i => V.right.mat a' (v i) j') j := by
  simpa [mat_apply, act_tmul, act_tmul'] using Finset.sum_comm

theorem Resolves.solve {l' : Type} [Fintype l'] {b' : Matrix l' m' B'} (h : d.Resolves k b a) (h' : d'.Resolves k b' a') {V : WindowAlgebraModule k Λ (B ⊗[k] B')}
    (hV : d.Regular V.left) (hV' : d'.Regular V.right) (v : m → m' → V) (z : ∀ j j', V.right.mat a' (fun i' => V.left.mat a (v · i') j) j' = 0) :
    ∃ (y : m' → l → V) (x : l' → m → V), ∀ i i', V.left.mat b (y i') i + V.right.mat b' (x · i) i' = v i i' := by
  obtain ⟨w, hw⟩ := (h' ((Flat.pure ⟨l, _, b, h⟩).regular_image hV hV') fun i' => ⟨_, (v · i'), rfl⟩).1 (by ext j' j; rw [val_mat, mat_pi]; exact z j j')
  choose x hx using fun i => (w i).2
  choose y hy using fun i' => (h hV ((v · i') - fun i => V.right.mat b' (x · i) i')).1 <| by
    ext j
    have := congr(($hw i').1 j)
    rw [val_mat, mat_pi] at this
    simp [← mat_comm, hx, this]
  exact ⟨y, x, by simp [hy]⟩

theorem Resolved.prod (h : d.Resolved k a) (h' : d'.Resolved k a') :
    (d.prod k d').Resolved k (.of fun (i : m × m') (j : n × n') => a i.1 j.1 ⊗ₜ[k] a' i.2 j.2) := by
  classical
  obtain ⟨l, _, b, h, p, _, c, g⟩ := h
  obtain ⟨l', _, b', h', p', _, c', g'⟩ := h'
  let L {l m n : Type} (b : Matrix l m B) (i : l × n) (j : m × n) : B ⊗[k] B' := if i.2 = j.2 then b i.1 j.1 ⊗ₜ 1 else 0
  let R {l m n : Type} (b : Matrix l m B') (i : n × l) (j : n × m) : B ⊗[k] B' := if i.1 = j.1 then 1 ⊗ₜ b i.2 j.2 else 0
  have eb (Λ) [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ (B ⊗[k] B')) (w i i') : V.mat (.of (Sum.elim (L b) (R b'))) w (i, i') =
      V.left.mat b (fun p => w (.inl (p, i'))) i + V.right.mat b' (fun p => w (.inr (i, p))) i' := by
    simp [L, R, mat_apply, Fintype.sum_prod_type, apply_ite V.act, DFunLike.ite_apply]
  refine ⟨_, inferInstance, .of (Sum.elim (L b) (R b')), fun Λ _ _ V hV v => ?_, p × m' ⊕ m × p' ⊕ l × l', inferInstance,
    .of (Sum.elim (fun i => Sum.elim (L c i) 0) (Sum.elim (fun i => Sum.elim 0 (R c' i)) fun i => Sum.elim (-R b' i) (L b i))), fun Λ _ _ V hV v => ?_⟩
    <;> obtain ⟨hV, hV'⟩ := regular_prod.1 hV
  · have ea (v j j') : V.mat (.of fun (i : m × m') (j : n × n') => a i.1 j.1 ⊗ₜ[k] a' i.2 j.2) v (j, j') =
        V.right.mat a' (fun i' => V.left.mat a (fun i => v (i, i')) j) j' := by simp [mat_apply, act_tmul', Fintype.sum_prod_type_right]
    refine ⟨fun z => ?_, ?_⟩
    · obtain ⟨y, x, e⟩ := h.solve h' hV hV' (fun i i' => v (i, i')) (by simp [← ea, z])
      exact ⟨Sum.elim (fun p => y p.2 p.1) fun p => x p.2 p.1, by ext ⟨i, i'⟩; simp [eb, e]⟩
    · rintro ⟨w, rfl⟩
      ext ⟨j, j'⟩
      simp only [ea, eb, ← Pi.add_def, map_add, (h hV).apply_apply_eq_zero, zero_add, ← mat_comm]
      exact congrFun ((h' hV').apply_apply_eq_zero _) j'
  generalize hc : Matrix.of (Sum.elim _ (Sum.elim _ _)) = C
  have e₁ (w i i') : V.mat C w (.inl (i, i')) = V.left.mat c (fun p => w (.inl (p, i'))) i - V.right.mat b' (fun p => w (.inr (.inr (i, p)))) i' := by
    simp [← hc, L, R, mat_apply, Fintype.sum_prod_type, apply_ite V.act, DFunLike.ite_apply, sub_eq_add_neg]
  have e₂ (w i i') : V.mat C w (.inr (i, i')) = V.right.mat c' (fun p => w (.inr (.inl (i, p)))) i' + V.left.mat b (fun p => w (.inr (.inr (p, i')))) i := by
    simp [← hc, L, R, mat_apply, Fintype.sum_prod_type, apply_ite V.act, DFunLike.ite_apply]
  refine ⟨fun z => ?_, ?_⟩
  · have z (i i') := eq_neg_of_add_eq_zero_right ((eb Λ V v i i').symm.trans (congrFun z _))
    obtain ⟨y, x, e⟩ := h.solve g' hV hV' (fun i i' => v (.inr (i, i'))) fun j j' => by
      simp only [mat_comm, z, ← Pi.neg_def, map_neg, (h hV).apply_apply_eq_zero]; simp
    choose w hw using fun i' => (g hV ((fun i => v (.inl (i, i'))) + fun i => V.right.mat b' (y · i) i')).1 <| by
      ext i
      have := z i i'
      simp only [← e, ← Pi.add_def, map_add, (g' hV').apply_apply_eq_zero, add_zero, mat_comm] at this
      simp [this]
    exact ⟨Sum.elim (fun p => w p.2 p.1) (Sum.elim (fun p => x p.2 p.1) fun p => y p.2 p.1), by ext (⟨i, i'⟩ | ⟨i, i'⟩) <;> simp [e₁, e₂, hw, ← e, add_comm]⟩
  · rintro ⟨w, rfl⟩
    ext ⟨j, j'⟩
    simp only [eb, e₁, e₂, ← Pi.add_def, ← Pi.sub_def, map_add, map_sub, (g hV).apply_apply_eq_zero, (g' hV').apply_apply_eq_zero]
    simp [mat_comm]

theorem _root_.GaussianCohomology.WindowAlgebraModule.mat_submatrix (V : WindowAlgebraModule k Λ B) (e : m' ≃ m) (f : n' → n) (v : m → V) : V.mat (a.submatrix e f) (v ∘ e) = V.mat a v ∘ f := by
  ext; simp [mat_apply, ← e.sum_comp]

theorem Resolves.submatrix {l' : Type} [Fintype l'] (h : d.Resolves k b a) (c : l' ≃ l) (e : m' ≃ m) (f : n' ≃ n) : d.Resolves k (b.submatrix c e) (a.submatrix e f) :=
  fun Λ _ _ V hV => e.injective.surjective_comp_right.forall.2 fun v => by
    rw [Set.mem_range, c.injective.surjective_comp_right.exists]
    simp only [V.mat_submatrix, e.surjective.right_cancellable]
    exact (f.surjective.right_cancellable (g₂ := 0)).trans (h hV v)

theorem Resolved.submatrix (h : d.Resolved k a) (e : m' ≃ m) (f : n' ≃ n) : d.Resolved k (a.submatrix e f) :=
  let ⟨l, _, _, h, p, _, _, g⟩ := h; ⟨l, _, _, h.submatrix (.refl l) e f, p, _, _, g.submatrix (.refl p) _ _⟩

variable (d d') in
def Respects (φ : B →ₐ[k] B') : Prop := ∀ ⦃Λ : Type⦄ [Ring Λ] [Algebra k Λ] ⦃V : WindowAlgebraModule k Λ B'⦄, d'.Regular V → d.Regular (V.comap φ)

theorem respects_left : d.Respects (d.prod k d') (Algebra.TensorProduct.includeLeft (S := k)) := fun _ _ _ _ h => (regular_prod.1 h).1
theorem respects_right : d'.Respects (d.prod k d') Algebra.TensorProduct.includeRight := fun _ _ _ _ h => (regular_prod.1 h).2

variable {φ : B →ₐ[k] B'}

theorem Pure.map (h : d.Pure k a) (r : d.Respects d' φ) : d'.Pure k (a.map φ) :=
  fun _ _ _ U V _ hf i hU hV => h (U := U.comap φ) (V := V.comap φ) (fun _ => hf _) i (r hU) (r hV)

theorem Resolves.map (h : d.Resolves k b a) (r : d.Respects d' φ) : d'.Resolves k (b.map φ) (a.map φ) := fun _ _ _ _ hV => h (r hV)

theorem Flat.map (h : d.Flat k a) (r : d.Respects d' φ) : d'.Flat k (a.map φ) := let ⟨l, i, _, h⟩ := h; ⟨l, i, _, h.map r⟩

theorem Resolved.map (h : d.Resolved k a) (r : d.Respects d' φ) : d'.Resolved k (a.map φ) := let ⟨l, i, _, h, g⟩ := h; ⟨l, i, _, h.map r, g.map r⟩

end GaussianCohomology.Test
