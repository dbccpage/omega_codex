import Gln.GaussianModel.Cohomology.Window.PositiveTestSheaves.Images

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function TensorProduct
open Algebra.TensorProduct (includeRight)
variable {k E E' B S ι : Type} [Field k] [Ring E] [Algebra k E] [Ring E'] [Algebra k E'] [Ring B] [Algebra k B] [Ring S] [Algebra k S] [Norm S] [Neumann S] [Fintype ι]
  {Y : Variety k} [Y.Projective] {W : Window Y B}

theorem clMod_image_map {σ : E ⊗[k] B →ₐ[k] S} {τ : E' ⊗[k] B →ₐ[k] S} {φ : E' →ₐ[k] E} {t} (c c') (e : ∀ z b, τ (z ⊗ₜ b) = σ (φ z ⊗ₜ b)) (a : Matrix ι ι E') :
    W.clMod ((WindowAlgebraModule.ideal σ t c).image (a.map φ)) = W.clMod ((WindowAlgebraModule.ideal τ t c').image a) := by
  have m (v) : (WindowAlgebraModule.ideal τ t c').left.mat a v = (WindowAlgebraModule.ideal σ t c).left.mat (a.map φ) v := funext fun j => by
    rw [WindowAlgebraModule.mat_apply, WindowAlgebraModule.mat_apply]; exact Finset.sum_congr rfl fun i _ => Subtype.ext (congrArg (_ * ·) (e ..))
  obtain ⟨f, h, b⟩ := WindowAlgebraModule.exists_onto_sub (U := (WindowAlgebraModule.ideal τ t c').image a) ((WindowAlgebraModule.ideal σ t c).isHom_left (a.map φ)).range ((WindowAlgebraModule.ideal τ t c').left.mat a).range.subtype
    (fun b v => funext fun j => Subtype.ext (congrArg (_ * ·) (map_one φ ▸ e 1 b : τ (1 ⊗ₜ b) = σ (1 ⊗ₜ b)))) Subtype.val_injective
    (by rintro ⟨_, v, rfl⟩; exact ⟨v, (m v).symm⟩) (by rintro _ ⟨v, rfl⟩; exact ⟨⟨_, v, rfl⟩, m v⟩)
  exact (clMod_congr h b).symm

theorem regular_element {σ : E ⊗[k] B →ₐ[k] S} {t} (c) (T : E) (r : W.test.Regular ((WindowAlgebraModule.ideal σ t c).image (.of fun _ _ : Unit => T))) :
    W.Regular (σ.comp includeRight) (σ (T ⊗ₜ 1) * t) ∧ W.cl (σ.comp includeRight) (σ (T ⊗ₜ 1) * t) = W.clMod ((WindowAlgebraModule.ideal σ t c).image (.of fun _ _ : Unit => T)) := by
  have c' (b) : Commute (σ (T ⊗ₜ 1) * t) (σ.comp includeRight b) := (((Commute.one_right T).tmul (.one_left b)).map σ).mul_left (c _)
  let F := (WindowAlgebraModule.ideal σ t c).left.mat (.of fun _ _ : Unit => T)
  have m (v) : (F v ()).1 = (v ()).1 * σ (T ⊗ₜ 1) := by rw [WindowAlgebraModule.mat_apply, Fintype.sum_unique]; rfl
  obtain ⟨f, h, b⟩ := WindowAlgebraModule.exists_onto_sub (U := (WindowAlgebraModule.ideal σ t c).image (.of fun _ _ : Unit => T)) (WindowAlgebraModule.stable_span c') ((S ∙ t).subtype ∘ₗ LinearMap.proj (R := S) (φ := fun _ : Unit => S ∙ t) () ∘ₗ F.range.subtype)
    (fun _ _ => rfl) (fun _ _ e => Subtype.ext (funext fun _ => Subtype.ext (by exact e))) (by
      rintro ⟨_, v, rfl⟩
      obtain ⟨r, q⟩ := Submodule.mem_span_singleton.1 (v ()).2
      exact Submodule.mem_span_singleton.2 ⟨r, .trans (by rw [← q, smul_mul_assoc, (c _).eq]) (m v).symm⟩) fun y hy => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
      exact ⟨⟨_, fun _ => ⟨r • t, Submodule.mem_span_singleton.2 ⟨r, rfl⟩⟩, rfl⟩, (m _).trans (by rw [smul_mul_assoc, (c _).eq])⟩
  exact ⟨⟨c', (Test.regular_congr h b).1 r⟩, (cl_def _ c').trans (clMod_congr h b).symm⟩

variable [DecidableEq ι]

omit [Algebra k S] in
theorem exists_matrix_units [Nonempty ι] {y : S} (h : ‖y‖ = (Fintype.card ι : ℝ)⁻¹) :
    ∃ e : ι → ι → S, (∀ i j l m, e i j * e l m = if j = l then e i m else 0) ∧ ∑ i, e i i = 1 := by
  obtain ⟨φ⟩ := nonempty_equiv_of_realDim_eq (R := S) (M := ι → S ∙ y) (N := S) (by simp [h])
  have m (x : S) (i j) : x * φ (Pi.single j (φ.symm 1 i)) = φ (Pi.single j (φ.symm x i)) := by
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, ← Pi.smul_apply, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨fun i j => φ (Pi.single j (φ.symm 1 i)), fun i j l _ => ?_, by rw [← map_sum, Finset.univ_sum_single, φ.apply_symm_apply]⟩
  rw [m]; split_ifs with q <;> simp [q]

variable (k) in
theorem nonempty_matrix_map [Nonempty ι] {y : S} (h : ‖y‖ = (Fintype.card ι : ℝ)⁻¹) : Nonempty (Matrix ι ι k →ₐ[k] S) := by
  obtain ⟨e, mul, sum⟩ := exists_matrix_units h
  obtain ⟨f, val⟩ : ∃ f : Matrix ι ι k →ₗ[k] S, ∀ i j c, f (.single i j c) = c • e i j := ⟨Matrix.liftLinear ℕ fun i j => .toSpanSingleton k S (e i j), by simp⟩
  refine ⟨.ofLinearMap f (by rw [← Matrix.sum_single_one, map_sum]; simpa [val]) fun a b =>
    a.induction_on' (by simp) (by simp +contextual [add_mul]) fun i j _ => b.induction_on' (by simp) (by simp +contextual [mul_add]) fun l m _ => ?_⟩
  obtain rfl | q := eq_or_ne j l <;> simp [*, smul_smul, mul_comm]

def IsConjugateToScalar (a : Matrix ι ι E) (T : E) : Prop := ∃ θ : Matrix ι ι E, θ * θ = 1 ∧ T • θ = θ * a

theorem exists_isConjugateToScalar (a : Matrix ι ι E) (e : ι → ι → E) (mul : ∀ i j l m, e i j * e l m = if j = l then e i m else 0) (sum : ∑ i, e i i = 1)
    (c : ∀ i j l m, Commute (e i j) (a l m)) : ∃ T, IsConjugateToScalar a T :=
  ⟨∑ i, ∑ j, a i j * e i j, .of fun i j => e j i, by ext; simp [Matrix.mul_apply, mul, sum, Matrix.one_apply], by
    ext; simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc, mul, (c ..).eq]⟩

namespace IsConjugateToScalar
variable {a : Matrix ι ι E} {T : E} (h : IsConjugateToScalar a T)
include h

theorem out : ∃ θ : Matrix ι ι E, ∀ {Λ : Type} [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ E), Involutive (V.mat θ) ∧ ∀ v, V.mat a (V.mat θ v) = V.mat θ fun i => V.act T (v i) :=
  h.imp fun θ ⟨i, e⟩ _ _ _ V => ⟨fun v => by rw [V.mat_mat, i, Setting.mat_one], fun v => by rw [V.mat_mat, ← e]; ext; simp [V.mat_apply, V.act_mul]⟩

theorem flat [n : Nonempty ι] {d : Test E} (f : d.Flat k a) : d.Flat k (.of fun _ _ : Unit => T) := by
  obtain ⟨θ, H⟩ := h.out (k := k)
  obtain ⟨l, _, b, f⟩ := f
  refine ⟨l, inferInstance, .of fun p _ => (b * θ) p n.some, fun Λ _ _ V r v => ?_⟩
  obtain ⟨i, e⟩ := H V
  have q (w j) : V.mat (.of fun p (_ : Unit) => (b * θ) p n.some) w j = V.mat θ (V.mat b w) n.some := by rw [V.mat_mat, V.mat_apply, V.mat_apply]; rfl
  have one (v j) : V.mat (.of fun _ _ : Unit => T) v j = V.act T (v ()) := by simp [V.mat_apply]
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨w, o⟩ := (f r (V.mat θ fun _ => v ())).1 (by rw [e, ← one v (), z]; exact map_zero _)
    exact ⟨w, funext fun _ => by rw [q, o, i]⟩
  · rintro ⟨w, rfl⟩
    ext j
    rw [one, q]
    exact congrFun (i.injective (a₂ := 0) ((e (V.mat θ (V.mat b w))).symm.trans (by rw [i, (f r).apply_apply_eq_zero, map_zero]))) n.some

theorem exists_map (V : WindowAlgebraModule k S E) : ∃ (θ : Matrix ι ι E) (f : (ι → (V.mat (.of fun _ _ : Unit => T)).range) →ₗ[S] (V.mat a).range), Bijective f ∧
    ∀ v, (f v).1 = V.mat θ fun i => (v i).1 () := by
  obtain ⟨θ, H⟩ := h.out (k := k)
  obtain ⟨i, e⟩ := H V
  have one (v j) : V.mat (.of fun _ _ : Unit => T) v j = V.act T (v ()) := by simp [V.mat_apply]
  refine ⟨θ, (V.mat θ ∘ₗ (.proj () ∘ₗ (V.mat (.of fun _ _ : Unit => T)).range.subtype).compLeft ι).codRestrict _ fun v => ?_,
    ⟨fun _ _ q => funext fun j => Subtype.ext (funext fun _ => congrFun (i.injective (congrArg Subtype.val q)) j), ?_⟩, fun _ => rfl⟩
  · choose w q using fun j => (v j).2
    exact ⟨_, (e (w · ())).trans (congrArg _ (funext fun j => (one (w j) ()).symm.trans (congrFun (q j) ())))⟩
  · rintro ⟨_, v, rfl⟩
    obtain ⟨v, rfl⟩ := i.surjective v
    exact ⟨fun j => ⟨_, fun _ => v j, rfl⟩, Subtype.ext (.trans (congrArg (V.mat θ) (funext fun j => one (fun _ => v j) ())) (e v).symm)⟩

theorem linearMapRealRank_mat_eq_card_mul (V : WindowAlgebraModule k S E) [Module.Finite S V] : linearMapRealRank (V.mat a) = Fintype.card ι * linearMapRealRank (V.mat (.of fun _ _ : Unit => T)) :=
  let ⟨_, f, b, _⟩ := h.exists_map V
  (realModuleDim_congr (.ofBijective f b)).symm.trans (by simp [GaussianCohomology.linearMapRealRank])

theorem clMod {V : WindowAlgebraModule k S (E ⊗[k] B)} [Module.Finite S V] [Module.Projective S V] (r : W.test.Regular (V.image (.of fun _ _ : Unit => T))) :
    W.clMod (V.image a) = (Fintype.card ι : ℝ) • W.clMod (V.image (.of fun _ _ : Unit => T)) := by
  obtain ⟨θ, f, b, e⟩ := h.exists_map V.left
  rw [← clMod_congr (U := (V.image (.of fun _ _ : Unit => T)).pow ι) (V := V.image a) (f := f)
    (fun x v => Subtype.ext ((e _).trans ((V.isHom_left θ x fun i => (v i).1 ()).trans (congrArg _ (e v).symm)))) b, clMod_pi fun _ => r, Nat.cast_smul_eq_nsmul]
  exact Finset.sum_const _

end IsConjugateToScalar
end GaussianCohomology.Window
