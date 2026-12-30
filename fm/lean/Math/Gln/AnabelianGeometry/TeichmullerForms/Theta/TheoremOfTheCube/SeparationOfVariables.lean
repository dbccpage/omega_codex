import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.ZeroOneLaw

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Cube
open Filter Nil

section algebra
variable {U V : Type} {A A' : Subalgebra Qbar (U → Qbar)} {B : Subalgebra Qbar (V → Qbar)} {f g : U → Qbar}

theorem const_mem (A : Subalgebra Qbar (U → Qbar)) (c : Qbar) : (fun _ => c) ∈ A := A.algebraMap_mem c

theorem fun_mul_mem (hf : f ∈ A) (hg : g ∈ A) : (fun x => f x * g x) ∈ A := mul_mem hf hg

theorem fun_sum_mem {ι : Type} [Fintype ι] {f : ι → U → Qbar} (h : ∀ i, f i ∈ A) : (fun x => ∑ i, f i x) ∈ A :=
  Finset.sum_fn _ f ▸ sum_mem fun i _ => h i

theorem mem_of_eq (hf : f ∈ A) (h : ∀ x, g x = f x) : g ∈ A := funext h ▸ hf

theorem eval_mem {ι : Type} {f : U → ι → Qbar} (h : ∀ i, (f · i) ∈ A) (P : MvPolynomial ι Qbar) :
    (fun x => P.eval (f x)) ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using const_mem A c
  | add _ _ h h' => exact mem_of_eq (add_mem h h') (by simp)
  | mul_X _ i h' => exact mem_of_eq (mul_mem h' (h i)) (by simp)

variable (A B) in
def tensor : Subalgebra Qbar (U × V → Qbar) where
  carrier := {f | ∃ (ι : Type) (_ : Fintype ι) (α : ι → U → Qbar) (β : ι → V → Qbar),
    (∀ i, α i ∈ A) ∧ (∀ i, β i ∈ B) ∧ f = fun z => ∑ i, α i z.1 * β i z.2}
  add_mem' := by
    rintro _ _ ⟨ι, _, α, β, hα, hβ, rfl⟩ ⟨ι', _, α', β', hα', hβ', rfl⟩
    exact ⟨ι ⊕ ι', inferInstance, Sum.elim α α', Sum.elim β β', Sum.rec hα hα', Sum.rec hβ hβ', by ext; simp⟩
  mul_mem' := by
    rintro _ _ ⟨ι, _, α, β, hα, hβ, rfl⟩ ⟨ι', _, α', β', hα', hβ', rfl⟩
    exact ⟨ι × ι', inferInstance, _, _, fun i => mul_mem (hα i.1) (hα' i.2), fun i => mul_mem (hβ i.1) (hβ' i.2),
      by ext; simp [Fintype.sum_prod_type, Finset.sum_mul_sum, mul_mul_mul_comm]⟩
  algebraMap_mem' c := ⟨Unit, inferInstance, _, _, fun _ => const_mem A c, fun _ => one_mem B, by ext; simp⟩

theorem fst_mem_tensor (hf : f ∈ A) : (fun z => f z.1) ∈ tensor A B :=
  ⟨Unit, inferInstance, _, _, fun _ => hf, fun _ => one_mem B, by simp⟩

theorem snd_mem_tensor (hf : f ∈ A) : (fun z => f z.2) ∈ tensor B A :=
  ⟨Unit, inferInstance, _, _, fun _ => one_mem B, fun _ => hf, by simp⟩

theorem comp_mem_of_mem_tensor {W : Type} {S : Subalgebra Qbar (W → Qbar)} {f : U × V → Qbar}
    (hf : f ∈ tensor A B) (x : W → U) (y : W → V) (hA : ∀ α ∈ A, (fun z => α (x z)) ∈ S)
    (hB : ∀ β ∈ B, (fun z => β (y z)) ∈ S) : (fun z => f (x z, y z)) ∈ S := by
  obtain ⟨ι, _, α, β, hα, hβ, rfl⟩ := hf
  exact fun_sum_mem fun i => fun_mul_mem (hA _ (hα i)) (hB _ (hβ i))

theorem exists_independent {f : U × V → Qbar} (hf : f ∈ tensor A B) (l : Filter V) :
    ∃ (ι : Type) (_ : Fintype ι) (α : ι → U → Qbar) (β : ι → V → Qbar), (∀ i, α i ∈ A) ∧ (∀ i, β i ∈ B) ∧
      (∀ q : ι → Qbar, (∀ᶠ y in l, ∑ i, q i * β i y = 0) → q = 0) ∧
      ∀ᶠ y in l, ∀ x, f (x, y) = ∑ i, α i x * β i y := by
  obtain ⟨ι, _, α, β, hα, hβ, rfl⟩ := hf
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' Qbar fun i => (β i : Germ l Qbar)
  let := Fintype.ofInjective a ha
  have key (q : κ → Qbar) : ∑ j, q j • (β (a j) : Germ l Qbar) = ↑fun y => ∑ j, q j * β (a j) y := by
    rw [← Finset.sum_fn, Germ.coe_sum]
    rfl
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.subset_span ⟨i, rfl⟩))
  refine ⟨κ, this, fun j x => ∑ i, α i x * c i j, fun j => β (a j),
    fun j => fun_sum_mem fun i => fun_mul_mem (hα i) (const_mem ..), fun j => hβ _,
    fun q hq => funext (Fintype.linearIndependent_iff.1 hi q ((key q).trans (Germ.coe_eq.2 hq))), ?_⟩
  filter_upwards [eventually_all.2 fun i => Germ.coe_eq.1 ((key _).symm.trans (hc i))] with y hy x
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hy]

variable [AddCommGroup U] [AddCommGroup V]

theorem tendsto_conull (φ : V → U) (hφ : Function.Surjective φ)
    (h : ∀ x y, φ (x + y) = φ x + φ y := by intros; simp <;> abel) : Tendsto φ (conull V) (conull U) :=
  (map_conull (.mk' φ h) hφ).le

theorem tendsto_fst_conull : Tendsto Prod.fst (conull (U × V)) (conull U) := tendsto_conull _ Prod.fst_surjective

theorem tendsto_snd_conull : Tendsto Prod.snd (conull (U × V)) (conull V) := tendsto_conull _ Prod.snd_surjective

theorem tendsto_sum_conull : Tendsto (fun z => z.1 + z.2) (conull (U × U)) (conull U) :=
  tendsto_conull _ fun y => ⟨(y, 0), add_zero y⟩

variable (A) in
def ratios : Subalgebra Qbar (U → Qbar) where
  carrier := {f | ∃ N ∈ A, ∃ D ∈ A, ∀ᶠ y in conull U, D y ≠ 0 ∧ f y = N y / D y}
  add_mem' := fun ⟨_, hN, _, hD, h⟩ ⟨_, hN', _, hD', h'⟩ =>
    ⟨_, add_mem (mul_mem hN hD') (mul_mem hD hN'), _, mul_mem hD hD',
      (h.and h').mono fun y h => by simp [h, div_add_div]⟩
  mul_mem' := fun ⟨_, hN, _, hD, h⟩ ⟨_, hN', _, hD', h'⟩ =>
    ⟨_, mul_mem hN hN', _, mul_mem hD hD', (h.and h').mono fun y h => by simp [h, div_mul_div_comm]⟩
  algebraMap_mem' c := ⟨_, const_mem A c, _, one_mem A, by simp⟩

theorem le_ratios : A ≤ ratios A := fun f hf => ⟨f, hf, _, one_mem A, by simp⟩

theorem ratios_ratios_le : ratios (ratios A) ≤ ratios A := fun _ ⟨_, ⟨_, h₁, _, h₂, h⟩, _, ⟨_, h₃, _, h₄, h'⟩, k⟩ =>
  ⟨_, mul_mem h₁ h₄, _, mul_mem h₂ h₃, by
    filter_upwards [h, h', k] with y h h' k
    rw [h.2, h'.2, div_div_div_eq, div_ne_zero_iff] at k
    exact ⟨mul_ne_zero h.1 k.1.1, k.2⟩⟩

theorem comp_mem_ratios (hf : f ∈ ratios A) {φ : V → U} (hφ : Tendsto φ (conull V) (conull U))
    (h : ∀ g ∈ A, (fun y => g (φ y)) ∈ B) : (fun y => f (φ y)) ∈ ratios B :=
  let ⟨N, hN, D, hD, k⟩ := hf; ⟨_, h N hN, _, h D hD, hφ.eventually k⟩

end algebra

variable {p : ℕ} [Fact p.Prime] {U V : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] U] [FiniteDimensional ℚ_[p] V]
  {f g : U × V → Qbar}

theorem isFraction_of_mem_tensor {A : Subalgebra Qbar (U → Qbar)} {B : Subalgebra Qbar (V → Qbar)}
    (hA : ∀ f ∈ A, IsFraction p f) (hB : ∀ f ∈ B, IsFraction p f) : ∀ f ∈ tensor A B, IsFraction p f := by
  rintro _ ⟨ι, _, α, β, hα, hβ, rfl⟩
  exact .sum fun i _ => ((hA _ (hα i)).comp (.fst _ U V)).mul ((hB _ (hβ i)).comp (.snd _ U V))

theorem isFraction_slice (hf : IsFraction p f) (y : V) : IsFraction p fun x => f (x, y) := by
  simpa using (hf.translate (0, y)).comp (.inl _ U V)

theorem slices_eq (hf : IsFraction p f) (hg : IsFraction p g) (h : ∀ᶠ z in conull _, f z = g z) :
    ∀ᶠ y in conull V, ∀ᶠ x in conull U, f (x, y) = g (x, y) := by
  simpa only [sub_eq_zero, h, true_iff] using (hf.sub hg).eventually_prod_iff

theorem slices_ne (hf : IsFraction p f) (h : ∀ᶠ z in conull _, f z ≠ 0) :
    ∀ᶠ y in conull V, ∀ᶠ x in conull U, f (x, y) ≠ 0 :=
  (slices_eq (hf.mul hf.inv) (isFraction_const p 1) (h.mono fun _ => mul_inv_cancel₀)).mono fun _ h =>
    h.mono fun _ => left_ne_zero_of_mul_eq_one

theorem slices_div {N D : U × V → Qbar} (hf : IsFraction p f) (hN : IsFraction p N) (hD : IsFraction p D)
    (h : ∀ᶠ z in conull _, D z ≠ 0 ∧ f z = N z / D z) :
    ∀ᶠ y in conull V, ∀ᶠ x in conull U, D (x, y) ≠ 0 ∧ f (x, y) = N (x, y) / D (x, y) := by
  simp only [eventually_and] at h ⊢
  exact ⟨slices_ne hD h.1, slices_eq hf (hN.div hD) h.2⟩

theorem comp_add_mem_ratios {f : U → Qbar} (hf : IsFraction p f) (h : HasAdditionTheorem f)
    (φ ψ : V →ₗ[ℚ_[p]] U) (hs : Function.Surjective (φ + ψ)) {S : Subalgebra Qbar (V → Qbar)}
    (hφ : ∀ a, (fun y => f (φ y + a)) ∈ S) (hψ : ∀ a, (fun y => f (ψ y + a)) ∈ S) :
    (fun y => f (φ y + ψ y)) ∈ ratios S := by
  obtain ⟨N, D, h⟩ := h
  let χ : V × U →ₗ[ℚ_[p]] U × U := (φ.coprod .id).prod (ψ.coprod (-.id))
  have hχ : Function.Surjective χ := fun z => by
    obtain ⟨y, hy⟩ := hs (z.1 + z.2)
    refine ⟨(y, z.1 - φ y), Prod.ext (by simp [χ]) ?_⟩
    change ψ y + -(z.1 - φ y) = _
    rw [eq_sub_of_add_eq' hy.symm, LinearMap.add_apply]
    abel
  let v (z : V × U) := Sum.elim (fun a => f ((χ z).1 + a)) fun a => f ((χ z).2 + a)
  have hv : ∀ i, IsFraction p (v · i) :=
    Sum.rec (fun a => (hf.translate a).comp (φ.coprod .id)) fun a => (hf.translate a).comp (ψ.coprod (-.id))
  obtain ⟨b, hb⟩ := (slices_div ((hf.comp (.coprod .id .id)).comp χ) (.eval hv N) (.eval hv D)
    ((tendsto_conull χ hχ χ.map_add).eventually h)).exists
  have hS : ∀ i, (fun y => v (y, b) i) ∈ S := by simp [v, χ, add_assoc, hφ, hψ]
  refine ⟨_, eval_mem hS N, _, eval_mem hS D, hb.mono fun y hy => ⟨hy.1, .trans (congrArg f ?_) hy.2⟩⟩
  simp [χ, add_add_add_comm _ b]

theorem mem_ratios_of_slices (hf : IsFraction p f) (h : HasAdditionTheorem f) {S : Subalgebra Qbar (U × V → Qbar)}
    (h₁ : ∀ a b, (fun z => f (z.1 + a, b)) ∈ S) (h₂ : ∀ a b, (fun z => f (a, z.2 + b)) ∈ S) : f ∈ ratios S := by
  simpa using comp_add_mem_ratios hf h (.prodMap .id 0) (.prodMap 0 .id) (fun z => ⟨z, by simp⟩) (S := S)
    (by simpa using h₁) (by simpa using h₂)

end MainClauses.AnabelianReciprocity.Forms.Theta.Cube
