import Gln.GaussianModel.Ramanujan.Lifting.NineLemma
import Gln.GaussianModel.Ramanujan.Variety.Defs

namespace ArthurParameters.Tower

open CategoryTheory Limits Module Function RamanujanBound

noncomputable section

set_option linter.unusedSectionVars false

variable {k : Type} [Field k] {V V' V'' : Type} [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  [AddCommGroup V''] [Module k V''] [Module.Finite k V''] {C D : Type*} [Category C] [Category D]

theorem exists_inner (l : V →ₗ[k] V') : ∃ t : V' →ₗ[k] V, ∀ v, l (t (l v)) = l v := by
  obtain ⟨r, e⟩ := l.rangeRestrict.exists_rightInverse_of_surjective l.range_rangeRestrict
  obtain ⟨t, rfl⟩ := r.exists_extend
  exact ⟨t, fun v => congr(($e (l.rangeRestrict v)).1)⟩

section

variable [Preadditive C] [Preadditive D] {A A' Z Z' T : C} {s : k → (A ⟶ A)} {s' : k → (A' ⟶ A')}

variable (V) in
structure Copies (s : k → (A ⟶ A)) (Z : C) where
  ι : V →+ (A ⟶ Z)
  π : Fin (finrank k V) → (Z ⟶ A)
  ι_smul (c v) : ι (c • v) = s c ≫ ι v
  ι_π (v a) : ι v ≫ π a = s ((finBasis k V).repr v a)
  total : ∑ a, π a ≫ ι (finBasis k V a) = 𝟙 Z

namespace Copies

variable (V) in
def sum [HasFiniteBiproducts C] (add : ∀ a b, s (a + b) = s a + s b) (one : s 1 = 𝟙 _) (mul : ∀ a b, s (a * b) = s a ≫ s b) :
    Copies V s (⨁ fun _ : Fin (finrank k V) => A) where
  ι := .mk' (fun v => biproduct.lift fun a => s ((finBasis k V).repr v a)) fun _ _ => by ext; simp [add]
  π := biproduct.π _
  ι_smul _ _ := by ext; simp [mul]
  ι_π := by simp
  total := biproduct.hom_ext _ _ fun a => by
    have : s 0 = 0 := by simpa using add 0 0
    rw [Preadditive.sum_comp, Fintype.sum_eq_single a fun b n => by simp [n, this]]; simp [one]

variable (c : Copies V s Z) (c' : Copies V' s' Z')

@[simps] def map (F : C ⥤ D) [F.Additive] : Copies V (fun c => F.map (s c)) (F.obj Z) :=
  ⟨F.mapAddHom.comp c.ι, fun a => F.map (c.π a), by simp [c.ι_smul], by simp [← F.map_comp, c.ι_π], by simpa using F.congr_map c.total⟩

theorem ext {f g : Z ⟶ T} (h : ∀ v, c.ι v ≫ f = c.ι v ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← c.total]; simp only [Preadditive.sum_comp, Category.assoc, h]

def hom (f : A ⟶ A') (l : V →ₗ[k] V') : Z ⟶ Z' := ∑ a, c.π a ≫ f ≫ c'.ι (l (finBasis k V a))

@[reassoc] theorem ι_hom {f : A ⟶ A'} (h : ∀ a, s a ≫ f = f ≫ s' a) (l v) : c.ι v ≫ c.hom c' f l = f ≫ c'.ι (l v) := by
  conv_rhs => rw [← (finBasis k V).sum_repr v]
  simp only [hom, Preadditive.comp_sum, reassoc_of% c.ι_π, reassoc_of% h, map_sum, map_smul, c'.ι_smul]

@[reassoc] theorem ι_hom_id (c' : Copies V' s Z') (l v) : c.ι v ≫ c.hom c' (𝟙 A) l = c'.ι (l v) := by rw [ι_hom] <;> simp

@[reassoc] theorem comp_π (c' : Copies V s' Z') {f : A ⟶ A'} (h : ∀ a, s a ≫ f = f ≫ s' a) {u : Z ⟶ Z'} (e : ∀ v, c.ι v ≫ u = f ≫ c'.ι v) (a) :
    u ≫ c'.π a = c.π a ≫ f := c.ext fun v => by rw [reassoc_of% e, ι_π, reassoc_of% c.ι_π, h]

theorem epi {f : A ⟶ A'} [Epi f] {l : V → V'} (onto : Surjective l) {u : Z ⟶ Z'} (e : ∀ v, c.ι v ≫ u = f ≫ c'.ι (l v)) : Epi u :=
  ⟨fun _ _ w => c'.ext (onto.forall.2 fun v => by rw [← cancel_epi f, ← reassoc_of% e, ← reassoc_of% e, w])⟩

theorem mono (c' : Copies V s' Z') {f : A ⟶ A'} [Mono f] (h : ∀ a, s a ≫ f = f ≫ s' a) {u : Z ⟶ Z'} (e : ∀ v, c.ι v ≫ u = f ≫ c'.ι v) : Mono u :=
  Preadditive.mono_of_cancel_zero _ fun x z => by
    have this a : x ≫ c.π a = 0 := zero_of_comp_mono f (by rw [Category.assoc, ← c.comp_π c' h e, reassoc_of% z, zero_comp])
    simpa [Preadditive.comp_sum, reassoc_of% this] using (x ≫= c.total).symm

theorem mono' (c' : Copies V' s Z') {l : V →ₗ[k] V'} (i : Injective l) {u : Z ⟶ Z'} (e : ∀ v, c.ι v ≫ u = c'.ι (l v)) : Mono u :=
  let ⟨t, h⟩ := exists_inner l
  mono_of_mono_fac (show u ≫ c'.hom c (𝟙 A) t = 𝟙 Z from c.ext fun v => by rw [reassoc_of% e, ι_hom_id, i (h v), Category.comp_id])

end Copies

end

namespace Copies

variable [Abelian C] {A A' A'' Z Z' Z'' : C} {s : k → (A ⟶ A)} {s' : k → (A' ⟶ A')} {s'' : k → (A'' ⟶ A'')} {u : Z ⟶ Z'} {w : Z' ⟶ Z''}

theorem exact (c : Copies V s Z) (c' : Copies V s' Z') (c'' : Copies V s'' Z'') {f : A ⟶ A'} {g : A' ⟶ A''} (x : Lift.Exact f g)
    (h : ∀ a, s' a ≫ g = g ≫ s'' a) (e : ∀ v, c.ι v ≫ u = f ≫ c'.ι v) (e' : ∀ v, c'.ι v ≫ w = g ≫ c''.ι v) : Lift.Exact u w := by
  obtain ⟨z, x⟩ := x
  refine ⟨c.ext fun v => by simp [reassoc_of% e, e', reassoc_of% z], (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).2 ?_⟩
  have this a : (kernel.ι w ≫ c'.π a) ≫ c'.ι (finBasis k V a) ≫ cokernel.π u = 0 :=
    x.comp_eq_zero (by simp [← c'.comp_π c'' h e']) (by simp [← reassoc_of% e])
  simp only [Category.assoc] at this
  simpa [Preadditive.comp_sum, Preadditive.sum_comp, this] using (kernel.ι w ≫= c'.total =≫ cokernel.π u).symm

theorem exists_homotopy {l : V →ₗ[k] V'} {m : V' →ₗ[k] V''} (x : Function.Exact l m) : ∃ (r : V' →ₗ[k] V) (t : V'' →ₗ[k] V'), ∀ v, l (r v) + t (m v) = v := by
  obtain ⟨⟨r, a⟩, t, b⟩ := And.intro (exists_inner l) (exists_inner m)
  refine ⟨r ∘ₗ (.id - t ∘ₗ m), t, fun v => ?_⟩
  obtain ⟨y, e⟩ := (x (v - t (m v))).1 (by simp [b])
  change l (r (v - t (m v))) + _ = _
  rw [← e, a, e, sub_add_cancel]

theorem exact' (c : Copies V s Z) (c' : Copies V' s Z') (c'' : Copies V'' s Z'') {l : V →ₗ[k] V'} {m : V' →ₗ[k] V''} (x : Function.Exact l m)
    (e : ∀ v, c.ι v ≫ u = c'.ι (l v)) (e' : ∀ v, c'.ι v ≫ w = c''.ι (m v)) : Lift.Exact u w := by
  obtain ⟨r, t, h⟩ := exists_homotopy x
  refine ⟨c.ext fun v => by simp [reassoc_of% e, e', x.apply_apply_eq_zero], (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).2 ?_⟩
  have : c'.hom c (𝟙 A) r ≫ u + w ≫ c''.hom c' (𝟙 A) t = 𝟙 _ := c'.ext fun v => by
    rw [Preadditive.comp_add, ι_hom_id_assoc, e, reassoc_of% e', ι_hom_id, ← map_add, h, Category.comp_id]
  simpa using (kernel.ι w ≫= this =≫ cokernel.π u).symm

end Copies

end

end ArthurParameters.Tower
