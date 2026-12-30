import Gln.GaussianModel.Cohomology.Rank.Regular

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianCohomology
open Function Submodule
variable {R S B L M N T : Type} [Ring R] [Ring S] [AddCommGroup B] [Module S B] [AddCommGroup T] [Module S T]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (ρ : Rᵐᵒᵖ →+* Module.End S B)

variable (M) in
def Balanced.rels : Submodule S (M →₀ B) := span S ({z | ∃ x y b, z = .single (x + y) b - (.single x b + .single y b)} ∪
  {z | ∃ (r : R) (x : M) (b : B), z = .single (r • x) b - .single x (ρ (.op r) b)})

variable (M) in
def Balanced : Type := (M →₀ B) ⧸ Balanced.rels M ρ

namespace Balanced
instance instAddCommGroup : AddCommGroup (Balanced M ρ) := inferInstanceAs (AddCommGroup (_ ⧸ rels M ρ))
instance instModule : Module S (Balanced M ρ) := inferInstanceAs (Module S (_ ⧸ rels M ρ))

section
variable {k k' : Type*} [Semiring k] [SMul k S] [Module k B] [IsScalarTower k S B] [Semiring k'] [SMul k' S] [Module k' B] [IsScalarTower k' S B]
instance (priority := 900) : Module k (Balanced M ρ) := inferInstanceAs (Module k (_ ⧸ rels M ρ))
instance instIsScalarTower [SMul k k'] [IsScalarTower k k' B] : IsScalarTower k k' (Balanced M ρ) := inferInstanceAs (IsScalarTower k k' (_ ⧸ rels M ρ))
end

def mk : (M →₀ B) →ₗ[S] Balanced M ρ := (rels M ρ).mkQ

def tmul : M →+ B →ₗ[S] Balanced M ρ := .mk' (fun x => mk ρ ∘ₗ Finsupp.lsingle x) fun x y => LinearMap.ext fun b =>
  (Submodule.Quotient.eq (rels M ρ)).2 (subset_span (.inl ⟨x, y, b, rfl⟩))

theorem tmul_smul (r : R) (x : M) (b : B) : tmul ρ (r • x) b = tmul ρ x (ρ (.op r) b) :=
  (Submodule.Quotient.eq (rels M ρ)).2 (subset_span (.inr ⟨r, x, b, rfl⟩))

variable {ρ} in
@[elab_as_elim, induction_eliminator] theorem induction {p : Balanced M ρ → Prop} (tmul : ∀ x b, p (tmul ρ x b)) (add : ∀ y z, p y → p z → p (y + z)) (z) : p z := by
  obtain ⟨z, rfl⟩ : ∃ w, mk ρ w = z := (rels M ρ).mkQ_surjective z
  induction z using Finsupp.induction_linear with
  | zero => simpa using tmul 0 0
  | add _ _ a b => exact add _ _ a b
  | single x b => exact tmul x b

variable {ρ} in
@[ext] theorem hom_ext {f g : Balanced M ρ →ₗ[S] T} (h : ∀ x b, f (tmul ρ x b) = g (tmul ρ x b)) : f = g :=
  LinearMap.ext fun z => by induction z <;> simp [*]

def lift (f : M → B →ₗ[S] T) (a : ∀ x y b, f (x + y) b = f x b + f y b) (h : ∀ (r : R) x b, f (r • x) b = f x (ρ (.op r) b)) : Balanced M ρ →ₗ[S] T :=
  (rels M ρ).liftQ (Finsupp.lsum ℕ f) (span_le.2 (by
    rintro _ (⟨x, y, b, rfl⟩ | ⟨r, x, b, rfl⟩) <;> simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, Finsupp.lsum_single, a, h, sub_self]))

@[simp] theorem lift_tmul (f : M → B →ₗ[S] T) (a h x b) : lift ρ f a h (tmul ρ x b) = f x b := Finsupp.lsum_single ℕ f x b

def map : (M →ₗ[R] N) →+ Balanced M ρ →ₗ[S] Balanced N ρ :=
  .mk' (fun f => lift ρ (fun x => tmul ρ (f x)) (by simp) (by simp [tmul_smul])) fun _ _ => by ext; simp

@[simp] theorem map_tmul (f : M →ₗ[R] N) (x b) : map ρ f (tmul ρ x b) = tmul ρ (f x) b := by simp [map]
@[simp] theorem map_id : map ρ (.id : M →ₗ[R] M) = .id := by ext; simp
theorem map_comp (g : M →ₗ[R] N) (f : L →ₗ[R] M) : map ρ (g ∘ₗ f) = map ρ g ∘ₗ map ρ f := by ext; simp
theorem map_map (g : M →ₗ[R] N) (f : L →ₗ[R] M) (z) : map ρ g (map ρ f z) = map ρ (g ∘ₗ f) z := by rw [map_comp]; rfl

def congr (e : M ≃ₗ[R] N) : Balanced M ρ ≃ₗ[S] Balanced N ρ := .ofLinearMap (map ρ e.toLinearMap) (map ρ e.symm.toLinearMap) (by ext; simp) (by ext; simp)

@[simp] theorem congr_apply (e : M ≃ₗ[R] N) (z) : congr ρ e z = map ρ e.toLinearMap z := rfl

theorem map_surjective {f : M →ₗ[R] N} (h : Surjective f) : Surjective (map ρ f) := fun z => show z ∈ (map ρ f).range by
  induction z with
  | tmul x b => obtain ⟨x, rfl⟩ := h x; exact ⟨_, map_tmul ..⟩
  | add _ _ a b => exact add_mem a b

theorem right_exact {f : L →ₗ[R] M} {g : M →ₗ[R] N} (e : Exact f g) (s : Surjective g) : Exact (map ρ f) (map ρ g) := by
  refine LinearMap.exact_of_comp_of_mem_range (by ext; simp [e.apply_apply_eq_zero]) fun z w => ?_
  choose s hs using s
  have key {x y : M} (h : g x = g y) (b) : (map ρ f).range.mkQ (tmul ρ x b) = (map ρ f).range.mkQ (tmul ρ y b) := by
    obtain ⟨u, h⟩ := (e (x - y)).1 (by simp [h])
    exact (Submodule.Quotient.eq _).2 ⟨tmul ρ u b, by simp [h]⟩
  have : (map ρ f).range.mkQ = lift ρ (fun y => (map ρ f).range.mkQ ∘ₗ tmul ρ (s y))
      (fun x y b => (key (y := s x + s y) (by simp [hs]) b).trans (by simp))
      (fun r x b => (key (y := r • s x) (by simp [hs]) b).trans (by simp [tmul_smul])) ∘ₗ map ρ g := by
    ext x b; rw [LinearMap.comp_apply, map_tmul, lift_tmul]; exact key (hs _).symm b
  exact (map ρ f).range.ker_mkQ.le (by rw [LinearMap.mem_ker, this, LinearMap.comp_apply, w, map_zero])

def self : B ≃ₗ[S] Balanced R ρ :=
  .ofLinearMap (tmul ρ 1) (lift ρ (fun r => ρ (.op r)) (by simp) (by simp)) (by ext; simp [← tmul_smul]) (by ext; simp)

@[simp] theorem self_apply (b) : self ρ b = tmul ρ 1 b := rfl

theorem range_mono {A A' : Submodule R M} (h : A ≤ A') : (map ρ A.subtype).range ≤ (map ρ A'.subtype).range := by
  rintro _ ⟨z, rfl⟩; exact ⟨map ρ (inclusion h) z, map_map ..⟩

theorem exists_fg (z : Balanced M ρ) : ∃ A : Submodule R M, A.FG ∧ z ∈ (map ρ A.subtype).range := by
  induction z with
  | tmul x b => exact ⟨_, fg_span_singleton x, tmul ρ ⟨x, mem_span_singleton_self x⟩ b, map_tmul ..⟩
  | add y z a b =>
    obtain ⟨A, a, m⟩ := a; obtain ⟨A', b, n⟩ := b
    exact ⟨_, a.sup b, add_mem (range_mono ρ le_sup_left m) (range_mono ρ le_sup_right n)⟩

def pi (ι : Type) [Fintype ι] : (ι → B) ≃ₗ[S] Balanced (ι → R) ρ := by
  classical
  refine .ofLinearMap (∑ i, tmul ρ (Pi.single i 1) ∘ₗ .proj i)
    (lift ρ (fun v => .pi fun i => ρ (.op (v i))) (fun _ _ _ => by ext; simp) fun _ _ _ => by ext; simp) (hom_ext fun v b => ?_) (LinearMap.ext fun v => ?_)
  · conv_rhs => rw [LinearMap.id_apply, ← Finset.univ_sum_single v]
    simp [← tmul_smul, ← Pi.single_smul]
  · ext j; simp [Pi.single_apply, apply_ite MulOpposite.op, apply_ite ρ, DFunLike.ite_apply]

instance instFinite [Module.Finite S B] [Module.Finite R M] : Module.Finite S (Balanced M ρ) :=
  let ⟨n, f, h⟩ := Module.Finite.exists_fin' R M
  .of_surjective (M := Fin n → B) (map ρ f ∘ₗ (pi ρ (Fin n)).toLinearMap) ((map_surjective ρ h).comp (pi ρ _).surjective)

instance [Module.Projective S B] [Module.Finite R M] [Module.Projective R M] : Module.Projective S (Balanced M ρ) := by
  obtain ⟨n, f, g, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  have : Module.Projective S (Balanced (Fin n → R) ρ) := .of_equiv (DFinsupp.linearEquivFunOnFintype ≪≫ₗ pi ρ (Fin n))
  exact .of_split (map ρ g) (map ρ f) (by rw [← map_comp, h, map_id])

variable [RegularRing R]

theorem map_injective {f : M →ₗ[R] N} (i : Injective f) : Injective (map ρ f) := (injective_iff_map_eq_zero _).2 fun z w => by
  obtain ⟨A, a, z, rfl⟩ := exists_fg ρ z
  have := Module.Finite.iff_fg.2 a
  obtain ⟨n, g, s⟩ := Module.Finite.exists_fin' R A
  obtain ⟨z, rfl⟩ := map_surjective ρ s z
  obtain ⟨F, _, _, _, π, onto⟩ : ∃ (F : Type) (_ : AddCommGroup F) (_ : Module R F) (_ : Module.Projective R F) (π : F →ₗ[R] N), Surjective π :=
    ⟨N →₀ R, inferInstance, inferInstance, inferInstance, _, Finsupp.linearCombination_id_surjective R N⟩
  obtain ⟨h, e⟩ := Module.projective_lifting_property π (f ∘ₗ A.subtype ∘ₗ g) onto
  obtain ⟨y, hy⟩ := (right_exact ρ π.exact_subtype_ker_map onto (map ρ h z)).1 (by simpa only [map_map, e] using w)
  obtain ⟨K, k, y, rfl⟩ := exists_fg ρ y
  have := Module.Finite.iff_fg.2 k
  obtain ⟨t, r⟩ := exists_quasi ((K.map π.ker.subtype).mkQ ∘ₗ h)
  have : A.subtype ∘ₗ g = (A.subtype ∘ₗ g ∘ₗ t) ∘ₗ (K.map π.ker.subtype).mkQ ∘ₗ h := LinearMap.ext fun x => i <|
    congr($e _).symm.trans ((LinearMap.sub_mem_ker_iff.1 (map_subtype_le _ _ ((Submodule.Quotient.eq _).1 (r x).symm))).trans congr($e _))
  have o : (K.map π.ker.subtype).mkQ ∘ₗ π.ker.subtype ∘ₗ K.subtype = 0 := LinearMap.ext fun x => (Quotient.mk_eq_zero _).2 ⟨x, x.2, rfl⟩
  rw [map_map, this, ← map_map, ← map_map ρ _ h, ← hy, map_map ρ π.ker.subtype, map_map ρ (mkQ _), o]; simp

theorem map_exact {f : L →ₗ[R] M} {g : M →ₗ[R] N} (e : Exact f g) : Exact (map ρ f) (map ρ g) := by
  have := (right_exact ρ (f := f) (g := g.rangeRestrict) (fun x => Subtype.ext_iff.trans (e x)) g.surjective_rangeRestrict).comp_injective _ (map_injective ρ g.range.injective_subtype) (map_zero _)
  rwa [← LinearMap.coe_comp, ← map_comp] at this

end Balanced
end GaussianCohomology
