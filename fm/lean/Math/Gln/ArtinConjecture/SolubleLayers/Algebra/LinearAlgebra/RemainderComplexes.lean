import Mathlib
namespace ArtinSoluble.RemainderLinear
open IsLocalRing
variable {A : Type*} [CommRing A] {I : Ideal A}
variable {P P₀ P₂ M N : Type*} [AddCommGroup P] [Module A P] [AddCommGroup P₀] [Module A P₀]
  [AddCommGroup P₂] [Module A P₂] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

theorem map_mem (f : P →ₗ[A] M) {J : Ideal A} {x : P} (hx : x ∈ J • (⊤ : Submodule A P)) :
    f x ∈ J • (⊤ : Submodule A M) :=
  Submodule.smul_top_le_comap_smul_top J f hx

theorem pow_mem {E : P →ₗ[A] P} (hE : ∀ x, E x ∈ I • (⊤ : Submodule A P)) (n : ℕ) (x : P) :
    (E ^ n) x ∈ I ^ n • (⊤ : Submodule A P) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ E, Module.End.mul_apply, pow_succ' I, mul_smul]
    refine Submodule.smul_induction_on (hE x) (fun a ha y _ => ?_) (fun a b ha hb => ?_)
    · rw [map_smul]; exact Submodule.smul_mem_smul ha (ih y)
    · rw [map_add]; exact add_mem ha hb

theorem eq_zero [IsHausdorff I N] {x : N} (h : ∀ n : ℕ, x ∈ I ^ n • (⊤ : Submodule A N)) : x = 0 :=
  IsHausdorff.haus ‹_› x fun n => SModEq.zero.2 (h n)

theorem eq_zero_of_fixed [IsHausdorff I N] {E : P →ₗ[A] P} (hE : ∀ x, E x ∈ I • (⊤ : Submodule A P))
    {Z : Set P} (hZ : ∀ x ∈ Z, E x ∈ Z) (g : P →ₗ[A] N) (hg : ∀ x ∈ Z, g (E x) = g x) :
    ∀ x ∈ Z, g x = 0 := by
  have : ∀ n : ℕ, ∀ x ∈ Z, g ((E ^ n) x) = g x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro x hx; rw [pow_succ, Module.End.mul_apply, ih _ (hZ x hx), hg x hx]
  exact fun x hx => eq_zero (I := I) fun n => this n x hx ▸ map_mem g (pow_mem hE n x)

theorem exists_geom [IsAdicComplete I M] {E : P →ₗ[A] P} (hE : ∀ x, E x ∈ I • (⊤ : Submodule A P))
    (f : P →ₗ[A] M) : ∃ q : P →ₗ[A] M, ∀ x, q (x - E x) = f x := by
  let s : ℕ → P →ₗ[A] M := fun n => f ∘ₗ ∑ i ∈ Finset.range n, E ^ i
  have hs : ∀ x, ∃ L : M, ∀ n, s n x - L ∈ I ^ n • (⊤ : Submodule A M) := by
    intro x
    simp only [← SModEq.sub_mem]
    refine IsPrecomplete.prec inferInstance fun {m n} h => ?_
    refine (SModEq.sub_mem.2 ?_).symm
    simp only [s, LinearMap.comp_apply, LinearMap.sum_apply, ← map_sub]
    rw [← Finset.sum_Ico_eq_sub _ h]
    exact map_mem f (Submodule.sum_mem _ fun i hi => Submodule.smul_mono_left
      (Ideal.pow_le_pow_right (Finset.mem_Ico.1 hi).1) (pow_mem hE i x))
  choose q hq using hs
  have key : ∀ x L, (∀ n, s n x - L ∈ I ^ n • (⊤ : Submodule A M)) → q x = L := fun x L h =>
    sub_eq_zero.1 (eq_zero (I := I) fun n => by simpa using sub_mem (h n) (hq x n))
  refine ⟨⟨⟨q, fun x y => key _ _ fun n => ?_⟩, fun a x => key _ _ fun n => ?_⟩,
    fun x => key _ _ fun n => ?_⟩
  · rw [map_add, add_sub_add_comm]; exact add_mem (hq x n) (hq y n)
  · rw [map_smul, RingHom.id_apply, ← smul_sub]; exact Submodule.smul_mem _ a (hq x n)
  · have : (∑ i ∈ Finset.range n, E ^ i) (x - E x) = x - (E ^ n) x :=
      LinearMap.congr_fun (geom_sum_mul_neg E n) x
    simp only [s, LinearMap.comp_apply, this]
    simpa using map_mem f (pow_mem hE n x)

variable (I) in
theorem mem_of_forms [I.IsMaximal] (Z : Submodule A P) (x : P)
    (h : ∀ f : P →ₗ[A] A ⧸ I, (∀ z ∈ Z, f z = 0) → f x = 0) : x ∈ Z ⊔ I • ⊤ := by
  letI := Ideal.Quotient.field I
  have ht : Module.IsTorsionBySet A (P ⧸ (Z ⊔ I • ⊤)) I :=
    (Module.isTorsionBySet_quotient_iff _ _).2 fun x r hr =>
      Submodule.mem_sup_right (Submodule.smul_mem_smul hr trivial)
  letI := ht.module
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff (A ⧸ I)]
  intro φ
  refine h (φ.restrictScalars A ∘ₗ Submodule.mkQ _) fun z hz => ?_
  simp [(Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left hz : z ∈ Z ⊔ I • ⊤)]

theorem exists_lift [Module.Projective A P₀] (T : P₂ →ₗ[A] P) (F : P₀ →ₗ[A] P)
    (h : ∀ x, F x ∈ LinearMap.range T ⊔ I • ⊤) :
    ∃ S : P₀ →ₗ[A] P₂, ∀ x, F x - T (S x) ∈ I • (⊤ : Submodule A P) := by
  let π := (I • (⊤ : Submodule A P)).mkQ
  obtain ⟨S, hS⟩ := Module.projective_lifting_property (π ∘ₗ T).rangeRestrict
    ((π ∘ₗ F).codRestrict (LinearMap.range (π ∘ₗ T)) fun x => by
      obtain ⟨_, ⟨a, rfl⟩, b, hb, e⟩ := Submodule.mem_sup.1 (h x)
      exact ⟨a, by simp [π, ← e, hb]⟩) (LinearMap.surjective_rangeRestrict _)
  exact ⟨S, fun x => (Submodule.Quotient.eq _).1 (congrArg Subtype.val (LinearMap.congr_fun hS x)).symm⟩

theorem exists_section [I.IsMaximal] [Module.Projective A P] (T : P₂ →ₗ[A] P)
    (hT : ∀ f : P →ₗ[A] A ⧸ I, f ∘ₗ T = 0 → f = 0) :
    ∃ S : P →ₗ[A] P₂, ∀ x, (1 - T ∘ₗ S) x ∈ I • (⊤ : Submodule A P) :=
  exists_lift T LinearMap.id fun x => mem_of_forms I _ _ fun f hf => by
    rw [hT f (LinearMap.ext fun y => hf _ ⟨y, rfl⟩)]; rfl

theorem injective [I.IsMaximal] [Module.Projective A P] [IsHausdorff I N] (T : P₂ →ₗ[A] P)
    (hT : ∀ f : P →ₗ[A] A ⧸ I, f ∘ₗ T = 0 → f = 0) (g : P →ₗ[A] N) (hg : g ∘ₗ T = 0) : g = 0 := by
  obtain ⟨S, hS⟩ := exists_section T hT
  ext x
  refine eq_zero_of_fixed hS (Z := Set.univ) (fun _ _ => trivial) g (fun y _ => ?_) x trivial
  simpa using LinearMap.congr_fun hg (S y)

theorem exists_quotient [I.IsMaximal] [Module.Projective A P] [IsAdicComplete I M] (T : P₂ →ₗ[A] P)
    (hT : ∀ f : P →ₗ[A] A ⧸ I, f ∘ₗ T = 0 → f = 0) (f : P₂ →ₗ[A] M) :
    ∃ q : P →ₗ[A] M, ∀ (N : Type) [AddCommGroup N] [Module A N] [IsHausdorff I N]
      (ℓ : M →ₗ[A] N) (g : P →ₗ[A] N), ℓ ∘ₗ f = g ∘ₗ T → ℓ ∘ₗ q = g := by
  obtain ⟨S, hS⟩ := exists_section T hT
  obtain ⟨q, hq⟩ := exists_geom hS (f ∘ₗ S)
  refine ⟨q, fun N _ _ _ ℓ g h => sub_eq_zero.1 (LinearMap.ext fun x => ?_)⟩
  refine eq_zero_of_fixed hS (Z := Set.univ) (fun _ _ => trivial) _ (fun y _ => ?_) x trivial
  have h1 : q (T (S y)) = f (S y) := by simpa using hq y
  have h2 : ℓ (f (S y)) = g (T (S y)) := LinearMap.congr_fun h (S y)
  simp [h1, h2]

theorem exact [I.IsMaximal] [Module.Projective A P] [Module.Projective A P₀] [IsAdicComplete I M]
    (T : P₂ →ₗ[A] P) (D : P →ₗ[A] P₀) (hDT : ∀ x, D (T x) = 0)
    (h : ∀ f : P →ₗ[A] A ⧸ I, f ∘ₗ T = 0 → ∃ g, f = g ∘ₗ D) (f : P →ₗ[A] M) (hf : f ∘ₗ T = 0) :
    ∃ g, f = g ∘ₗ D := by
  letI := Ideal.Quotient.field I
  let Z : Submodule A P := LinearMap.range T ⊔ I • ⊤
  have hZ : Z ≤ (I • (⊤ : Submodule A P₀)).comap D :=
    sup_le (by rintro _ ⟨x, rfl⟩; simp [hDT]) (Submodule.smul_top_le_comap_smul_top I D)
  have hinj : Function.Injective (Submodule.mapQ _ _ D hZ) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    refine (Submodule.Quotient.mk_eq_zero _).2 (mem_of_forms I _ _ fun φ hφ => ?_)
    obtain ⟨g, rfl⟩ := h φ (LinearMap.ext fun y => hφ _ ⟨y, rfl⟩)
    show g (D x) = 0
    refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun a b ha hb => by simp [ha, hb])
    rw [map_smul, Algebra.smul_def]
    simp [Ideal.Quotient.eq_zero_iff_mem.2 ha]
  have : IsSemisimpleModule A (P₀ ⧸ I • (⊤ : Submodule A P₀)) :=
    (Module.isTorsionBySet_quotient_ideal_smul P₀ I).isSemisimpleModule_iff.1
      (by letI := (Module.isTorsionBySet_quotient_ideal_smul P₀ I).module; infer_instance)
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property _ hinj LinearMap.id
  obtain ⟨S₀, hS₀⟩ := Module.projective_lifting_property Z.mkQ (r ∘ₗ Submodule.mkQ _) Z.mkQ_surjective
  obtain ⟨S₁, hS₁⟩ := exists_lift (I := I) T (1 - S₀ ∘ₗ D) fun x => (Submodule.Quotient.eq Z).1
    ((LinearMap.congr_fun hS₀ (D x)).trans (LinearMap.congr_fun hr (Z.mkQ x))).symm
  have hE : ∀ x, (1 - S₀ ∘ₗ D - T ∘ₗ S₁) x ∈ I • (⊤ : Submodule A P) := hS₁
  obtain ⟨q, hq⟩ := exists_geom hE f
  have hq0 := eq_zero_of_fixed hE (Z := Set.range T)
    (by rintro _ ⟨x, rfl⟩; exact ⟨x - S₁ (T x), by simp [hDT]⟩) q (by
      rintro _ ⟨x, rfl⟩
      have := (hq (T x)).trans (LinearMap.congr_fun hf x)
      rw [map_sub] at this
      exact (sub_eq_zero.1 this).symm)
  refine ⟨q ∘ₗ S₀, LinearMap.ext fun x => ?_⟩
  rw [← hq x]
  simp [hq0 _ ⟨S₁ x, rfl⟩]

end ArtinSoluble.RemainderLinear
