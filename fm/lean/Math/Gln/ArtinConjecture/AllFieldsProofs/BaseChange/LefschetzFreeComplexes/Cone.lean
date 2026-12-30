import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFreeComplexes.ElementwiseHomology
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFreeComplexes.Reduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.LefschetzTraceInvariance
open CategoryTheory Opposite ArtinAllFields.Tr TensorProduct
open scoped ChangeOfRings

theorem up_prev (i : ℕ) : (ComplexShape.up ℕ).prev i = i - 1 := by cases i <;> simp
theorem up_next (i : ℕ) : (ComplexShape.up ℕ).next i = i + 1 := by simp
theorem down_next (i : ℕ) : (ComplexShape.down ℕ).next i = i - 1 := by cases i <;> simp
theorem down_prev (i : ℕ) : (ComplexShape.down ℕ).prev i = i + 1 := by simp

section dual
variable {W : Type} [CommRing W] {C D : ChainComplex (ModuleCat.{0} W) ℕ}

theorem cochains_d (i j : ℕ) (h : C.X i ⟶ ModuleCat.of W W) :
    (((cochains W).obj (op C)).d i j).hom h = C.d j i ≫ h := rfl

theorem subsingleton_coh_iff (i : ℕ) : Subsingleton ((coh W i).obj (op C)) ↔
    ∀ φ : C.X i →ₗ[W] W, φ ∘ₗ (C.d (i + 1) i).hom = 0 → ∃ ψ : C.X (i - 1) →ₗ[W] W, ψ ∘ₗ (C.d i (i - 1)).hom = φ := by
  show Subsingleton (((cochains W).obj (op C)).homology i) ↔ _
  rw [subsingleton_homology_iff (up_prev i) (up_next i)]
  constructor
  · intro H φ hφ
    obtain ⟨ψ, hψ⟩ := H (ModuleCat.ofHom φ) (ModuleCat.hom_ext hφ)
    exact ⟨ModuleCat.Hom.hom ψ, congrArg ModuleCat.Hom.hom hψ⟩
  · intro H φ hφ
    obtain ⟨ψ, hψ⟩ := H (ModuleCat.Hom.hom φ) (congrArg ModuleCat.Hom.hom hφ)
    exact ⟨ModuleCat.ofHom ψ, ModuleCat.hom_ext hψ⟩

def DualInjectiveInDegree (u : C ⟶ D) (i : ℕ) : Prop :=
  ∀ φ : D.X i →ₗ[W] W, φ ∘ₗ (D.d (i + 1) i).hom = 0 →
    (∃ γ : C.X (i - 1) →ₗ[W] W, γ ∘ₗ (C.d i (i - 1)).hom = φ ∘ₗ (u.f i).hom) →
    ∃ δ : D.X (i - 1) →ₗ[W] W, δ ∘ₗ (D.d i (i - 1)).hom = φ

def DualSurjectiveInDegree (u : C ⟶ D) (i : ℕ) : Prop :=
  ∀ α : C.X i →ₗ[W] W, α ∘ₗ (C.d (i + 1) i).hom = 0 →
    ∃ φ : D.X i →ₗ[W] W, ∃ γ : C.X (i - 1) →ₗ[W] W, φ ∘ₗ (D.d (i + 1) i).hom = 0 ∧
      φ ∘ₗ (u.f i).hom + γ ∘ₗ (C.d i (i - 1)).hom = α

theorem isIso_coh_iff (u : C ⟶ D) (i : ℕ) : IsIso ((coh W i).map u.op) ↔ DualInjectiveInDegree u i ∧ DualSurjectiveInDegree u i := by
  show IsIso (HomologicalComplex.homologyMap ((cochains W).map u.op) i) ↔ _
  rw [isIso_homologyMap_iff _ (up_prev i) (up_next i)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun φ hφ ⟨γ, hγ⟩ => ?_, fun α hα => ?_⟩
    · obtain ⟨δ, hδ⟩ := h1 (ModuleCat.ofHom φ) (ModuleCat.hom_ext hφ) ⟨ModuleCat.ofHom γ, ModuleCat.hom_ext hγ⟩
      exact ⟨ModuleCat.Hom.hom δ, congrArg ModuleCat.Hom.hom hδ⟩
    · obtain ⟨φ, γ, hφ, h⟩ := h2 (ModuleCat.ofHom α) (ModuleCat.hom_ext hα)
      exact ⟨ModuleCat.Hom.hom φ, ModuleCat.Hom.hom γ, congrArg ModuleCat.Hom.hom hφ, congrArg ModuleCat.Hom.hom h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun φ hφ ⟨γ, hγ⟩ => ?_, fun α hα => ?_⟩
    · obtain ⟨δ, hδ⟩ := h1 (ModuleCat.Hom.hom φ) (congrArg ModuleCat.Hom.hom hφ)
        ⟨ModuleCat.Hom.hom γ, congrArg ModuleCat.Hom.hom hγ⟩
      exact ⟨ModuleCat.ofHom δ, ModuleCat.hom_ext hδ⟩
    · obtain ⟨φ, γ, hφ, h⟩ := h2 (ModuleCat.Hom.hom α) (congrArg ModuleCat.Hom.hom hα)
      exact ⟨ModuleCat.ofHom φ, ModuleCat.ofHom γ, ModuleCat.hom_ext hφ, ModuleCat.hom_ext h⟩

theorem d_d_apply₂ (i j l : ℕ) (x : C.X i) : (C.d j l).hom ((C.d i j).hom x) = 0 :=
  ConcreteCategory.congr_hom (C.d_comp_d i j l) x

theorem comm_apply (u : C ⟶ D) (i j : ℕ) (x : C.X i) : (D.d i j).hom ((u.f i).hom x) = (u.f j).hom ((C.d i j).hom x) :=
  ConcreteCategory.congr_hom (u.comm i j) x

end dual

section reduction
variable {W k : Type} [CommRing W] [Field k] (r : W →+* k)

def rho (M : ModuleCat.{0} W) : M →+ ((ModuleCat.extendScalars r).obj M) :=
  letI := r.toAlgebra
  AddMonoidHom.mk' (fun x => (1 : k) ⊗ₜ[W,r] x) (fun x y => TensorProduct.tmul_add _ x y)

theorem rho_map {M N : ModuleCat.{0} W} (g : M ⟶ N) (x : M) :
    ((ModuleCat.extendScalars r).map g).hom (rho r M x) = rho r N (g.hom x) :=
  ModuleCat.ExtendScalars.map_tmul r g 1 x

theorem rho_surjective (hr : Function.Surjective r) (M : ModuleCat.{0} W) : Function.Surjective (rho r M) :=
  letI := r.toAlgebra
  one_tmul_surjective hr

theorem rho_eq_zero {p : W} (hker : ∀ w, r w = 0 ↔ p ∣ w) (M : ModuleCat.{0} W) [Module.Free W M] (x : M) :
    rho r M x = 0 ↔ ∃ z, x = p • z :=
  letI := r.toAlgebra
  one_tmul_eq_zero hker x

variable (C D : ChainComplex (ModuleCat.{0} W) ℕ) {p : W}

def REx (p : W) (i : ℕ) : Prop :=
  ∀ x : C.X i, (∃ z, (C.d i (i - 1)).hom x = p • z) → ∃ y z, x = (C.d (i + 1) i).hom y + p • z

variable {C D} [∀ i, Module.Free W (C.X i)] [∀ i, Module.Free W (D.X i)]

theorem rho_d_eq_zero (hker : ∀ w, r w = 0 ↔ p ∣ w) (i j : ℕ) (x : C.X i) :
    ((((ModuleCat.extendScalars r).mapHomologicalComplex (ComplexShape.down ℕ)).obj C).d i j).hom (rho r (C.X i) x) = 0 ↔ ∃ z, (C.d i j).hom x = p • z := by
  rw [show ((((ModuleCat.extendScalars r).mapHomologicalComplex (ComplexShape.down ℕ)).obj C).d i j).hom (rho r (C.X i) x) = rho r (C.X j) ((C.d i j).hom x) from rho_map r _ x]
  exact rho_eq_zero r hker _ _

theorem exactAt_red_iff (hr : Function.Surjective r) (hker : ∀ w, r w = 0 ↔ p ∣ w) (i : ℕ) :
    (((ModuleCat.extendScalars r).mapHomologicalComplex (ComplexShape.down ℕ)).obj C).ExactAt i ↔ REx C p i := by
  rw [exactAt_elem (down_prev i) (down_next i)]
  constructor
  · intro H x hx
    obtain ⟨y, hy⟩ := H (rho r (C.X i) x) ((rho_d_eq_zero r hker _ _ x).2 hx)
    obtain ⟨y, rfl⟩ := rho_surjective r hr (C.X (i + 1)) y
    obtain ⟨z, hz⟩ := (rho_eq_zero r hker (C.X i) (x - (C.d (i + 1) i).hom y)).1
      (by rw [map_sub, sub_eq_zero, ← rho_map]; exact hy.symm)
    exact ⟨y, z, by rw [← hz, add_sub_cancel]⟩
  · intro H x hx
    obtain ⟨x, rfl⟩ := rho_surjective r hr (C.X i) x
    obtain ⟨y, z, rfl⟩ := H x ((rho_d_eq_zero r hker _ _ x).1 hx)
    refine ⟨rho r _ y, ?_⟩
    rw [map_add, (rho_eq_zero r hker (C.X i) (p • z)).2 ⟨z, rfl⟩, add_zero]
    exact rho_map r _ y

def ReductionInjectiveInDegree (u : C ⟶ D) (p : W) (i : ℕ) : Prop :=
  ∀ x : C.X i, (∃ z, (C.d i (i - 1)).hom x = p • z) → (∃ y z, (u.f i).hom x = (D.d (i + 1) i).hom y + p • z) →
    ∃ y z, x = (C.d (i + 1) i).hom y + p • z

def ReductionSurjectiveInDegree (u : C ⟶ D) (p : W) (i : ℕ) : Prop :=
  ∀ y : D.X i, (∃ z, (D.d i (i - 1)).hom y = p • z) →
    ∃ x y' z, (∃ z', (C.d i (i - 1)).hom x = p • z') ∧ y = (u.f i).hom x + (D.d (i + 1) i).hom y' + p • z

theorem isIso_red_iff (hr : Function.Surjective r) (hker : ∀ w, r w = 0 ↔ p ∣ w) (u : C ⟶ D) (i : ℕ) :
    IsIso (HomologicalComplex.homologyMap (((ModuleCat.extendScalars r).mapHomologicalComplex (ComplexShape.down ℕ)).map u) i) ↔ ReductionInjectiveInDegree u p i ∧ ReductionSurjectiveInDegree u p i := by
  rw [isIso_homologyMap_iff _ (down_prev i) (down_next i)]
  have hu : ∀ x, ((((ModuleCat.extendScalars r).mapHomologicalComplex (ComplexShape.down ℕ)).map u).f i).hom (rho r (C.X i) x) = rho r (D.X i) ((u.f i).hom x) := fun x => rho_map r _ x
  have hdC : ∀ x, ((((ModuleCat.extendScalars r).mapHomologicalComplex (ComplexShape.down ℕ)).obj C).d (i + 1) i).hom (rho r (C.X (i + 1)) x) = rho r (C.X i) ((C.d (i + 1) i).hom x) :=
    fun x => rho_map r _ x
  have hdD : ∀ x, ((((ModuleCat.extendScalars r).mapHomologicalComplex (ComplexShape.down ℕ)).obj D).d (i + 1) i).hom (rho r (D.X (i + 1)) x) = rho r (D.X i) ((D.d (i + 1) i).hom x) :=
    fun x => rho_map r _ x
  have zC : ∀ z : C.X i, rho r (C.X i) (p • z) = 0 := fun z => (rho_eq_zero r hker _ _).2 ⟨z, rfl⟩
  have zD : ∀ z : D.X i, rho r (D.X i) (p • z) = 0 := fun z => (rho_eq_zero r hker _ _).2 ⟨z, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx ⟨y, z, hyz⟩ => ?_, fun y hy => ?_⟩
    · obtain ⟨w, hw⟩ := h1 (rho r (C.X i) x) ((rho_d_eq_zero r hker _ _ x).2 hx)
        ⟨rho r (D.X (i + 1)) y, by rw [hdD, hu, hyz, map_add, zD, add_zero]⟩
      obtain ⟨w, rfl⟩ := rho_surjective r hr (C.X (i + 1)) w
      rw [hdC] at hw
      obtain ⟨z, hz⟩ := (rho_eq_zero r hker (C.X i) (x - (C.d (i + 1) i).hom w)).1 (by rw [map_sub, hw, sub_self])
      exact ⟨w, z, by rw [← hz, add_sub_cancel]⟩
    · obtain ⟨x, w, hx, hw⟩ := h2 (rho r (D.X i) y) ((rho_d_eq_zero r hker _ _ y).2 hy)
      obtain ⟨x, rfl⟩ := rho_surjective r hr (C.X i) x
      obtain ⟨w, rfl⟩ := rho_surjective r hr (D.X (i + 1)) w
      rw [hu, hdD] at hw
      replace hw := (map_add (rho r (D.X i)) _ _).trans hw
      obtain ⟨z, hz⟩ := (rho_eq_zero r hker (D.X i) (y - ((u.f i).hom x + (D.d (i + 1) i).hom w))).1
        (by rw [map_sub, hw, sub_self])
      exact ⟨x, w, z, (rho_d_eq_zero r hker _ _ x).1 hx, by rw [← hz, add_sub_cancel]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx ⟨w, hw⟩ => ?_, fun y hy => ?_⟩
    · obtain ⟨x, rfl⟩ := rho_surjective r hr (C.X i) x
      obtain ⟨w, rfl⟩ := rho_surjective r hr (D.X (i + 1)) w
      rw [hdD, hu] at hw
      obtain ⟨z, hz⟩ := (rho_eq_zero r hker (D.X i) ((u.f i).hom x - (D.d (i + 1) i).hom w)).1
        (by rw [map_sub, hw, sub_self])
      obtain ⟨y, z', rfl⟩ := h1 x ((rho_d_eq_zero r hker _ _ x).1 hx) ⟨w, z, by rw [← hz, add_sub_cancel]⟩
      exact ⟨rho r _ y, by rw [hdC, map_add, zC, add_zero]⟩
    · obtain ⟨y, rfl⟩ := rho_surjective r hr (D.X i) y
      obtain ⟨x, y', z, hx, rfl⟩ := h2 y ((rho_d_eq_zero r hker _ _ y).1 hy)
      exact ⟨rho r _ x, rho r _ y', (rho_d_eq_zero r hker _ _ x).2 hx, by rw [hu, hdD, map_add, map_add, zD, add_zero]⟩

theorem exists_prime [IsDomain W] [IsDiscreteValuationRing W] (hr : Function.Surjective r) :
    ∃ p : W, p ≠ 0 ∧ (∀ w, r w = 0 ↔ p ∣ w) ∧ IsLocalRing.maximalIdeal W = Ideal.span {p} := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hm := hp.maximalIdeal_eq
  refine ⟨p, hp.ne_zero, fun w => ?_, hm⟩
  rw [← RingHom.mem_ker, IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective r hr), hm,
    Ideal.mem_span_singleton]

variable [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W]

theorem coh_zero_iff (hr : Function.Surjective r) :
    (∀ i, Subsingleton ((coh W i).obj (op C))) ↔ (((ModuleCat.extendScalars r).mapHomologicalComplex (ComplexShape.down ℕ)).obj C).Acyclic := by
  obtain ⟨p, hp, hker, hm⟩ := exists_prime r hr
  have : IsAdicComplete (Ideal.span {p}) W := hm ▸ inferInstance
  letI := r.toAlgebra
  simp only [subsingleton_coh_iff, HomologicalComplex.Acyclic, exactAt_red_iff r hr hker]
  have dd : ∀ i j l, (C.d j l).hom ∘ₗ (C.d i j).hom = 0 := fun i j l => LinearMap.ext (d_d_apply₂ i j l)
  constructor
  · intro H i x hx
    exact red_exact_of_dual (k := k) hp hr hker (C.d (i + 2) (i + 1)).hom (C.d (i + 1) i).hom (C.d i (i - 1)).hom
      (dd _ _ _) (H (i + 1)) (H i) x hx
  · intro H i φ hφ
    exact dual_exact_of_red (k := k) hp hr hker (C.d (i + 1) i).hom (C.d i (i - 1)).hom (dd _ _ _) (H i) φ hφ

def mappingConeDifferential₂ (u : C ⟶ D) (i : ℕ) : (C.X i × D.X (i + 1)) →ₗ[W] (C.X (i - 1) × D.X i) :=
  (-((C.d i (i - 1)).hom ∘ₗ LinearMap.fst W _ _)).prod
    ((u.f i).hom ∘ₗ LinearMap.fst W _ _ + (D.d (i + 1) i).hom ∘ₗ LinearMap.snd W _ _)

def mappingConeDifferentialSucc (u : C ⟶ D) (i : ℕ) : (C.X (i + 1) × D.X (i + 2)) →ₗ[W] (C.X i × D.X (i + 1)) :=
  (-((C.d (i + 1) i).hom ∘ₗ LinearMap.fst W _ _)).prod
    ((u.f (i + 1)).hom ∘ₗ LinearMap.fst W _ _ + (D.d (i + 2) (i + 1)).hom ∘ₗ LinearMap.snd W _ _)

theorem coh_iso_iff (hr : Function.Surjective r) (u : C ⟶ D) :
    (∀ i, IsIso ((coh W i).map u.op)) ↔ QuasiIso (((ModuleCat.extendScalars r).mapHomologicalComplex (ComplexShape.down ℕ)).map u) := by
  obtain ⟨p, hp, hker, hm⟩ := exists_prime r hr
  have : IsAdicComplete (Ideal.span {p}) W := hm ▸ inferInstance
  letI := r.toAlgebra
  simp only [isIso_coh_iff, quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap, isIso_red_iff r hr hker]
  have hcd : ∀ i v, mappingConeDifferential₂ u i v = (-(C.d i (i - 1)).hom v.1, (u.f i).hom v.1 + (D.d (i + 1) i).hom v.2) :=
    fun i v => rfl
  have h00 : ∀ x, (C.d 0 (0 - 1)).hom x = 0 := fun x => by
    rw [C.shape 0 (0 - 1) (by simp)]; rfl
  have h00' : ∀ x, (D.d 0 (0 - 1)).hom x = 0 := fun x => by
    rw [D.shape 0 (0 - 1) (by simp)]; rfl
  let a0 : (C.X 0 × D.X 1) →ₗ[W] D.X 0 := LinearMap.snd W _ _ ∘ₗ mappingConeDifferential₂ u 0
  have hcs : ∀ i v, mappingConeDifferentialSucc u i v =
      (-(C.d (i + 1) i).hom v.1, (u.f (i + 1)).hom v.1 + (D.d (i + 2) (i + 1)).hom v.2) :=
    fun i v => rfl
  have cc : ∀ i, mappingConeDifferential₂ u i ∘ₗ mappingConeDifferentialSucc u i = 0 := fun i => LinearMap.ext fun v => by
    refine Prod.ext ?_ ?_
    · show -(C.d i (i - 1)).hom (-(C.d (i + 1) i).hom v.1) = 0
      rw [map_neg, d_d_apply₂, neg_zero, neg_zero]
    · show (u.f i).hom (-(C.d (i + 1) i).hom v.1) +
        (D.d (i + 1) i).hom ((u.f (i + 1)).hom v.1 + (D.d (i + 2) (i + 1)).hom v.2) = 0
      rw [map_neg, map_add, comm_apply, d_d_apply₂, add_zero, neg_add_cancel]
  have cc0 : a0 ∘ₗ mappingConeDifferentialSucc u 0 = 0 := by rw [LinearMap.comp_assoc, cc 0, LinearMap.comp_zero]
  have css : ∀ i, mappingConeDifferentialSucc u i ∘ₗ mappingConeDifferentialSucc u (i + 1) = 0 := fun i => cc (i + 1)
  let E0 : Prop := ∀ φ : D.X 0 →ₗ[W] W, φ ∘ₗ a0 = 0 → ∃ ψ : D.X 0 →ₗ[W] W, ψ ∘ₗ (0 : D.X 0 →ₗ[W] D.X 0) = φ
  let E : ℕ → Prop := fun i => ∀ φ : C.X i × D.X (i + 1) →ₗ[W] W, φ ∘ₗ mappingConeDifferentialSucc u i = 0 →
    ∃ ψ : C.X (i - 1) × D.X i →ₗ[W] W, ψ ∘ₗ mappingConeDifferential₂ u i = φ
  let F0 : Prop := ∀ y : D.X 0, (∃ z, (0 : D.X 0 →ₗ[W] D.X 0) y = p • z) → ∃ v z, y = a0 v + p • z
  let F : ℕ → Prop := fun i => ∀ v : C.X i × D.X (i + 1), (∃ z, mappingConeDifferential₂ u i v = p • z) →
    ∃ w z, v = mappingConeDifferentialSucc u i w + p • z
  have hE : (∀ i, DualInjectiveInDegree u i ∧ DualSurjectiveInDegree u i) ↔ E0 ∧ ∀ i, E i := by
    constructor
    · intro H
      refine ⟨fun φ hφ => ⟨0, ?_⟩, fun i φ hφ => ?_⟩
      · obtain ⟨δ, rfl⟩ := (H 0).1 φ
          (LinearMap.ext fun y => by simpa [a0, hcd] using LinearMap.congr_fun hφ (0, y))
          ⟨0, LinearMap.ext fun x => by simpa [a0, hcd] using (LinearMap.congr_fun hφ (x, 0)).symm⟩
        refine LinearMap.ext fun y => ?_
        simp [h00']
      · let α := φ ∘ₗ LinearMap.inl W _ _
        let β := φ ∘ₗ LinearMap.inr W _ _
        have hsplit : ∀ a b, φ (a, b) = α a + β b := fun a b => by
          simp [α, β, ← map_add]
        have e : ∀ x y, -α ((C.d (i + 1) i).hom x) + β ((u.f (i + 1)).hom x) + β ((D.d (i + 2) (i + 1)).hom y) = 0 :=
          fun x y => by
            have h : φ (-(C.d (i + 1) i).hom x, (u.f (i + 1)).hom x + (D.d (i + 2) (i + 1)).hom y) = 0 :=
              LinearMap.congr_fun hφ (x, y)
            rw [hsplit, map_neg, map_add, ← add_assoc] at h
            exact h
        obtain ⟨δ₀, hδ₀⟩ : ∃ δ : D.X i →ₗ[W] W, δ ∘ₗ (D.d (i + 1) i).hom = β := (H (i + 1)).1 β (LinearMap.ext fun y => by simpa using e 0 y)
          ⟨α, LinearMap.ext fun x => by
            have := e x 0
            simp only [map_zero, add_zero, neg_add_eq_zero] at this
            exact this⟩
        have hδ₀' : ∀ y, δ₀ ((D.d (i + 1) i).hom y) = β y := LinearMap.congr_fun hδ₀
        obtain ⟨δ₁, γ, hδ₁, hγ⟩ := (H i).2 (α - δ₀ ∘ₗ (u.f i).hom) (LinearMap.ext fun x => by
          have := e x 0
          simp only [map_zero, add_zero] at this
          simp [← comm_apply, hδ₀']
          linear_combination -this)
        refine ⟨(-γ).coprod (δ₀ + δ₁), LinearMap.ext fun v => ?_⟩
        obtain ⟨x, y⟩ := v
        have h1 := LinearMap.congr_fun hγ x
        have h2 := LinearMap.congr_fun hδ₁ y
        simp at h1 h2
        simp [hcd, hsplit, hδ₀', h2]
        linear_combination h1
    · rintro ⟨H0, H⟩ i
      refine ⟨?_, fun α hα => ?_⟩
      · cases i with
        | zero =>
          rintro φ hφ ⟨γ, hγ⟩
          refine ⟨0, ?_⟩
          obtain ⟨ψ, rfl⟩ := H0 φ (LinearMap.ext fun v => by
            have h1 := LinearMap.congr_fun hγ v.1
            have h2 := LinearMap.congr_fun hφ v.2
            simp [h00] at h1 h2
            simp [a0, hcd, ← h1, h2])
          simp
        | succ i =>
          rintro φ hφ ⟨γ, hγ⟩
          obtain ⟨ψ, hψ⟩ := H i (LinearMap.coprod γ φ) (LinearMap.ext fun v => by
            have h1 := LinearMap.congr_fun hγ v.1
            have h2 := LinearMap.congr_fun hφ v.2
            simp at h1 h2
            simp [hcs, h1, h2])
          refine ⟨ψ ∘ₗ LinearMap.inr W _ _, LinearMap.ext fun y => ?_⟩
          have := LinearMap.congr_fun hψ (0, y)
          simpa [hcd] using this
      · obtain ⟨ψ, hψ⟩ := H i (LinearMap.coprod α 0) (LinearMap.ext fun v => by
          have h1 := LinearMap.congr_fun hα v.1
          simp at h1
          simp [hcs, h1])
        refine ⟨ψ ∘ₗ LinearMap.inr W _ _, -(ψ ∘ₗ LinearMap.inl W _ _), LinearMap.ext fun y => ?_, LinearMap.ext fun x => ?_⟩
        · have := LinearMap.congr_fun hψ (0, y)
          simpa [hcd] using this
        · have := LinearMap.congr_fun hψ (x, 0)
          simp [hcd] at this
          simp
          rw [← this, ← map_neg, ← map_add]
          simp
  have hF : (∀ i, ReductionInjectiveInDegree u p i ∧ ReductionSurjectiveInDegree u p i) ↔ F0 ∧ ∀ i, F i := by
    constructor
    · intro H
      refine ⟨fun y _ => ?_, fun i v hv => ?_⟩
      · obtain ⟨x, y', z, -, rfl⟩ := (H 0).2 y ⟨0, by rw [h00', smul_zero]⟩
        exact ⟨(x, y'), z, rfl⟩
      · obtain ⟨x, y⟩ := v
        obtain ⟨⟨z1, z2⟩, hz⟩ := hv
        rw [hcd, Prod.smul_mk, Prod.mk.injEq] at hz
        obtain ⟨hz1, hz2⟩ := hz
        obtain ⟨x', z', rfl⟩ := (H i).1 x ⟨-z1, by rw [smul_neg, ← hz1, neg_neg]⟩ ⟨-y, z2, by rw [map_neg, ← hz2]; abel⟩
        obtain ⟨x'', y', w, ⟨w', hw'⟩, hw⟩ : ∃ x'' y' w, (∃ w' : C.X i, (C.d (i + 1) i).hom x'' = p • w') ∧
            y + (u.f (i + 1)).hom x' = (u.f (i + 1)).hom x'' + (D.d (i + 2) (i + 1)).hom y' + p • w :=
          (H (i + 1)).2 (y + (u.f (i + 1)).hom x')
          ⟨z2 - (u.f i).hom z', by
            show (D.d (i + 1) i).hom (y + _) = _
            simp only [map_add, map_smul] at hz2
            rw [smul_sub, ← hz2, map_add, comm_apply, add_comm _ ((D.d (i + 1) i).hom y), ← add_assoc]
            exact (add_sub_cancel_right _ _).symm⟩
        refine ⟨(x'' - x', y'), (z' + w', w), ?_⟩
        have hw'' : (C.d (i + 1) i).hom x'' = p • w' := hw'
        rw [Prod.smul_mk]
        refine Prod.ext ?_ ?_
        · show _ = -(C.d (i + 1) i).hom (x'' - x') + p • (z' + w')
          rw [map_sub, hw'', smul_add]; abel
        · show y = (u.f (i + 1)).hom (x'' - x') + (D.d (i + 2) (i + 1)).hom y' + p • w
          rw [eq_sub_of_add_eq hw, map_sub]; abel
    · rintro ⟨H0, H⟩ i
      refine ⟨fun x ⟨z1, hz1⟩ ⟨y, z, hyz⟩ => ?_, ?_⟩
      · obtain ⟨⟨x', y'⟩, ⟨w1, w2⟩, hw⟩ := H i (x, -y) ⟨(-z1, z), by
          rw [hcd, Prod.smul_mk, smul_neg, ← hz1]
          refine Prod.ext rfl ?_
          show (u.f i).hom x + (D.d (i + 1) i).hom (-y) = p • z
          rw [hyz, map_neg]; abel⟩
        exact ⟨-x', w1, (congrArg Prod.fst hw).trans (by rw [map_neg]; rfl)⟩
      · cases i with
        | zero =>
          intro y _
          obtain ⟨⟨x, y'⟩, z, hz⟩ := H0 y ⟨0, by simp⟩
          exact ⟨x, y', z, ⟨0, by rw [h00, smul_zero]⟩, hz⟩
        | succ i =>
          rintro y ⟨z, hz⟩
          obtain ⟨⟨x', y'⟩, ⟨w1, w2⟩, hw⟩ := H i (0, y) ⟨(0, z), by
            rw [hcd, Prod.smul_mk, map_zero, map_zero, neg_zero, zero_add, smul_zero]
            exact Prod.ext rfl hz⟩
          have h1 : (0 : C.X i) = -(C.d (i + 1) i).hom x' + p • w1 := congrArg Prod.fst hw
          exact ⟨x', y', w2, ⟨w1, neg_add_eq_zero.1 h1.symm⟩, congrArg Prod.snd hw⟩
  rw [hE, hF]
  constructor
  · rintro ⟨H0, H⟩
    exact ⟨fun y hy => red_exact_of_dual (k := k) hp hr hker (mappingConeDifferentialSucc u 0) a0 0 cc0 (fun θ hθ => by
        obtain ⟨ψ, hψ⟩ := H 0 θ hθ
        refine ⟨ψ ∘ₗ LinearMap.inr W _ _, LinearMap.ext fun v => ?_⟩
        have := LinearMap.congr_fun hψ v
        rw [← this]
        simp [a0, hcd, h00]) H0 y hy,
      fun i v hv => red_exact_of_dual (k := k) hp hr hker (mappingConeDifferentialSucc u (i + 1)) (mappingConeDifferentialSucc u i) (mappingConeDifferential₂ u i)
        (css i) (H (i + 1)) (H i) v hv⟩
  · rintro ⟨H0, H⟩
    exact ⟨fun φ hφ => dual_exact_of_red (k := k) hp hr hker a0 0 (LinearMap.zero_comp _) H0 φ hφ,
      fun i φ hφ => dual_exact_of_red (k := k) hp hr hker (mappingConeDifferentialSucc u i) (mappingConeDifferential₂ u i) (cc i) (H i) φ hφ⟩

end reduction

end ArtinAllFieldsProofs.LefschetzTraceInvariance
