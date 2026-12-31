import Mathlib
section
open CategoryTheory Limits
noncomputable section
namespace UniformisedCompactification
namespace AbstractCohomologySyzygies
attribute [local instance 2000] CategoryTheory.Abelian.toPreadditive
attribute [local instance 2000] CategoryTheory.Preadditive.preadditiveHasZeroMorphisms
universe w v u

structure CohomologicalDeltaFunctor (Λ : Type) [CommRing Λ] {C : Type u} [Category.{v} C] [Abelian C] (H : C → ℤ → Type w)
    [∀ F m, AddCommGroup (H F m)] [∀ F m, Module Λ (H F m)] where
  act : ∀ {F G : C}, (F ⟶ G) → ∀ m, H F m →ₗ[Λ] H G m
  act_comp : ∀ {F G K : C} (a : F ⟶ G) (b : G ⟶ K) (m : ℤ) (x : H F m), act b m (act a m x) = act (a ≫ b) m x
  dl : ∀ {S : ShortComplex C}, S.ShortExact → ∀ m m' : ℤ, 1 + m = m' → (H S.X₃ m →ₗ[Λ] H S.X₁ m')
  exA : ∀ {S : ShortComplex C} (hS : S.ShortExact) (m m' : ℤ) (h : 1 + m = m') (x : H S.X₁ m'),
    act S.f m' x = 0 ↔ ∃ y, dl hS m m' h y = x
  exB : ∀ {S : ShortComplex C} (_ : S.ShortExact) (m : ℤ) (x : H S.X₂ m), act S.g m x = 0 ↔ ∃ y, act S.f m y = x
  exC : ∀ {S : ShortComplex C} (hS : S.ShortExact) (m m' : ℤ) (h : 1 + m = m') (x : H S.X₃ m),
    dl hS m m' h x = 0 → ∃ y, act S.g m y = x

variable {Λ : Type} [CommRing Λ] {C : Type u} [Category.{v} C] [Abelian C] {H : C → ℤ → Type w}
  [∀ F m, AddCommGroup (H F m)] [∀ F m, Module Λ (H F m)] (E : CohomologicalDeltaFunctor Λ H)

section ses
variable {S : ShortComplex C} (hS : S.ShortExact)

theorem connecting_injective_of_subsingleton (m m' : ℤ) (h : 1 + m = m') (hs : Subsingleton (H S.X₂ m)) : Function.Injective (E.dl hS m m' h) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨z, hz⟩ := E.exC hS m m' h y hy
  rw [← hz, Subsingleton.elim z 0, map_zero]

theorem connecting_surjective_of_subsingleton (m m' : ℤ) (h : 1 + m = m') (hs : Subsingleton (H S.X₂ m')) :
    Function.Surjective (E.dl hS m m' h) := fun x => (E.exA hS m m' h x).1 (Subsingleton.elim _ _)

include hS in
theorem b_surj (m m' : ℤ) (h : 1 + m = m') (hs : Subsingleton (H S.X₁ m')) :
    Function.Surjective (E.act S.g m) := fun x => E.exC hS m m' h x (Subsingleton.elim _ _)

include hS in
theorem b_ker (m : ℤ) : LinearMap.ker (E.act S.g m) = LinearMap.range (E.act S.f m) := by
  ext x; exact E.exB hS m x

theorem range_connecting_eq_ker (m m' : ℤ) (h : 1 + m = m') : LinearMap.range (E.dl hS m m' h) = LinearMap.ker (E.act S.f m') := by
  ext x; exact (E.exA hS m m' h x).symm
end ses

theorem kernel_inclusion_comp_factorThruImage {A B : C} (e : A ⟶ B) : kernel.ι e ≫ factorThruImage e = 0 := by
  rw [← cancel_mono (image.ι e)]
  simp

theorem shortExact_kernel_image₄ {A B : C} (e : A ⟶ B) : (ShortComplex.mk _ _ (kernel_inclusion_comp_factorThruImage e)).ShortExact := by
  refine { exact := ?_ }
  let φ : ShortComplex.mk _ _ (kernel_inclusion_comp_factorThruImage e) ⟶ ShortComplex.mk (kernel.ι e) e (by simp) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := image.ι _ }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (ShortComplex.exact_kernel _)

def imageToKernelMap {A B K : C} {f : A ⟶ B} {g : B ⟶ K} (w : f ≫ g = 0) : image f ⟶ kernel g :=
  kernel.lift _ (image.ι f) (by rw [← cancel_epi (factorThruImage f), image.fac_assoc, comp_zero, w])

theorem imageToKernelMap_comp_kernel_inclusion {A B K : C} {f : A ⟶ B} {g : B ⟶ K} (w : f ≫ g = 0) : imageToKernelMap w ≫ kernel.ι g = image.ι f :=
  kernel.lift_ι _ _ _

instance {A B K : C} {f : A ⟶ B} {g : B ⟶ K} (w : f ≫ g = 0) : Mono (imageToKernelMap w) := mono_of_mono_fac (imageToKernelMap_comp_kernel_inclusion w)

theorem epi_map_imageToKernelMap {C' : Type*} [Category C'] [Abelian C'] (F : C ⥤ C') [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] {A B K : C} {f : A ⟶ B} {g : B ⟶ K} (w : f ≫ g = 0)
    (h : ((ShortComplex.mk f g w).map F).Exact) : Epi (F.map (imageToKernelMap w)) := by
  have e := (ShortComplex.exact_iff_epi_kernel_lift _).1 h
  have hl : kernel.lift g f w = factorThruImage f ≫ imageToKernelMap w := by
    rw [← cancel_mono (kernel.ι g), kernel.lift_ι, Category.assoc, imageToKernelMap_comp_kernel_inclusion, image.fac]
  have e2 : F.map (kernel.lift g f w) ≫ kernelComparison g F = kernel.lift _ _ _ :=
    map_lift_kernelComparison g F w
  rw [hl, Functor.map_comp, Category.assoc] at e2
  have : Epi (F.map (factorThruImage f) ≫ F.map (imageToKernelMap w) ≫ kernelComparison g F) := by
    rw [e2]; exact e
  have := epi_of_epi_fac (f := F.map (factorThruImage f)) (g := F.map (imageToKernelMap w) ≫ kernelComparison g F) rfl
  exact (epi_comp_iff_of_isIso _ _).1 this

structure AugmentedAcyclicComplex (n : ℕ) where
  Q : ℕ → C
  D : ∀ k, Q (k + 1) ⟶ Q k
  DD : ∀ k, D (k + 1) ≫ D k = 0
  bA : ∀ m, Function.Bijective (E.act (image.ι (D 0)) m)
  bZ : ∀ k m, Function.Bijective (E.act (imageToKernelMap (DD k)) m)
  van : ∀ k (m : ℤ), m ≠ n → Subsingleton (H (Q (k + 1)) m)
  cd : ∃ B : ℕ, ∀ (F : C) (m : ℤ), B < m → Subsingleton (H F m)

variable {E} {n : ℕ} (X : AugmentedAcyclicComplex E n)

def trDeg (F : C) {m m' : ℤ} (h : m = m') : H F m ≃ₗ[Λ] H F m' := by subst h; exact LinearEquiv.refl _ _

def jAe (m : ℤ) : H (image (X.D 0)) m ≃ₗ[Λ] H (X.Q 0) m := LinearEquiv.ofBijective _ (X.bA m)

def imageKernelCohomologyEquiv (k : ℕ) (m : ℤ) : H (image (X.D (k + 1))) m ≃ₗ[Λ] H (kernel (X.D k)) m :=
  LinearEquiv.ofBijective _ (X.bZ k m)

def dlk (k : ℕ) (m m' : ℤ) (h : 1 + m = m') : H (image (X.D k)) m →ₗ[Λ] H (kernel (X.D k)) m' :=
  E.dl (shortExact_kernel_image₄ (X.D k)) m m' h

def Psi : ∀ (k : ℕ) (m m' : ℤ), m + k = m' → (H (X.Q 0) m →ₗ[Λ] H (image (X.D k)) m')
  | 0, m, m', h => (jAe X m').symm.toLinearMap ∘ₗ (trDeg (Λ := Λ) _ (by omega : m = m')).toLinearMap
  | k + 1, m, m', _ => (imageKernelCohomologyEquiv X k m').symm.toLinearMap ∘ₗ dlk X k (m' - 1) m' (by omega) ∘ₗ
      Psi k m (m' - 1) (by omega)

def Phi (k : ℕ) (m m' : ℤ) (h : m + k + 1 = m') : H (X.Q 0) m →ₗ[Λ] H (kernel (X.D k)) m' :=
  dlk X k (m' - 1) m' (by omega) ∘ₗ Psi X k m (m' - 1) (by omega)

def sMap (k : ℕ) : H (X.Q (k + 1 + 1)) n →ₗ[Λ] H (kernel (X.D k)) n :=
  (imageKernelCohomologyEquiv X k n).toLinearMap ∘ₗ E.act (factorThruImage (X.D (k + 1))) n

theorem act_differential_eq_act_kernel (k : ℕ) (x : H (X.Q (k + 1 + 1)) n) :
    E.act (X.D (k + 1)) n x = E.act (kernel.ι (X.D k)) n (sMap X k x) := by
  show _ = E.act _ n (E.act (imageToKernelMap (X.DD k)) n (E.act _ n x))
  rw [E.act_comp, E.act_comp, imageToKernelMap_comp_kernel_inclusion, image.fac]

theorem D0_eq (x : H (X.Q (0 + 1)) n) :
    E.act (X.D 0) n x = jAe X n (E.act (factorThruImage (X.D 0)) n x) := by
  show _ = E.act _ n (E.act _ n x)
  rw [E.act_comp, image.fac]

theorem syzygyConnecting_injective (k : ℕ) (m m' : ℤ) (h : 1 + m = m') (hm : m ≠ n) : Function.Injective (dlk X k m m' h) :=
  connecting_injective_of_subsingleton E (shortExact_kernel_image₄ (X.D k)) m m' h (X.van k m hm)

theorem subsingleton_cohomology_kernel_of_bound {B : ℕ} (hB : ∀ (F : C) (m : ℤ), B < m → Subsingleton (H F m)) :
    ∀ (j k : ℕ) (m : ℤ), (n : ℤ) < m → (B : ℤ) < m + j → Subsingleton (H (kernel (X.D k)) m)
  | 0, k, m, _, h2 => hB _ m (by omega)
  | j + 1, k, m, h1, h2 => by
    have := subsingleton_cohomology_kernel_of_bound hB j (k + 1) (m + 1) (by omega) (by omega)
    exact ((syzygyConnecting_injective X (k + 1) m (m + 1) (by omega) (by omega)).comp (imageKernelCohomologyEquiv X k m).symm.injective).subsingleton

theorem subsingleton_cohomology_kernel (k : ℕ) (m : ℤ) (h : (n : ℤ) < m) : Subsingleton (H (kernel (X.D k)) m) := by
  obtain ⟨B, hB⟩ := X.cd
  exact subsingleton_cohomology_kernel_of_bound X hB (B + 1) k m h (by omega)

theorem subsingleton_cohomology_of_lt₂ (m : ℤ) (h : (n : ℤ) < m) : Subsingleton (H (X.Q 0) m) := by
  have := subsingleton_cohomology_kernel X 0 (m + 1) (by omega)
  exact ((syzygyConnecting_injective X 0 m (m + 1) (by omega) (by omega)).comp (jAe X m).symm.injective).subsingleton

theorem p_surj (k : ℕ) : Function.Surjective (E.act (factorThruImage (X.D k)) n) :=
  b_surj E (shortExact_kernel_image₄ (X.D k)) n (n + 1) (add_comm _ _) (subsingleton_cohomology_kernel X k (n + 1) (by omega))

theorem p_ker (k : ℕ) : LinearMap.ker (E.act (factorThruImage (X.D k)) n) =
    LinearMap.range (E.act (kernel.ι (X.D k)) n) := b_ker E (shortExact_kernel_image₄ (X.D k)) n

theorem s_surj (k : ℕ) : Function.Surjective (sMap X k) := (imageKernelCohomologyEquiv X k n).surjective.comp (p_surj X (k + 1))

theorem D_range (k : ℕ) : LinearMap.range (E.act (X.D (k + 1)) n) = LinearMap.range (E.act (kernel.ι (X.D k)) n) := by
  have e : E.act (X.D (k + 1)) n = E.act (kernel.ι (X.D k)) n ∘ₗ sMap X k := LinearMap.ext (act_differential_eq_act_kernel X k)
  rw [e, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (s_surj X k))]

theorem s_ker (k : ℕ) : LinearMap.ker (sMap X k) = LinearMap.range (E.act (X.D (k + 1 + 1)) n) := by
  rw [D_range, sMap, LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _), p_ker]

theorem eps_surj : Function.Surjective (E.act (X.D 0) n) := by
  intro y
  obtain ⟨x, hx⟩ := p_surj X 0 ((jAe X n).symm y)
  exact ⟨x, by rw [D0_eq X, hx]; exact (jAe X n).apply_symm_apply y⟩

theorem eps_ker : LinearMap.ker (E.act (X.D 0) n) = LinearMap.range (E.act (X.D (0 + 1)) n) := by
  have e0 : E.act (X.D 0) n = (jAe X n).toLinearMap ∘ₗ E.act (factorThruImage (X.D 0)) n := LinearMap.ext (D0_eq X)
  rw [e0, D_range, LinearMap.ker_comp_of_ker_eq_bot _ (LinearEquiv.ker _), p_ker]

theorem Psi_bij : ∀ (k : ℕ) (m m' : ℤ) (h : m + k = m'), m' < n → Function.Bijective (Psi X k m m' h)
  | 0, m, m', h, _ => (jAe X m').symm.bijective.comp (trDeg (Λ := Λ) _ (by omega : m = m')).bijective
  | k + 1, m, m', h, hm => by
    have h1 : Function.Bijective (dlk X k (m' - 1) m' (by omega)) :=
      ⟨syzygyConnecting_injective X k (m' - 1) m' (by omega) (by omega),
        connecting_surjective_of_subsingleton E (shortExact_kernel_image₄ (X.D k)) (m' - 1) m' (by omega) (X.van k m' (by omega))⟩
    exact (imageKernelCohomologyEquiv X k m').symm.bijective.comp (h1.comp (Psi_bij k m (m' - 1) (by omega) (by omega)))

theorem Phi_inj (k : ℕ) (m : ℤ) (h : m + k + 1 = n) : Function.Injective (Phi X k m n h) :=
  (syzygyConnecting_injective X k ((n : ℤ) - 1) n (by omega) (by omega)).comp (Psi_bij X k m _ (by omega) (by omega)).1

theorem Phi_range (k : ℕ) (m : ℤ) (h : m + k + 1 = n) :
    LinearMap.range (Phi X k m n h) = LinearMap.ker (E.act (kernel.ι (X.D k)) n) := by
  rw [Phi, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (Psi_bij X k m _ (by omega) (by omega)).2)]
  exact range_connecting_eq_ker E (shortExact_kernel_image₄ (X.D k)) _ _ _

end AbstractCohomologySyzygies
end UniformisedCompactification
end
end
section
open CategoryTheory Limits
noncomputable section
namespace UniformisedCompactification
namespace AbstractCohomologySyzygies
attribute [local instance 2000] CategoryTheory.Abelian.toPreadditive
attribute [local instance 2000] CategoryTheory.Preadditive.preadditiveHasZeroMorphisms
universe w v u
variable {Λ : Type} [CommRing Λ] {C : Type u} [Category.{v} C] [Abelian C] {H : C → ℤ → Type w}
  [∀ F m, AddCommGroup (H F m)] [∀ F m, Module Λ (H F m)] {E : CohomologicalDeltaFunctor Λ H} {n : ℕ}

abbrev AugmentedCycles (X : AugmentedAcyclicComplex E n) (k : ℕ) : Submodule Λ (H (X.Q (k + 1 + 1)) n) := LinearMap.ker (E.act (X.D (k + 1)) n)

abbrev AugmentedBoundaries (X : AugmentedAcyclicComplex E n) (k : ℕ) : Submodule Λ (AugmentedCycles X k) :=
  (LinearMap.range (E.act (X.D (k + 1 + 1)) n)).comap (AugmentedCycles X k).subtype

section theta
variable (X : AugmentedAcyclicComplex E n) (k : ℕ) (m : ℤ) (hm : m + k + 1 = n)

theorem s_mem (x : AugmentedCycles X k) : (sMap X k ∘ₗ (AugmentedCycles X k).subtype) x ∈ LinearMap.range (Phi X k m n hm) := by
  rw [Phi_range, LinearMap.mem_ker]
  have h : E.act (X.D (k + 1)) n x.1 = 0 := x.2
  rw [act_differential_eq_act_kernel] at h
  exact h

def Fmap : AugmentedCycles X k →ₗ[Λ] H (X.Q 0) m :=
  (LinearEquiv.ofInjective (Phi X k m n hm) (Phi_inj X k m hm)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (sMap X k ∘ₗ (AugmentedCycles X k).subtype) (s_mem X k m hm)

theorem Fmap_spec (x : AugmentedCycles X k) : Phi X k m n hm (Fmap X k m hm x) = sMap X k x.1 :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (Phi X k m n hm) (Phi_inj X k m hm)).apply_symm_apply
    ⟨sMap X k x.1, s_mem X k m hm x⟩)

theorem Fmap_surj : Function.Surjective (Fmap X k m hm) := by
  intro c
  obtain ⟨x, hx⟩ := s_surj X k (Phi X k m n hm c)
  have hk : x ∈ AugmentedCycles X k := by
    rw [LinearMap.mem_ker, act_differential_eq_act_kernel, hx, ← LinearMap.mem_ker, ← Phi_range X k m hm]
    exact ⟨c, rfl⟩
  exact ⟨⟨x, hk⟩, Phi_inj X k m hm (by rw [Fmap_spec]; exact hx)⟩

theorem Fmap_ker : AugmentedBoundaries X k = LinearMap.ker (Fmap X k m hm) := by
  ext x
  rw [Submodule.mem_comap, ← s_ker X, LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    exact Phi_inj X k m hm (by rw [Fmap_spec, map_zero]; exact h)
  · intro h
    have := Fmap_spec X k m hm x
    rw [h, map_zero] at this
    exact this.symm

def theta : H (X.Q 0) m ≃ₗ[Λ] (AugmentedCycles X k ⧸ AugmentedBoundaries X k) :=
  ((Submodule.quotEquivOfEq _ _ (Fmap_ker X k m hm)).trans
    ((Fmap X k m hm).quotKerEquivOfSurjective (Fmap_surj X k m hm))).symm

theorem theta_symm (x : AugmentedCycles X k) : (theta X k m hm).symm (Submodule.Quotient.mk x) = Fmap X k m hm x := rfl

theorem theta_spec (c : H (X.Q 0) m) (x : AugmentedCycles X k) (h : theta X k m hm c = Submodule.Quotient.mk x) :
    Phi X k m n hm c = sMap X k x.1 := by
  have e : c = Fmap X k m hm x := by rw [← theta_symm X k m hm, ← h, LinearEquiv.symm_apply_apply]
  rw [e, Fmap_spec]

theorem theta_of (c : H (X.Q 0) m) (x : AugmentedCycles X k) (h : Phi X k m n hm c = sMap X k x.1) :
    theta X k m hm c = Submodule.Quotient.mk x := by
  have e : Fmap X k m hm x = c := Phi_inj X k m hm (by rw [Fmap_spec, h])
  rw [← e, ← theta_symm X k m hm, LinearEquiv.apply_symm_apply]
end theta

variable {C' : Type u} [Category.{v} C'] [Abelian C'] {H' : C' → ℤ → Type w}
  [∀ F m, AddCommGroup (H' F m)] [∀ F m, Module Λ (H' F m)]

structure CohomologyActionOverFunctor (E : CohomologicalDeltaFunctor Λ H) (E' : CohomologicalDeltaFunctor Λ H') (P : C ⥤ C')
    (ov : ∀ (F : C) (G : C'), (P.obj F ⟶ G) → ∀ m, H F m → H' G m) : Prop where
  zero : ∀ F G u m, ov F G u m 0 = 0
  sq : ∀ {A B : C} {A' B' : C'} {a : A ⟶ B} {b : A' ⟶ B'} {u : P.obj A ⟶ A'} {v : P.obj B ⟶ B'},
    P.map a ≫ v = u ≫ b → ∀ m x, ov _ _ v m (E.act a m x) = E'.act b m (ov _ _ u m x)
  dn : ∀ {S : ShortComplex C} {S' : ShortComplex C'} (hS : S.ShortExact) (hS' : S'.ShortExact)
    (u₁ : P.obj S.X₁ ⟶ S'.X₁) (u₂ : P.obj S.X₂ ⟶ S'.X₂) (u₃ : P.obj S.X₃ ⟶ S'.X₃),
    P.map S.f ≫ u₂ = u₁ ≫ S'.f → P.map S.g ≫ u₃ = u₂ ≫ S'.g → ∀ (m m' : ℤ) (h : 1 + m = m') x,
    ov _ _ u₁ m' (E.dl hS m m' h x) = E'.dl hS' m m' h (ov _ _ u₃ m x)

variable {E' : CohomologicalDeltaFunctor Λ H'} {P : C ⥤ C'} [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

theorem exists_kernel_image_maps {A B : C} {A' B' : C'} (e : A ⟶ B) (e' : A' ⟶ B') (u : P.obj A ⟶ A') (v : P.obj B ⟶ B')
    (w : P.map e ≫ v = u ≫ e') : ∃ (z : P.obj (kernel e) ⟶ kernel e') (c : P.obj (image e) ⟶ image e'),
    P.map (kernel.ι e) ≫ u = z ≫ kernel.ι e' ∧ P.map (factorThruImage e) ≫ c = u ≫ factorThruImage e' ∧
    P.map (image.ι e) ≫ v = c ≫ image.ι e' := by
  let z : P.obj (kernel e) ⟶ kernel e' := kernel.lift _ (P.map (kernel.ι e) ≫ u) (by
    rw [Category.assoc, ← w, ← Functor.map_comp_assoc, kernel.condition, Functor.map_zero, zero_comp])
  have hz : z ≫ kernel.ι e' = P.map (kernel.ι e) ≫ u := kernel.lift_ι _ _ _
  have hS := (shortExact_kernel_image₄ e).map_of_exact P
  have := hS.epi_g
  have h0 : P.map (kernel.ι e) ≫ u ≫ factorThruImage e' = 0 := by
    rw [← Category.assoc, ← hz, Category.assoc, kernel_inclusion_comp_factorThruImage, comp_zero]
  let c : P.obj (image e) ⟶ image e' :=
    hS.exact.desc (show P.obj A ⟶ image e' from u ≫ factorThruImage e') h0
  have hc : P.map (factorThruImage e) ≫ c = u ≫ factorThruImage e' := hS.exact.g_desc _ _
  refine ⟨z, c, hz.symm, hc, ?_⟩
  have : Epi (P.map (factorThruImage e)) := hS.epi_g
  rw [← cancel_epi (P.map (factorThruImage e)), reassoc_of% hc, image.fac, ← Functor.map_comp_assoc, image.fac, w]

theorem theta_nat {ov} (O : CohomologyActionOverFunctor E E' P ov) (X : AugmentedAcyclicComplex E n) (Y : AugmentedAcyclicComplex E' n) (q : ∀ k, P.obj (X.Q k) ⟶ Y.Q k)
    (w : ∀ k, P.map (X.D k) ≫ q k = q (k + 1) ≫ Y.D k) (k : ℕ) (m : ℤ) (hm : m + k + 1 = n)
    (c : H (X.Q 0) m) (x : AugmentedCycles X k) (h : theta X k m hm c = Submodule.Quotient.mk x) :
    ∃ hx : ov _ _ (q (k + 1 + 1)) n x.1 ∈ AugmentedCycles Y k,
      theta Y k m hm (ov _ _ (q 0) m c) = Submodule.Quotient.mk ⟨_, hx⟩ := by
  choose z cc hz hp hi using fun k => exists_kernel_image_maps (X.D k) (Y.D k) (q (k + 1)) (q k) (w k)
  have sZ : ∀ k, P.map (imageToKernelMap (X.DD k)) ≫ z k = cc (k + 1) ≫ imageToKernelMap (Y.DD k) := fun k => by
    rw [← cancel_mono (kernel.ι (Y.D k)), Category.assoc, Category.assoc, ← hz, ← Functor.map_comp_assoc,
      imageToKernelMap_comp_kernel_inclusion, imageToKernelMap_comp_kernel_inclusion, hi]
  have dn : ∀ k (m m' : ℤ) (h : 1 + m = m') x, ov _ _ (z k) m' (dlk X k m m' h x) =
      dlk Y k m m' h (ov _ _ (cc k) m x) := fun k m m' h x =>
    O.dn (shortExact_kernel_image₄ (X.D k)) (shortExact_kernel_image₄ (Y.D k)) (z k) (q (k + 1)) (cc k) (hz k) (hp k) m m' h x
  have ps : ∀ (k : ℕ) (m m' : ℤ) (h : m + k = m') x, ov _ _ (cc k) m' (Psi X k m m' h x) =
      Psi Y k m m' h (ov _ _ (q 0) m x) := by
    intro k
    induction k with
    | zero =>
      intro m m' h x
      obtain rfl : m' = m := by omega
      show ov _ _ (cc 0) m' ((jAe X m').symm x) = (jAe Y m').symm (ov _ _ (q 0) m' x)
      rw [LinearEquiv.eq_symm_apply]
      have := O.sq (hi 0) m' ((jAe X m').symm x)
      have e : E.act (image.ι (X.D 0)) m' ((jAe X m').symm x) = x := (jAe X m').apply_symm_apply x
      rw [e] at this
      exact this.symm
    | succ k ih =>
      intro m m' h x
      show ov _ _ (cc (k + 1)) m' ((imageKernelCohomologyEquiv X k m').symm (dlk X k (m' - 1) m' (by omega)
          (Psi X k m (m' - 1) (by omega) x))) =
        (imageKernelCohomologyEquiv Y k m').symm (dlk Y k (m' - 1) m' (by omega) (Psi Y k m (m' - 1) (by omega) (ov _ _ (q 0) m x)))
      rw [← ih m (m' - 1) (by omega) x, ← dn, LinearEquiv.eq_symm_apply]
      generalize dlk X k (m' - 1) m' (by omega) (Psi X k m (m' - 1) (by omega) x) = y
      have := O.sq (sZ k) m' ((imageKernelCohomologyEquiv X k m').symm y)
      have e : E.act (imageToKernelMap (X.DD k)) m' ((imageKernelCohomologyEquiv X k m').symm y) = y := (imageKernelCohomologyEquiv X k m').apply_symm_apply y
      rw [e] at this
      exact this.symm
  have hx : ov _ _ (q (k + 1 + 1)) n x.1 ∈ AugmentedCycles Y k := by
    have h0 : E.act (X.D (k + 1)) n x.1 = 0 := x.2
    rw [LinearMap.mem_ker, ← O.sq (w (k + 1)), h0, O.zero]
  refine ⟨hx, theta_of Y k m hm _ _ ?_⟩
  have h1 : dlk X k (n - 1) n (by omega) (Psi X k m (n - 1) (by omega) c) =
      E.act (imageToKernelMap (X.DD k)) n (E.act (factorThruImage (X.D (k + 1))) n x.1) := theta_spec X k m hm c x h
  show dlk Y k (n - 1) n (by omega) (Psi Y k m (n - 1) (by omega) (ov _ _ (q 0) m c)) =
    E'.act (imageToKernelMap (Y.DD k)) n (E'.act (factorThruImage (Y.D (k + 1))) n (ov _ _ (q (k + 1 + 1)) n x.1))
  rw [← ps, ← dn, h1, O.sq (sZ k), O.sq (hp (k + 1))]

end AbstractCohomologySyzygies
end UniformisedCompactification
end
end
section
open CategoryTheory Limits
noncomputable section
namespace UniformisedCompactification
namespace AbstractCohomologySyzygies
attribute [local instance 2000] CategoryTheory.Abelian.toPreadditive
attribute [local instance 2000] CategoryTheory.Preadditive.preadditiveHasZeroMorphisms
universe w v u
variable {Λ : Type} [CommRing Λ] {C : Type u} [Category.{v} C] [Abelian C] {H : C → ℤ → Type w}
  [∀ F m, AddCommGroup (H F m)] [∀ F m, Module Λ (H F m)]

structure Hyp (E : CohomologicalDeltaFunctor Λ H) (n : ℕ) (P : ℕ → C) (d : ∀ k, P (k + 1) ⟶ P k) (A : C) (ε : P 0 ⟶ A) : Prop where
  dd : ∀ k, d (k + 1) ≫ d k = 0
  dε : d 0 ≫ ε = 0
  bA : ∀ m, Function.Bijective (E.act (image.ι ε) m)
  b0 : ∀ m, Function.Bijective (E.act (imageToKernelMap dε) m)
  bZ : ∀ k m, Function.Bijective (E.act (imageToKernelMap (dd k)) m)
  van : ∀ k (m : ℤ), m ≠ n → Subsingleton (H (P k) m)
  cd : ∃ B : ℕ, ∀ (F : C) (m : ℤ), B < m → Subsingleton (H F m)

variable {E : CohomologicalDeltaFunctor Λ H} {n : ℕ} {P : ℕ → C} {d : ∀ k, P (k + 1) ⟶ P k} {A : C} {ε : P 0 ⟶ A}

theorem Hyp.ofPts {ι : Type} {C₀ : Type u} [Category.{v} C₀] [Abelian C₀] (F : ι → C ⥤ C₀)
    [∀ t, (F t).PreservesZeroMorphisms] [∀ t, PreservesFiniteLimits (F t)]
    (hb : ∀ {G K : C} (a : G ⟶ K), Mono a → (∀ t, Epi ((F t).map a)) → ∀ m, Function.Bijective (E.act a m))
    (dd : ∀ k, d (k + 1) ≫ d k = 0) (dε : d 0 ≫ ε = 0)
    (ex0 : ∀ t, ((ShortComplex.mk _ _ dε).map (F t)).Exact ∧ Epi ((F t).map ε))
    (ex : ∀ t k, ((ShortComplex.mk _ _ (dd k)).map (F t)).Exact)
    (van : ∀ k (m : ℤ), m ≠ n → Subsingleton (H (P k) m))
    (cd : ∃ B : ℕ, ∀ (F : C) (m : ℤ), B < m → Subsingleton (H F m)) : Hyp E n P d A ε where
  dd := dd
  dε := dε
  bA := hb _ inferInstance fun t => by
    have := (ex0 t).2
    exact epi_of_epi_fac (f := (F t).map (factorThruImage ε)) (by rw [← Functor.map_comp, image.fac])
  b0 := hb _ inferInstance fun t => epi_map_imageToKernelMap (F t) dε (ex0 t).1
  bZ k := hb _ inferInstance fun t => epi_map_imageToKernelMap (F t) (dd k) (ex t k)
  van := van
  cd := cd

def augmentedTerm (P : ℕ → C) (A : C) : ℕ → C
  | 0 => A
  | k + 1 => P k

def augmentedDifferential (d : ∀ k, P (k + 1) ⟶ P k) (ε : P 0 ⟶ A) : ∀ k, augmentedTerm P A (k + 1) ⟶ augmentedTerm P A k
  | 0 => ε
  | k + 1 => d k

def Hyp.aug (h : Hyp E n P d A ε) : AugmentedAcyclicComplex E n where
  Q := augmentedTerm P A
  D := augmentedDifferential d ε
  DD k := by
    cases k with
    | zero => exact h.dε
    | succ k => exact h.dd k
  bA := h.bA
  bZ k := by
    cases k with
    | zero => exact h.b0
    | succ k => exact h.bZ k
  van := h.van
  cd := h.cd

theorem Hyp.subsingleton_cohomology_of_lt₃ (h : Hyp E n P d A ε) (m : ℤ) (hm : (n : ℤ) < m) : Subsingleton (H A m) := AbstractCohomologySyzygies.subsingleton_cohomology_of_lt₂ h.aug m hm

theorem Hyp.surj (h : Hyp E n P d A ε) : Function.Surjective (E.act ε n) := eps_surj h.aug

theorem Hyp.ker (h : Hyp E n P d A ε) : LinearMap.ker (E.act ε n) = LinearMap.range (E.act (d 0) n) :=
  eps_ker h.aug

def Hyp.θ (h : Hyp E n P d A ε) (δ : ∀ k, H (P (k + 1)) n →ₗ[Λ] H (P k) n) (hδ : δ = fun k => E.act (d k) n)
    (k : ℕ) (m : ℤ) (hm : m + k + 1 = n) : H A m ≃ₗ[Λ]
    (LinearMap.ker (δ k) ⧸ (LinearMap.range (δ (k + 1))).comap (LinearMap.ker (δ k)).subtype) := by
  subst hδ
  exact theta h.aug k m hm

variable {C' : Type u} [Category.{v} C'] [Abelian C'] {H' : C' → ℤ → Type w}
  [∀ F m, AddCommGroup (H' F m)] [∀ F m, Module Λ (H' F m)] {E' : CohomologicalDeltaFunctor Λ H'}

theorem Hyp.nat {G : C ⥤ C'} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {P' : ℕ → C'} {d' : ∀ k, P' (k + 1) ⟶ P' k} {A' : C'} {ε' : P' 0 ⟶ A'} {ov} (O : CohomologyActionOverFunctor E E' G ov)
    (h : Hyp E n P d A ε) (h' : Hyp E' n P' d' A' ε') (δ hδ δ' hδ') (f : ∀ k, G.obj (P k) ⟶ P' k)
    (a : G.obj A ⟶ A') (wd : ∀ k, G.map (d k) ≫ f k = f (k + 1) ≫ d' k) (wε : G.map ε ≫ a = f 0 ≫ ε')
    (k : ℕ) (m : ℤ) (hm : m + k + 1 = n) (c : H A m) (x : LinearMap.ker (δ k))
    (hc : h.θ δ hδ k m hm c = Submodule.Quotient.mk x) (y : H' (P' (k + 1)) n) (c' : H' A' m)
    (hy : y = ov _ _ (f (k + 1)) n x.1) (hc' : c' = ov _ _ a m c) :
    ∃ hx : y ∈ LinearMap.ker (δ' k), h'.θ δ' hδ' k m hm c' = Submodule.Quotient.mk ⟨y, hx⟩ := by
  subst hδ hδ' hy hc'
  let q : ∀ k, G.obj (h.aug.Q k) ⟶ h'.aug.Q k := fun k => match k with
    | 0 => a
    | k + 1 => f k
  refine theta_nat O h.aug h'.aug q (fun k => ?_) k m hm c x hc
  cases k with
  | zero => exact wε
  | succ k => exact wd k

theorem Hyp.nat_id
    (dn : ∀ {S S' : ShortComplex C} (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S') (m m' : ℤ)
      (h : 1 + m = m') x, E.act φ.τ₁ m' (E.dl hS m m' h x) = E.dl hS' m m' h (E.act φ.τ₃ m x))
    {P' : ℕ → C} {d' : ∀ k, P' (k + 1) ⟶ P' k} {A' : C} {ε' : P' 0 ⟶ A'}
    (h : Hyp E n P d A ε) (h' : Hyp E n P' d' A' ε') (δ hδ δ' hδ') (f : ∀ k, P k ⟶ P' k)
    (a : A ⟶ A') (wd : ∀ k, d k ≫ f k = f (k + 1) ≫ d' k) (wε : ε ≫ a = f 0 ≫ ε')
    (k : ℕ) (m : ℤ) (hm : m + k + 1 = n) (c : H A m) (x : LinearMap.ker (δ k))
    (hc : h.θ δ hδ k m hm c = Submodule.Quotient.mk x) (y : H (P' (k + 1)) n) (c' : H A' m)
    (hy : y = E.act (f (k + 1)) n x.1) (hc' : c' = E.act a m c) :
    ∃ hx : y ∈ LinearMap.ker (δ' k), h'.θ δ' hδ' k m hm c' = Submodule.Quotient.mk ⟨y, hx⟩ := by
  have O : CohomologyActionOverFunctor E E (𝟭 C) (fun F G u m x => E.act (show F ⟶ G from u) m x) :=
    { zero := fun _ _ _ _ => map_zero _
      sq := fun {A B A' B' a b u v} w m x => by
        have w' : a ≫ (show B ⟶ B' from v) = (show A ⟶ A' from u) ≫ b := w
        show E.act _ m (E.act _ m x) = E.act _ m (E.act _ m x)
        rw [E.act_comp, E.act_comp, w']
      dn := fun hS hS' u₁ u₂ u₃ w₁ w₂ m m' hm x =>
        dn hS hS' ⟨u₁, u₂, u₃, w₁.symm, w₂.symm⟩ m m' hm x }
  exact Hyp.nat O h h' δ hδ δ' hδ' f a wd wε k m hm c x hc y c' hy hc'

theorem ext_nat [HasExt.{w} C] [HasExt.{w} C'] (G : C ⥤ C') [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {S : ShortComplex C} {S' : ShortComplex C'} (hS : S.ShortExact) (hS' : S'.ShortExact)
    (u₁ : G.obj S.X₁ ⟶ S'.X₁) (u₂ : G.obj S.X₂ ⟶ S'.X₂) (u₃ : G.obj S.X₃ ⟶ S'.X₃)
    (w₁ : G.map S.f ≫ u₂ = u₁ ≫ S'.f) (w₂ : G.map S.g ≫ u₃ = u₂ ≫ S'.g) :
    (hS.extClass.mapExactFunctor G).comp (Abelian.Ext.mk₀ u₁) (add_zero 1) =
      (Abelian.Ext.mk₀ u₃).comp hS'.extClass (zero_add 1) := by
  have e := ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact G) hS' ⟨u₁, u₂, u₃, w₁.symm, w₂.symm⟩
  rw [← Abelian.Ext.mapExactFunctor_extClass] at e
  exact e

end AbstractCohomologySyzygies
end UniformisedCompactification
end
end
