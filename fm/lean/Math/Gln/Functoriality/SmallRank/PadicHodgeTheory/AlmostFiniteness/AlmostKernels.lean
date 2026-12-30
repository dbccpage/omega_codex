import Mathlib
import Gln.ForMathlib.Compatibility.ShortNames
section

open TensorProduct

namespace PerfectRingCohomology
namespace AlmostKernels
section
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable {F Y : Type*} [AddCommGroup F] [Module A F] [AddCommGroup Y] [Module A Y] [Module B Y]
  [IsScalarTower A B Y]
def Good (u : F →ₗ[A] Y) (c : B) : Prop :=
  (∀ z : Y, ∃ t : B ⊗[A] F, u.liftBaseChange B t = c • z) ∧
  ∀ t : B ⊗[A] F, u.liftBaseChange B t = 0 → c • t = 0
end

section Lemmas₂
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable {F G Y : Type*} [AddCommGroup F] [Module A F] [AddCommGroup G] [Module A G]
  [AddCommGroup Y] [Module A Y] [Module B Y] [IsScalarTower A B Y]
theorem liftBaseChange_lTensor (u : F →ₗ[A] Y) (h : G →ₗ[A] F) (t : B ⊗[A] G) :
    u.liftBaseChange B (h.lTensor B t) = (u ∘ₗ h).liftBaseChange B t := by
  induction t with
  | zero => simp
  | tmul b v => simp
  | add x y hx hy => simp only [map_add, hx, hy]
theorem lTensor_smul_baseChange (h : G →ₗ[A] F) (c : B) (t : B ⊗[A] G) :
    h.lTensor B (c • t) = c • h.lTensor B t := by
  induction t with
  | zero => simp
  | tmul b v => simp [TensorProduct.smul_tmul']
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
end Lemmas₂

section core
variable {A B D : Type} [CommRing A] [CommRing B] [Algebra A B] [CommRing D] [Algebra A D]
variable {E : Type} {T Y Y' V : Type*} [AddCommGroup T] [Module A T] [Module D T] [IsScalarTower A D T]
  [AddCommGroup E] [Module A E] [Module B E] [Module D E] [IsScalarTower A B E] [IsScalarTower A D E]
  [SMulCommClass D B E]
  [AddCommGroup Y] [Module A Y] [Module B Y] [Module D Y] [IsScalarTower A B Y] [IsScalarTower A D Y]
  [SMulCommClass D B Y]
  [AddCommGroup Y'] [Module A Y'] [Module B Y'] [Module D Y'] [IsScalarTower A B Y'] [IsScalarTower A D Y']
  [AddCommGroup V] [Module A V] [Module D V] [IsScalarTower A D V]

omit [SMulCommClass D B E] in
theorem lift_inj (ρ : V →ₗ[D] E)
    (H2 : ∀ t : B ⊗[A] V, (ρ.restrictScalars A).liftBaseChange B t = 0 →
      t ∈ LinearMap.range (LinearMap.lTensor B ((LinearMap.ker ρ).subtype.restrictScalars A))) :
    Function.Injective (((LinearMap.range ρ).subtype.restrictScalars A).liftBaseChange B) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  have hs : Function.Surjective (ρ.rangeRestrict.restrictScalars A) := ρ.surjective_rangeRestrict
  obtain ⟨t0, rfl⟩ := LinearMap.lTensor_surjective B hs t
  have h4 : ((LinearMap.range ρ).subtype.restrictScalars A) ∘ₗ
      (ρ.rangeRestrict.restrictScalars A) = ρ.restrictScalars A := LinearMap.ext fun v => rfl
  rw [liftBaseChange_lTensor, h4] at ht
  obtain ⟨t1, rfl⟩ := H2 t0 ht
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  have : (ρ.rangeRestrict.restrictScalars A) ∘ₗ ((LinearMap.ker ρ).subtype.restrictScalars A) = 0 :=
    LinearMap.ext fun v => Subtype.ext v.2
  rw [this, LinearMap.lTensor_zero]; rfl

abbrev Kb (ρ : V →ₗ[D] E) (ψ : V →ₗ[D] T) : Submodule D E := (LinearMap.ker ψ).map ρ
abbrev ρF (ρ : V →ₗ[D] E) (ψ : V →ₗ[D] T) : Kb ρ ψ →ₗ[D] E := (Kb ρ ψ).subtype

omit [SMulCommClass D B E] in
theorem kernel_liftBaseChange_injective [Module.Flat A B] (ρ : V →ₗ[D] E) (ψ : V →ₗ[D] T)
    (H2 : ∀ t : B ⊗[A] V, (ρ.restrictScalars A).liftBaseChange B t = 0 →
      t ∈ LinearMap.range (LinearMap.lTensor B ((LinearMap.ker ρ).subtype.restrictScalars A))) :
    Function.Injective (((ρF ρ ψ).restrictScalars A).liftBaseChange B) := by
  have hle : Kb ρ ψ ≤ LinearMap.range ρ := LinearMap.map_le_range
  let i : Kb ρ ψ →ₗ[D] LinearMap.range ρ := Submodule.inclusion hle
  have hi : Function.Injective (i.restrictScalars A) := Submodule.inclusion_injective hle
  have hl : Function.Injective ((i.restrictScalars A).lTensor B) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hi
  have : ⇑(((ρF ρ ψ).restrictScalars A).liftBaseChange B) =
      (((LinearMap.range ρ).subtype.restrictScalars A).liftBaseChange B) ∘
        (i.restrictScalars A).lTensor B := by
    funext t
    have h : ((LinearMap.range ρ).subtype.restrictScalars A) ∘ₗ (i.restrictScalars A) =
      (ρF ρ ψ).restrictScalars A := LinearMap.ext fun _ => rfl
    rw [Function.comp_apply, liftBaseChange_lTensor, h]
  rw [this]
  exact (lift_inj ρ H2).comp hl

omit [SMulCommClass D B E] [SMulCommClass D B Y] in
theorem kernel_liftBaseChange_almost_surjective [Module.Flat A B] (U : T →ₗ[D] Y) (φ : E →ₗ[D] Y) (hφ : ∀ (b : B) e, φ (b • e) = b • φ e)
    (ρ : V →ₗ[D] E) (ψ : V →ₗ[D] T) (c : B) (h1 : ∀ v, c • φ (ρ v) = U (ψ v))
    (hG : Good (U.restrictScalars A) c)
    (H1 : Function.Surjective ((ρ.restrictScalars A).liftBaseChange B)) (z : E) (hz : φ z = 0) :
    ∃ t, ((ρF ρ ψ).restrictScalars A).liftBaseChange B t = c • z := by
  obtain ⟨t0, rfl⟩ := H1 z
  have hs : ∀ t : B ⊗[A] V, (U.restrictScalars A).liftBaseChange B ((ψ.restrictScalars A).lTensor B t) =
      c • φ ((ρ.restrictScalars A).liftBaseChange B t) := by
    intro t
    rw [liftBaseChange_lTensor]
    induction t with
    | zero => simp
    | tmul b v =>
      have e1 : ((U.restrictScalars A) ∘ₗ (ψ.restrictScalars A)).liftBaseChange B (b ⊗ₜ v) = b • U (ψ v) := by
        simp
      have e2 : (ρ.restrictScalars A).liftBaseChange B (b ⊗ₜ v) = b • ρ v := by simp
      rw [e1, e2, hφ, ← h1, smul_comm]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  have h3 := hG.2 _ ((hs t0).trans (by rw [hz, smul_zero]))
  rw [← lTensor_smul_baseChange] at h3
  have hex : Function.Exact ((LinearMap.ker ψ).subtype.restrictScalars A) (ψ.restrictScalars A) := fun v =>
    ⟨fun h => ⟨⟨v, h⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.2⟩
  obtain ⟨t1, ht1⟩ := (Module.Flat.lTensor_exact B hex (c • t0)).1 h3
  let π : LinearMap.ker ψ →ₗ[D] Kb ρ ψ := ρ.restrict (fun v hv => ⟨v, hv, rfl⟩)
  refine ⟨(π.restrictScalars A).lTensor B t1, ?_⟩
  have h4 : ((ρF ρ ψ).restrictScalars A) ∘ₗ (π.restrictScalars A) =
      (ρ.restrictScalars A) ∘ₗ ((LinearMap.ker ψ).subtype.restrictScalars A) := LinearMap.ext fun v => rfl
  rw [liftBaseChange_lTensor, h4, ← liftBaseChange_lTensor, ht1, map_smul]

omit [SMulCommClass D B Y] in
theorem core0 [Module.Flat A B] [IsNoetherian D V]
    (U : T →ₗ[D] Y) (φ : E →ₗ[D] Y) (hφ : ∀ (b : B) e, φ (b • e) = b • φ e)
    (ι : Y' →ₗ[D] E) (hι : ∀ (b : B) y, ι (b • y) = b • ι y) (hinj : Function.Injective ι)
    (hr : ∀ z, φ z = 0 → ∃ y, ι y = z) (hr' : ∀ y, φ (ι y) = 0)
    (ρ : V →ₗ[D] E) (ψ : V →ₗ[D] T) (c : B) (h1 : ∀ v, c • φ (ρ v) = U (ψ v))
    (hG : Good (U.restrictScalars A) c)
    (H1 : Function.Surjective ((ρ.restrictScalars A).liftBaseChange B))
    (H2 : ∀ t : B ⊗[A] V, (ρ.restrictScalars A).liftBaseChange B t = 0 →
      t ∈ LinearMap.range (LinearMap.lTensor B ((LinearMap.ker ρ).subtype.restrictScalars A))) :
    ∃ u : Kb ρ ψ →ₗ[D] Y', Good (u.restrictScalars A) (c ^ 2) := by
  have hK : ∀ y : Kb ρ ψ, φ (c • ρF ρ ψ y) = 0 := by
    rintro ⟨_, v, hv, rfl⟩
    have hv' : ψ v = 0 := hv
    change φ (c • ρ v) = 0
    rw [hφ, h1, hv', map_zero]
  let cρ : Kb ρ ψ →ₗ[D] E := c • ρF ρ ψ
  have hrg : ∀ y, cρ y ∈ LinearMap.range ι := fun y => by
    obtain ⟨w, hw⟩ := hr _ (hK y); exact ⟨w, hw⟩
  let eq := LinearEquiv.ofInjective ι hinj
  let u : Kb ρ ψ →ₗ[D] Y' := eq.symm.toLinearMap ∘ₗ cρ.codRestrict _ hrg
  have hu : ∀ y, ι (u y) = c • ρF ρ ψ y := fun y => by
    have := eq.apply_symm_apply (cρ.codRestrict _ hrg y)
    exact congrArg Subtype.val this
  have hL : ∀ t, ι ((u.restrictScalars A).liftBaseChange B t) =
      c • ((ρF ρ ψ).restrictScalars A).liftBaseChange B t := by
    intro t
    induction t with
    | zero => simp
    | tmul b y =>
      have e1 : (u.restrictScalars A).liftBaseChange B (b ⊗ₜ y) = b • u y := by simp
      have e2 : ((ρF ρ ψ).restrictScalars A).liftBaseChange B (b ⊗ₜ y) = b • ρF ρ ψ y := by simp
      rw [e1, e2, hι, hu, smul_comm]
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  have he' := kernel_liftBaseChange_injective ρ ψ H2
  refine ⟨u, fun z => ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht⟩ := kernel_liftBaseChange_almost_surjective U φ hφ ρ ψ c h1 hG H1 (ι z) (hr' z)
    refine ⟨t, hinj ?_⟩
    rw [hL, ht, hι, pow_two, mul_smul]
  · have h5 : ((ρF ρ ψ).restrictScalars A).liftBaseChange B (c • t) = 0 := by
      have := hL t
      rw [ht, map_zero] at this
      rw [map_smul, ← this]
    have h6 : c • t = 0 := he' (h5.trans (map_zero _).symm)
    rw [pow_two, mul_smul, h6, smul_zero]

variable (D) in
abbrev lc {M : Type*} [AddCommGroup M] [Module D M] {n : ℕ} (g : Fin n → M) : (Fin n → D) →ₗ[D] M :=
  Fintype.linearCombination D g

theorem core [Module.Flat A B] [IsNoetherianRing D] {n : ℕ}
    (U : T →ₗ[D] Y) (φ : E →ₗ[D] Y) (hφ : ∀ (b : B) e, φ (b • e) = b • φ e)
    (ι : Y' →ₗ[D] E) (hι : ∀ (b : B) y, ι (b • y) = b • ι y) (hinj : Function.Injective ι)
    (hr : ∀ z, φ z = 0 → ∃ y, ι y = z) (hr' : ∀ y, φ (ι y) = 0)
    (g : Fin n → E) (f : Fin n → T) (c : B) (hf : ∀ i, U (f i) = c • φ (g i))
    (hG : Good (U.restrictScalars A) c)
    (H1 : Function.Surjective (((lc D g).restrictScalars A).liftBaseChange B))
    (H2 : ∀ t : B ⊗[A] (Fin n → D), ((lc D g).restrictScalars A).liftBaseChange B t = 0 →
      t ∈ LinearMap.range (LinearMap.lTensor B ((LinearMap.ker (lc D g)).subtype.restrictScalars A))) :
    ∃ (F : Type) (_ : AddCommGroup F) (_ : Module A F) (_ : Module D F) (_ : IsScalarTower A D F)
      (_ : Module.Finite D F) (u : F →ₗ[D] Y'), Good (u.restrictScalars A) (c ^ 2) := by
  have h1 : ∀ v, c • φ (lc D g v) = U (lc D f v) := fun v => by
    simp only [lc, Fintype.linearCombination_apply, map_sum, map_smul, hf, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_comm _ _ _).symm
  obtain ⟨u, hu⟩ := core0 U φ hφ ι hι hinj hr hr' (lc D g) (lc D f) c h1 hG H1 H2
  have hfin : Module.Finite D (Kb (lc D g) (lc D f)) :=
    Module.Finite.iff_fg.2 ((IsNoetherian.noetherian _).map _)
  exact ⟨Kb (lc D g) (lc D f), inferInstance, inferInstance, inferInstance, inferInstance, hfin, u, hu⟩
end core
end AlmostKernels
end PerfectRingCohomology
end
section

open TensorProduct

namespace PerfectRingCohomology
namespace AlmostKernels
section bc
variable {A₀ A B D₀ D : Type*} [CommRing A₀] [CommRing A] [CommRing B] [CommRing D₀] [CommRing D]
  [Algebra A₀ A] [Algebra A B] [Algebra A₀ B] [IsScalarTower A₀ A B]
  [Algebra A₀ D₀] [Algebra A D] [Algebra D₀ D] [Algebra A₀ D] [IsScalarTower A₀ A D] [IsScalarTower A₀ D₀ D]
  [SMulCommClass D₀ A D]
variable {F Y : Type*} [AddCommGroup F] [Module A₀ F] [Module D₀ F] [IsScalarTower A₀ D₀ F]
  [AddCommGroup Y] [Module A₀ Y] [Module A Y] [Module B Y] [Module D₀ Y] [Module D Y]
  [IsScalarTower A₀ B Y] [IsScalarTower A B Y] [IsScalarTower A₀ D₀ Y] [IsScalarTower A D Y]
  [IsScalarTower D₀ D Y]

variable (A₀ A B D₀ D F) in
def Φ : B ⊗[A₀] F →ₗ[B] B ⊗[A] (D ⊗[D₀] F) :=
  LinearMap.liftBaseChange B
    { toFun := fun y => (1 : B) ⊗ₜ[A] ((1 : D) ⊗ₜ[D₀] y)
      map_add' := fun x y => by simp [TensorProduct.tmul_add]
      map_smul' := fun a y => by
        have e1 : (1 : D) ⊗ₜ[D₀] (a • y) = (algebraMap A₀ A a) • ((1 : D) ⊗ₜ[D₀] y) := by
          rw [← algebraMap_smul D₀ a y, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def, mul_one, mul_one,
            ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
        simp only [RingHom.id_apply]
        rw [e1, TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
          Algebra.smul_def, Algebra.smul_def, mul_one, mul_one, ← IsScalarTower.algebraMap_apply] }

theorem Φ_tmul (b : B) (y : F) : Φ A₀ A B D₀ D F (b ⊗ₜ y) = b ⊗ₜ ((1 : D) ⊗ₜ y) := by
  simp [Φ, TensorProduct.smul_tmul']

theorem Φ_surj (hgen : ∀ d : D, d ∈ Submodule.span A (Set.range (algebraMap D₀ D))) :
    Function.Surjective (Φ A₀ A B D₀ D F) := by
  have key : ∀ (y : F) (d : D) (b : B), b ⊗ₜ[A] (d ⊗ₜ[D₀] y) ∈ LinearMap.range (Φ A₀ A B D₀ D F) := by
    intro y d
    induction hgen d using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨d₀, rfl⟩ := h
      intro b
      refine ⟨b ⊗ₜ (d₀ • y), ?_⟩
      rw [Φ_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      intro b
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add]
      exact add_mem (h1 b) (h2 b)
    | smul a d _ h =>
      intro b
      rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      exact h _
  intro t
  change t ∈ LinearMap.range (Φ A₀ A B D₀ D F)
  induction t with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul b τ =>
    induction τ with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
    | tmul d y => exact key y d b

theorem bc (u : F →ₗ[D₀] Y) (c : B) (hG : Good (u.restrictScalars A₀) c)
    (hgen : ∀ d : D, d ∈ Submodule.span A (Set.range (algebraMap D₀ D))) :
    Good ((u.liftBaseChange D).restrictScalars A) c := by
  have hΦ : ∀ t, ((u.liftBaseChange D).restrictScalars A).liftBaseChange B (Φ A₀ A B D₀ D F t) =
      (u.restrictScalars A₀).liftBaseChange B t := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b y => simp [Φ_tmul]
  refine ⟨fun z => ?_, fun t ht => ?_⟩
  · obtain ⟨t, ht⟩ := hG.1 z
    exact ⟨Φ A₀ A B D₀ D F t, (hΦ t).trans ht⟩
  · obtain ⟨t0, rfl⟩ := Φ_surj (A₀ := A₀) hgen t
    rw [← map_smul, hG.2 t0 ((hΦ t0).symm.trans ht), map_zero]
end bc
end AlmostKernels
end PerfectRingCohomology
end
section

open TensorProduct

namespace PerfectRingCohomology
namespace AlmostKernels
class CommutingLinearOperators (σ : Type) (B : outParam Type) (Y : Type*) [CommRing B] [AddCommGroup Y] [Module B Y] where
  X : σ → Module.End B Y
  comm : ∀ i j, X i * X j = X j * X i

section
variable {σ : Type} {A₀ A B : Type} [CommRing A₀] [CommRing A] [CommRing B] [Algebra A B]
  {Y : Type*} [AddCommGroup Y] [Module B Y] [CommutingLinearOperators σ B Y]

variable (σ B Y) in
noncomputable def pe : MvPolynomial σ B →ₐ[B] Module.End B Y :=
  letI : CommRing (Algebra.adjoin B (Set.range (CommutingLinearOperators.X (σ := σ) (B := B) (Y := Y)))) :=
    Algebra.adjoinCommRingOfComm B (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      exact CommutingLinearOperators.comm i j)
  (Algebra.adjoin B (Set.range (CommutingLinearOperators.X (σ := σ) (B := B) (Y := Y)))).val.comp
    (MvPolynomial.aeval fun k => ⟨CommutingLinearOperators.X k, Algebra.subset_adjoin ⟨k, rfl⟩⟩)

theorem polynomialAction_X (k : σ) : pe σ B Y (MvPolynomial.X k) = CommutingLinearOperators.X k := by
  simp [pe]

theorem pe_C_eq_smul (b : B) (y : Y) : pe σ B Y (MvPolynomial.C b) y = b • y := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl

noncomputable instance dmod : Module (MvPolynomial σ A) Y :=
  Module.compHom Y ((pe σ B Y).toRingHom.comp (MvPolynomial.map (algebraMap A B)))

theorem d_smul (d : MvPolynomial σ A) (y : Y) : d • y = pe σ B Y (MvPolynomial.map (algebraMap A B) d) y := rfl

theorem X_smul (k : σ) (y : Y) : (MvPolynomial.X k : MvPolynomial σ A) • y = CommutingLinearOperators.X (B := B) k y := by
  rw [d_smul, MvPolynomial.map_X, polynomialAction_X]

theorem C_smul (a : A) (y : Y) : (MvPolynomial.C a : MvPolynomial σ A) • y = algebraMap A B a • y := by
  rw [d_smul, MvPolynomial.map_C, pe_C_eq_smul]

instance instSMulCommClassMvPolynomial : SMulCommClass (MvPolynomial σ A) B Y := ⟨fun d b y => by
  rw [d_smul, d_smul, map_smul]⟩

instance instIsScalarTowerMvPolynomial [Module A Y] [IsScalarTower A B Y] : IsScalarTower A (MvPolynomial σ A) Y :=
  ⟨fun a d y => by
    rw [MvPolynomial.smul_eq_C_mul, mul_smul, C_smul, algebraMap_smul]⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial

noncomputable def liftPolynomialLinear {Y' : Type*} [AddCommGroup Y'] [Module B Y'] [CommutingLinearOperators σ B Y'] (f : Y →ₗ[B] Y')
    (hf : ∀ (k : σ) y, f (CommutingLinearOperators.X (B := B) k y) = CommutingLinearOperators.X (B := B) k (f y)) : Y →ₗ[MvPolynomial σ A] Y' where
  toFun := f
  map_add' := map_add f
  map_smul' d := by
    simp only [RingHom.id_apply]
    induction d using MvPolynomial.induction_on with
    | C a => intro y; rw [C_smul (B := B), C_smul (B := B), map_smul]
    | add a b ha hb => intro y; rw [add_smul, map_add, ha, hb, add_smul]
    | mul_X a k ha =>
      intro y
      rw [mul_smul, ha, X_smul (B := B), hf, mul_smul, X_smul (B := B)]

variable [Algebra A₀ A] [Algebra A₀ B] [IsScalarTower A₀ A B]

instance instIsScalarTowerMvPolynomial_functoriality : IsScalarTower (MvPolynomial σ A₀) (MvPolynomial σ A) Y :=
  ⟨fun d₀ d y => by
    rw [Algebra.smul_def, mul_smul]
    rw [MvPolynomial.algebraMap_def, d_smul (A := A) (MvPolynomial.map _ d₀), d_smul (A := A₀),
      MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]⟩

instance instSMulCommClassMvPolynomial_functoriality : SMulCommClass (MvPolynomial σ A₀) A (MvPolynomial σ A) :=
  ⟨fun d₀ a d => by
    simp only [Algebra.smul_def]; ring⟩

theorem hgen (d : MvPolynomial σ A) :
    d ∈ Submodule.span A (Set.range (algebraMap (MvPolynomial σ A₀) (MvPolynomial σ A))) := by
  induction d using MvPolynomial.induction_on' with
  | monomial c a =>
    have : MvPolynomial.monomial c a = a • algebraMap (MvPolynomial σ A₀) (MvPolynomial σ A)
        (MvPolynomial.monomial c 1) := by
      rw [MvPolynomial.algebraMap_def, MvPolynomial.map_monomial, map_one,
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

instance instIsScalarTowerMvPolynomial_functoriality_1 : IsScalarTower A₀ (MvPolynomial σ A₀) (MvPolynomial σ A) :=
  IsScalarTower.of_algebraMap_eq fun a => by
    rw [MvPolynomial.algebraMap_def, MvPolynomial.algebraMap_eq, MvPolynomial.map_C]; rfl

theorem bcP [Module A₀ Y] [Module A Y] [IsScalarTower A₀ B Y] [IsScalarTower A B Y]
    {F : Type*} [AddCommGroup F] [Module A₀ F] [Module (MvPolynomial σ A₀) F]
    [IsScalarTower A₀ (MvPolynomial σ A₀) F] (u : F →ₗ[MvPolynomial σ A₀] Y) (c : B)
    (hG : Good (u.restrictScalars A₀) c) :
    Good ((u.liftBaseChange (MvPolynomial σ A)).restrictScalars A) c :=
  bc (A₀ := A₀) u c hG hgen
end

def IsAlmostBaseChangeOfFinite (σ : Type) {B : Type} [CommRing B] (A : Type) [CommRing A] [Algebra A B] (Y : Type*) [AddCommGroup Y]
    [Module B Y] [CommutingLinearOperators σ B Y] [Module A Y] [IsScalarTower A B Y] (c : B) : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F) (_ : Module A F) (_ : Module (MvPolynomial σ A) F)
    (_ : IsScalarTower A (MvPolynomial σ A) F) (_ : Module.Finite (MvPolynomial σ A) F)
    (u : F →ₗ[MvPolynomial σ A] Y), Good (u.restrictScalars A) c
end AlmostKernels
end PerfectRingCohomology
end
section

open TensorProduct

namespace PerfectRingCohomology
namespace AlmostKernels
section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {σ : Type} [Finite σ] {A₀ A B : Type} [CommRing A₀] [CommRing A] [CommRing B] [Algebra A B]
  [Algebra A₀ A] [Algebra A₀ B] [IsScalarTower A₀ A B]
  {Y Y' : Type*} {E : Type} [AddCommGroup Y] [Module B Y] [CommutingLinearOperators σ B Y] [Module A₀ Y] [Module A Y]
  [IsScalarTower A₀ B Y] [IsScalarTower A B Y]
  [AddCommGroup Y'] [Module B Y'] [CommutingLinearOperators σ B Y'] [Module A Y'] [IsScalarTower A B Y']
  [AddCommGroup E] [Module B E] [CommutingLinearOperators σ B E] [Module A E] [IsScalarTower A B E]
  {F : Type*} [AddCommGroup F] [Module A₀ F] [Module (MvPolynomial σ A₀) F]
  [IsScalarTower A₀ (MvPolynomial σ A₀) F]

theorem coreP [Module.Flat A B] [IsNoetherianRing A] (u : F →ₗ[MvPolynomial σ A₀] Y) (c : B)
    (hG : Good (u.restrictScalars A₀) c)
    (φ : E →ₗ[B] Y) (hφ : ∀ (k : σ) e, φ (CommutingLinearOperators.X (B := B) k e) = CommutingLinearOperators.X (B := B) k (φ e))
    (ι : Y' →ₗ[B] E) (hι : ∀ (k : σ) e, ι (CommutingLinearOperators.X (B := B) k e) = CommutingLinearOperators.X (B := B) k (ι e))
    (hinj : Function.Injective ι) (hr : ∀ z, φ z = 0 → ∃ y, ι y = z) (hr' : ∀ y, φ (ι y) = 0)
    {n : ℕ} (g : Fin n → E) (m : Fin n → ℕ) (s : ∀ i, Fin (m i) → A) (y : ∀ i, Fin (m i) → F)
    (hf : ∀ i, ∑ a, algebraMap A B (s i a) • u (y i a) = c • φ (g i))
    (H1 : Function.Surjective (((lc (MvPolynomial σ A) g).restrictScalars A).liftBaseChange B))
    (H2 : ∀ t : B ⊗[A] (Fin n → MvPolynomial σ A),
      ((lc (MvPolynomial σ A) g).restrictScalars A).liftBaseChange B t = 0 →
      t ∈ LinearMap.range (LinearMap.lTensor B
        ((LinearMap.ker (lc (MvPolynomial σ A) g)).subtype.restrictScalars A))) :
    IsAlmostBaseChangeOfFinite σ A Y' (c ^ 2) := by
  have hG' := bcP (A := A) u c hG
  let φD : E →ₗ[MvPolynomial σ A] Y := liftPolynomialLinear φ hφ
  let ιD : Y' →ₗ[MvPolynomial σ A] E := liftPolynomialLinear ι hι
  let f : Fin n → MvPolynomial σ A ⊗[MvPolynomial σ A₀] F :=
    fun i => ∑ a, (MvPolynomial.C (s i a) : MvPolynomial σ A) ⊗ₜ y i a
  have hf' : ∀ i, (u.liftBaseChange (MvPolynomial σ A)) (f i) = c • φD (g i) := by
    intro i
    refine Eq.trans ?_ (hf i)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.liftBaseChange_tmul, C_smul (B := B)]
  exact core (u.liftBaseChange (MvPolynomial σ A)) φD (fun b e => map_smul φ b e) ιD
    (fun b e => map_smul ι b e) hinj hr hr' g f c hf' hG' H1 H2
end
end AlmostKernels
end PerfectRingCohomology
end
