import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Algebra.DirectLimit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_Algebra_exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct

universe u₀ u v w w₁ w₂

namespace AlgHomSpreadDirected

open TensorProduct

variable {R₀ : Type u₀} [CommRing R₀]
  {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] [DecidableEq ι]
  {G : ι → Type v} [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
  (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
  {R : Type w} [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
  (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))

abbrev F (i j : ι) (h : i ≤ j) : G i →ₗ[R₀] G j := (f i j h).toLinearMap

scoped instance directedSystem_F : DirectedSystem G fun i j h => ⇑(F f i j h) := by
  change DirectedSystem G fun i j h => ⇑(f i j h)
  infer_instance

abbrev toR (i : ι) : G i →ₐ[R₀] R := IsScalarTower.toAlgHom R₀ (G i) R

theorem toR_apply (i : ι) (x : G i) : toR (R₀ := R₀) (R := R) i x = algebraMap (G i) R x := rfl

include hR in
theorem toR_f {i j : ι} (hij : i ≤ j) (x : G i) :
    toR (R₀ := R₀) (R := R) j (f i j hij x) = toR (R₀ := R₀) (R := R) i x :=
  hR.compatibility i j hij x

noncomputable def limToR : Module.DirectLimit G (F f) →ₗ[R₀] R :=
  Module.DirectLimit.lift R₀ ι G (F f) (fun i => (toR i).toLinearMap) (fun i j hij x => hR.compatibility i j hij x)

theorem limToR_of (i : ι) (x : G i) :
    limToR f hR (Module.DirectLimit.of R₀ ι G (F f) i x) = algebraMap (G i) R x :=
  Module.DirectLimit.lift_of _ _ x

theorem limToR_bijective : Function.Bijective (limToR f hR) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using Module.DirectLimit.induction_on with
    | ih i x =>
      rw [limToR_of] at hz
      have h0 : algebraMap (G i) R x = algebraMap (G i) R 0 := by rw [hz, map_zero]
      obtain ⟨k, hik, hik', hk⟩ := hR.inj i i x 0 h0
      have hk' : f i k hik x = 0 := by
        have : f i k hik' (0 : G i) = 0 := map_zero _
        rw [← this]; exact hk
      rw [← Module.DirectLimit.of_f (f := F f) (hij := hik)]
      change Module.DirectLimit.of R₀ ι G (F f) k (f i k hik x) = 0
      rw [hk', map_zero]
  · intro r
    obtain ⟨i, x, hx⟩ := hR.surj r
    exact ⟨Module.DirectLimit.of R₀ ι G (F f) i x, by rw [limToR_of]; exact hx⟩

noncomputable def limEquiv : Module.DirectLimit G (F f) ≃ₗ[R₀] R :=
  LinearEquiv.ofBijective (limToR f hR) (limToR_bijective f hR)

theorem limEquiv_symm_algebraMap (i : ι) (x : G i) :
    (limEquiv f hR).symm (algebraMap (G i) R x) = Module.DirectLimit.of R₀ ι G (F f) i x := by
  rw [LinearEquiv.symm_apply_eq]
  exact (limToR_of f hR i x).symm

section Tensor

variable (B : Type w₂) [CommRing B] [Algebra R₀ B]

abbrev mapT (i : ι) : G i ⊗[R₀] B →ₐ[R₀] R ⊗[R₀] B :=
  Algebra.TensorProduct.map (toR i) (AlgHom.id R₀ B)

abbrev stepT {i j : ι} (hij : i ≤ j) : G i ⊗[R₀] B →ₐ[R₀] G j ⊗[R₀] B :=
  Algebra.TensorProduct.map (f i j hij) (AlgHom.id R₀ B)

theorem mapT_eq_rTensor (i : ι) (x : G i ⊗[R₀] B) :
    mapT (R := R) B i x = (toR (R₀ := R₀) (R := R) i).toLinearMap.rTensor B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b => rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem stepT_eq_rTensor {i j : ι} (hij : i ≤ j) (x : G i ⊗[R₀] B) :
    stepT f B hij x = (F f i j hij).rTensor B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b => rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

include hR in
theorem mapT_stepT {i j : ι} (hij : i ≤ j) (x : G i ⊗[R₀] B) :
    mapT (R := R) B j (stepT f B hij x) = mapT B i x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, toR_f f hR]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem stepT_stepT {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (x : G i ⊗[R₀] B) :
    stepT f B hjk (stepT f B hij x) = stepT f B (hij.trans hjk) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    congr 1
    exact DirectedSystem.map_map (f := fun i j h => ⇑(f i j h)) hij hjk g
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

noncomputable def Φ :
    R ⊗[R₀] B ≃ₗ[R₀] Module.DirectLimit (fun i => G i ⊗[R₀] B) (fun i j h => (F f i j h).rTensor B) :=
  (limEquiv f hR).symm.rTensor B ≪≫ₗ TensorProduct.directLimitLeft (F f) B

theorem Φ_mapT (i : ι) (x : G i ⊗[R₀] B) :
    Φ f hR B (mapT B i x) =
      Module.DirectLimit.of R₀ ι (fun i => G i ⊗[R₀] B) (fun i j h => (F f i j h).rTensor B) i x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b =>
    rw [Algebra.TensorProduct.map_tmul]
    change TensorProduct.directLimitLeft (F f) B (((limEquiv f hR).symm.rTensor B) (toR i g ⊗ₜ[R₀] b)) = _
    rw [LinearEquiv.rTensor_tmul, toR_apply, limEquiv_symm_algebraMap, TensorProduct.directLimitLeft_tmul_of]
  | add x y hx hy => simp only [map_add, hx, hy]

include hR in

theorem exists_mapT_eq (z : R ⊗[R₀] B) : ∃ (i : ι) (x : G i ⊗[R₀] B), mapT B i x = z := by
  obtain ⟨i, y, hy⟩ := Module.DirectLimit.exists_of (Φ f hR B z)
  refine ⟨i, y, (Φ f hR B).injective ?_⟩
  rw [Φ_mapT, hy]

include hR in

theorem exists_stepT_eq_zero {i : ι} (x : G i ⊗[R₀] B) (hx : mapT (R := R) B i x = 0) :
    ∃ (j : ι) (hij : i ≤ j), stepT f B hij x = 0 := by
  have h0 : Module.DirectLimit.of R₀ ι (fun i => G i ⊗[R₀] B) (fun i j h => (F f i j h).rTensor B) i x = 0 := by
    rw [← Φ_mapT f hR, hx, map_zero]
  obtain ⟨j, hij, hj⟩ := Module.DirectLimit.of.zero_exact h0
  exact ⟨j, hij, by rw [stepT_eq_rTensor]; exact hj⟩

include hR in

theorem exists_common_lift {n : ℕ} (b : Fin n → R ⊗[R₀] B) :
    ∃ (i : ι) (y : Fin n → G i ⊗[R₀] B), ∀ k, mapT B i (y k) = b k := by
  choose idx x hx using fun k => exists_mapT_eq f hR B (b k)
  obtain ⟨M, hM⟩ := Finset.exists_le (Finset.univ.image idx)
  have hle : ∀ k, idx k ≤ M := fun k => hM _ (Finset.mem_image_of_mem idx (Finset.mem_univ k))
  refine ⟨M, fun k => stepT f B (hle k) (x k), fun k => ?_⟩
  rw [mapT_stepT f hR, hx]

include hR in

theorem exists_common_kill {i : ι} {m : ℕ} (x : Fin m → G i ⊗[R₀] B) (hx : ∀ l, mapT (R := R) B i (x l) = 0) :
    ∃ (j : ι) (hij : i ≤ j), ∀ l, stepT f B hij (x l) = 0 := by
  choose idx hidx hzero using fun l => exists_stepT_eq_zero f hR B (x l) (hx l)
  obtain ⟨M, hM⟩ := Finset.exists_le (insert i (Finset.univ.image idx))
  have hiM : i ≤ M := hM _ (Finset.mem_insert_self _ _)
  have hle : ∀ l, idx l ≤ M := fun l =>
    hM _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (Finset.mem_univ l)))
  refine ⟨M, hiM, fun l => ?_⟩
  have : stepT f B hiM (x l) = stepT f B (hle l) (stepT f B (hidx l) (x l)) := by
    rw [stepT_stepT]
  rw [this, hzero, map_zero]

end Tensor

open MvPolynomial in
include hR in
theorem exists_algHom
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FinitePresentation R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B]
    (φ : R ⊗[R₀] A →ₐ[R] R ⊗[R₀] B) :
    ∃ (i : ι) (φ₀ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B),
      ∀ x : G i ⊗[R₀] A,
        φ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ A) x) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B) (φ₀ x) := by
  classical

  let P := Algebra.Presentation.ofFinitePresentation R₀ A
  set n := Algebra.Presentation.ofFinitePresentationVars R₀ A
  set m := Algebra.Presentation.ofFinitePresentationRels R₀ A

  let θ : MvPolynomial (Fin n) R₀ →ₐ[R₀] R ⊗[R₀] B :=
    (φ.restrictScalars R₀).comp
      ((Algebra.TensorProduct.includeRight (R := R₀) (A := R) (B := A)).comp (MvPolynomial.aeval P.val))
  have hθ : ∀ p, θ p = φ ((1 : R) ⊗ₜ[R₀] MvPolynomial.aeval P.val p) := fun p => rfl

  obtain ⟨i₁, y, hy⟩ := exists_common_lift f hR B fun k : Fin n => φ ((1 : R) ⊗ₜ[R₀] P.val k)
  let ψ₁ : MvPolynomial (Fin n) R₀ →ₐ[R₀] G i₁ ⊗[R₀] B := MvPolynomial.aeval y
  have hψ₁ : (mapT B i₁).comp ψ₁ = θ := by
    refine MvPolynomial.algHom_ext fun k => ?_
    rw [AlgHom.comp_apply, hθ]
    change mapT B i₁ (MvPolynomial.aeval y (X k)) = _
    rw [MvPolynomial.aeval_X, hy, MvPolynomial.aeval_X]

  have hrel : ∀ l : Fin m, mapT (R := R) B i₁ (ψ₁ (P.relation l)) = 0 := by
    intro l
    have := AlgHom.congr_fun hψ₁ (P.relation l)
    rw [AlgHom.comp_apply] at this
    rw [this, hθ, P.aeval_val_relation l, TensorProduct.tmul_zero, map_zero]
  obtain ⟨j, hij, hkill⟩ := exists_common_kill f hR B (fun l => ψ₁ (P.relation l)) hrel

  let ψ : MvPolynomial (Fin n) R₀ →ₐ[R₀] G j ⊗[R₀] B := (stepT f B hij).comp ψ₁
  have hψker : ∀ a ∈ RingHom.ker (MvPolynomial.aeval (R := R₀) P.val), ψ a = 0 := by
    have hle : RingHom.ker (MvPolynomial.aeval (R := R₀) P.val) ≤ RingHom.ker ψ.toRingHom := by
      rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker, Ideal.span_le]
      rintro _ ⟨l, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      exact hkill l
    intro a ha
    exact hle ha
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := R₀) P.val) := P.aeval_val_surjective
  let e : (MvPolynomial (Fin n) R₀ ⧸ RingHom.ker (MvPolynomial.aeval (R := R₀) P.val)) ≃ₐ[R₀] A :=
    Ideal.quotientKerAlgEquivOfSurjective hsurj
  let ψA : A →ₐ[R₀] G j ⊗[R₀] B :=
    (Ideal.Quotient.liftₐ (RingHom.ker (MvPolynomial.aeval (R := R₀) P.val)) ψ hψker).comp (e.symm : A →ₐ[R₀] _)
  have hψA : ∀ p : MvPolynomial (Fin n) R₀, ψA (MvPolynomial.aeval P.val p) = ψ p := by
    intro p
    change Ideal.Quotient.liftₐ _ ψ hψker (e.symm (MvPolynomial.aeval P.val p)) = ψ p
    rw [Ideal.quotientKerAlgEquivOfSurjective_symm_apply hsurj p, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
    rfl

  let φ₀ : G j ⊗[R₀] A →ₐ[G j] G j ⊗[R₀] B :=
    Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft (S := G j) (R := R₀) (A := G j) (B := B)) ψA
      (fun _ _ => Commute.all _ _)
  have hφ₀ : ∀ (g : G j) (a : A), φ₀ (g ⊗ₜ[R₀] a) = (g ⊗ₜ[R₀] (1 : B)) * ψA a := fun g a =>
    Algebra.TensorProduct.lift_tmul _ _ _ g a
  refine ⟨j, φ₀, ?_⟩

  let H₁ : G j ⊗[R₀] A →ₐ[R₀] R ⊗[R₀] B := (φ.restrictScalars R₀).comp (mapT A j)
  let H₂ : G j ⊗[R₀] A →ₐ[R₀] R ⊗[R₀] B := (mapT B j).comp (φ₀.restrictScalars R₀)
  suffices hH : H₁ = H₂ by
    intro x
    exact AlgHom.congr_fun hH x
  apply Algebra.TensorProduct.ext
  ·
    ext g
    change φ (mapT A j (g ⊗ₜ[R₀] (1 : A))) = mapT B j (φ₀ (g ⊗ₜ[R₀] (1 : A)))
    rw [hφ₀, map_one, mul_one, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one,
      AlgHom.id_apply]
    have h1 : (toR (R₀ := R₀) (R := R) j g) ⊗ₜ[R₀] (1 : A) = algebraMap R (R ⊗[R₀] A) (toR (R₀ := R₀) (R := R) j g) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    have h2 : (toR (R₀ := R₀) (R := R) j g) ⊗ₜ[R₀] (1 : B) = algebraMap R (R ⊗[R₀] B) (toR (R₀ := R₀) (R := R) j g) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [h1, AlgHom.commutes, ← h2]
  ·
    have key : ((H₁.restrictScalars R₀).comp Algebra.TensorProduct.includeRight).comp (MvPolynomial.aeval P.val) =
        ((H₂.restrictScalars R₀).comp Algebra.TensorProduct.includeRight).comp (MvPolynomial.aeval P.val) := by
      refine MvPolynomial.algHom_ext fun k => ?_
      change φ (mapT A j ((1 : G j) ⊗ₜ[R₀] MvPolynomial.aeval P.val (X k))) =
        mapT B j (φ₀ ((1 : G j) ⊗ₜ[R₀] MvPolynomial.aeval P.val (X k)))
      rw [hφ₀, hψA, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, MvPolynomial.aeval_X]
      change φ ((1 : R) ⊗ₜ[R₀] P.val k) = mapT B j (((1 : G j) ⊗ₜ[R₀] (1 : B)) * ψ (X k))
      rw [show ((1 : G j) ⊗ₜ[R₀] (1 : B)) = 1 from rfl, one_mul]
      change _ = mapT B j (stepT f B hij (MvPolynomial.aeval y (X k)))
      rw [MvPolynomial.aeval_X, mapT_stepT f hR, hy]
    apply AlgHom.ext
    intro a
    obtain ⟨p, rfl⟩ := hsurj a
    exact AlgHom.congr_fun key p

end AlgHomSpreadDirected
p2m_reactivate "FermatProofs.S_Algebra_exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit.AlgHomSpreadDirected"

theorem solution
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (R₀ : Type u₀) [CommRing R₀]
    (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
    (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
    (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FinitePresentation R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B]
    (φ : R ⊗[R₀] A →ₐ[R] R ⊗[R₀] B) :
    ∃ (i : ι) (φ₀ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B),
      ∀ x : G i ⊗[R₀] A,
        φ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ A) x) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B) (φ₀ x) := by
  classical
  exact AlgHomSpreadDirected.exists_algHom f hR A B φ
end S_Algebra_exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u₀ u v w w₁ w₂

theorem Algebra.exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (R₀ : Type u₀) [CommRing R₀]
    (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
    (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
    (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FinitePresentation R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B]
    (φ : R ⊗[R₀] A →ₐ[R] R ⊗[R₀] B) :
    ∃ (i : ι) (φ₀ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B),
      ∀ x : G i ⊗[R₀] A,
        φ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ A) x) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B) (φ₀ x) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit.solution
end
section
namespace FermatProofs.S_Algebra_exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct

universe u₀ u v w w₁ w₂

namespace AlgHomSpreadUnique

open TensorProduct

variable {R₀ : Type u₀} [CommRing R₀]
  {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] [DecidableEq ι]
  {G : ι → Type v} [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
  (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
  {R : Type w} [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
  (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))

abbrev F (i j : ι) (h : i ≤ j) : G i →ₗ[R₀] G j := (f i j h).toLinearMap

scoped instance directedSystem_F : DirectedSystem G fun i j h => ⇑(F f i j h) := by
  change DirectedSystem G fun i j h => ⇑(f i j h)
  infer_instance

abbrev toR (i : ι) : G i →ₐ[R₀] R := IsScalarTower.toAlgHom R₀ (G i) R

theorem toR_apply (i : ι) (x : G i) : toR (R₀ := R₀) (R := R) i x = algebraMap (G i) R x := rfl

include hR in
theorem toR_f {i j : ι} (hij : i ≤ j) (x : G i) :
    toR (R₀ := R₀) (R := R) j (f i j hij x) = toR (R₀ := R₀) (R := R) i x :=
  hR.compatibility i j hij x

noncomputable def limToR : Module.DirectLimit G (F f) →ₗ[R₀] R :=
  Module.DirectLimit.lift R₀ ι G (F f) (fun i => (toR i).toLinearMap) (fun i j hij x => hR.compatibility i j hij x)

theorem limToR_of (i : ι) (x : G i) :
    limToR f hR (Module.DirectLimit.of R₀ ι G (F f) i x) = algebraMap (G i) R x :=
  Module.DirectLimit.lift_of _ _ x

theorem limToR_bijective : Function.Bijective (limToR f hR) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    induction z using Module.DirectLimit.induction_on with
    | ih i x =>
      rw [limToR_of] at hz
      have h0 : algebraMap (G i) R x = algebraMap (G i) R 0 := by rw [hz, map_zero]
      obtain ⟨k, hik, hik', hk⟩ := hR.inj i i x 0 h0
      have hk' : f i k hik x = 0 := by
        have : f i k hik' (0 : G i) = 0 := map_zero _
        rw [← this]; exact hk
      rw [← Module.DirectLimit.of_f (f := F f) (hij := hik)]
      change Module.DirectLimit.of R₀ ι G (F f) k (f i k hik x) = 0
      rw [hk', map_zero]
  · intro r
    obtain ⟨i, x, hx⟩ := hR.surj r
    exact ⟨Module.DirectLimit.of R₀ ι G (F f) i x, by rw [limToR_of]; exact hx⟩

noncomputable def limEquiv : Module.DirectLimit G (F f) ≃ₗ[R₀] R :=
  LinearEquiv.ofBijective (limToR f hR) (limToR_bijective f hR)

theorem limEquiv_symm_algebraMap (i : ι) (x : G i) :
    (limEquiv f hR).symm (algebraMap (G i) R x) = Module.DirectLimit.of R₀ ι G (F f) i x := by
  rw [LinearEquiv.symm_apply_eq]
  exact (limToR_of f hR i x).symm

section Tensor

variable (B : Type w₂) [CommRing B] [Algebra R₀ B]

abbrev mapT (i : ι) : G i ⊗[R₀] B →ₐ[R₀] R ⊗[R₀] B :=
  Algebra.TensorProduct.map (toR i) (AlgHom.id R₀ B)

abbrev stepT {i j : ι} (hij : i ≤ j) : G i ⊗[R₀] B →ₐ[R₀] G j ⊗[R₀] B :=
  Algebra.TensorProduct.map (f i j hij) (AlgHom.id R₀ B)

theorem mapT_eq_rTensor (i : ι) (x : G i ⊗[R₀] B) :
    mapT (R := R) B i x = (toR (R₀ := R₀) (R := R) i).toLinearMap.rTensor B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b => rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem stepT_eq_rTensor {i j : ι} (hij : i ≤ j) (x : G i ⊗[R₀] B) :
    stepT f B hij x = (F f i j hij).rTensor B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b => rw [Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

include hR in
theorem mapT_stepT {i j : ι} (hij : i ≤ j) (x : G i ⊗[R₀] B) :
    mapT (R := R) B j (stepT f B hij x) = mapT B i x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, toR_f f hR]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem stepT_stepT {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (x : G i ⊗[R₀] B) :
    stepT f B hjk (stepT f B hij x) = stepT f B (hij.trans hjk) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    congr 1
    exact DirectedSystem.map_map (f := fun i j h => ⇑(f i j h)) hij hjk g
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

noncomputable def Φ :
    R ⊗[R₀] B ≃ₗ[R₀] Module.DirectLimit (fun i => G i ⊗[R₀] B) (fun i j h => (F f i j h).rTensor B) :=
  (limEquiv f hR).symm.rTensor B ≪≫ₗ TensorProduct.directLimitLeft (F f) B

theorem Φ_mapT (i : ι) (x : G i ⊗[R₀] B) :
    Φ f hR B (mapT B i x) =
      Module.DirectLimit.of R₀ ι (fun i => G i ⊗[R₀] B) (fun i j h => (F f i j h).rTensor B) i x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b =>
    rw [Algebra.TensorProduct.map_tmul]
    change TensorProduct.directLimitLeft (F f) B (((limEquiv f hR).symm.rTensor B) (toR i g ⊗ₜ[R₀] b)) = _
    rw [LinearEquiv.rTensor_tmul, toR_apply, limEquiv_symm_algebraMap, TensorProduct.directLimitLeft_tmul_of]
  | add x y hx hy => simp only [map_add, hx, hy]

include hR in

theorem exists_mapT_eq (z : R ⊗[R₀] B) : ∃ (i : ι) (x : G i ⊗[R₀] B), mapT B i x = z := by
  obtain ⟨i, y, hy⟩ := Module.DirectLimit.exists_of (Φ f hR B z)
  refine ⟨i, y, (Φ f hR B).injective ?_⟩
  rw [Φ_mapT, hy]

include hR in

theorem exists_stepT_eq_zero {i : ι} (x : G i ⊗[R₀] B) (hx : mapT (R := R) B i x = 0) :
    ∃ (j : ι) (hij : i ≤ j), stepT f B hij x = 0 := by
  have h0 : Module.DirectLimit.of R₀ ι (fun i => G i ⊗[R₀] B) (fun i j h => (F f i j h).rTensor B) i x = 0 := by
    rw [← Φ_mapT f hR, hx, map_zero]
  obtain ⟨j, hij, hj⟩ := Module.DirectLimit.of.zero_exact h0
  exact ⟨j, hij, by rw [stepT_eq_rTensor]; exact hj⟩

include hR in

theorem exists_common_lift {n : ℕ} (b : Fin n → R ⊗[R₀] B) :
    ∃ (i : ι) (y : Fin n → G i ⊗[R₀] B), ∀ k, mapT B i (y k) = b k := by
  choose idx x hx using fun k => exists_mapT_eq f hR B (b k)
  obtain ⟨M, hM⟩ := Finset.exists_le (Finset.univ.image idx)
  have hle : ∀ k, idx k ≤ M := fun k => hM _ (Finset.mem_image_of_mem idx (Finset.mem_univ k))
  refine ⟨M, fun k => stepT f B (hle k) (x k), fun k => ?_⟩
  rw [mapT_stepT f hR, hx]

include hR in

theorem exists_common_kill {i : ι} {m : ℕ} (x : Fin m → G i ⊗[R₀] B) (hx : ∀ l, mapT (R := R) B i (x l) = 0) :
    ∃ (j : ι) (hij : i ≤ j), ∀ l, stepT f B hij (x l) = 0 := by
  choose idx hidx hzero using fun l => exists_stepT_eq_zero f hR B (x l) (hx l)
  obtain ⟨M, hM⟩ := Finset.exists_le (insert i (Finset.univ.image idx))
  have hiM : i ≤ M := hM _ (Finset.mem_insert_self _ _)
  have hle : ∀ l, idx l ≤ M := fun l =>
    hM _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem idx (Finset.mem_univ l)))
  refine ⟨M, hiM, fun l => ?_⟩
  have : stepT f B hiM (x l) = stepT f B (hle l) (stepT f B (hidx l) (x l)) := by
    rw [stepT_stepT]
  rw [this, hzero, map_zero]

end Tensor

open MvPolynomial in
include hR in
theorem exists_apply_eq
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FiniteType R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B]
    {i : ι} (φ₁ φ₂ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B)
    (h : ∀ x : G i ⊗[R₀] A, mapT (R := R) B i (φ₁ x) = mapT B i (φ₂ x)) :
    ∃ (j : ι) (hij : i ≤ j), ∀ x : G i ⊗[R₀] A, stepT f B hij (φ₁ x) = stepT f B hij (φ₂ x) := by
  classical

  obtain ⟨n, g, hg⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R₀) (S := A)).mp ‹_›

  obtain ⟨j, hij, hkill⟩ := exists_common_kill f hR B
    (fun k : Fin n => φ₁ ((1 : G i) ⊗ₜ[R₀] g (X k)) - φ₂ ((1 : G i) ⊗ₜ[R₀] g (X k)))
    (fun k => by rw [map_sub, h, sub_self])
  refine ⟨j, hij, ?_⟩

  let H : (G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) → (G i ⊗[R₀] A →ₐ[R₀] G j ⊗[R₀] B) := fun ψ =>
    (stepT f B hij).comp (ψ.restrictScalars R₀)
  suffices hH : H φ₁ = H φ₂ by
    intro x
    exact AlgHom.congr_fun hH x
  have hleft : ∀ (ψ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) (a : G i),
      ψ (a ⊗ₜ[R₀] (1 : A)) = a ⊗ₜ[R₀] (1 : B) := by
    intro ψ a
    have h1 : a ⊗ₜ[R₀] (1 : A) = algebraMap (G i) (G i ⊗[R₀] A) a := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    have h2 : a ⊗ₜ[R₀] (1 : B) = algebraMap (G i) (G i ⊗[R₀] B) a := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [h1, AlgHom.commutes, ← h2]
  apply Algebra.TensorProduct.ext
  · ext a
    change stepT f B hij (φ₁ (a ⊗ₜ[R₀] (1 : A))) = stepT f B hij (φ₂ (a ⊗ₜ[R₀] (1 : A)))
    rw [hleft, hleft]
  ·
    have key : (((H φ₁).restrictScalars R₀).comp Algebra.TensorProduct.includeRight).comp g =
        (((H φ₂).restrictScalars R₀).comp Algebra.TensorProduct.includeRight).comp g := by
      refine MvPolynomial.algHom_ext fun k => ?_
      change stepT f B hij (φ₁ ((1 : G i) ⊗ₜ[R₀] g (X k))) = stepT f B hij (φ₂ ((1 : G i) ⊗ₜ[R₀] g (X k)))
      rw [← sub_eq_zero, ← map_sub]
      exact hkill k
    apply AlgHom.ext
    intro a
    obtain ⟨p, rfl⟩ := hg a
    exact AlgHom.congr_fun key p

end AlgHomSpreadUnique
p2m_reactivate "FermatProofs.S_Algebra_exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit.AlgHomSpreadUnique"

theorem solution
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (R₀ : Type u₀) [CommRing R₀]
    (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
    (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
    (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FiniteType R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B]
    {i : ι} (φ₁ φ₂ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B)
    (h : ∀ x : G i ⊗[R₀] A,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B) (φ₁ x) =
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B) (φ₂ x)) :
    ∃ (j : ι) (hij : i ≤ j), ∀ x : G i ⊗[R₀] A,
      Algebra.TensorProduct.map (f i j hij) (AlgHom.id R₀ B) (φ₁ x) =
        Algebra.TensorProduct.map (f i j hij) (AlgHom.id R₀ B) (φ₂ x) := by
  classical
  exact AlgHomSpreadUnique.exists_apply_eq f hR A B φ₁ φ₂ h
end S_Algebra_exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u₀ u v w w₁ w₂

theorem Algebra.exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (R₀ : Type u₀) [CommRing R₀]
    (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
    (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
    (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FiniteType R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B]
    {i : ι} (φ₁ φ₂ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B)
    (h : ∀ x : G i ⊗[R₀] A,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B) (φ₁ x) =
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B) (φ₂ x)) :
    ∃ (j : ι) (hij : i ≤ j), ∀ x : G i ⊗[R₀] A,
      Algebra.TensorProduct.map (f i j hij) (AlgHom.id R₀ B) (φ₁ x) =
        Algebra.TensorProduct.map (f i j hij) (AlgHom.id R₀ B) (φ₂ x) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit.solution
end
section
namespace FermatProofs.S_Algebra_exists_algEquiv_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped TensorProduct

universe u₀ u v w w₁ w₂

namespace AlgEquivSpreadDirected

open TensorProduct

variable {R₀ : Type u₀} [CommRing R₀]
  {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
  {G : ι → Type v} [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
  (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
  {R : Type w} [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
  (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))

abbrev toR (i : ι) : G i →ₐ[R₀] R := IsScalarTower.toAlgHom R₀ (G i) R

section Maps

variable (M : Type w₁) [CommRing M] [Algebra R₀ M]

abbrev mapT (i : ι) : G i ⊗[R₀] M →ₐ[R₀] R ⊗[R₀] M :=
  Algebra.TensorProduct.map (toR i) (AlgHom.id R₀ M)

abbrev stepT {i j : ι} (hij : i ≤ j) : G i ⊗[R₀] M →ₐ[R₀] G j ⊗[R₀] M :=
  Algebra.TensorProduct.map (f i j hij) (AlgHom.id R₀ M)

include hR in
theorem mapT_stepT {i j : ι} (hij : i ≤ j) (x : G i ⊗[R₀] M) :
    mapT (R := R) M j (stepT f M hij x) = mapT M i x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    exact congrArg (fun r : R => r ⊗ₜ[R₀] (AlgHom.id R₀ M b)) (hR.compatibility i j hij g)
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem stepT_stepT {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (x : G i ⊗[R₀] M) :
    stepT f M hjk (stepT f M hij x) = stepT f M (hij.trans hjk) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul g b =>
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    congr 1
    exact DirectedSystem.map_map (f := fun i j h => ⇑(f i j h)) hij hjk g
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem tmul_one_eq_algebraMap (i : ι) (g : G i) :
    g ⊗ₜ[R₀] (1 : M) = algebraMap (G i) (G i ⊗[R₀] M) g := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem tmul_one_eq_algebraMap_R (r : R) :
    r ⊗ₜ[R₀] (1 : M) = algebraMap R (R ⊗[R₀] M) r := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

end Maps

section Relevel

variable (A : Type w₁) [CommRing A] [Algebra R₀ A] (B : Type w₂) [CommRing B] [Algebra R₀ B]

noncomputable def relevel {i j : ι} (hij : i ≤ j) (φ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) :
    G j ⊗[R₀] A →ₐ[G j] G j ⊗[R₀] B :=
  Algebra.TensorProduct.lift (Algebra.TensorProduct.includeLeft (S := G j) (R := R₀) (A := G j) (B := B))
    ((stepT f B hij).comp ((φ.restrictScalars R₀).comp
      (Algebra.TensorProduct.includeRight (R := R₀) (A := G i) (B := A))))
    (fun _ _ => Commute.all _ _)

theorem relevel_tmul {i j : ι} (hij : i ≤ j) (φ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) (g : G j) (a : A) :
    relevel f A B hij φ (g ⊗ₜ[R₀] a) = (g ⊗ₜ[R₀] (1 : B)) * stepT f B hij (φ ((1 : G i) ⊗ₜ[R₀] a)) :=
  Algebra.TensorProduct.lift_tmul _ _ _ g a

theorem stage_tmul_one {i : ι} (φ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) (g : G i) :
    φ (g ⊗ₜ[R₀] (1 : A)) = g ⊗ₜ[R₀] (1 : B) := by
  rw [tmul_one_eq_algebraMap, AlgHom.commutes, ← tmul_one_eq_algebraMap]

theorem relevel_tensorTransition {i j : ι} (hij : i ≤ j) (φ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B) (x : G i ⊗[R₀] A) :
    relevel f A B hij φ (stepT f A hij x) = stepT f B hij (φ x) := by

  let H₁ : G i ⊗[R₀] A →ₐ[R₀] G j ⊗[R₀] B := ((relevel f A B hij φ).restrictScalars R₀).comp (stepT f A hij)
  let H₂ : G i ⊗[R₀] A →ₐ[R₀] G j ⊗[R₀] B := (stepT f B hij).comp (φ.restrictScalars R₀)
  suffices hH : H₁ = H₂ from AlgHom.congr_fun hH x
  apply Algebra.TensorProduct.ext
  · ext g
    change relevel f A B hij φ (stepT f A hij (g ⊗ₜ[R₀] (1 : A))) = stepT f B hij (φ (g ⊗ₜ[R₀] (1 : A)))
    have hone : stepT f B hij (φ ((1 : G i) ⊗ₜ[R₀] (1 : A))) = 1 := by
      rw [stage_tmul_one, Algebra.TensorProduct.map_tmul, map_one, map_one]; rfl
    rw [stage_tmul_one]
    change relevel f A B hij φ (f i j hij g ⊗ₜ[R₀] AlgHom.id R₀ A 1) = f i j hij g ⊗ₜ[R₀] AlgHom.id R₀ B 1
    rw [map_one, map_one, relevel_tmul, hone, mul_one]
  · ext a
    change relevel f A B hij φ (stepT f A hij ((1 : G i) ⊗ₜ[R₀] a)) = stepT f B hij (φ ((1 : G i) ⊗ₜ[R₀] a))
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, relevel_tmul,
      show ((1 : G j) ⊗ₜ[R₀] (1 : B)) = 1 from rfl, one_mul]

include hR in

theorem square_relevel {i j : ι} (hij : i ≤ j) (φ : G i ⊗[R₀] A →ₐ[G i] G i ⊗[R₀] B)
    (e : R ⊗[R₀] A →ₐ[R] R ⊗[R₀] B)
    (hφ : ∀ x : G i ⊗[R₀] A, e (mapT A i x) = mapT B i (φ x)) :
    ∀ y : G j ⊗[R₀] A, e (mapT A j y) = mapT B j (relevel f A B hij φ y) := by
  let H₁ : G j ⊗[R₀] A →ₐ[R₀] R ⊗[R₀] B := (e.restrictScalars R₀).comp (mapT A j)
  let H₂ : G j ⊗[R₀] A →ₐ[R₀] R ⊗[R₀] B := (mapT B j).comp ((relevel f A B hij φ).restrictScalars R₀)
  suffices hH : H₁ = H₂ from fun y => AlgHom.congr_fun hH y
  have hone : stepT f B hij (φ ((1 : G i) ⊗ₜ[R₀] (1 : A))) = 1 := by
    rw [stage_tmul_one, Algebra.TensorProduct.map_tmul, map_one, map_one]; rfl
  apply Algebra.TensorProduct.ext
  · ext g
    change e (mapT A j (g ⊗ₜ[R₀] (1 : A))) = mapT B j (relevel f A B hij φ (g ⊗ₜ[R₀] (1 : A)))
    rw [relevel_tmul, hone, mul_one]
    change e (toR (R₀ := R₀) (R := R) j g ⊗ₜ[R₀] AlgHom.id R₀ A 1) = toR (R₀ := R₀) (R := R) j g ⊗ₜ[R₀] AlgHom.id R₀ B 1
    rw [map_one, map_one, tmul_one_eq_algebraMap_R A (toR (R₀ := R₀) (R := R) j g), AlgHom.commutes,
      ← tmul_one_eq_algebraMap_R B (toR (R₀ := R₀) (R := R) j g)]
  · ext a
    change e (mapT A j ((1 : G j) ⊗ₜ[R₀] a)) = mapT B j (relevel f A B hij φ ((1 : G j) ⊗ₜ[R₀] a))
    rw [relevel_tmul, show ((1 : G j) ⊗ₜ[R₀] (1 : B)) = 1 from rfl, one_mul, mapT_stepT f hR, ← hφ,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, map_one]

end Relevel

include hR in
theorem exists_algEquiv
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FinitePresentation R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B] [Algebra.FinitePresentation R₀ B]
    (e : R ⊗[R₀] A ≃ₐ[R] R ⊗[R₀] B) :
    ∃ (i : ι) (e₀ : G i ⊗[R₀] A ≃ₐ[G i] G i ⊗[R₀] B),
      ∀ x : G i ⊗[R₀] A, e (mapT A i x) = mapT B i (e₀ x) := by
  classical

  obtain ⟨i₁, φ₀, hφ₀⟩ :=
    Algebra.exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit R₀ G f R hR A B (e : R ⊗[R₀] A →ₐ[R] R ⊗[R₀] B)
  obtain ⟨i₂, ψ₀, hψ₀⟩ :=
    Algebra.exists_algHom_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit R₀ G f R hR B A
      (e.symm : R ⊗[R₀] B →ₐ[R] R ⊗[R₀] A)

  obtain ⟨j₀, h₁, h₂⟩ := exists_ge_ge i₁ i₂
  let φ₁ := relevel f A B h₁ φ₀
  let ψ₁ := relevel f B A h₂ ψ₀
  have hφ₁ : ∀ y, e (mapT A j₀ y) = mapT B j₀ (φ₁ y) := square_relevel f hR A B h₁ φ₀ e hφ₀
  have hψ₁ : ∀ y, e.symm (mapT B j₀ y) = mapT A j₀ (ψ₁ y) := square_relevel f hR B A h₂ ψ₀ e.symm hψ₀

  have hcompA : ∀ x : G j₀ ⊗[R₀] A, mapT (R := R) A j₀ ((ψ₁.comp φ₁) x) = mapT A j₀ ((AlgHom.id (G j₀) _) x) := by
    intro x
    rw [AlgHom.comp_apply, ← hψ₁, ← hφ₁, AlgEquiv.symm_apply_apply, AlgHom.id_apply]
  have hcompB : ∀ y : G j₀ ⊗[R₀] B, mapT (R := R) B j₀ ((φ₁.comp ψ₁) y) = mapT B j₀ ((AlgHom.id (G j₀) _) y) := by
    intro y
    rw [AlgHom.comp_apply, ← hφ₁, ← hψ₁, AlgEquiv.apply_symm_apply, AlgHom.id_apply]
  obtain ⟨j₁, hj₁, hkA⟩ :=
    Algebra.exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit R₀ G f R hR A A (ψ₁.comp φ₁) (AlgHom.id _ _) hcompA
  obtain ⟨j₂, hj₂, hkB⟩ :=
    Algebra.exists_tensorProduct_map_apply_eq_of_finiteType_of_isDirectLimit R₀ G f R hR B B (φ₁.comp ψ₁) (AlgHom.id _ _) hcompB
  obtain ⟨j, hj₁', hj₂'⟩ := exists_ge_ge j₁ j₂
  have h₀ : j₀ ≤ j := hj₁.trans hj₁'
  have hkA' : ∀ x : G j₀ ⊗[R₀] A, stepT f A h₀ (ψ₁ (φ₁ x)) = stepT f A h₀ x := by
    intro x
    have := congrArg (stepT f A hj₁') (hkA x)
    rw [AlgHom.comp_apply, AlgHom.id_apply, stepT_stepT, stepT_stepT] at this
    exact this
  have hkB' : ∀ y : G j₀ ⊗[R₀] B, stepT f B h₀ (φ₁ (ψ₁ y)) = stepT f B h₀ y := by
    intro y
    have h₀' : j₀ ≤ j := hj₂.trans hj₂'
    have := congrArg (stepT f B hj₂') (hkB y)
    rw [AlgHom.comp_apply, AlgHom.id_apply, stepT_stepT, stepT_stepT] at this
    exact this

  let φ₂ := relevel f A B h₀ φ₁
  let ψ₂ := relevel f B A h₀ ψ₁
  have hφ₂ : ∀ y, e (mapT A j y) = mapT B j (φ₂ y) := square_relevel f hR A B h₀ φ₁ e hφ₁
  have left_inv : ψ₂.comp φ₂ = AlgHom.id (G j) (G j ⊗[R₀] A) := by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · ext a
      change ψ₂ (φ₂ ((1 : G j) ⊗ₜ[R₀] a)) = (1 : G j) ⊗ₜ[R₀] a
      rw [relevel_tmul, show ((1 : G j) ⊗ₜ[R₀] (1 : B)) = 1 from rfl, one_mul]
      change relevel f B A h₀ ψ₁ (stepT f B h₀ (φ₁ ((1 : G j₀) ⊗ₜ[R₀] a))) = _
      rw [relevel_tensorTransition, hkA', Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  have right_inv : φ₂.comp ψ₂ = AlgHom.id (G j) (G j ⊗[R₀] B) := by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · ext b
      change φ₂ (ψ₂ ((1 : G j) ⊗ₜ[R₀] b)) = (1 : G j) ⊗ₜ[R₀] b
      rw [relevel_tmul, show ((1 : G j) ⊗ₜ[R₀] (1 : A)) = 1 from rfl, one_mul]
      change relevel f A B h₀ φ₁ (stepT f A h₀ (ψ₁ ((1 : G j₀) ⊗ₜ[R₀] b))) = _
      rw [relevel_tensorTransition, hkB', Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  exact ⟨j, AlgEquiv.ofAlgHom φ₂ ψ₂ right_inv left_inv, hφ₂⟩

end AlgEquivSpreadDirected

theorem solution
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (R₀ : Type u₀) [CommRing R₀]
    (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
    (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
    (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FinitePresentation R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B] [Algebra.FinitePresentation R₀ B]
    (e : R ⊗[R₀] A ≃ₐ[R] R ⊗[R₀] B) :
    ∃ (i : ι) (e₀ : G i ⊗[R₀] A ≃ₐ[G i] G i ⊗[R₀] B),
      ∀ x : G i ⊗[R₀] A,
        e (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ A) x) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B) (e₀ x) := by
  classical
  exact AlgEquivSpreadDirected.exists_algEquiv f hR A B e
end S_Algebra_exists_algEquiv_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit
end FermatProofs
end
section

set_option autoImplicit false

open scoped TensorProduct

universe u₀ u v w w₁ w₂

theorem Algebra.exists_algEquiv_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit
    {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (R₀ : Type u₀) [CommRing R₀]
    (G : ι → Type v) [∀ i, CommRing (G i)] [∀ i, Algebra R₀ (G i)]
    (f : ∀ i j : ι, i ≤ j → G i →ₐ[R₀] G j) [DirectedSystem G fun i j h => ⇑(f i j h)]
    (R : Type w) [CommRing R] [Algebra R₀ R] [∀ i, Algebra (G i) R] [∀ i, IsScalarTower R₀ (G i) R]
    (hR : IsDirectLimit (fun i j h => ⇑(f i j h)) fun i => ⇑(algebraMap (G i) R))
    (A : Type w₁) [CommRing A] [Algebra R₀ A] [Algebra.FinitePresentation R₀ A]
    (B : Type w₂) [CommRing B] [Algebra R₀ B] [Algebra.FinitePresentation R₀ B]
    (e : R ⊗[R₀] A ≃ₐ[R] R ⊗[R₀] B) :
    ∃ (i : ι) (e₀ : G i ⊗[R₀] A ≃ₐ[G i] G i ⊗[R₀] B),
      ∀ x : G i ⊗[R₀] A,
        e (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ A) x) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ (G i) R) (AlgHom.id R₀ B) (e₀ x) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_exists_algEquiv_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Smooth_exists_fg_subalgebra_of_smooth_pullback_snd

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace SmoothDescentFgSubalgebra

section Stages

variable {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]

abbrev Stage (A₁ : Subalgebra A₀ A) (s : Finset A) : Type u :=
  {T : Subalgebra A₀ A // T.FG ∧ A₁ ≤ T ∧ (↑s : Set A) ⊆ T}

namespace Stage

variable (A₁ : Subalgebra A₀ A) (s : Finset A)

scoped instance isDirectedOrder : IsDirectedOrder (Stage A₁ s) :=
  ⟨fun i j => ⟨⟨i.1 ⊔ j.1, i.2.1.sup j.2.1, i.2.2.1.trans le_sup_left,
      i.2.2.2.trans (SetLike.coe_subset_coe.mpr le_sup_left)⟩,
    (le_sup_left : i.1 ≤ i.1 ⊔ j.1), (le_sup_right : j.1 ≤ i.1 ⊔ j.1)⟩⟩

theorem nonempty (hA₁ : A₁.FG) : Nonempty (Stage A₁ s) :=
  ⟨⟨A₁ ⊔ Algebra.adjoin A₀ ↑s, hA₁.sup (Subalgebra.fg_adjoin_finset s), le_sup_left,
    Algebra.subset_adjoin.trans (SetLike.coe_subset_coe.mpr le_sup_right)⟩⟩

scoped instance algebra (i : Stage A₁ s) : Algebra A₁ i.1 :=
  (Subalgebra.inclusion i.2.2.1).toRingHom.toAlgebra

scoped instance isScalarTower_top (i : Stage A₁ s) : IsScalarTower A₁ i.1 A :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

scoped instance isScalarTower_bot (i : Stage A₁ s) : IsScalarTower A₀ A₁ i.1 :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

def incl (i j : Stage A₁ s) (h : i ≤ j) : i.1 →ₐ[A₁] j.1 :=
  { (Subalgebra.inclusion (show i.1 ≤ j.1 from h)).toRingHom with commutes' := fun _ => rfl }

@[scoped simp] theorem incl_apply (i j : Stage A₁ s) (h : i ≤ j) (x : i.1) : (incl A₁ s i j h x : A) = x := rfl

scoped instance directedSystem :
    DirectedSystem (fun i : Stage A₁ s => ↥i.1) (fun i j h => ⇑(incl A₁ s i j h)) where
  map_self := by intros; rfl
  map_map := by intros; rfl

theorem isDirectLimit (hA₁ : A₁.FG) :
    IsDirectLimit (fun i j h => ⇑(incl A₁ s i j h)) (fun i : Stage A₁ s => ⇑(algebraMap i.1 A)) where
  surj := fun m => by
    classical
    let T : Subalgebra A₀ A := A₁ ⊔ Algebra.adjoin A₀ (↑(insert m s) : Set A)
    have hle : Algebra.adjoin A₀ (↑(insert m s) : Set A) ≤ T := le_sup_right
    have hT : T.FG ∧ A₁ ≤ T ∧ (↑s : Set A) ⊆ T :=
      ⟨hA₁.sup (Subalgebra.fg_adjoin_finset (insert m s)), le_sup_left,
        fun x hx => hle (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)))⟩
    have hm : m ∈ T := hle (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self m s)))
    exact ⟨⟨T, hT⟩, ⟨m, hm⟩, rfl⟩
  inj := fun i j mi mj h => by
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    exact ⟨k, hik, hjk, Subtype.ext h⟩
  compatibility := fun _ _ _ _ => rfl

end Stage
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Smooth_exists_fg_subalgebra_of_smooth_pullback_snd.SmoothDescentFgSubalgebra.Stage"

theorem exists_fg_subalgebra_smooth_tensorProduct
    {B₀ : Type u} [CommRing B₀] [Algebra A₀ B₀]
    [Algebra.FinitePresentation A₀ B₀] [Algebra.Smooth A (A ⊗[A₀] B₀)] (s : Finset A) :
    ∃ T : Subalgebra A₀ A, T.FG ∧ (↑s : Set A) ⊆ T ∧ Algebra.Smooth T (T ⊗[A₀] B₀) := by
  classical
  obtain ⟨A₁, B₁, _, _, hA₁, hB₁, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg A₀ A (A ⊗[A₀] B₀)
  haveI := hB₁
  haveI : Nonempty (Stage A₁ s) := Stage.nonempty A₁ s hA₁
  let e' : A ⊗[A₁] (A₁ ⊗[A₀] B₀) ≃ₐ[A] A ⊗[A₁] B₁ :=
    (Algebra.TensorProduct.cancelBaseChange A₀ A₁ A A B₀).trans e
  obtain ⟨i, e₀, -⟩ :=
    Algebra.exists_algEquiv_tensorProduct_map_eq_of_finitePresentation_of_isDirectLimit
      (↥A₁) (fun i : Stage A₁ s => ↥i.1) (Stage.incl A₁ s) A (Stage.isDirectLimit A₁ s hA₁)
      (↥A₁ ⊗[A₀] B₀) B₁ e'
  refine ⟨i.1, i.2.1, i.2.2.2, ?_⟩
  haveI : Algebra.Smooth i.1 (i.1 ⊗[A₁] (A₁ ⊗[A₀] B₀)) := .of_equiv e₀.symm
  exact .of_equiv (Algebra.TensorProduct.cancelBaseChange A₀ A₁ i.1 i.1 B₀)

end Stages
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Smooth_exists_fg_subalgebra_of_smooth_pullback_snd.SmoothDescentFgSubalgebra.Stage"

theorem smooth_pullback_snd_Spec_iff {A₀ B R : Type u} [CommRing A₀] [CommRing B] [CommRing R]
    [Algebra A₀ B] [Algebra A₀ R] :
    Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A₀ B)))
      (Spec.map (CommRingCat.ofHom (algebraMap A₀ R)))) ↔ Algebra.Smooth R (R ⊗[A₀] B) := by
  rw [← RingHom.smooth_algebraMap, ← CommRingCat.hom_ofHom (algebraMap R (R ⊗[A₀] B)),
    ← HasRingHomProperty.Spec_iff (P := @Smooth), ← pullbackSpecIso_inv_fst' A₀ R B,
    MorphismProperty.cancel_left_of_respectsIso @Smooth, ← pullbackSymmetry_hom_comp_snd,
    MorphismProperty.cancel_left_of_respectsIso @Smooth]

theorem smooth_tensor_of_le {A₀ A B : Type u} [CommRing A₀] [CommRing A] [CommRing B]
    [Algebra A₀ A] [Algebra A₀ B] (T' T : Subalgebra A₀ A) (h : T' ≤ T)
    [Algebra.Smooth T' (T' ⊗[A₀] B)] : Algebra.Smooth T (T ⊗[A₀] B) := by
  letI : Algebra T' T := (Subalgebra.inclusion h).toAlgebra
  haveI : IsScalarTower A₀ T' T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Smooth T (T ⊗[T'] (T' ⊗[A₀] B)) := inferInstance
  exact .of_equiv (Algebra.TensorProduct.cancelBaseChange A₀ T' T T B)

end SmoothDescentFgSubalgebra
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_Smooth_exists_fg_subalgebra_of_smooth_pullback_snd.SmoothDescentFgSubalgebra.Stage FermatProofs.S_AlgebraicGeometry_Smooth_exists_fg_subalgebra_of_smooth_pullback_snd.SmoothDescentFgSubalgebra"

open SmoothDescentFgSubalgebra in
theorem solution
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f] [LocallyOfFinitePresentation f]
    [Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))) := by
  classical
  set gA := Spec.map (CommRingCat.ofHom (algebraMap A₀ A)) with hgA

  haveI : CompactSpace ↥X := by
    constructor
    rw [← Set.preimage_univ (f := f.base)]
    exact QuasiCompact.isCompact_preimage (f := f) _ isOpen_univ isCompact_univ
  let 𝒰₀ := X.affineCover.finiteSubcover
  let 𝒰 : X.OpenCover := 𝒰₀.copy 𝒰₀.I₀ (fun i => Spec Γ(𝒰₀.X i, ⊤)) (fun i => (𝒰₀.X i).isoSpec.inv ≫ 𝒰₀.f i)
    (Equiv.refl _) (fun i => (𝒰₀.X i).isoSpec.symm) (fun i => rfl)
  haveI : Fintype 𝒰.I₀ := show Fintype 𝒰₀.I₀ from inferInstance

  let B : 𝒰.I₀ → Type u := fun i => Γ(𝒰₀.X i, ⊤)
  let φ : ∀ i, CommRingCat.of A₀ ⟶ Γ(𝒰₀.X i, ⊤) := fun i => Spec.preimage (𝒰.f i ≫ f)
  letI alg : ∀ i, Algebra A₀ (B i) := fun i => (φ i).hom.toAlgebra
  have comp_eq_chart : ∀ i, 𝒰.f i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A₀ (B i))) := by
    intro i
    exact (Spec.map_preimage (𝒰.f i ≫ f)).symm
  haveI hfp : ∀ i, Algebra.FinitePresentation A₀ (B i) := by
    intro i
    have h1 : LocallyOfFinitePresentation (𝒰.f i ≫ f) := inferInstance
    rw [comp_eq_chart] at h1
    exact RingHom.finitePresentation_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp h1)

  haveI hsmA : ∀ i, Algebra.Smooth A (A ⊗[A₀] B i) := by
    intro i
    rw [← smooth_pullback_snd_Spec_iff, ← hgA]
    have key : Smooth (pullback.snd (𝒰.f i ≫ f) gA) := by
      refine (MorphismProperty.cancel_left_of_respectsIso @Smooth (pullbackRightPullbackFstIso f gA (𝒰.f i)).hom _).mp ?_
      rw [pullbackRightPullbackFstIso_hom_snd]
      infer_instance
    exact (comp_eq_chart i) ▸ key

  have hT : ∀ i, ∃ T : Subalgebra A₀ A, T.FG ∧ (↑s : Set A) ⊆ T ∧ Algebra.Smooth T (T ⊗[A₀] B i) :=
    fun i => exists_fg_subalgebra_smooth_tensorProduct (A₀ := A₀) (A := A) (B₀ := B i) s
  choose Ti hTi using hT
  have hgen : ∀ i, ∃ t : Finset A, Algebra.adjoin A₀ ↑t = Ti i := fun i => (hTi i).1
  choose t ht using hgen
  let T : Subalgebra A₀ A := Algebra.adjoin A₀ ↑(s ∪ Finset.univ.biUnion t)
  have hTfg : T.FG := Subalgebra.fg_adjoin_finset _
  have hsT : (↑s : Set A) ⊆ T := fun x hx => Algebra.subset_adjoin (Finset.mem_union_left _ hx)
  have hle : ∀ i, Ti i ≤ T := by
    intro i
    rw [← ht i]
    apply Algebra.adjoin_mono
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hx⟩)
  haveI hsmT : ∀ i, Algebra.Smooth T (T ⊗[A₀] B i) := fun i =>
    haveI := (hTi i).2.2
    smooth_tensor_of_le (Ti i) T (hle i)
  refine ⟨T, hTfg, hsT, ?_⟩

  set gT := Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)) with hgT
  apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) (Scheme.Pullback.openCoverOfLeft 𝒰 f gT)
  intro i
  have h1 : (Scheme.Pullback.openCoverOfLeft 𝒰 f gT).f i ≫ pullback.snd f gT = pullback.snd (𝒰.f i ≫ f) gT := by
    rw [Scheme.Pullback.openCoverOfLeft_f]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have key : Smooth (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A₀ (B i)))) gT) := by
    rw [hgT, smooth_pullback_snd_Spec_iff]; exact hsmT i
  rw [h1]
  show Smooth (pullback.snd (𝒰.f i ≫ f) gT)
  rw [comp_eq_chart]
  exact key
end S_AlgebraicGeometry_Smooth_exists_fg_subalgebra_of_smooth_pullback_snd
end FermatProofs
end
section
attribute [-instance] IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty
attribute [-simp] IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.Smooth.exists_fg_subalgebra_of_smooth_pullback_snd
    {A₀ : Type u} [CommRing A₀] {A : Type u} [CommRing A] [Algebra A₀ A]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A₀)) [QuasiCompact f] [LocallyOfFinitePresentation f]
    [Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ A))))] (s : Finset A) :
    ∃ (T : Subalgebra A₀ A), T.FG ∧ (↑s : Set A) ⊆ T ∧
      Smooth (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap A₀ ↥T)))) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Smooth_exists_fg_subalgebra_of_smooth_pullback_snd.solution
end
