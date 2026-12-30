import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoherentBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AlgebraicGeometry.TwoChartCechSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.TwoTermComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.SpreadingFromFibre
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.LocalGenerator
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Frames.Trivialisation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawTranslation
section
namespace FermatProofs.S_CoherentBaseChange_TwoTermComplex_exists_nonempty_H0_linearEquiv_annihilator_of_fibreH0_le_one

set_option autoImplicit false

universe u

open TensorProduct

noncomputable section

namespace TwoTermH0Annihilator

variable {R : Type u} [CommRing R]

section Nakayama

variable {V : Type u} [AddCommGroup V] [Module R V]

theorem span_one_tmul_eq_top (K : Type u) [CommRing K] [Algebra R K] (Q : Type u) [AddCommGroup Q]
    [Module R Q] : Submodule.span K (Set.range (TensorProduct.mk R K Q 1)) = ⊤ := by
  have h := (Submodule.baseChange_eq_span (p := (⊤ : Submodule R Q)) (A := K)).symm.trans
    (Submodule.baseChange_top (R := R) (M := Q) (A := K))
  rwa [Submodule.map_coe, Submodule.top_coe, Set.image_univ] at h

theorem exists_span_singleton (W : Submodule R V) (𝔭 : PrimeSpectrum R)
    (hle : Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[R] (V ⧸ W)) ≤ 1)
    [Module.Finite R V] :
    ∃ q : V, ∀ w : 𝔭.asIdeal.ResidueField ⊗[R] (V ⧸ W), ∃ c : 𝔭.asIdeal.ResidueField,
      c • ((1 : 𝔭.asIdeal.ResidueField) ⊗ₜ[R] Submodule.Quotient.mk q) = w := by
  set K := 𝔭.asIdeal.ResidueField
  set Q := V ⧸ W
  by_cases hall : ∀ v : V, ((1 : K) ⊗ₜ[R] Submodule.Quotient.mk v : K ⊗[R] Q) = 0
  · refine ⟨0, fun w => ⟨0, ?_⟩⟩
    have htop : (⊤ : Submodule K (K ⊗[R] Q)) = ⊥ := by
      rw [← span_one_tmul_eq_top K Q, Submodule.span_eq_bot]
      rintro _ ⟨x, rfl⟩
      induction x using Submodule.Quotient.induction_on with
      | _ v => exact hall v
    have hw : w = 0 := by
      have : w ∈ (⊤ : Submodule K (K ⊗[R] Q)) := Submodule.mem_top
      rwa [htop, Submodule.mem_bot] at this
    rw [hw, zero_smul]
  · push Not at hall
    obtain ⟨q, hq⟩ := hall
    refine ⟨q, fun w => ?_⟩
    have hspan : Submodule.span K {((1 : K) ⊗ₜ[R] Submodule.Quotient.mk q : K ⊗[R] Q)} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      refine le_antisymm (Submodule.finrank_le _) ?_
      rw [finrank_span_singleton hq]
      calc Module.finrank K (K ⊗[R] Q) ≤ 1 := hle
        _ = 1 := rfl
    have hw : w ∈ Submodule.span K {((1 : K) ⊗ₜ[R] Submodule.Quotient.mk q : K ⊗[R] Q)} := by
      rw [hspan]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨c, hc⟩

theorem exists_generator (W : Submodule R V) (𝔭 : PrimeSpectrum R) [Module.Finite R V]
    (hle : Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[R] (V ⧸ W)) ≤ 1) :
    ∃ (q : V) (h : R), h ∉ 𝔭.asIdeal ∧ ∀ v : V, ∃ r : R, h • v - r • q ∈ W := by
  set K := 𝔭.asIdeal.ResidueField
  obtain ⟨q, hq⟩ := exists_span_singleton W 𝔭 hle
  let W' : Submodule R V := W ⊔ R ∙ q
  let Q' := V ⧸ W'

  have hsub : Subsingleton (K ⊗[R] Q') := by
    let π : (V ⧸ W) →ₗ[R] Q' := Submodule.mapQ W W' LinearMap.id (le_sup_left.trans_eq (Submodule.comap_id W').symm)
    have hπ : ∀ v : V, π (Submodule.Quotient.mk v) = Submodule.Quotient.mk v := fun v => rfl
    have hzero : ∀ v : V, ((1 : K) ⊗ₜ[R] Submodule.Quotient.mk v : K ⊗[R] Q') = 0 := by
      intro v
      obtain ⟨c, hc⟩ := hq ((1 : K) ⊗ₜ[R] Submodule.Quotient.mk v)
      have h1 := congrArg (π.baseChange K) hc
      rw [map_smul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hπ, hπ] at h1
      rw [← h1]
      have hq0 : (Submodule.Quotient.mk q : Q') = 0 :=
        (Submodule.Quotient.mk_eq_zero W').mpr (Submodule.mem_sup_right (Submodule.mem_span_singleton_self q))
      rw [hq0, TensorProduct.tmul_zero, smul_zero]
    have htop : (⊤ : Submodule K (K ⊗[R] Q')) = ⊥ := by
      rw [← span_one_tmul_eq_top K Q', Submodule.span_eq_bot]
      rintro _ ⟨x, rfl⟩
      induction x using Submodule.Quotient.induction_on with
      | _ v => exact hzero v
    exact subsingleton_of_forall_eq 0 fun w => by
      have : w ∈ (⊤ : Submodule K (K ⊗[R] Q')) := Submodule.mem_top
      rwa [htop, Submodule.mem_bot] at this

  have hsupp : 𝔭 ∉ Module.support R Q' := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct, not_nontrivial_iff_subsingleton]
    exact hsub
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus, Set.not_subset] at hsupp
  obtain ⟨h, hann, hnot⟩ := hsupp
  refine ⟨q, h, hnot, fun v => ?_⟩
  have h1 : h • (Submodule.Quotient.mk v : Q') = 0 :=
    Module.mem_annihilator.mp hann _
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup] at h1
  obtain ⟨y, hy, z, hz, hyz⟩ := h1
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨r, ?_⟩
  rw [← hyz, add_sub_cancel_right]
  exact hy

end Nakayama

section Coordinates

open scoped Classical
open Matrix

variable (G : CoherentBaseChange.TwoTermComplex.{u, u} R)

abbrev ι0 : Type u := Module.Free.ChooseBasisIndex R G.C0

abbrev ι1 : Type u := Module.Free.ChooseBasisIndex R G.C1

abbrev b0 : Module.Basis (ι0 G) R G.C0 := Module.Free.chooseBasis R G.C0

abbrev b1 : Module.Basis (ι1 G) R G.C1 := Module.Free.chooseBasis R G.C1

def Dm : Matrix (ι1 G) (ι0 G) R := LinearMap.toMatrix (b0 G) (b1 G) G.d

def W : Submodule R (ι0 G → R) := LinearMap.range (Matrix.mulVecLin (Dm G)ᵀ)

theorem row_mem_W (j : ι1 G) : (fun i => Dm G j i) ∈ W G := by
  refine LinearMap.mem_range.mpr ⟨Pi.single j 1, ?_⟩
  funext i
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rfl

theorem mem_W_iff (y : ι0 G → R) : y ∈ W G ↔ ∃ w : ι1 G → R, ∀ i, y i = ∑ j, Dm G j i * w j := by
  rw [W, LinearMap.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, fun i => by simp [Matrix.vecMul, dotProduct, mul_comm]⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, funext fun i => ?_⟩
    rw [hw i]
    simp [Matrix.vecMul, dotProduct, mul_comm]

variable (B : Type u) [CommRing B] [Algebra R B]

def MatrixKernel : Submodule B (ι0 G → B) := LinearMap.ker ((Dm G).map (algebraMap R B)).mulVecLin

theorem mem_matrixKernel_iff (x : ι0 G → B) :
    x ∈ MatrixKernel G B ↔ ∀ j, ∑ i, algebraMap R B (Dm G j i) * x i = 0 := by
  rw [MatrixKernel, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h j
    have := congrFun h j
    simpa [Matrix.mulVec, dotProduct] using this
  · intro h
    funext j
    simpa [Matrix.mulVec, dotProduct] using h j

abbrev β0 : Module.Basis (ι0 G) B (B ⊗[R] G.C0) := Algebra.TensorProduct.basis B (b0 G)

abbrev β1 : Module.Basis (ι1 G) B (B ⊗[R] G.C1) := Algebra.TensorProduct.basis B (b1 G)

theorem Dm_map_eq_toMatrix_baseChange : (Dm G).map (algebraMap R B) = LinearMap.toMatrix (β0 G B) (β1 G B) (G.d.baseChange B) := by
  rw [Dm, LinearMap.toMatrix_baseChange]

theorem repr_baseChange (y : B ⊗[R] G.C0) :
    ((β1 G B).repr (G.d.baseChange B y) : ι1 G → B) = ((Dm G).map (algebraMap R B)) *ᵥ ((β0 G B).repr y) := by
  rw [Dm_map_eq_toMatrix_baseChange, LinearMap.toMatrix_mulVec_repr]

theorem mem_H0_iff (y : B ⊗[R] G.C0) : y ∈ G.H0 B ↔ ((β0 G B).repr y : ι0 G → B) ∈ MatrixKernel G B := by
  change y ∈ LinearMap.ker (G.d.baseChange B) ↔ _ ∈ LinearMap.ker _
  rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← repr_baseChange]
  constructor
  · intro h; rw [h]; simp
  · intro h
    apply (β1 G B).repr.injective
    ext j
    have := congrFun h j
    simpa using this

def H0Equiv : G.H0 B ≃ₗ[B] MatrixKernel G B :=
  (LinearEquiv.ofEq _ _ (by
    ext y
    rw [mem_H0_iff, Submodule.mem_comap]
    rfl)).trans ((β0 G B).equivFun.ofSubmodule' (MatrixKernel G B))

def baseChangeCokerEquiv {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (φ : P →ₗ[R] Q) (A : Type u) [CommRing A] [Algebra R A] :
    ((A ⊗[R] Q) ⧸ LinearMap.range (φ.baseChange A)) ≃ₗ[A] A ⊗[R] (Q ⧸ LinearMap.range φ) := by
  have hex : Function.Exact φ (LinearMap.range φ).mkQ := LinearMap.exact_map_mkQ_range φ
  have hsurj : Function.Surjective (LinearMap.range φ).mkQ := Submodule.mkQ_surjective _
  have hexA : Function.Exact (φ.baseChange A) ((LinearMap.range φ).mkQ.baseChange A) := by
    have h := lTensor_exact A hex hsurj
    rwa [← LinearMap.baseChange_eq_ltensor, ← LinearMap.baseChange_eq_ltensor] at h
  exact hexA.linearEquivOfSurjective (LinearMap.baseChange_surjective A hsurj)

theorem finrank_fibre_eq (𝔭 : PrimeSpectrum R) :
    Module.finrank 𝔭.asIdeal.ResidueField (𝔭.asIdeal.ResidueField ⊗[R] ((ι0 G → R) ⧸ W G)) = G.fibreH0 𝔭 := by
  haveI : Nontrivial R := ⟨⟨0, 1, fun h => 𝔭.isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr (h ▸ 𝔭.asIdeal.zero_mem))⟩⟩
  set K := 𝔭.asIdeal.ResidueField
  set DK : Matrix (ι1 G) (ι0 G) K := (Dm G).map (algebraMap R K) with hDK

  have h1 : Module.finrank K (LinearMap.range (G.d.baseChange K)) + G.fibreH0 𝔭 = Fintype.card (ι0 G) := by
    have := LinearMap.finrank_range_add_finrank_ker (G.d.baseChange K)
    rw [Module.finrank_baseChange, Module.finrank_eq_card_basis (b0 G)] at this
    exact this
  have h2 : Module.finrank K (LinearMap.range (G.d.baseChange K)) = DK.rank := by
    rw [Matrix.rank_eq_finrank_range_toLin DK (β1 G K) (β0 G K), hDK, Dm_map_eq_toMatrix_baseChange, Matrix.toLin_toMatrix]

  set δ : (ι1 G → R) →ₗ[R] (ι0 G → R) := (Dm G)ᵀ.mulVecLin with hδ
  have h3 : Module.finrank K (K ⊗[R] ((ι0 G → R) ⧸ W G)) =
      Module.finrank K ((K ⊗[R] (ι0 G → R)) ⧸ LinearMap.range (δ.baseChange K)) :=
    (baseChangeCokerEquiv δ K).symm.finrank_eq
  have h4 : Module.finrank K ((K ⊗[R] (ι0 G → R)) ⧸ LinearMap.range (δ.baseChange K)) +
      Module.finrank K (LinearMap.range (δ.baseChange K)) = Fintype.card (ι0 G) := by
    rw [Submodule.finrank_quotient_add_finrank, Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card]
  have h5 : Module.finrank K (LinearMap.range (δ.baseChange K)) = DKᵀ.rank := by
    have hδ' : δ = Matrix.toLin (Pi.basisFun R (ι1 G)) (Pi.basisFun R (ι0 G)) (Dm G)ᵀ := by
      rw [hδ, Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
    have hmat : LinearMap.toMatrix (Algebra.TensorProduct.basis K (Pi.basisFun R (ι1 G)))
        (Algebra.TensorProduct.basis K (Pi.basisFun R (ι0 G))) (δ.baseChange K) = DKᵀ := by
      rw [LinearMap.toMatrix_baseChange, hδ', LinearMap.toMatrix_toLin, hDK, Matrix.transpose_map]
    rw [Matrix.rank_eq_finrank_range_toLin DKᵀ (Algebra.TensorProduct.basis K (Pi.basisFun R (ι0 G)))
      (Algebra.TensorProduct.basis K (Pi.basisFun R (ι1 G))), ← hmat, Matrix.toLin_toMatrix]
  rw [Matrix.rank_transpose] at h5
  refine h3.trans ?_
  omega

end Coordinates

section Pairing

open scoped Classical
open Matrix

variable (G : CoherentBaseChange.TwoTermComplex.{u, u} R)
variable (B : Type u) [CommRing B] [Algebra R B]

def pair (v : ι0 G → R) (x : ι0 G → B) : B := ∑ i, algebraMap R B (v i) * x i

theorem pair_add_left (v v' : ι0 G → R) (x : ι0 G → B) : pair G B (v + v') x = pair G B v x + pair G B v' x := by
  simp [pair, add_mul, Finset.sum_add_distrib]

theorem pair_smul_left (r : R) (v : ι0 G → R) (x : ι0 G → B) :
    pair G B (r • v) x = algebraMap R B r * pair G B v x := by
  simp [pair, Finset.mul_sum, mul_assoc]

theorem pair_sub_left (v v' : ι0 G → R) (x : ι0 G → B) : pair G B (v - v') x = pair G B v x - pair G B v' x := by
  simp [pair, sub_mul, Finset.sum_sub_distrib]

theorem pair_single (i : ι0 G) (x : ι0 G → B) : pair G B (Pi.single i 1) x = x i := by
  rw [pair, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem pair_add_right (v : ι0 G → R) (x x' : ι0 G → B) : pair G B v (x + x') = pair G B v x + pair G B v x' := by
  simp [pair, mul_add, Finset.sum_add_distrib]

theorem pair_smul_right (b : B) (v : ι0 G → R) (x : ι0 G → B) : pair G B v (b • x) = b * pair G B v x := by
  simp [pair, Finset.mul_sum, mul_left_comm]

theorem pair_eq_zero_of_mem_W {y : ι0 G → R} (hy : y ∈ W G) {x : ι0 G → B} (hx : x ∈ MatrixKernel G B) :
    pair G B y x = 0 := by
  obtain ⟨w, hw⟩ := (mem_W_iff G y).mp hy
  rw [mem_matrixKernel_iff] at hx
  have : pair G B y x = ∑ j, algebraMap R B (w j) * ∑ i, algebraMap R B (Dm G j i) * x i := by
    simp only [pair, hw, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  exact Finset.sum_eq_zero fun j _ => by rw [hx j, mul_zero]

variable (q : ι0 G → R) (h : R)

def J : Ideal R := (W G).comap (LinearMap.toSpanSingleton R (ι0 G → R) q)

theorem mem_J_iff (r : R) : r ∈ J G q ↔ r • q ∈ W G := Iff.rfl

def Φ : MatrixKernel G B →ₗ[B] B where
  toFun x := pair G B q x
  map_add' x x' := pair_add_right G B q x x'
  map_smul' b x := pair_smul_right G B b q x

theorem Φ_apply (x : MatrixKernel G B) : Φ G B q x = pair G B q x := rfl

variable {q h}
variable (hE : ∀ v : ι0 G → R, ∃ r : R, h • v - r • q ∈ W G) (hu : IsUnit (algebraMap R B h))
include hE hu

omit hE hu in

theorem pair_eq (v : ι0 G → R) (r : R) (hr : h • v - r • q ∈ W G) (x : MatrixKernel G B) :
    algebraMap R B h * pair G B v x = algebraMap R B r * Φ G B q x := by
  have h0 := pair_eq_zero_of_mem_W G B hr x.2
  rw [pair_sub_left, pair_smul_left, pair_smul_left, sub_eq_zero] at h0
  rw [h0, Φ_apply]

theorem Φ_injective : Function.Injective (Φ G B q) := by
  intro x x' hxx'
  rw [← sub_eq_zero] at hxx' ⊢
  rw [← map_sub] at hxx'
  set y := x - x'
  apply Subtype.ext
  funext i
  obtain ⟨r, hr⟩ := hE (Pi.single i 1)
  have h1 := pair_eq G B (q := q) (h := h) (Pi.single i 1) r hr y
  rw [hxx', mul_zero, pair_single] at h1
  exact (hu.mul_right_eq_zero.mp h1).trans rfl

omit hE in
theorem Φ_mem (x : MatrixKernel G B) : Φ G B q x ∈ ((J G q).map (algebraMap R B)).annihilator := by
  rw [Submodule.mem_annihilator]
  intro b hb
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨r, hr, rfl⟩
    have h1 := pair_eq G B (q := q) (h := h) (r • q) (h * r) (by
      rw [smul_smul, sub_self]; exact zero_mem _) x
    have h2 : pair G B (r • q) x = 0 := pair_eq_zero_of_mem_W G B hr x.2
    rw [h2, mul_zero, map_mul, mul_assoc] at h1
    rw [smul_eq_mul, mul_comm]
    exact (hu.mul_right_eq_zero.mp h1.symm)
  · simp
  · intro a b _ _ ha hb; rw [smul_add, ha, hb, add_zero]
  · intro a b _ hb; rw [smul_comm, hb, smul_zero]

theorem Φ_surjective (b : B) (hb : b ∈ ((J G q).map (algebraMap R B)).annihilator) :
    ∃ x : MatrixKernel G B, Φ G B q x = b := by
  rw [Submodule.mem_annihilator] at hb
  have hkill : ∀ r ∈ J G q, algebraMap R B r * b = 0 := fun r hr => by
    rw [mul_comm]; exact hb _ (Ideal.mem_map_of_mem _ hr)
  choose rr hrr using hE
  obtain ⟨u, hu'⟩ := hu.exists_left_inv

  let x : ι0 G → B := fun i => u * algebraMap R B (rr (Pi.single i 1)) * b

  have hs : ∀ j, (∑ i, Dm G j i * rr (Pi.single i 1)) ∈ J G q := by
    intro j
    rw [mem_J_iff]
    have h1 : (∑ i, Dm G j i * rr (Pi.single i 1)) • q =
        h • (fun i => Dm G j i) - ∑ i, Dm G j i • (h • Pi.single i 1 - rr (Pi.single i 1) • q) := by
      have hrow : (fun i => Dm G j i) = ∑ i, Dm G j i • (Pi.single i 1 : ι0 G → R) := by
        funext k
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [Ne.symm hik]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      conv_rhs => rw [hrow]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_sub, smul_smul, smul_smul, mul_comm h (Dm G j i), sub_sub_cancel, smul_smul, mul_comm]
    rw [h1]
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (row_mem_W G j)) (Submodule.sum_mem _ fun i _ => ?_)
    exact Submodule.smul_mem _ _ (hrr _)
  have hx : x ∈ MatrixKernel G B := by
    rw [mem_matrixKernel_iff]
    intro j
    have h1 : ∑ i, algebraMap R B (Dm G j i) * x i =
        u * b * algebraMap R B (∑ i, Dm G j i * rr (Pi.single i 1)) := by
      simp only [x, map_sum, map_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, mul_assoc, mul_comm b, hkill _ (hs j), mul_zero]
  refine ⟨⟨x, hx⟩, ?_⟩

  have ht : (h - ∑ i, q i * rr (Pi.single i 1)) ∈ J G q := by
    rw [mem_J_iff]
    have hq : q = ∑ i, q i • (Pi.single i 1 : ι0 G → R) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Ne.symm hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have h1 : (h - ∑ i, q i * rr (Pi.single i 1)) • q =
        ∑ i, q i • (h • Pi.single i 1 - rr (Pi.single i 1) • q) := by
      rw [sub_smul, Finset.sum_smul]
      conv_lhs => rw [hq, Finset.smul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_sub, smul_smul, smul_smul, mul_comm h, ← hq, smul_smul]
    rw [h1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hrr _)
  have h2 := hkill _ ht
  rw [map_sub, sub_mul, sub_eq_zero] at h2
  rw [Φ_apply]
  change pair G B q x = b
  have h3 : pair G B q x = u * b * algebraMap R B (∑ i, q i * rr (Pi.single i 1)) := by
    simp only [pair, x, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h3, mul_assoc, mul_comm b, ← h2, ← mul_assoc, hu', one_mul]

def MatrixKernelEquivAnnihilator : MatrixKernel G B ≃ₗ[B] ((J G q).map (algebraMap R B)).annihilator :=
  LinearEquiv.ofBijective ((Φ G B q).codRestrict _ (Φ_mem G B hu))
    ⟨fun x x' hxx' => Φ_injective G B hE hu (congrArg Subtype.val hxx'),
     fun ⟨b, hb⟩ => by
      obtain ⟨x, hx⟩ := Φ_surjective G B hE hu b hb
      exact ⟨x, Subtype.ext hx⟩⟩

end Pairing

section Main

theorem main (G : CoherentBaseChange.TwoTermComplex.{u, u} R) (𝔭 : PrimeSpectrum R) (h𝔭 : G.fibreH0 𝔭 ≤ 1) :
    ∃ (h : R) (J : Ideal R), h ∉ 𝔭.asIdeal ∧
      ∀ (B : Type u) [CommRing B] [Algebra R B], IsUnit (algebraMap R B h) →
        Nonempty (G.H0 B ≃ₗ[B] (J.map (algebraMap R B)).annihilator) := by
  have hle : Module.finrank 𝔭.asIdeal.ResidueField
      (𝔭.asIdeal.ResidueField ⊗[R] ((ι0 G → R) ⧸ W G)) ≤ 1 := by
    rw [finrank_fibre_eq]; exact h𝔭
  obtain ⟨q, h, hnot, hE⟩ := exists_generator (W G) 𝔭 hle
  refine ⟨h, J G q, hnot, fun B _ _ hu => ⟨(H0Equiv G B).trans (MatrixKernelEquivAnnihilator G B hE hu)⟩⟩

end Main

end TwoTermH0Annihilator

end

theorem solution
    {R : Type u} [CommRing R] (G : CoherentBaseChange.TwoTermComplex.{u, u} R)
    (𝔭 : PrimeSpectrum R) (h𝔭 : G.fibreH0 𝔭 ≤ 1) :
    ∃ (h : R) (J : Ideal R), h ∉ 𝔭.asIdeal ∧
      ∀ (B : Type u) [CommRing B] [Algebra R B], IsUnit (algebraMap R B h) →
        Nonempty (G.H0 B ≃ₗ[B] (J.map (algebraMap R B)).annihilator) :=
  TwoTermH0Annihilator.main G 𝔭 h𝔭
end S_CoherentBaseChange_TwoTermComplex_exists_nonempty_H0_linearEquiv_annihilator_of_fibreH0_le_one
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem CoherentBaseChange.TwoTermComplex.exists_nonempty_H0_linearEquiv_annihilator_of_fibreH0_le_one
    {R : Type u} [CommRing R] (G : CoherentBaseChange.TwoTermComplex.{u, u} R)
    (𝔭 : PrimeSpectrum R) (h𝔭 : G.fibreH0 𝔭 ≤ 1) :
    ∃ (h : R) (J : Ideal R), h ∉ 𝔭.asIdeal ∧
      ∀ (B : Type u) [CommRing B] [Algebra R B], IsUnit (algebraMap R B h) →
        Nonempty (G.H0 B ≃ₗ[B] (J.map (algebraMap R B)).annihilator) := by p2m_exact_reverting @_root_.FermatProofs.S_CoherentBaseChange_TwoTermComplex_exists_nonempty_H0_linearEquiv_annihilator_of_fibreH0_le_one.solution
end
section
namespace FermatProofs.S_CoherentBaseChange_TwoTermComplex_one_tmul_ne_zero_of_forall_nonempty_H0_linearEquiv

set_option autoImplicit false

universe u

open TensorProduct

noncomputable section

namespace TwoTermH0Unimodular

variable {R : Type u} [CommRing R]

section Naturality

variable {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]

theorem baseChange_rTensor (d : C0 →ₗ[R] C1) (φ : A →ₗ[R] B) (x : A ⊗[R] C0) :
    (d.baseChange B) (φ.rTensor C0 x) = φ.rTensor C1 (d.baseChange A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a c => simp [LinearMap.rTensor_tmul, LinearMap.baseChange_tmul]
  | add x y hx hy => simp [map_add, hx, hy]

theorem lid_baseChange_apply (d : C0 →ₗ[R] C1) (x : R ⊗[R] C0) :
    TensorProduct.lid R C1 (d.baseChange R x) = d (TensorProduct.lid R C0 x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => rw [LinearMap.baseChange_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, map_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end Naturality

section SqZero

variable (R) (M : Type u) [AddCommGroup M] [Module R M]

@[reducible] def opModule : Module Rᵐᵒᵖ M := Module.compHom M ((RingHom.id R).fromOpposite mul_comm)

attribute [local instance] opModule

theorem op_smul_eq (r : R) (m : M) : (MulOpposite.op r) • m = r • m := rfl

scoped instance isCentralScalar : IsCentralScalar R M := ⟨fun _ _ => rfl⟩

scoped instance isScalarTower_op : IsScalarTower R Rᵐᵒᵖ M :=
  ⟨fun r x m => by
    change (r * MulOpposite.unop x) • m = r • ((MulOpposite.unop x) • m)
    rw [mul_smul]⟩

scoped instance smulCommClass_op : SMulCommClass R Rᵐᵒᵖ M :=
  ⟨fun r x m => by
    change r • ((MulOpposite.unop x) • m) = (MulOpposite.unop x) • (r • m)
    rw [smul_comm]⟩

example : CommRing (TrivSqZeroExt R M) := inferInstance
example : Algebra R (TrivSqZeroExt R M) := inferInstance

theorem inr_mul_eq (m : M) (x : TrivSqZeroExt R M) :
    (TrivSqZeroExt.inr m : TrivSqZeroExt R M) * x = TrivSqZeroExt.inr (x.fst • m) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp
  · rw [TrivSqZeroExt.snd_mul]
    simp

end SqZero

section Main

variable (G : CoherentBaseChange.TwoTermComplex.{u, u} R)

variable (M : Type u) [AddCommGroup M] [Module R M]

attribute [local instance] opModule

theorem inr_smul_eq (m : M) (k : TrivSqZeroExt R M ⊗[R] G.C0) :
    (TrivSqZeroExt.inr m : TrivSqZeroExt R M) • k =
      (TrivSqZeroExt.inr m : TrivSqZeroExt R M) ⊗ₜ[R]
        TensorProduct.lid R G.C0 ((TrivSqZeroExt.fstHom R R M).toLinearMap.rTensor G.C0 k) := by
  induction k using TensorProduct.induction_on with
  | zero => simp
  | tmul x c =>
      rw [TensorProduct.smul_tmul', smul_eq_mul, inr_mul_eq, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply, TrivSqZeroExt.fstHom_apply, TensorProduct.lid_tmul,
        TrivSqZeroExt.inr_smul, TensorProduct.smul_tmul]
  | add x y hx hy => rw [smul_add, hx, hy, map_add, map_add, TensorProduct.tmul_add]

theorem inr_tmul_eq_zero (g₀ : G.C0) (h : ∀ m : M, (m ⊗ₜ[R] g₀ : M ⊗[R] G.C0) = 0) (m : M) (r : R) :
    ((TrivSqZeroExt.inr m : TrivSqZeroExt R M) ⊗ₜ[R] (r • g₀) : TrivSqZeroExt R M ⊗[R] G.C0) = 0 := by
  have h1 : ((TrivSqZeroExt.inrHom R M).rTensor G.C0) ((r • m) ⊗ₜ[R] g₀) =
      (TrivSqZeroExt.inr m : TrivSqZeroExt R M) ⊗ₜ[R] (r • g₀) := by
    rw [LinearMap.rTensor_tmul]
    change (TrivSqZeroExt.inr (r • m) : TrivSqZeroExt R M) ⊗ₜ[R] g₀ = _
    rw [TrivSqZeroExt.inr_smul, TensorProduct.smul_tmul]
  rw [← h1, h (r • m), map_zero]

theorem subsingleton_of_forall_tmul_eq_zero (g₀ : G.C0)
    (hker : ∀ x : G.C0, G.d x = 0 → ∃ r : R, x = r • g₀)
    (ψ : G.H0 (TrivSqZeroExt R M) ≃ₗ[TrivSqZeroExt R M] TrivSqZeroExt R M)
    (h : ∀ m : M, (m ⊗ₜ[R] g₀ : M ⊗[R] G.C0) = 0) : Subsingleton M := by

  have hkill : ∀ (m : M) (k : G.H0 (TrivSqZeroExt R M)),
      (TrivSqZeroExt.inr m : TrivSqZeroExt R M) • (k : TrivSqZeroExt R M ⊗[R] G.C0) = 0 := by
    intro m k
    set x := TensorProduct.lid R G.C0 ((TrivSqZeroExt.fstHom R R M).toLinearMap.rTensor G.C0 k) with hx
    have hdx : G.d x = 0 := by
      rw [hx, ← lid_baseChange_apply, baseChange_rTensor, LinearMap.mem_ker.mp k.2, map_zero, map_zero]
    obtain ⟨r, hr⟩ := hker x hdx
    rw [inr_smul_eq, ← hx, hr]
    exact inr_tmul_eq_zero G M g₀ h m r
  refine ⟨fun a b => ?_⟩

  have h1 : (TrivSqZeroExt.inr (a - b) : TrivSqZeroExt R M) = 0 := by
    have h2 : (TrivSqZeroExt.inr (a - b) : TrivSqZeroExt R M) • ψ.symm 1 = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_zero]
      exact hkill (a - b) (ψ.symm 1)
    have h3 := congrArg ψ h2
    rw [map_smul, LinearEquiv.apply_symm_apply, map_zero, smul_eq_mul, mul_one] at h3
    exact h3
  have h4 := congrArg TrivSqZeroExt.snd h1
  simp only [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at h4
  exact sub_eq_zero.mp h4

theorem main (g₀ : G.C0)
    (hker : ∀ x : G.C0, G.d x = 0 → ∃ r : R, x = r • g₀)
    (hH0 : ∀ (C : Type u) [CommRing C] [Algebra R C], Nonempty (G.H0 C ≃ₗ[C] C))
    (C : Type u) [CommRing C] [Algebra R C] [Nontrivial C] :
    ((1 : C) ⊗ₜ[R] g₀ : C ⊗[R] G.C0) ≠ 0 := by
  intro h0
  have hall : ∀ m : C, (m ⊗ₜ[R] g₀ : C ⊗[R] G.C0) = 0 := fun m => by
    have : (m ⊗ₜ[R] g₀ : C ⊗[R] G.C0) = m • ((1 : C) ⊗ₜ[R] g₀) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, h0, smul_zero]
  obtain ⟨ψ⟩ := hH0 (TrivSqZeroExt R C)
  haveI := subsingleton_of_forall_tmul_eq_zero G C g₀ hker ψ hall
  exact false_of_nontrivial_of_subsingleton C

end Main

end TwoTermH0Unimodular
p2m_reactivate "FermatProofs.S_CoherentBaseChange_TwoTermComplex_one_tmul_ne_zero_of_forall_nonempty_H0_linearEquiv.TwoTermH0Unimodular"

end
p2m_reactivate "FermatProofs.S_CoherentBaseChange_TwoTermComplex_one_tmul_ne_zero_of_forall_nonempty_H0_linearEquiv.TwoTermH0Unimodular"

theorem solution
    {R : Type u} [CommRing R] (G : CoherentBaseChange.TwoTermComplex.{u, u} R) (g₀ : G.C0)
    (hker : ∀ x : G.C0, G.d x = 0 → ∃ r : R, x = r • g₀)
    (hH0 : ∀ (C : Type u) [CommRing C] [Algebra R C], Nonempty (G.H0 C ≃ₗ[C] C))
    (C : Type u) [CommRing C] [Algebra R C] [Nontrivial C] :
    ((1 : C) ⊗ₜ[R] g₀ : C ⊗[R] G.C0) ≠ 0 :=
  TwoTermH0Unimodular.main G g₀ hker hH0 C
end S_CoherentBaseChange_TwoTermComplex_one_tmul_ne_zero_of_forall_nonempty_H0_linearEquiv
end FermatProofs
end
section

set_option autoImplicit false

universe u

open TensorProduct

theorem CoherentBaseChange.TwoTermComplex.one_tmul_ne_zero_of_forall_nonempty_H0_linearEquiv
    {R : Type u} [CommRing R] (G : CoherentBaseChange.TwoTermComplex.{u, u} R) (g₀ : G.C0)
    (hker : ∀ x : G.C0, G.d x = 0 → ∃ r : R, x = r • g₀)
    (hH0 : ∀ (C : Type u) [CommRing C] [Algebra R C], Nonempty (G.H0 C ≃ₗ[C] C))
    (C : Type u) [CommRing C] [Algebra R C] [Nontrivial C] :
    ((1 : C) ⊗ₜ[R] g₀ : C ⊗[R] G.C0) ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.S_CoherentBaseChange_TwoTermComplex_one_tmul_ne_zero_of_forall_nonempty_H0_linearEquiv.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_nonempty_pullback_preimage_basicOpen_iso_unit_of_forall_sections_linearEquiv
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
attribute [-simp] DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

namespace SeesawLocalTriviality

section UnitFrame

variable {Y : Scheme.{u}}

lemma app_map {N N' : Y.Modules} (φ : N ⟶ N') {W W' : Y.Opens} (i : W' ⟶ W) (n : Γ(N, W)) :
    φ.app W' (N.presheaf.map i.op n) = N'.presheaf.map i.op (φ.app W n) := by
  have h := φ.mapPresheaf.naturality i.op
  exact ConcreteCategory.congr_hom h n

lemma inv_app_hom_app {N N' : Y.Modules} (e : N ≅ N') (W : Y.Opens) (n : Γ(N, W)) :
    e.inv.app W (e.hom.app W n) = n := by
  change (e.hom.app W ≫ e.inv.app W) n = n
  rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl

lemma hom_app_inv_app {N N' : Y.Modules} (e : N ≅ N') (W : Y.Opens) (n : Γ(N', W)) :
    e.hom.app W (e.inv.app W n) = n := by
  change (e.inv.app W ≫ e.hom.app W) n = n
  rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl

theorem bijective_smul_map_of_iso_unit (P : Y.Modules) (e : P ≅ SheafOfModules.unit Y.ringCatSheaf)
    (hfield : ∀ t : Γ(Y, ⊤), t ≠ 0 → IsUnit t) (s : Γ(P, ⊤)) (hs : s ≠ 0) (V : Y.Opens) :
    Function.Bijective fun g : Γ(Y, V) => g • (P.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s : Γ(P, V)) := by

  set t : Γ(Y, ⊤) := (e.hom.app ⊤ s : Γ(SheafOfModules.unit Y.ringCatSheaf, ⊤)) with ht
  have ht0 : t ≠ 0 := by
    intro h0
    apply hs
    have := inv_app_hom_app e ⊤ s
    rw [← this, ← ht, h0]
    exact map_zero _
  obtain ⟨tu, htu⟩ := hfield t ht0

  set t' : Γ(Y, V) := Y.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t with ht'
  have ht'u : IsUnit t' := by rw [ht', ← htu]; exact RingHom.isUnit_map _ tu.isUnit

  have hfac : (fun g : Γ(Y, V) => g • (P.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s : Γ(P, V))) =
      (fun x : Γ(SheafOfModules.unit Y.ringCatSheaf, V) => e.inv.app V x) ∘ (fun g : Γ(Y, V) => g * t') := by
    funext g
    have h2 : e.inv.app V (show Γ(SheafOfModules.unit Y.ringCatSheaf, V) from t') =
        P.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s := by
      rw [ht', ht]
      change e.inv.app V ((show Y.Modules from SheafOfModules.unit Y.ringCatSheaf).presheaf.map
        (homOfLE (le_top : V ≤ ⊤)).op (e.hom.app ⊤ s)) = _
      rw [← app_map e.hom, inv_app_hom_app]
    have h3 := Scheme.Modules.Hom.app_smul e.inv g (show Γ(SheafOfModules.unit Y.ringCatSheaf, V) from t')
    rw [h2] at h3
    exact h3.symm
  rw [hfac]
  refine Function.Bijective.comp ?_ ?_
  · exact ConcreteCategory.bijective_of_isIso (e.inv.app V)
  · exact (Units.mulRight ht'u.unit).bijective

end UnitFrame

section Main

theorem main
    {R : Type u} [CommRing R] [IsNoetherianRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R))
    [IsProper f] [Flat f] (P : Y.Modules) (hP : Scheme.Modules.IsInvertible P)
    (hsec0 : letI := moduleSectionsOfHom f P ⊤
      Nonempty (Γ(P, ⊤) ≃ₗ[R] R))
    (hsec : ∀ (C : Type u) [CommRing C] [Algebra R C],
      letI := moduleSectionsOfHom (Limits.pullback.snd f (specMap R C))
        ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R C))).obj P) ⊤
      Nonempty (Γ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R C))).obj P, ⊤) ≃ₗ[C] C))
    (𝔭 : PrimeSpectrum R)
    (hO : ∀ t : Γ(Limits.pullback f (specMap R 𝔭.asIdeal.ResidueField), ⊤), t ≠ 0 → IsUnit t)
    (htriv : Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.fst f (specMap R 𝔭.asIdeal.ResidueField))).obj P ≅
      SheafOfModules.unit (Limits.pullback f (specMap R 𝔭.asIdeal.ResidueField)).ringCatSheaf)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ (PrimeSpectrum.basicOpen g)).ι).obj P ≅
        SheafOfModules.unit (↑(f ⁻¹ᵁ (PrimeSpectrum.basicOpen g)) : Scheme.{u}).ringCatSheaf) := by
  set K := 𝔭.asIdeal.ResidueField
  letI instP := moduleSectionsOfHom f P ⊤

  obtain ⟨G, ε₀, ε, hcompat⟩ :=
    Scheme.Modules.exists_twoTermComplex_sectionsEquiv_forall_baseChange f P hP.1

  have hH0 : ∀ (C : Type u) [CommRing C] [Algebra R C], Nonempty (G.H0 C ≃ₗ[C] C) := by
    intro C _ _
    obtain ⟨e⟩ := hsec C
    exact ⟨(ε C).symm.trans e⟩

  obtain ⟨e0⟩ := hsec0
  set σ : Γ(P, ⊤) := e0.symm 1 with hσ
  set g₀ : G.C0 := (ε₀ σ : G.C0) with hg₀
  have hker : ∀ x : G.C0, G.d x = 0 → ∃ r : R, x = r • g₀ := by
    intro x hx
    set m : Γ(P, ⊤) := ε₀.symm ⟨x, hx⟩ with hm
    have hmσ : m = e0 m • σ := by
      apply e0.injective
      rw [map_smul, hσ, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    refine ⟨e0 m, ?_⟩
    have h1 : (⟨x, hx⟩ : LinearMap.ker G.d) = ε₀ m := by rw [hm, LinearEquiv.apply_symm_apply]
    have h2 := congrArg Subtype.val h1
    rw [hmσ, map_smul] at h2
    exact h2

  have hne : ((1 : K) ⊗ₜ[R] g₀ : K ⊗[R] G.C0) ≠ 0 :=
    CoherentBaseChange.TwoTermComplex.one_tmul_ne_zero_of_forall_nonempty_H0_linearEquiv G g₀ hker hH0 K
  let p₁ := Limits.pullback.fst f (specMap R K)
  let PK : (Limits.pullback f (specMap R K)).Modules := (Scheme.Modules.pullback p₁).obj P
  set s : Γ(PK, ⊤) := ((Scheme.Modules.pullbackPushforwardAdjunction p₁).unit.app P).app ⊤ σ with hs
  have hs0 : s ≠ 0 := by
    intro h0
    apply hne
    have h1 := hcompat K σ
    have h2 : (ε K) s = 0 := by rw [h0, map_zero]
    change (ε K) s = _ at h1
    rw [h2] at h1
    have h3 := congrArg (fun z => ((z : G.H0 K) : K ⊗[R] G.C0)) h1
    simp only [Submodule.coe_zero, CoherentBaseChange.TwoTermComplex.kerBaseChangeHom_apply_coe,
      LinearMap.baseChange_tmul, Submodule.subtype_apply] at h3
    rw [hg₀]; exact h3.symm

  obtain ⟨eK⟩ := htriv
  have hframe : ∀ V' : (Limits.pullback f (specMap R K)).Opens,
      Function.Bijective fun g : Γ(Limits.pullback f (specMap R K), V') =>
        g • (PK.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s : Γ(PK, V')) :=
    bijective_smul_map_of_iso_unit PK eK hO s hs0

  obtain ⟨g, hg𝔭, hgen⟩ := Scheme.Modules.exists_basicOpen_forall_exists_frame_of_frame_pullback f P hP
    (fun _ : PUnit.{u + 1} => σ) K 𝔭 (Ideal.ker_algebraMap_residueField _)
    (fun z => ⟨PUnit.unit, ⊤, trivial, fun V' _ => hframe V'⟩)
  refine ⟨g, hg𝔭, ?_⟩

  set W : Y.Opens := f ⁻¹ᵁ (PrimeSpectrum.basicOpen g)
  have hW : Scheme.Modules.IsFrameOn σ W := by
    intro W' hW'U hW'W
    have := Scheme.Modules.bijective_smul_of_forall_exists_bijective_smul P σ W' (fun x hx => by
      obtain ⟨_, U, hxU, hU⟩ := hgen x (hW'W hx)
      exact ⟨U, hxU, hU⟩)
    convert this using 2
  exact Scheme.Modules.IsFrameOn.nonempty_pullback_iso_unit hW W le_top le_rfl

end Main

end SeesawLocalTriviality

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.TwoAffineOpenCover in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R))
    [IsProper f] [Flat f] (P : Y.Modules) (hP : Scheme.Modules.IsInvertible P)
    (hsec0 : letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f P ⊤
      Nonempty (Γ(P, ⊤) ≃ₗ[R] R))
    (hsec : ∀ (C : Type u) [CommRing C] [Algebra R C],
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom (Limits.pullback.snd f (specMap R C))
        ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R C))).obj P) ⊤
      Nonempty (Γ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R C))).obj P, ⊤) ≃ₗ[C] C))
    (𝔭 : PrimeSpectrum R)
    (hO : ∀ t : Γ(Limits.pullback f (specMap R 𝔭.asIdeal.ResidueField), ⊤), t ≠ 0 → IsUnit t)
    (htriv : Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.fst f (specMap R 𝔭.asIdeal.ResidueField))).obj P ≅
      SheafOfModules.unit (Limits.pullback f (specMap R 𝔭.asIdeal.ResidueField)).ringCatSheaf)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ (PrimeSpectrum.basicOpen g)).ι).obj P ≅
        SheafOfModules.unit (↑(f ⁻¹ᵁ (PrimeSpectrum.basicOpen g)) : Scheme.{u}).ringCatSheaf) :=
  SeesawLocalTriviality.main f P hP hsec0 hsec 𝔭 hO htriv
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_nonempty_pullback_preimage_basicOpen_iso_unit_of_forall_sections_linearEquiv
end FermatProofs
end
section
attribute [-instance] PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-instance] DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U
attribute [-simp] AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec
attribute [-simp] ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_nonempty_pullback_preimage_basicOpen_iso_unit_of_forall_sections_linearEquiv
    {R : Type u} [CommRing R] [IsNoetherianRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R))
    [IsProper f] [Flat f] (P : Y.Modules) (hP : Scheme.Modules.IsInvertible P)
    (hsec0 : letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f P ⊤
      Nonempty (Γ(P, ⊤) ≃ₗ[R] R))
    (hsec : ∀ (C : Type u) [CommRing C] [Algebra R C],
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom (Limits.pullback.snd f (specMap R C))
        ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R C))).obj P) ⊤
      Nonempty (Γ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R C))).obj P, ⊤) ≃ₗ[C] C))
    (𝔭 : PrimeSpectrum R)
    (hO : ∀ t : Γ(Limits.pullback f (specMap R 𝔭.asIdeal.ResidueField), ⊤), t ≠ 0 → IsUnit t)
    (htriv : Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.fst f (specMap R 𝔭.asIdeal.ResidueField))).obj P ≅
      SheafOfModules.unit (Limits.pullback f (specMap R 𝔭.asIdeal.ResidueField)).ringCatSheaf)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ (PrimeSpectrum.basicOpen g)).ι).obj P ≅
        SheafOfModules.unit (↑(f ⁻¹ᵁ (PrimeSpectrum.basicOpen g)) : Scheme.{u}).ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_nonempty_pullback_preimage_basicOpen_iso_unit_of_forall_sections_linearEquiv.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_ideal_forall_locallyIsoOver_unit_iff_map_eq_bot
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
attribute [-simp] DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

namespace SeesawLocalRepresentability

section Notation

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A))

abbrev XB (B : Type u) [CommRing B] [Algebra A B] : Scheme.{u} := Limits.pullback c (specMap A B)

abbrev fB (B : Type u) [CommRing B] [Algebra A B] : XB c B ⟶ X := Limits.pullback.fst c (specMap A B)

abbrev sB (B : Type u) [CommRing B] [Algebra A B] : XB c B ⟶ Spec (.of B) := Limits.pullback.snd c (specMap A B)

abbrev NB (N : X.Modules) (B : Type u) [CommRing B] [Algebra A B] : (XB c B).Modules :=
  (Scheme.Modules.pullback (fB c B)).obj N

end Notation

section ModuleLemmas

variable {Y : Scheme.{u}}

lemma app_map {N N' : Y.Modules} (φ : N ⟶ N') {W W' : Y.Opens} (i : W' ⟶ W) (n : Γ(N, W)) :
    φ.app W' (N.presheaf.map i.op n) = N'.presheaf.map i.op (φ.app W n) := by
  have h := φ.mapPresheaf.naturality i.op
  exact ConcreteCategory.congr_hom h n

lemma inv_app_hom_app {N N' : Y.Modules} (e : N ≅ N') (W : Y.Opens) (n : Γ(N, W)) :
    e.inv.app W (e.hom.app W n) = n := by
  change (e.hom.app W ≫ e.inv.app W) n = n
  rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl

lemma hom_app_inv_app {N N' : Y.Modules} (e : N ≅ N') (W : Y.Opens) (n : Γ(N', W)) :
    e.hom.app W (e.inv.app W n) = n := by
  change (e.inv.app W ≫ e.hom.app W) n = n
  rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl

variable {R : Type u} [CommRing R] (π : Y ⟶ Spec (.of R))

def sectionsEquivOfIso {M N : Y.Modules} (e : M ≅ N) :
    letI := moduleSectionsOfHom π M ⊤
    letI := moduleSectionsOfHom π N ⊤
    Γ(M, ⊤) ≃ₗ[R] Γ(N, ⊤) :=
  letI := algebraOfHom π ⊤
  letI := moduleSectionsOfHom π M ⊤
  letI := moduleSectionsOfHom π N ⊤
  { toFun := fun x => e.hom.app ⊤ x
    invFun := fun y => e.inv.app ⊤ y
    map_add' := fun x y => map_add _ x y
    map_smul' := fun r x => by
      show e.hom.app ⊤ ((algebraMap R Γ(Y, ⊤) r) • x) = (algebraMap R Γ(Y, ⊤) r) • e.hom.app ⊤ x
      exact Scheme.Modules.Hom.app_smul _ _ _
    left_inv := fun x => inv_app_hom_app e ⊤ x
    right_inv := fun y => hom_app_inv_app e ⊤ y }

variable (Y) in

def unitSectionsEquiv :
    letI := moduleSectionsOfHom π (SheafOfModules.unit Y.ringCatSheaf) ⊤
    letI := algebraOfHom π ⊤
    Γ(SheafOfModules.unit Y.ringCatSheaf, ⊤) ≃ₗ[R] Γ(Y, ⊤) :=
  letI := moduleSectionsOfHom π (SheafOfModules.unit Y.ringCatSheaf) ⊤
  letI := algebraOfHom π ⊤
  { toFun := fun x => (x : Γ(Y, ⊤))
    invFun := fun y => (y : Γ(SheafOfModules.unit Y.ringCatSheaf, ⊤))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem algebraMap_top_eq (r : R) :
    letI := algebraOfHom π ⊤
    algebraMap R Γ(Y, ⊤) r = π.appTop ((Scheme.ΓSpecIso (.of R)).inv r) := by
  change (π.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of R)).inv r) = _
  rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
  change (Y.presheaf.map (homOfLE (le_top : (⊤ : Y.Opens) ≤ π ⁻¹ᵁ ⊤)).op) (π.app ⊤ _) = _
  have : (homOfLE (le_top : (⊤ : Y.Opens) ≤ π ⁻¹ᵁ ⊤)) = 𝟙 _ := Subsingleton.elim _ _
  rw [this, op_id, Y.presheaf.map_id]
  rfl

def functionsEquivOfBijective (h : Function.Bijective π.appTop) :
    letI := algebraOfHom π ⊤
    Γ(Y, ⊤) ≃ₗ[R] R :=
  letI := algebraOfHom π ⊤
  (LinearEquiv.ofBijective (Algebra.linearMap R Γ(Y, ⊤)) (by
    have : (Algebra.linearMap R Γ(Y, ⊤) : R → Γ(Y, ⊤)) = π.appTop ∘ (Scheme.ΓSpecIso (.of R)).inv := by
      funext r; exact algebraMap_top_eq π r
    rw [this]
    exact h.comp (ConcreteCategory.bijective_of_isIso _))).symm

theorem isIso_unit_of_isIso {Y' : Scheme.{u}} (e : Y' ≅ Y) :
    IsIso (Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit := by
  let E : Y.Modules ≌ Y'.Modules := CategoryTheory.Equivalence.mk (Scheme.Modules.pullback e.hom) (Scheme.Modules.pullback e.inv)
    ((Scheme.Modules.pullbackId Y).symm ≪≫ Scheme.Modules.pullbackCongr e.inv_hom_id.symm ≪≫
        (Scheme.Modules.pullbackComp e.inv e.hom).symm)
    (Scheme.Modules.pullbackComp e.hom e.inv ≪≫ Scheme.Modules.pullbackCongr e.hom_inv_id ≪≫
        Scheme.Modules.pullbackId Y')
  haveI : (Scheme.Modules.pullback e.hom).IsEquivalence := E.isEquivalence_functor
  exact (Scheme.Modules.pullbackPushforwardAdjunction e.hom).unit_isIso_of_L_fully_faithful

def isoUnitOfPullbackIsoUnit {Y' : Scheme.{u}} (θ : Y' ≅ Y) (M : Y.Modules)
    (e : (Scheme.Modules.pullback θ.hom).obj M ≅ SheafOfModules.unit Y'.ringCatSheaf) :
    M ≅ SheafOfModules.unit Y.ringCatSheaf :=
  ((Scheme.Modules.pullbackId Y).symm ≪≫ Scheme.Modules.pullbackCongr θ.inv_hom_id.symm ≪≫
      (Scheme.Modules.pullbackComp θ.inv θ.hom).symm).app M ≪≫
    (Scheme.Modules.pullback θ.inv).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso θ.inv

def isoUnitOfFac {Y' Y'' : Scheme.{u}} (l : Y'' ⟶ Y') (ι : Y' ⟶ Y) (g : Y'' ⟶ Y) (h : l ≫ ι = g)
    (M : Y.Modules) (e : (Scheme.Modules.pullback ι).obj M ≅ SheafOfModules.unit Y'.ringCatSheaf) :
    (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit Y''.ringCatSheaf :=
  (Scheme.Modules.pullbackCongr h.symm).app M ≪≫ ((Scheme.Modules.pullbackComp l ι).app M).symm ≪≫
    (Scheme.Modules.pullback l).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso l

end ModuleLemmas

section Tower

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A))
variable (B C : Type u) [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

theorem specMap_comp : specMap B C ≫ specMap A B = specMap A C := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq A B C]

abbrev XBC : Scheme.{u} := Limits.pullback (sB c B) (specMap B C)

def θ : XBC c B C ≅ XB c C :=
  pullbackLeftPullbackSndIso c (specMap A B) (specMap B C) ≪≫ pullback.congrHom rfl (specMap_comp B C)

@[reassoc]
theorem θ_hom_fst : (θ c B C).hom ≫ fB c C = Limits.pullback.fst _ _ ≫ fB c B := by
  change ((pullbackLeftPullbackSndIso c (specMap A B) (specMap B C)).hom ≫
    (pullback.congrHom rfl (specMap_comp B C)).hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id,
    pullbackLeftPullbackSndIso_hom_fst]

@[reassoc]
theorem θ_hom_snd : (θ c B C).hom ≫ sB c C = Limits.pullback.snd _ _ := by
  change ((pullbackLeftPullbackSndIso c (specMap A B) (specMap B C)).hom ≫
    (pullback.congrHom rfl (specMap_comp B C)).hom) ≫ pullback.snd _ _ = _
  rw [Category.assoc, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id,
    pullbackLeftPullbackSndIso_hom_snd]

theorem snd_eq : Limits.pullback.snd (sB c B) (specMap B C) = (θ c B C).hom ≫ sB c C := (θ_hom_snd c B C).symm

def μ (N : X.Modules) :
    (Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B) ≅
      (Scheme.Modules.pullback (θ c B C).hom).obj (NB c N C) :=
  (Scheme.Modules.pullbackComp _ _).app N ≪≫ (Scheme.Modules.pullbackCongr (θ_hom_fst c B C).symm).app N ≪≫
    ((Scheme.Modules.pullbackComp _ _).app N).symm

theorem algebraMap_XBC_eq (r : C) :
    letI := algebraOfHom (Limits.pullback.snd (sB c B) (specMap B C)) ⊤
    letI := algebraOfHom (sB c C) ⊤
    algebraMap C Γ(XBC c B C, ⊤) r = (θ c B C).hom.appTop (algebraMap C Γ(XB c C, ⊤) r) := by
  rw [algebraMap_top_eq, algebraMap_top_eq, snd_eq, Scheme.Hom.comp_appTop]
  rfl

def unitTop (M : (XB c C).Modules) (m : Γ(M, (⊤ : Scheme.Opens _))) : Γ((Scheme.Modules.pullback (θ c B C).hom).obj M, (⊤ : Scheme.Opens _)) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (θ c B C).hom).unit.app M).app ⊤ m

theorem unitTop_add (M : (XB c C).Modules) (m m' : Γ(M, (⊤ : Scheme.Opens _))) :
    unitTop c B C M (m + m') = unitTop c B C M m + unitTop c B C M m' := map_add _ _ _

theorem unitTop_smul (M : (XB c C).Modules) (a : Γ(XB c C, (⊤ : Scheme.Opens _))) (m : Γ(M, (⊤ : Scheme.Opens _))) :
    unitTop c B C M (a • m) = (θ c B C).hom.appTop a • unitTop c B C M m :=
  Scheme.Modules.Hom.app_smul _ a m

theorem bijective_unitTop (M : (XB c C).Modules) : Function.Bijective (unitTop c B C M) := by
  haveI := isIso_unit_of_isIso (θ c B C)
  haveI : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction (θ c B C).hom).unit.app M) := inferInstance
  exact ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.pullbackPushforwardAdjunction (θ c B C).hom).unit.app M).app ⊤)

def transfer (N : X.Modules) (m : Γ(NB c N C, (⊤ : Scheme.Opens _))) :
    Γ((Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B), (⊤ : Scheme.Opens _)) :=
  (μ c B C N).inv.app ⊤ (unitTop c B C (NB c N C) m)

theorem transfer_add (N : X.Modules) (m m' : Γ(NB c N C, (⊤ : Scheme.Opens _))) :
    transfer c B C N (m + m') = transfer c B C N m + transfer c B C N m' := by
  rw [transfer, unitTop_add, map_add]; rfl

theorem transfer_smul (N : X.Modules) (r : C) (m : Γ(NB c N C, (⊤ : Scheme.Opens _))) :
    letI := moduleSectionsOfHom (sB c C) (NB c N C) ⊤
    letI := moduleSectionsOfHom (Limits.pullback.snd (sB c B) (specMap B C))
      ((Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B)) ⊤
    transfer c B C N (r • m) = r • transfer c B C N m := by
  letI := algebraOfHom (Limits.pullback.snd (sB c B) (specMap B C)) ⊤
  letI := algebraOfHom (sB c C) ⊤
  change transfer c B C N ((algebraMap C Γ(XB c C, (⊤ : Scheme.Opens _)) r) • m) =
    (algebraMap C Γ(XBC c B C, (⊤ : Scheme.Opens _)) r) • transfer c B C N m
  rw [transfer, unitTop_smul, Scheme.Modules.Hom.app_smul, algebraMap_XBC_eq]
  rfl

theorem bijective_transfer (N : X.Modules) : Function.Bijective (transfer c B C N) :=
  (ConcreteCategory.bijective_of_isIso ((μ c B C N).inv.app ⊤)).comp (bijective_unitTop c B C (NB c N C))

def secTransfer (N : X.Modules) :
    letI := moduleSectionsOfHom (sB c C) (NB c N C) ⊤
    letI := moduleSectionsOfHom (Limits.pullback.snd (sB c B) (specMap B C))
      ((Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B)) ⊤
    Γ(NB c N C, (⊤ : Scheme.Opens _)) ≃ₗ[C]
      Γ((Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B), (⊤ : Scheme.Opens _)) :=
  letI := moduleSectionsOfHom (sB c C) (NB c N C) ⊤
  letI := moduleSectionsOfHom (Limits.pullback.snd (sB c B) (specMap B C))
    ((Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B)) ⊤
  LinearEquiv.ofBijective
    { toFun := transfer c B C N
      map_add' := transfer_add c B C N
      map_smul' := transfer_smul c B C N }
    (bijective_transfer c B C N)

def isoUnitOfIsoUnit (N : X.Modules)
    (e : (Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B) ≅
      SheafOfModules.unit (XBC c B C).ringCatSheaf) :
    NB c N C ≅ SheafOfModules.unit (XB c C).ringCatSheaf :=
  isoUnitOfPullbackIsoUnit (θ c B C) (NB c N C) ((μ c B C N).symm ≪≫ e)

def isoUnitOfIsoUnit' (N : X.Modules) (e : NB c N C ≅ SheafOfModules.unit (XB c C).ringCatSheaf) :
    (Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B) ≅
      SheafOfModules.unit (XBC c B C).ringCatSheaf :=
  μ c B C N ≪≫ (Scheme.Modules.pullback (θ c B C).hom).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _

theorem forall_isUnit_globalSection_iterated_baseChange (h : ∀ t : Γ(XB c C, ⊤), t ≠ 0 → IsUnit t) :
    ∀ t : Γ(XBC c B C, ⊤), t ≠ 0 → IsUnit t := by
  intro t ht
  haveI : IsIso ((θ c B C).hom.app ⊤) := inferInstance
  have hbij : Function.Bijective ((θ c B C).hom.app ⊤) := ConcreteCategory.bijective_of_isIso _
  obtain ⟨t', rfl⟩ := hbij.2 t
  have ht' : t' ≠ 0 := by rintro rfl; exact ht (map_zero _)
  exact RingHom.isUnit_map _ (h t' ht')

end Tower

section Away

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A))
variable (B : Type u) [CommRing B] [Algebra A B] (g : B)

abbrev VB : (XB c B).Opens := sB c B ⁻¹ᵁ PrimeSpectrum.basicOpen g

theorem range_fst_away :
    Set.range (Limits.pullback.fst (sB c B) (specMap B (Localization.Away g))) = (VB c B g : Set (XB c B)) := by
  rw [Scheme.Pullback.range_fst]
  have : Set.range (specMap B (Localization.Away g)) = (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum B)) := by
    change Set.range (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away g)))).base = _
    rw [Spec.map_base]
    exact PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  rw [this]
  rfl

def ρ : XBC c B (Localization.Away g) ≅ (VB c B g : Scheme.{u}) :=
  IsOpenImmersion.isoOfRangeEq (Limits.pullback.fst (sB c B) (specMap B (Localization.Away g))) (VB c B g).ι
    ((range_fst_away c B g).trans (Scheme.Opens.range_ι _).symm)

theorem ρ_hom_ι : (ρ c B g).hom ≫ (VB c B g).ι = Limits.pullback.fst (sB c B) (specMap B (Localization.Away g)) :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

def isoUnitAway (N : X.Modules)
    (e : (Scheme.Modules.pullback (VB c B g).ι).obj (NB c N B) ≅ SheafOfModules.unit (VB c B g : Scheme.{u}).ringCatSheaf) :
    NB c N (Localization.Away g) ≅ SheafOfModules.unit (XB c (Localization.Away g)).ringCatSheaf :=
  isoUnitOfIsoUnit c B (Localization.Away g) N (isoUnitOfFac (ρ c B g).hom (VB c B g).ι _ (ρ_hom_ι c B g) _ e)

end Away

section Algebra

theorem ideal_eq_bot_of_annihilator_equiv {C : Type u} [CommRing C] (I : Ideal C)
    (e : I.annihilator ≃ₗ[C] C) : I = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun i hi => ?_
  have h1 : i • e.symm 1 = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_smul, Submodule.coe_zero]
    have := (Submodule.mem_annihilator.mp (e.symm 1).2) i hi
    rwa [smul_eq_mul, mul_comm] at this
  have h2 := congrArg e h1
  rw [map_smul, LinearEquiv.apply_symm_apply, map_zero, smul_eq_mul, mul_one] at h2
  exact h2

theorem eq_zero_of_forall_prime {B : Type u} [CommRing B] (b : B)
    (h : ∀ 𝔮 : PrimeSpectrum B, ∃ g : B, g ∉ 𝔮.asIdeal ∧ ∃ n : ℕ, g ^ n * b = 0) : b = 0 := by
  let I : Ideal B := Submodule.annihilator (Submodule.span B {b})
  by_contra hb
  have hI : I ≠ ⊤ := by
    intro hI
    have h1 : (1 : B) ∈ I := hI ▸ Submodule.mem_top
    have := Submodule.mem_annihilator_span_singleton b 1 |>.mp h1
    rw [one_smul] at this
    exact hb this
  obtain ⟨𝔪, h𝔪, hI𝔪⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨g, hg, n, hn⟩ := h ⟨𝔪, h𝔪.isPrime⟩
  apply hg
  have hgn : g ^ n ∈ 𝔪 := hI𝔪 ((Submodule.mem_annihilator_span_singleton b (g ^ n)).mpr hn)
  exact h𝔪.isPrime.mem_of_pow_mem n hgn

theorem map_eq_bot_iff {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (J : Ideal A) :
    J.map (algebraMap A B) = ⊥ ↔ ∀ j ∈ J, algebraMap A B j = 0 := by
  rw [Ideal.map, Ideal.span_eq_bot]
  simp

end Algebra

section Backward

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A)) (N : X.Modules)

theorem exists_away_iso_unit (B : Type u) [CommRing B] [Algebra A B]
    (hloc : Scheme.Modules.LocallyIsoOver (sB c B) (NB c N B) (SheafOfModules.unit (XB c B).ringCatSheaf))
    (𝔮 : PrimeSpectrum B) :
    ∃ g : B, g ∉ 𝔮.asIdeal ∧
      Nonempty (NB c N (Localization.Away g) ≅ SheafOfModules.unit (XB c (Localization.Away g)).ringCatSheaf) := by
  obtain ⟨U, h𝔮U, ⟨eU⟩⟩ := hloc 𝔮
  obtain ⟨_, ⟨g, rfl⟩, hg𝔮, hgU⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h𝔮U U.2
  refine ⟨g, hg𝔮, ⟨?_⟩⟩
  have hle : (PrimeSpectrum.basicOpen g : (Spec (CommRingCat.of B)).Opens) ≤ U := fun x hx => hgU hx
  exact isoUnitAway c B g N
    (Scheme.Modules.LocallyIsoOver.restrict (q := sB c B) hle eU ≪≫ Scheme.Modules.pullbackUnitIso _)

variable (hH0 : ∀ (B : Type u) [CommRing B] [Algebra A B], Function.Bijective (sB c B).appTop)
include hH0

def secEquivOfIsoUnit (C : Type u) [CommRing C] [Algebra A C]
    (e : NB c N C ≅ SheafOfModules.unit (XB c C).ringCatSheaf) :
    letI := moduleSectionsOfHom (sB c C) (NB c N C) ⊤
    Γ(NB c N C, ⊤) ≃ₗ[C] C :=
  letI := moduleSectionsOfHom (sB c C) (NB c N C) ⊤
  letI := moduleSectionsOfHom (sB c C) (SheafOfModules.unit (XB c C).ringCatSheaf) ⊤
  letI := algebraOfHom (sB c C) ⊤
  sectionsEquivOfIso (sB c C) e ≪≫ₗ unitSectionsEquiv (XB c C) (sB c C) ≪≫ₗ functionsEquivOfBijective (sB c C) (hH0 C)

variable (G : CoherentBaseChange.TwoTermComplex.{u, u} A)
variable (ε : ∀ (B : Type u) [CommRing B] [Algebra A B],
  letI := moduleSectionsOfHom (sB c B) (NB c N B) ⊤
  Γ(NB c N B, ⊤) ≃ₗ[B] G.H0 B)
include ε

section WithJ

variable (h₁ : A) (J : Ideal A)
variable (hA1 : ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h₁) →
  Nonempty (G.H0 B ≃ₗ[B] (J.map (algebraMap A B)).annihilator))
include hA1

theorem map_eq_bot_of_iso_unit (C : Type u) [CommRing C] [Algebra A C] (hu : IsUnit (algebraMap A C h₁))
    (e : NB c N C ≅ SheafOfModules.unit (XB c C).ringCatSheaf) : J.map (algebraMap A C) = ⊥ := by
  obtain ⟨e1⟩ := hA1 C hu
  letI := moduleSectionsOfHom (sB c C) (NB c N C) ⊤

  exact ideal_eq_bot_of_annihilator_equiv _ (e1.symm ≪≫ₗ (ε C).symm ≪≫ₗ secEquivOfIsoUnit c N hH0 C e)

theorem map_eq_bot_of_locallyIsoOver (B : Type u) [CommRing B] [Algebra A B] (hu : IsUnit (algebraMap A B h₁))
    (hloc : Scheme.Modules.LocallyIsoOver (sB c B) (NB c N B) (SheafOfModules.unit (XB c B).ringCatSheaf)) :
    J.map (algebraMap A B) = ⊥ := by
  rw [map_eq_bot_iff]
  intro j hj
  apply eq_zero_of_forall_prime
  intro 𝔮
  obtain ⟨g, hg𝔮, ⟨eC⟩⟩ := exists_away_iso_unit c N B hloc 𝔮
  refine ⟨g, hg𝔮, ?_⟩
  have huC : IsUnit (algebraMap A (Localization.Away g) h₁) := by
    rw [IsScalarTower.algebraMap_apply A B (Localization.Away g)]
    exact RingHom.isUnit_map _ hu
  have h1 := map_eq_bot_of_iso_unit c N hH0 G ε h₁ J hA1 (Localization.Away g) huC eC
  rw [map_eq_bot_iff] at h1
  have h2 := h1 j hj
  rw [IsScalarTower.algebraMap_apply A B (Localization.Away g), IsLocalization.map_eq_zero_iff (Submonoid.powers g)]
    at h2
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := h2
  exact ⟨n, hn⟩

end WithJ

theorem exists_forall_subsingleton_of_fibreH0_eq_zero (𝔭 : PrimeSpectrum A) (h0 : G.fibreH0 𝔭 = 0) :
    ∃ h : A, h ∉ 𝔭.asIdeal ∧ ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h) →
      Scheme.Modules.LocallyIsoOver (sB c B) (NB c N B) (SheafOfModules.unit (XB c B).ringCatSheaf) →
        Subsingleton B := by
  set κ := 𝔭.asIdeal.ResidueField
  obtain ⟨h', J', h'𝔭, hA1'⟩ :=
    CoherentBaseChange.TwoTermComplex.exists_nonempty_H0_linearEquiv_annihilator_of_fibreH0_le_one G 𝔭 (by omega)

  have hu' : IsUnit (algebraMap A κ h') := by
    rw [isUnit_iff_ne_zero, ne_eq, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
    exact h'𝔭
  obtain ⟨e1⟩ := hA1' κ hu'
  haveI : Subsingleton (G.H0 κ) := by
    have h1 : Module.finrank κ (G.H0 κ) = 0 := h0
    exact Module.finrank_zero_iff.mp h1 |> fun h => h
  have hJ' : ¬ (J'.map (algebraMap A κ) = ⊥) := by
    intro hbot
    have hone : (1 : κ) ∈ (J'.map (algebraMap A κ)).annihilator := by
      rw [hbot, Submodule.annihilator_bot]; exact Submodule.mem_top
    have h2 : (⟨1, hone⟩ : (J'.map (algebraMap A κ)).annihilator) = 0 :=
      e1.symm.injective (Subsingleton.elim _ _)
    exact one_ne_zero (congrArg Subtype.val h2)
  rw [map_eq_bot_iff] at hJ'
  push Not at hJ'
  obtain ⟨j, hjJ', hj0⟩ := hJ'
  have hj𝔭 : j ∉ 𝔭.asIdeal := by
    rwa [ne_eq, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField] at hj0
  refine ⟨h' * j, 𝔭.isPrime.mul_notMem h'𝔭 hj𝔭, fun B _ _ hu hloc => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hu

  have hzero : ∀ (C : Type u) [CommRing C] [Algebra A C], IsUnit (algebraMap A C h') → IsUnit (algebraMap A C j) →
      Subsingleton (G.H0 C) := by
    intro C _ _ huh huj
    obtain ⟨eC⟩ := hA1' C huh
    have htop : J'.map (algebraMap A C) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hjJ') huj
    haveI : Subsingleton (J'.map (algebraMap A C)).annihilator := by
      rw [htop]
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hx := (Submodule.mem_annihilator.mp x.2) 1 Submodule.mem_top
      have hy := (Submodule.mem_annihilator.mp y.2) 1 Submodule.mem_top
      rw [smul_eq_mul, mul_one] at hx hy
      rw [hx, hy]
    exact eC.toEquiv.subsingleton

  by_contra hB
  rw [not_subsingleton_iff_nontrivial] at hB
  obtain ⟨𝔮⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
  obtain ⟨g, hg𝔮, ⟨eC⟩⟩ := exists_away_iso_unit c N B hloc 𝔮
  set C := Localization.Away g
  letI := moduleSectionsOfHom (sB c C) (NB c N C) ⊤
  haveI : Subsingleton (G.H0 C) := hzero C
    (by rw [IsScalarTower.algebraMap_apply A B C]; exact RingHom.isUnit_map _ hu.1)
    (by rw [IsScalarTower.algebraMap_apply A B C]; exact RingHom.isUnit_map _ hu.2)
  haveI : Subsingleton C := ((ε C).symm ≪≫ₗ secEquivOfIsoUnit c N hH0 C eC).symm.toEquiv.subsingleton
  have h1 : (algebraMap B C 1) = 0 := Subsingleton.elim _ _
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers g)] at h1
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := h1
  rw [mul_one] at hn
  have hgn : g ^ n ∈ 𝔮.asIdeal := by
    have : (g ^ n : B) = 0 := hn
    rw [this]; exact 𝔮.asIdeal.zero_mem
  exact hg𝔮 (𝔮.isPrime.mem_of_pow_mem n hgn)

end Backward

section FieldChange

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A)) (N : X.Modules)

def mapAlg (K₁ K₂ : Type u) [CommRing K₁] [Algebra A K₁] [CommRing K₂] [Algebra A K₂] (φ : K₁ →ₐ[A] K₂) :
    XB c K₂ ⟶ XB c K₁ :=
  pullback.map c (specMap A K₂) c (specMap A K₁) (𝟙 X) (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp])
    (by
      rw [Category.comp_id]
      change _ = Spec.map _ ≫ Spec.map _
      have hφ : φ.toRingHom.comp (algebraMap A K₁) = algebraMap A K₂ := RingHom.ext φ.commutes
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ])

theorem mapAlg_fst (K₁ K₂ : Type u) [CommRing K₁] [Algebra A K₁] [CommRing K₂] [Algebra A K₂] (φ : K₁ →ₐ[A] K₂) :
    mapAlg c K₁ K₂ φ ≫ fB c K₁ = fB c K₂ := by
  rw [mapAlg, fB, pullback.lift_fst, Category.comp_id]

def isoUnitOfAlgHom (K₁ K₂ : Type u) [CommRing K₁] [Algebra A K₁] [CommRing K₂] [Algebra A K₂] (φ : K₁ →ₐ[A] K₂)
    (e : NB c N K₁ ≅ SheafOfModules.unit (XB c K₁).ringCatSheaf) :
    NB c N K₂ ≅ SheafOfModules.unit (XB c K₂).ringCatSheaf :=
  isoUnitOfFac (mapAlg c K₁ K₂ φ) (fB c K₁) (fB c K₂) (mapAlg_fst c K₁ K₂ φ) N e

end FieldChange

section CaseT

variable {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A))
  [IsProper c] [Flat c] (N : X.Modules) (hN : Scheme.Modules.IsInvertible N)
variable (hH0 : ∀ (B : Type u) [CommRing B] [Algebra A B], Function.Bijective (sB c B).appTop)
variable (G : CoherentBaseChange.TwoTermComplex.{u, u} A)
variable (ε : ∀ (B : Type u) [CommRing B] [Algebra A B],
  letI := moduleSectionsOfHom (sB c B) (NB c N B) ⊤
  Γ(NB c N B, ⊤) ≃ₗ[B] G.H0 B)
include hN hH0 ε

omit [IsNoetherianRing A] [IsProper c] [Flat c] hN ε in

theorem forall_isUnit (K : Type u) [Field K] [Algebra A K] : ∀ t : Γ(XB c K, ⊤), t ≠ 0 → IsUnit t := by
  letI := algebraOfHom (sB c K) ⊤
  intro t ht
  obtain ⟨x, rfl⟩ := (functionsEquivOfBijective (sB c K) (hH0 K)).symm.surjective t
  have hx : x ≠ 0 := by rintro rfl; exact ht (map_zero _)
  change IsUnit (algebraMap K Γ(XB c K, ⊤) x)
  exact RingHom.isUnit_map _ (isUnit_iff_ne_zero.mpr hx)

omit [IsNoetherianRing A] in

theorem nonempty_iso_unit_of_isUnit_algebraMap (h₁ : A) (J : Ideal A)
    (hA1 : ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h₁) →
      Nonempty (G.H0 B ≃ₗ[B] (J.map (algebraMap A B)).annihilator))
    (B₀ : Type u) [CommRing B₀] [IsNoetherianRing B₀] [Algebra A B₀]
    (hu₁B₀ : IsUnit (algebraMap A B₀ h₁)) (hJB₀ : J.map (algebraMap A B₀) = ⊥)
    (𝔭₀ : PrimeSpectrum B₀) (K₁ : Type u) [CommRing K₁] [Algebra A K₁]
    (φ : K₁ →ₐ[A] 𝔭₀.asIdeal.ResidueField)
    (eκ : NB c N K₁ ≅ SheafOfModules.unit (XB c K₁).ringCatSheaf) :
    ∃ g : B₀, g ∉ 𝔭₀.asIdeal ∧ ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra B₀ B] [IsScalarTower A B₀ B],
      IsUnit (algebraMap B₀ B g) → Nonempty (NB c N B ≅ SheafOfModules.unit (XB c B).ringCatSheaf) := by
  let Y := XB c B₀
  let f := sB c B₀
  let P : Y.Modules := NB c N B₀
  have hP : Scheme.Modules.IsInvertible P := hN.pullback _
  letI instP := moduleSectionsOfHom f P ⊤

  have annTop : ∀ (C : Type u) [CommRing C] [Algebra A C], J.map (algebraMap A C) = ⊥ →
      ((J.map (algebraMap A C)).annihilator ≃ₗ[C] C) := by
    intro C _ _ hC
    exact (LinearEquiv.ofEq _ _ (by rw [hC, Submodule.annihilator_bot])) ≪≫ₗ Submodule.topEquiv

  obtain ⟨e1B₀⟩ := hA1 B₀ hu₁B₀
  have hsec0 : Nonempty (Γ(P, ⊤) ≃ₗ[B₀] B₀) := ⟨(ε B₀) ≪≫ₗ e1B₀ ≪≫ₗ annTop B₀ hJB₀⟩

  have hsec : ∀ (C : Type u) [CommRing C] [Algebra B₀ C],
      letI := moduleSectionsOfHom (Limits.pullback.snd f (specMap B₀ C))
        ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap B₀ C))).obj P) ⊤
      Nonempty (Γ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap B₀ C))).obj P, ⊤) ≃ₗ[C] C) := by
    intro C _ _
    letI : Algebra A C := ((algebraMap B₀ C).comp (algebraMap A B₀)).toAlgebra
    haveI : IsScalarTower A B₀ C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := moduleSectionsOfHom (sB c C) (NB c N C) ⊤
    have huC : IsUnit (algebraMap A C h₁) := by
      rw [IsScalarTower.algebraMap_apply A B₀ C]; exact RingHom.isUnit_map _ hu₁B₀
    have hJC : J.map (algebraMap A C) = ⊥ := by
      rw [IsScalarTower.algebraMap_eq A B₀ C, ← Ideal.map_map, hJB₀, Ideal.map_bot]
    obtain ⟨e1C⟩ := hA1 C huC
    exact ⟨(secTransfer c B₀ C N).symm ≪≫ₗ (ε C) ≪≫ₗ e1C ≪≫ₗ annTop C hJC⟩

  have hO : ∀ t : Γ(Limits.pullback f (specMap B₀ 𝔭₀.asIdeal.ResidueField), ⊤), t ≠ 0 → IsUnit t :=
    forall_isUnit_globalSection_iterated_baseChange c B₀ _ (forall_isUnit c hH0 _)
  have htriv₀ : Nonempty ((Scheme.Modules.pullback
      (Limits.pullback.fst f (specMap B₀ 𝔭₀.asIdeal.ResidueField))).obj P ≅
        SheafOfModules.unit (Limits.pullback f (specMap B₀ 𝔭₀.asIdeal.ResidueField)).ringCatSheaf) :=
    ⟨isoUnitOfIsoUnit' c B₀ _ N (isoUnitOfAlgHom c N K₁ _ φ eκ)⟩
  obtain ⟨g, hg𝔭₀, ⟨eW⟩⟩ :=
    Scheme.Modules.IsInvertible.exists_nonempty_pullback_preimage_basicOpen_iso_unit_of_forall_sections_linearEquiv
      f P hP hsec0 hsec 𝔭₀ hO htriv₀
  refine ⟨g, hg𝔭₀, fun B _ _ _ _ hg => ⟨?_⟩⟩

  set W : Y.Opens := f ⁻¹ᵁ PrimeSpectrum.basicOpen g
  have hrange : Set.range (Limits.pullback.fst f (specMap B₀ B)) ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change f (Limits.pullback.fst f (specMap B₀ B) x) ∈ PrimeSpectrum.basicOpen g
    rw [← Scheme.Hom.comp_apply, Limits.pullback.condition, Scheme.Hom.comp_apply]
    change g ∉ ((specMap B₀ B) (Limits.pullback.snd f (specMap B₀ B) x)).asIdeal
    have : ((specMap B₀ B) (Limits.pullback.snd f (specMap B₀ B) x)).asIdeal =
        (Limits.pullback.snd f (specMap B₀ B) x).asIdeal.comap (algebraMap B₀ B) := by
      change ((Spec.map (CommRingCat.ofHom (algebraMap B₀ B))).base _).asIdeal = _
      rw [Spec.map_base]
      rfl
    rw [this, Ideal.mem_comap]
    exact fun hmem => (Limits.pullback.snd f (specMap B₀ B) x).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem hg)
  let l := IsOpenImmersion.lift W.ι (Limits.pullback.fst f (specMap B₀ B)) hrange
  have eBC : (Scheme.Modules.pullback (Limits.pullback.fst f (specMap B₀ B))).obj P ≅
      SheafOfModules.unit (Limits.pullback f (specMap B₀ B)).ringCatSheaf :=
    isoUnitOfFac l W.ι _ (IsOpenImmersion.lift_fac _ _ _) P eW
  exact isoUnitOfIsoUnit c B₀ B N eBC

theorem caseT (𝔭 : PrimeSpectrum A)
    (htriv : Nonempty (NB c N 𝔭.asIdeal.ResidueField ≅ SheafOfModules.unit (XB c 𝔭.asIdeal.ResidueField).ringCatSheaf)) :
    ∃ (h : A) (J : Ideal A), h ∉ 𝔭.asIdeal ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h) →
        (Scheme.Modules.LocallyIsoOver (sB c B) (NB c N B) (SheafOfModules.unit (XB c B).ringCatSheaf) ↔
          J.map (algebraMap A B) = ⊥) := by
  set κ := 𝔭.asIdeal.ResidueField with hκ
  obtain ⟨eκ⟩ := htriv
  letI instκ := moduleSectionsOfHom (sB c κ) (NB c N κ) ⊤

  have hH0κ : G.H0 κ ≃ₗ[κ] κ := (ε κ).symm ≪≫ₗ secEquivOfIsoUnit c N hH0 κ eκ
  have h1 : G.fibreH0 𝔭 ≤ 1 := by
    change Module.finrank κ (G.H0 κ) ≤ 1
    rw [hH0κ.finrank_eq, Module.finrank_self]

  obtain ⟨h₁, J, h₁𝔭, hA1⟩ :=
    CoherentBaseChange.TwoTermComplex.exists_nonempty_H0_linearEquiv_annihilator_of_fibreH0_le_one G 𝔭 h1
  have hu₁κ : IsUnit (algebraMap A κ h₁) := by
    rw [isUnit_iff_ne_zero, ne_eq, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]; exact h₁𝔭

  have hJκ : ∀ j ∈ J, algebraMap A κ j = 0 := by
    rw [← map_eq_bot_iff]
    obtain ⟨e1⟩ := hA1 κ hu₁κ
    exact ideal_eq_bot_of_annihilator_equiv _ (e1.symm ≪≫ₗ hH0κ)

  let B₀ : Type u := Localization.Away (Ideal.Quotient.mk J h₁)
  have hu₁B₀ : IsUnit (algebraMap A B₀ h₁) := by
    rw [IsScalarTower.algebraMap_apply A (A ⧸ J) B₀, Ideal.Quotient.algebraMap_eq]
    exact IsLocalization.Away.algebraMap_isUnit _
  have hJB₀ : J.map (algebraMap A B₀) = ⊥ := by
    rw [map_eq_bot_iff]
    intro j hj
    rw [IsScalarTower.algebraMap_apply A (A ⧸ J) B₀, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.mpr hj, map_zero]

  have hunit : IsUnit ((Ideal.Quotient.lift J (algebraMap A κ) hJκ) (Ideal.Quotient.mk J h₁)) := by
    rw [Ideal.Quotient.lift_mk]; exact hu₁κ
  let ψ : B₀ →+* κ := IsLocalization.Away.lift (Ideal.Quotient.mk J h₁) hunit
  have hψ : ∀ a : A, ψ (algebraMap A B₀ a) = algebraMap A κ a := by
    intro a
    rw [IsScalarTower.algebraMap_apply A (A ⧸ J) B₀, Ideal.Quotient.algebraMap_eq]
    change IsLocalization.Away.lift _ hunit _ = _
    rw [IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]
  let 𝔭₀ : PrimeSpectrum B₀ := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
  have hcomap : 𝔭.asIdeal = 𝔭₀.asIdeal.comap (Algebra.ofId A B₀).toRingHom := by
    change 𝔭.asIdeal = (RingHom.ker ψ).comap (algebraMap A B₀)
    rw [RingHom.comap_ker]
    have : ψ.comp (algebraMap A B₀) = algebraMap A κ := RingHom.ext hψ
    rw [this, Ideal.ker_algebraMap_residueField]
  haveI : 𝔭₀.asIdeal.IsPrime := 𝔭₀.isPrime
  let φ : κ →ₐ[A] 𝔭₀.asIdeal.ResidueField :=
    Ideal.ResidueField.mapₐ 𝔭.asIdeal 𝔭₀.asIdeal (Algebra.ofId A B₀) hcomap

  obtain ⟨g, hg𝔭₀, hg⟩ := nonempty_iso_unit_of_isUnit_algebraMap c N hN hH0 G ε h₁ J hA1 B₀ hu₁B₀ hJB₀ 𝔭₀ κ φ eκ

  obtain ⟨⟨x, s⟩, hgs⟩ := IsLocalization.surj (Submonoid.powers (Ideal.Quotient.mk J h₁)) g
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  have hgs' : g * algebraMap A B₀ h₁ ^ n = algebraMap A B₀ a := by
    rw [IsScalarTower.algebraMap_apply A (A ⧸ J) B₀, IsScalarTower.algebraMap_apply A (A ⧸ J) B₀,
      Ideal.Quotient.algebraMap_eq, ← map_pow, hn]
    exact hgs
  have ha𝔭 : a ∉ 𝔭.asIdeal := by
    intro ha
    apply hg𝔭₀
    change ψ g = 0
    have h2 := congrArg ψ hgs'
    rw [map_mul, map_pow, hψ, hψ] at h2
    have h3 : algebraMap A κ a = 0 := by
      rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]; exact ha
    rw [h3] at h2
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero n hu₁κ.ne_zero)
  refine ⟨h₁ * a, J, 𝔭.isPrime.mul_notMem h₁𝔭 ha𝔭, fun B _ _ hu => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hu
  refine ⟨map_eq_bot_of_locallyIsoOver c N hH0 G ε h₁ J hA1 B hu.1, fun hJB => ?_⟩

  rw [map_eq_bot_iff] at hJB
  have hunitB : IsUnit ((Ideal.Quotient.lift J (algebraMap A B) hJB) (Ideal.Quotient.mk J h₁)) := by
    rw [Ideal.Quotient.lift_mk]; exact hu.1
  let χ : B₀ →+* B := IsLocalization.Away.lift (Ideal.Quotient.mk J h₁) hunitB
  have hχ : ∀ a : A, χ (algebraMap A B₀ a) = algebraMap A B a := by
    intro a
    rw [IsScalarTower.algebraMap_apply A (A ⧸ J) B₀, Ideal.Quotient.algebraMap_eq]
    change IsLocalization.Away.lift _ hunitB _ = _
    rw [IsLocalization.Away.lift_eq, Ideal.Quotient.lift_mk]
  letI : Algebra B₀ B := χ.toAlgebra
  haveI : IsScalarTower A B₀ B := IsScalarTower.of_algebraMap_eq (fun a => (hχ a).symm)
  have hχg : IsUnit (algebraMap B₀ B g) := by
    have h2 := congrArg (algebraMap B₀ B) hgs'
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h2
    exact isUnit_of_mul_isUnit_left (h2 ▸ hu.2)
  obtain ⟨e⟩ := hg B hχg
  exact Scheme.Modules.LocallyIsoOver.of_iso _ e

end CaseT

section Main

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A)) (N InvariantUnderN : X.Modules)

theorem locallyIsoOver_inv
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf))
    (B : Type u) [CommRing B] [Algebra A B]
    (hloc : Scheme.Modules.LocallyIsoOver (sB c B) (NB c N B) (SheafOfModules.unit (XB c B).ringCatSheaf)) :
    Scheme.Modules.LocallyIsoOver (sB c B) (NB c InvariantUnderN B) (SheafOfModules.unit (XB c B).ringCatSheaf) := by
  intro τ
  obtain ⟨U, hτ, ⟨e⟩⟩ := hloc τ
  set V : (XB c B).Opens := sB c B ⁻¹ᵁ U
  have e1 : (Scheme.Modules.pullback (V.ι ≫ fB c B)).obj N ≅ SheafOfModules.unit (V : Scheme.{u}).ringCatSheaf :=
    ((Scheme.Modules.pullbackComp V.ι (fB c B)).app N).symm ≪≫ e ≪≫ Scheme.Modules.pullbackUnitIso _
  obtain ⟨e2⟩ := hinv V (V.ι ≫ fB c B) ⟨e1⟩
  exact ⟨U, hτ, ⟨(Scheme.Modules.pullbackComp V.ι (fB c B)).app InvariantUnderN ≪≫ e2 ≪≫
    (Scheme.Modules.pullbackUnitIso _).symm⟩⟩

theorem main [IsNoetherianRing A] [IsProper c] [Flat c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra A B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap A B)))).appTop)
    (hN : Scheme.Modules.IsInvertible N) (hInvariantUnderN : Scheme.Modules.IsInvertible InvariantUnderN)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      (∃ s : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N, ⊤), s ≠ 0) →
      (∃ t : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj InvariantUnderN, ⊤), t ≠ 0) →
        Nonempty ((Scheme.Modules.pullback
            (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N ≅
          SheafOfModules.unit (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A K)))).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf))
    (𝔭 : PrimeSpectrum A) :
    ∃ (h : A) (J : Ideal A), h ∉ 𝔭.asIdeal ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h) →
        (Scheme.Modules.LocallyIsoOver (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap A B))))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A B))))).obj N)
            (SheafOfModules.unit
              (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A B)))).ringCatSheaf) ↔
          Ideal.map (algebraMap A B) J = ⊥) := by
  set κ := 𝔭.asIdeal.ResidueField

  obtain ⟨G, -, ε, -⟩ := Scheme.Modules.exists_twoTermComplex_sectionsEquiv_forall_baseChange c N hN.1
  obtain ⟨G', -, ε', -⟩ := Scheme.Modules.exists_twoTermComplex_sectionsEquiv_forall_baseChange c InvariantUnderN hInvariantUnderN.1
  by_cases htriv : Nonempty (NB c N κ ≅ SheafOfModules.unit (XB c κ).ringCatSheaf)
  ·
    exact caseT c N hN hH0 G (fun B _ _ => ε B) 𝔭 htriv
  ·
    have hcases : (∀ s : Γ(NB c N κ, ⊤), s = 0) ∨ (∀ t : Γ(NB c InvariantUnderN κ, ⊤), t = 0) := by
      by_contra hcon
      rw [not_or] at hcon
      push Not at hcon
      obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hcon
      exact htriv (exists_place_above₆ κ ⟨s, hs⟩ ⟨t, ht⟩)

    have hZ : ∃ h : A, h ∉ 𝔭.asIdeal ∧ ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h) →
        Scheme.Modules.LocallyIsoOver (sB c B) (NB c N B) (SheafOfModules.unit (XB c B).ringCatSheaf) →
          Subsingleton B := by
      rcases hcases with hs | ht
      · letI := moduleSectionsOfHom (sB c κ) (NB c N κ) ⊤
        haveI : Subsingleton Γ(NB c N κ, ⊤) := subsingleton_of_forall_eq 0 hs
        haveI : Subsingleton (G.H0 κ) := (ε κ).symm.toEquiv.subsingleton
        have h0 : G.fibreH0 𝔭 = 0 := Module.finrank_zero_of_subsingleton
        exact exists_forall_subsingleton_of_fibreH0_eq_zero c N hH0 G (fun B _ _ => ε B) 𝔭 h0
      · letI := moduleSectionsOfHom (sB c κ) (NB c InvariantUnderN κ) ⊤
        haveI : Subsingleton Γ(NB c InvariantUnderN κ, ⊤) := subsingleton_of_forall_eq 0 ht
        haveI : Subsingleton (G'.H0 κ) := (ε' κ).symm.toEquiv.subsingleton
        have h0 : G'.fibreH0 𝔭 = 0 := Module.finrank_zero_of_subsingleton
        obtain ⟨h, h𝔭, hh⟩ :=
          exists_forall_subsingleton_of_fibreH0_eq_zero c InvariantUnderN hH0 G' (fun B _ _ => ε' B) 𝔭 h0
        exact ⟨h, h𝔭, fun B _ _ hu hloc => hh B hu (locallyIsoOver_inv c N InvariantUnderN hinv B hloc)⟩
    obtain ⟨h, h𝔭, hh⟩ := hZ
    refine ⟨h, ⊤, h𝔭, fun B _ _ hu => ?_⟩
    rw [Ideal.map_top]
    constructor
    · intro hloc
      haveI := hh B hu hloc
      exact Subsingleton.elim _ _
    · intro htop
      haveI : Subsingleton B := by
        have h1 : (1 : B) ∈ (⊥ : Ideal B) := htop ▸ Submodule.mem_top
        rw [Ideal.mem_bot] at h1
        exact subsingleton_of_zero_eq_one h1.symm
      haveI : IsEmpty (PrimeSpectrum B) := inferInstance
      intro τ
      exact (IsEmpty.false (show PrimeSpectrum B from τ)).elim

end Main

end SeesawLocalRepresentability

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem solution
    {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of A))
    [IsProper c] [Flat c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra A B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap A B)))).appTop)
    (N InvariantUnderN : X.Modules) (hN : Scheme.Modules.IsInvertible N) (hInvariantUnderN : Scheme.Modules.IsInvertible InvariantUnderN)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      (∃ s : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N, ⊤), s ≠ 0) →
      (∃ t : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj InvariantUnderN, ⊤), t ≠ 0) →
        Nonempty ((Scheme.Modules.pullback
            (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N ≅
          SheafOfModules.unit (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A K)))).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf))
    (𝔭 : PrimeSpectrum A) :
    ∃ (h : A) (J : Ideal A), h ∉ 𝔭.asIdeal ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h) →
        (Scheme.Modules.LocallyIsoOver (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap A B))))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A B))))).obj N)
            (SheafOfModules.unit
              (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A B)))).ringCatSheaf) ↔
          Ideal.map (algebraMap A B) J = ⊥) :=
  SeesawLocalRepresentability.main c N InvariantUnderN hH0 hN hInvariantUnderN exists_place_above₆ hinv 𝔭
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_ideal_forall_locallyIsoOver_unit_iff_map_eq_bot
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app
attribute [-simp] PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_ideal_forall_locallyIsoOver_unit_iff_map_eq_bot
    {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of A))
    [IsProper c] [Flat c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra A B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap A B)))).appTop)
    (N InvariantUnderN : X.Modules) (hN : Scheme.Modules.IsInvertible N) (hInvariantUnderN : Scheme.Modules.IsInvertible InvariantUnderN)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      (∃ s : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N, ⊤), s ≠ 0) →
      (∃ t : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj InvariantUnderN, ⊤), t ≠ 0) →
        Nonempty ((Scheme.Modules.pullback
            (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N ≅
          SheafOfModules.unit (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A K)))).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf))
    (𝔭 : PrimeSpectrum A) :
    ∃ (h : A) (J : Ideal A), h ∉ 𝔭.asIdeal ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h) →
        (Scheme.Modules.LocallyIsoOver (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap A B))))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A B))))).obj N)
            (SheafOfModules.unit
              (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A B)))).ringCatSheaf) ↔
          Ideal.map (algebraMap A B) J = ⊥) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_ideal_forall_locallyIsoOver_unit_iff_map_eq_bot.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_ideal_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup
attribute [-instance] ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
attribute [-simp] DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq
attribute [-simp] AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace TensorProduct
p2m_open "AlgebraicGeometry.Scheme.TwoAffineOpenCover"

namespace SeesawAffineRepresentability

section Notation

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A))

abbrev XB (B : Type u) [CommRing B] [Algebra A B] : Scheme.{u} := Limits.pullback c (specMap A B)

abbrev fB (B : Type u) [CommRing B] [Algebra A B] : XB c B ⟶ X := Limits.pullback.fst c (specMap A B)

abbrev sB (B : Type u) [CommRing B] [Algebra A B] : XB c B ⟶ Spec (.of B) := Limits.pullback.snd c (specMap A B)

abbrev NB (N : X.Modules) (B : Type u) [CommRing B] [Algebra A B] : (XB c B).Modules :=
  (Scheme.Modules.pullback (fB c B)).obj N

end Notation

section ModuleLemmas

variable {Y : Scheme.{u}}

lemma app_map {N N' : Y.Modules} (φ : N ⟶ N') {W W' : Y.Opens} (i : W' ⟶ W) (n : Γ(N, W)) :
    φ.app W' (N.presheaf.map i.op n) = N'.presheaf.map i.op (φ.app W n) := by
  have h := φ.mapPresheaf.naturality i.op
  exact ConcreteCategory.congr_hom h n

lemma inv_app_hom_app {N N' : Y.Modules} (e : N ≅ N') (W : Y.Opens) (n : Γ(N, W)) :
    e.inv.app W (e.hom.app W n) = n := by
  change (e.hom.app W ≫ e.inv.app W) n = n
  rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl

lemma hom_app_inv_app {N N' : Y.Modules} (e : N ≅ N') (W : Y.Opens) (n : Γ(N', W)) :
    e.hom.app W (e.inv.app W n) = n := by
  change (e.inv.app W ≫ e.hom.app W) n = n
  rw [← Scheme.Modules.Hom.comp_app, e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl

def isoUnitOfPullbackIsoUnit {Y' : Scheme.{u}} (θ : Y' ≅ Y) (M : Y.Modules)
    (e : (Scheme.Modules.pullback θ.hom).obj M ≅ SheafOfModules.unit Y'.ringCatSheaf) :
    M ≅ SheafOfModules.unit Y.ringCatSheaf :=
  ((Scheme.Modules.pullbackId Y).symm ≪≫ Scheme.Modules.pullbackCongr θ.inv_hom_id.symm ≪≫
      (Scheme.Modules.pullbackComp θ.inv θ.hom).symm).app M ≪≫
    (Scheme.Modules.pullback θ.inv).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso θ.inv

def isoUnitOfFac {Y' Y'' : Scheme.{u}} (l : Y'' ⟶ Y') (ι : Y' ⟶ Y) (g : Y'' ⟶ Y) (h : l ≫ ι = g)
    (M : Y.Modules) (e : (Scheme.Modules.pullback ι).obj M ≅ SheafOfModules.unit Y'.ringCatSheaf) :
    (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit Y''.ringCatSheaf :=
  (Scheme.Modules.pullbackCongr h.symm).app M ≪≫ ((Scheme.Modules.pullbackComp l ι).app M).symm ≪≫
    (Scheme.Modules.pullback l).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso l

end ModuleLemmas

section Tower

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A))
variable (B C : Type u) [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

theorem specMap_comp : specMap B C ≫ specMap A B = specMap A C := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq A B C]

abbrev XBC : Scheme.{u} := Limits.pullback (sB c B) (specMap B C)

def θ : XBC c B C ≅ XB c C :=
  pullbackLeftPullbackSndIso c (specMap A B) (specMap B C) ≪≫ pullback.congrHom rfl (specMap_comp B C)

@[reassoc]
theorem θ_hom_fst : (θ c B C).hom ≫ fB c C = Limits.pullback.fst _ _ ≫ fB c B := by
  change ((pullbackLeftPullbackSndIso c (specMap A B) (specMap B C)).hom ≫
    (pullback.congrHom rfl (specMap_comp B C)).hom) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id,
    pullbackLeftPullbackSndIso_hom_fst]

@[reassoc]
theorem θ_hom_snd : (θ c B C).hom ≫ sB c C = Limits.pullback.snd _ _ := by
  change ((pullbackLeftPullbackSndIso c (specMap A B) (specMap B C)).hom ≫
    (pullback.congrHom rfl (specMap_comp B C)).hom) ≫ pullback.snd _ _ = _
  rw [Category.assoc, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id,
    pullbackLeftPullbackSndIso_hom_snd]

theorem snd_eq : Limits.pullback.snd (sB c B) (specMap B C) = (θ c B C).hom ≫ sB c C := (θ_hom_snd c B C).symm

def μ (N : X.Modules) :
    (Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B) ≅
      (Scheme.Modules.pullback (θ c B C).hom).obj (NB c N C) :=
  (Scheme.Modules.pullbackComp _ _).app N ≪≫ (Scheme.Modules.pullbackCongr (θ_hom_fst c B C).symm).app N ≪≫
    ((Scheme.Modules.pullbackComp _ _).app N).symm

def isoUnitOfIsoUnit (N : X.Modules)
    (e : (Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B) ≅
      SheafOfModules.unit (XBC c B C).ringCatSheaf) :
    NB c N C ≅ SheafOfModules.unit (XB c C).ringCatSheaf :=
  isoUnitOfPullbackIsoUnit (θ c B C) (NB c N C) ((μ c B C N).symm ≪≫ e)

def isoUnitOfIsoUnit' (N : X.Modules) (e : NB c N C ≅ SheafOfModules.unit (XB c C).ringCatSheaf) :
    (Scheme.Modules.pullback (Limits.pullback.fst (sB c B) (specMap B C))).obj (NB c N B) ≅
      SheafOfModules.unit (XBC c B C).ringCatSheaf :=
  μ c B C N ≪≫ (Scheme.Modules.pullback (θ c B C).hom).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _

end Tower

section LIO

variable {X X' T T' : Scheme.{u}}

abbrev LIO (q : X ⟶ T) (M : X.Modules) : Prop :=
  Scheme.Modules.LocallyIsoOver q M (SheafOfModules.unit X.ringCatSheaf)

theorem locallyIsoOver_of_iso {q : X ⟶ T} {M M' : X.Modules} (e : M ≅ M') (h : LIO q M) : LIO q M' :=
  (Scheme.Modules.LocallyIsoOver.of_iso q e.symm).trans h

def restrictIsoOfMapsTo (g : X' ⟶ X) (M : X.Modules) (V : X.Opens) (W : X'.Opens)
    (hWV : ∀ x : X', x ∈ W → g x ∈ V)
    (e : (Scheme.Modules.pullback V.ι).obj M ≅ (Scheme.Modules.pullback V.ι).obj (SheafOfModules.unit X.ringCatSheaf)) :
    (Scheme.Modules.pullback W.ι).obj ((Scheme.Modules.pullback g).obj M) ≅ (Scheme.Modules.pullback W.ι).obj (SheafOfModules.unit X'.ringCatSheaf) :=
  have hrange : Set.range (W.ι ≫ g) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact hWV _ x.2
  let l := IsOpenImmersion.lift V.ι (W.ι ≫ g) hrange
  (Scheme.Modules.pullbackComp W.ι g).app M ≪≫
    isoUnitOfFac l V.ι (W.ι ≫ g) (IsOpenImmersion.lift_fac _ _ _) M (e ≪≫ Scheme.Modules.pullbackUnitIso V.ι) ≪≫
      (Scheme.Modules.pullbackUnitIso W.ι).symm

theorem locallyIsoOver_precomp (q : X ⟶ T) (g : X' ⟶ X) (M : X.Modules) (h : LIO q M) : LIO (g ≫ q) ((Scheme.Modules.pullback g).obj M) := by
  intro τ
  obtain ⟨U, hτ, ⟨e⟩⟩ := h τ
  refine ⟨U, hτ, ⟨restrictIsoOfMapsTo g M (q ⁻¹ᵁ U) ((g ≫ q) ⁻¹ᵁ U) (fun x hx => ?_) e⟩⟩
  change (g ≫ q) x ∈ U at hx
  rwa [Scheme.Hom.comp_apply] at hx

theorem locallyIsoOver_baseChange (q : X ⟶ T) (z : T' ⟶ T) (M : X.Modules) (h : LIO q M) :
    LIO (Limits.pullback.snd q z) ((Scheme.Modules.pullback (Limits.pullback.fst q z)).obj M) := by
  intro τ'
  obtain ⟨U, hτ, ⟨e⟩⟩ := h (z τ')
  refine ⟨z ⁻¹ᵁ U, hτ, ⟨restrictIsoOfMapsTo _ M (q ⁻¹ᵁ U) _ (fun x hx => ?_) e⟩⟩
  change (Limits.pullback.snd q z) x ∈ z ⁻¹ᵁ U at hx
  change q (Limits.pullback.fst q z x) ∈ U
  rw [← Scheme.Hom.comp_apply, Limits.pullback.condition, Scheme.Hom.comp_apply]
  exact hx

theorem exists_iso_of_openImmersion (q : X ⟶ T) (q' : X' ⟶ T') (j : X' ⟶ X) (i : T' ⟶ T)
    [IsOpenImmersion j] [IsOpenImmersion i] (hsq : j ≫ q = q' ≫ i)
    (hsurj : ∀ x : X, q x ∈ Set.range i → x ∈ Set.range j)
    (M : X.Modules) (h : LIO q' ((Scheme.Modules.pullback j).obj M)) (τ' : T') :
    ∃ U : T.Opens, i τ' ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj M ≅
        (Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj (SheafOfModules.unit X.ringCatSheaf)) := by
  obtain ⟨U', hτ', ⟨e'⟩⟩ := h τ'
  refine ⟨i ''ᵁ U', ⟨τ', hτ', rfl⟩, ⟨?_⟩⟩

  have hrange : Set.range ((q' ⁻¹ᵁ U').ι ≫ j) = Set.range (q ⁻¹ᵁ (i ''ᵁ U')).ι := by
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι]
    ext x
    constructor
    · rintro ⟨x', hx', rfl⟩
      change q (j x') ∈ i ''ᵁ U'
      rw [← Scheme.Hom.comp_apply, hsq, Scheme.Hom.comp_apply]
      exact ⟨q' x', hx', rfl⟩
    · rintro ⟨τ'', hτ'', hx⟩
      obtain ⟨x', rfl⟩ := hsurj x ⟨τ'', hx⟩
      refine ⟨x', ?_, rfl⟩
      change q' x' ∈ U'
      have h1 : i (q' x') = i τ'' := by
        rw [← Scheme.Hom.comp_apply, ← hsq, Scheme.Hom.comp_apply]; exact hx.symm
      rw [i.isOpenEmbedding.injective h1]
      exact hτ''
  let ν := IsOpenImmersion.isoOfRangeEq ((q' ⁻¹ᵁ U').ι ≫ j) (q ⁻¹ᵁ (i ''ᵁ U')).ι hrange
  have hfac : ν.inv ≫ ((q' ⁻¹ᵁ U').ι ≫ j) = (q ⁻¹ᵁ (i ''ᵁ U')).ι := by
    rw [Iso.inv_comp_eq, IsOpenImmersion.isoOfRangeEq_hom_fac]
  exact isoUnitOfFac ν.inv ((q' ⁻¹ᵁ U').ι ≫ j) _ hfac M
      (((Scheme.Modules.pullbackComp (q' ⁻¹ᵁ U').ι j).app M).symm ≪≫ e' ≪≫ Scheme.Modules.pullbackUnitIso _) ≪≫
    (Scheme.Modules.pullbackUnitIso _).symm

end LIO

section IsLocallyTrivialOverAlgebra

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A)) (N : X.Modules)

abbrev IsLocallyTrivialOverAlgebra (B : Type u) [CommRing B] [Algebra A B] : Prop := LIO (sB c B) (NB c N B)

theorem θ_inv_snd (B C : Type u) [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] :
    (θ c B C).inv ≫ Limits.pullback.snd (sB c B) (specMap B C) = sB c C := by
  rw [Iso.inv_comp_eq, θ_hom_snd]

def invHomIso (B C : Type u) [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] (M : (XB c C).Modules) :
    (Scheme.Modules.pullback (θ c B C).inv).obj ((Scheme.Modules.pullback (θ c B C).hom).obj M) ≅ M :=
  (Scheme.Modules.pullbackComp (θ c B C).inv (θ c B C).hom).app M ≪≫
    (Scheme.Modules.pullbackCongr (θ c B C).inv_hom_id).app M ≪≫ (Scheme.Modules.pullbackId _).app M

theorem isLocallyTrivialOverAlgebra_of_isScalarTower (B C : Type u) [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] (h : IsLocallyTrivialOverAlgebra c N B) : IsLocallyTrivialOverAlgebra c N C := by
  have h1 := locallyIsoOver_baseChange (sB c B) (specMap B C) (NB c N B) h
  have h2 := locallyIsoOver_precomp _ (θ c B C).inv _ h1
  rw [θ_inv_snd] at h2
  exact locallyIsoOver_of_iso ((Scheme.Modules.pullback (θ c B C).inv).mapIso (μ c B C N) ≪≫ invHomIso c B C _) h2

theorem isLocallyTrivialOverAlgebra_of_localizationAway_cover (B : Type u) [CommRing B] [Algebra A B] {ι : Type*} (h : ι → A)
    (hcov : ∀ 𝔮 : PrimeSpectrum B, ∃ i, algebraMap A B (h i) ∉ 𝔮.asIdeal)
    (hloc : ∀ i, IsLocallyTrivialOverAlgebra c N (Localization.Away (algebraMap A B (h i)))) : IsLocallyTrivialOverAlgebra c N B := by
  intro τ
  obtain ⟨i, hi⟩ := hcov τ
  set g := algebraMap A B (h i)
  set C := Localization.Away g
  haveI : IsOpenImmersion (specMap B C) := IsOpenImmersion.of_isLocalization g
  let fst' := Limits.pullback.fst (sB c B) (specMap B C)
  let j : XB c C ⟶ XB c B := (θ c B C).inv ≫ fst'
  have hsq : j ≫ sB c B = sB c C ≫ specMap B C := by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, θ_inv_snd]
  have hsurj : ∀ x : XB c B, sB c B x ∈ Set.range (specMap B C) → x ∈ Set.range j := by
    intro x hx
    have hx' : x ∈ Set.range fst' := by rw [Scheme.Pullback.range_fst]; exact hx
    obtain ⟨y, rfl⟩ := hx'
    refine ⟨(θ c B C).hom y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
  have hj : LIO (sB c C) ((Scheme.Modules.pullback j).obj (NB c N B)) := by
    refine locallyIsoOver_of_iso ?_ (hloc i)
    exact ((invHomIso c B C _).symm ≪≫ (Scheme.Modules.pullback (θ c B C).inv).mapIso (μ c B C N).symm) ≪≫
      (Scheme.Modules.pullbackComp (θ c B C).inv fst').app (NB c N B)

  have hτ : τ ∈ Set.range (specMap B C) := by
    change τ ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap B C))).base
    rw [Spec.map_base]
    change τ ∈ Set.range (PrimeSpectrum.comap (algebraMap B C))
    rw [PrimeSpectrum.localization_away_comap_range C g]
    exact hi
  obtain ⟨τ', rfl⟩ := hτ
  obtain ⟨U, hU, hiso⟩ := exists_iso_of_openImmersion (sB c B) (sB c C) j (specMap B C) hsq hsurj (NB c N B) hj τ'
  exact ⟨U, hU, hiso⟩

end IsLocallyTrivialOverAlgebra

section Glue

variable {A : Type u} [CommRing A]

theorem map_le_of_map_quotient_eq_bot {C : Type u} [CommRing C] [Algebra A C] (J J' : Ideal A)
    (h : J.map (algebraMap A (C ⧸ J'.map (algebraMap A C))) = ⊥) :
    J.map (algebraMap A C) ≤ J'.map (algebraMap A C) := by
  rw [IsScalarTower.algebraMap_eq A C (C ⧸ J'.map (algebraMap A C)), ← Ideal.map_map, Ideal.Quotient.algebraMap_eq,
    Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at h
  exact h

theorem exists_pow_mul_mem_of_mem_map (g : A) (J : Ideal A) (x : A)
    (hx : algebraMap A (Localization.Away g) x ∈ J.map (algebraMap A (Localization.Away g))) :
    ∃ n : ℕ, g ^ n * x ∈ J := by
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g)] at hx
  obtain ⟨⟨⟨a, ha⟩, ⟨_, m, rfl⟩⟩, hax⟩ := hx
  change algebraMap A (Localization.Away g) x * algebraMap A _ (g ^ m) = algebraMap A _ a at hax
  rw [← map_mul, IsLocalization.eq_iff_exists (Submonoid.powers g)] at hax
  obtain ⟨⟨_, t, rfl⟩, ht⟩ := hax
  change g ^ t * (x * g ^ m) = g ^ t * a at ht
  refine ⟨t + m, ?_⟩
  have : g ^ (t + m) * x = g ^ t * a := by rw [← ht]; ring
  rw [this]
  exact J.mul_mem_left _ ha

theorem mem_map_of_pow_mul_mem (g : A) (J : Ideal A) (x : A) (n : ℕ) (hx : g ^ n * x ∈ J) :
    algebraMap A (Localization.Away g) x ∈ J.map (algebraMap A (Localization.Away g)) := by
  have hu : IsUnit (algebraMap A (Localization.Away g) (g ^ n)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow n
  have h1 : algebraMap A (Localization.Away g) (g ^ n * x) ∈ J.map (algebraMap A (Localization.Away g)) :=
    Ideal.mem_map_of_mem _ hx
  rw [map_mul] at h1
  exact (Ideal.unit_mul_mem_iff_mem _ hu).mp h1

end Glue

section GlueMain

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A)) (N : X.Modules)

theorem eq_zero_of_forall_prime {B : Type u} [CommRing B] (b : B)
    (h : ∀ 𝔮 : PrimeSpectrum B, ∃ g : B, g ∉ 𝔮.asIdeal ∧ ∃ n : ℕ, g ^ n * b = 0) : b = 0 := by
  let I : Ideal B := Submodule.annihilator (Submodule.span B {b})
  by_contra hb
  have hI : I ≠ ⊤ := by
    intro hI
    have h1 : (1 : B) ∈ I := hI ▸ Submodule.mem_top
    have := Submodule.mem_annihilator_span_singleton b 1 |>.mp h1
    rw [one_smul] at this
    exact hb this
  obtain ⟨𝔪, h𝔪, hI𝔪⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨g, hg, n, hn⟩ := h ⟨𝔪, h𝔪.isPrime⟩
  apply hg
  have hgn : g ^ n ∈ 𝔪 := hI𝔪 ((Submodule.mem_annihilator_span_singleton b (g ^ n)).mpr hn)
  exact h𝔪.isPrime.mem_of_pow_mem n hgn

theorem map_eq_bot_iff' {B : Type u} [CommRing B] [Algebra A B] (J : Ideal A) :
    J.map (algebraMap A B) = ⊥ ↔ ∀ j ∈ J, algebraMap A B j = 0 := by
  rw [Ideal.map, Ideal.span_eq_bot]
  simp

theorem exists_ideal_repr
    (loc : ∀ 𝔭 : PrimeSpectrum A, ∃ (h : A) (J : Ideal A), h ∉ 𝔭.asIdeal ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B h) →
        (IsLocallyTrivialOverAlgebra c N B ↔ J.map (algebraMap A B) = ⊥)) :
    ∃ I : Ideal A, ∀ (B : Type u) [CommRing B] [Algebra A B], IsLocallyTrivialOverAlgebra c N B ↔ I.map (algebraMap A B) = ⊥ := by
  classical
  choose hf Jf hnot hrep using loc

  have hspan : (1 : A) ∈ Ideal.span (Set.range hf) := by
    by_contra h1
    have hne : Ideal.span (Set.range hf) ≠ ⊤ := fun htop => h1 (htop ▸ Submodule.mem_top)
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hnot ⟨𝔪, h𝔪.isPrime⟩ (hle (Ideal.subset_span ⟨⟨𝔪, h𝔪.isPrime⟩, rfl⟩))
  obtain ⟨S, hSsub, hS1⟩ := Submodule.mem_span_finite_of_mem_span hspan
  have hpr : ∀ g : S, ∃ 𝔭 : PrimeSpectrum A, hf 𝔭 = g.1 := fun g => hSsub g.2
  choose pr hpr using hpr

  let hh : S → A := fun i => i.1
  let JJ : S → Ideal A := fun i => Jf (pr i)
  have rep : ∀ (i : S) (B : Type u) [CommRing B] [Algebra A B], IsUnit (algebraMap A B (hh i)) →
      (IsLocallyTrivialOverAlgebra c N B ↔ (JJ i).map (algebraMap A B) = ⊥) := by
    intro i B _ _ hu
    exact hrep (pr i) B (by rw [hpr]; exact hu)
  have hcovB : ∀ (B : Type u) [CommRing B] [Algebra A B] (𝔮 : PrimeSpectrum B), ∃ i : S, algebraMap A B (hh i) ∉ 𝔮.asIdeal := by
    intro B _ _ 𝔮
    by_contra hall
    push Not at hall
    have hle : Ideal.span (S : Set A) ≤ 𝔮.asIdeal.comap (algebraMap A B) :=
      Ideal.span_le.mpr fun g hg => hall ⟨g, hg⟩
    exact 𝔮.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using hle hS1))

  have overlap : ∀ i k : S,
      (JJ i).map (algebraMap A (Localization.Away (hh i * hh k))) ≤
        (JJ k).map (algebraMap A (Localization.Away (hh i * hh k))) := by
    intro i k
    set Aik := Localization.Away (hh i * hh k)
    have hu : IsUnit (algebraMap A Aik (hh i * hh k)) := IsLocalization.Away.algebraMap_isUnit _
    rw [map_mul, IsUnit.mul_iff] at hu
    set C' := Aik ⧸ (JJ k).map (algebraMap A Aik)
    have huC : ∀ x : A, IsUnit (algebraMap A Aik x) → IsUnit (algebraMap A C' x) := fun x hx => by
      rw [IsScalarTower.algebraMap_apply A Aik C']; exact RingHom.isUnit_map _ hx
    have hk : (JJ k).map (algebraMap A C') = ⊥ := by
      rw [IsScalarTower.algebraMap_eq A Aik C', ← Ideal.map_map, Ideal.Quotient.algebraMap_eq, Ideal.map_quotient_self]
    have hF : IsLocallyTrivialOverAlgebra c N C' := (rep k C' (huC _ hu.2)).mpr hk
    have hi : (JJ i).map (algebraMap A C') = ⊥ := (rep i C' (huC _ hu.1)).mp hF
    exact map_le_of_map_quotient_eq_bot _ _ hi

  let I : Ideal A := ⨅ i : S, ((JJ i).map (algebraMap A (Localization.Away (hh i)))).comap (algebraMap A _)
  refine ⟨I, fun B _ _ => ⟨fun hF => ?_, fun hI => ?_⟩⟩
  ·
    rw [map_eq_bot_iff']
    intro a ha
    apply eq_zero_of_forall_prime
    intro 𝔮
    obtain ⟨i, hi⟩ := hcovB B 𝔮
    set g := algebraMap A B (hh i)
    set Bg := Localization.Away g
    refine ⟨g, hi, ?_⟩
    have huBg : IsUnit (algebraMap A Bg (hh i)) := by
      rw [IsScalarTower.algebraMap_apply A B Bg]; exact IsLocalization.Away.algebraMap_isUnit g
    have hFg : IsLocallyTrivialOverAlgebra c N Bg := isLocallyTrivialOverAlgebra_of_isScalarTower c N B Bg hF
    have hJ : (JJ i).map (algebraMap A Bg) = ⊥ := (rep i Bg huBg).mp hFg
    have ha_i : algebraMap A (Localization.Away (hh i)) a ∈ (JJ i).map (algebraMap A _) := (Ideal.mem_iInf.mp ha) i
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_map (hh i) (JJ i) a ha_i
    have h0 : algebraMap A Bg (hh i ^ n * a) = 0 := by
      rw [← Ideal.mem_bot, ← hJ]
      exact Ideal.mem_map_of_mem _ hn
    rw [IsScalarTower.algebraMap_apply A B Bg, IsLocalization.map_eq_zero_iff (Submonoid.powers g)] at h0
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := h0
    refine ⟨m + n, ?_⟩
    change g ^ m * algebraMap A B (hh i ^ n * a) = 0 at hm
    rw [map_mul, map_pow] at hm
    rw [pow_add, mul_assoc]
    exact hm
  ·
    refine isLocallyTrivialOverAlgebra_of_localizationAway_cover c N B hh (hcovB B) fun i => ?_
    set Bi := Localization.Away (algebraMap A B (hh i))
    have huBi : IsUnit (algebraMap A Bi (hh i)) := by
      rw [IsScalarTower.algebraMap_apply A B Bi]; exact IsLocalization.Away.algebraMap_isUnit _
    refine (rep i Bi huBi).mpr ?_
    rw [map_eq_bot_iff']
    intro j hj

    have hk : ∀ k : S, ∃ nk : ℕ, ∀ n, nk ≤ n → algebraMap A (Localization.Away (hh k)) (hh i ^ n * j) ∈
        (JJ k).map (algebraMap A (Localization.Away (hh k))) := by
      intro k
      have h1 : algebraMap A (Localization.Away (hh i * hh k)) j ∈ (JJ k).map (algebraMap A _) :=
        overlap i k (Ideal.mem_map_of_mem _ hj)
      obtain ⟨nk, hnk⟩ := exists_pow_mul_mem_of_mem_map _ _ _ h1
      refine ⟨nk, fun n hn => mem_map_of_pow_mul_mem (hh k) (JJ k) _ nk ?_⟩
      have : hh k ^ nk * (hh i ^ n * j) = hh i ^ (n - nk) * ((hh i * hh k) ^ nk * j) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [Nat.add_sub_cancel_left, mul_pow, pow_add]; ring
      rw [this]
      exact Ideal.mul_mem_left _ _ hnk
    choose nk hnk using hk
    let n := Finset.univ.sup nk
    have hmem : hh i ^ n * j ∈ I := Ideal.mem_iInf.mpr fun k => hnk k n (Finset.le_sup (Finset.mem_univ k))
    have h0 : algebraMap A B (hh i ^ n * j) = 0 := by
      rw [← Ideal.mem_bot, ← hI]; exact Ideal.mem_map_of_mem _ hmem
    have h1 : algebraMap A Bi (hh i ^ n * j) = 0 := by
      rw [IsScalarTower.algebraMap_apply A B Bi, h0, map_zero]
    rw [map_mul, map_pow] at h1
    exact (huBi.pow n).mul_right_eq_zero.mp h1

end GlueMain

section TestSchemes

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (c : X ⟶ Spec (.of A)) (N : X.Modules)

abbrev F {T' : Scheme.{u}} (ψ : T' ⟶ Spec (.of A)) : Prop :=
  LIO (Limits.pullback.snd c ψ) ((Scheme.Modules.pullback (Limits.pullback.fst c ψ)).obj N)

theorem F_comp {T' T'' : Scheme.{u}} (ψ : T' ⟶ Spec (.of A)) (z : T'' ⟶ T') (h : F c N ψ) : F c N (z ≫ ψ) := by
  have h1 := locallyIsoOver_baseChange (Limits.pullback.snd c ψ) z _ h
  let π := pullbackLeftPullbackSndIso c ψ z
  have h2 := locallyIsoOver_precomp _ π.inv _ h1
  have hsnd : π.inv ≫ Limits.pullback.snd (Limits.pullback.snd c ψ) z = Limits.pullback.snd c (z ≫ ψ) := by
    rw [Iso.inv_comp_eq, pullbackLeftPullbackSndIso_hom_snd]
  rw [hsnd] at h2
  refine locallyIsoOver_of_iso ?_ h2
  have hfst : π.inv ≫ Limits.pullback.fst (Limits.pullback.snd c ψ) z ≫ Limits.pullback.fst c ψ =
      Limits.pullback.fst c (z ≫ ψ) := pullbackLeftPullbackSndIso_inv_fst c ψ z
  exact (Scheme.Modules.pullback π.inv).mapIso ((Scheme.Modules.pullbackComp _ _).app N) ≪≫
    (Scheme.Modules.pullbackComp _ _).app N ≪≫ (Scheme.Modules.pullbackCongr hfst).app N

theorem fromSpec_comp {T' : Scheme.{u}} (ψ : T' ⟶ Spec (.of A)) (W : T'.Opens) (hW : IsAffineOpen W) :
    letI := algebraOfHom ψ W
    hW.fromSpec ≫ ψ = specMap A Γ(T', W) := by
  have h := IsAffineOpen.SpecMap_appLE_fromSpec ψ (isAffineOpen_top _) hW (le_top : W ≤ ψ ⁻¹ᵁ ⊤)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
  exact h.symm

theorem isLocallyTrivialOverAlgebra_of_isAffineOpen {T' : Scheme.{u}} (ψ : T' ⟶ Spec (.of A)) (h : F c N ψ) (W : T'.Opens) (hW : IsAffineOpen W) :
    letI := algebraOfHom ψ W
    IsLocallyTrivialOverAlgebra c N Γ(T', W) := by
  letI := algebraOfHom ψ W
  have h1 := F_comp c N ψ hW.fromSpec h
  rw [fromSpec_comp] at h1
  exact h1

theorem F_iff_of_repr (I : Ideal A)
    (hI : ∀ (B : Type u) [CommRing B] [Algebra A B], IsLocallyTrivialOverAlgebra c N B ↔ I.map (algebraMap A B) = ⊥)
    {T' : Scheme.{u}} (ψ : T' ⟶ Spec (.of A)) :
    (∃ z : T' ⟶ Spec (.of (A ⧸ I)), z ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))) = ψ) ↔ F c N ψ := by
  constructor
  · rintro ⟨z, rfl⟩
    apply F_comp
    change IsLocallyTrivialOverAlgebra c N (A ⧸ I)
    rw [hI, Ideal.Quotient.algebraMap_eq, Ideal.map_quotient_self]
  · intro hF

    let φ : A →+* Γ(T', ⊤) := ((Scheme.ΓSpecIso (.of A)).inv ≫ ψ.appTop).hom
    have hφ : ∀ a ∈ I, φ a = 0 := by
      intro a ha
      apply TopCat.Sheaf.eq_of_locally_eq' T'.sheaf (fun W : T'.affineOpens => (W : T'.Opens)) ⊤
        (fun W => homOfLE le_top) (by rw [iSup_affineOpens_eq_top])
      intro W
      change T'.presheaf.map (homOfLE (le_top : (W : T'.Opens) ≤ ⊤)).op (φ a) =
        T'.presheaf.map (homOfLE (le_top : (W : T'.Opens) ≤ ⊤)).op 0
      rw [map_zero]
      letI := algebraOfHom ψ W
      have h1 : IsLocallyTrivialOverAlgebra c N Γ(T', W) := isLocallyTrivialOverAlgebra_of_isAffineOpen c N ψ hF W W.2
      rw [hI, map_eq_bot_iff'] at h1
      have h2 := h1 a ha
      rw [algebraMap_algebraOfHom] at h2
      change (ψ.app ⊤ ≫ T'.presheaf.map (homOfLE _).op).hom _ = 0 at h2
      exact h2
    let φ' : A ⧸ I →+* Γ(T', ⊤) := Ideal.Quotient.lift I φ hφ
    refine ⟨T'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ'), ?_⟩
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.lift_comp_mk]
    change T'.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫ ψ.appTop) = ψ
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

end TestSchemes

section Main

theorem main {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of A))
    [IsProper c] [Flat c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra A B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap A B)))).appTop)
    (N InvariantUnderN : X.Modules) (hN : Scheme.Modules.IsInvertible N) (hInvariantUnderN : Scheme.Modules.IsInvertible InvariantUnderN)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      (∃ s : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N, ⊤), s ≠ 0) →
      (∃ t : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj InvariantUnderN, ⊤), t ≠ 0) →
        Nonempty ((Scheme.Modules.pullback
            (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N ≅
          SheafOfModules.unit (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A K)))).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf)) :
    ∃ I : Ideal A, ∀ {T' : Scheme.{u}} (ψ : T' ⟶ Spec (CommRingCat.of A)),
      (∃ z : T' ⟶ Spec (CommRingCat.of (A ⧸ I)), z ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))) = ψ) ↔
        Scheme.Modules.LocallyIsoOver (Limits.pullback.snd c ψ)
          ((Scheme.Modules.pullback (Limits.pullback.fst c ψ)).obj N)
          (SheafOfModules.unit (Limits.pullback c ψ).ringCatSheaf) := by
  obtain ⟨I, hI⟩ := exists_ideal_repr c N (fun 𝔭 =>
    Scheme.Modules.IsInvertible.exists_ideal_forall_locallyIsoOver_unit_iff_map_eq_bot c hH0 N InvariantUnderN hN hInvariantUnderN
      exists_place_above₆ hinv 𝔭)
  exact ⟨I, fun ψ => F_iff_of_repr c N I hI ψ⟩

end Main

end SeesawAffineRepresentability

end

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem solution {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of A))
    [IsProper c] [Flat c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra A B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap A B)))).appTop)
    (N InvariantUnderN : X.Modules) (hN : Scheme.Modules.IsInvertible N) (hInvariantUnderN : Scheme.Modules.IsInvertible InvariantUnderN)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      (∃ s : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N, ⊤), s ≠ 0) →
      (∃ t : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj InvariantUnderN, ⊤), t ≠ 0) →
        Nonempty ((Scheme.Modules.pullback
            (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N ≅
          SheafOfModules.unit (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A K)))).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf)) :
    ∃ I : Ideal A, ∀ {T' : Scheme.{u}} (ψ : T' ⟶ Spec (CommRingCat.of A)),
      (∃ z : T' ⟶ Spec (CommRingCat.of (A ⧸ I)), z ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))) = ψ) ↔
        Scheme.Modules.LocallyIsoOver (Limits.pullback.snd c ψ)
          ((Scheme.Modules.pullback (Limits.pullback.fst c ψ)).obj N)
          (SheafOfModules.unit (Limits.pullback c ψ).ringCatSheaf) :=
  SeesawAffineRepresentability.main c hH0 N InvariantUnderN hN hInvariantUnderN exists_place_above₆ hinv
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_ideal_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
end FermatProofs
end
section
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ
attribute [-instance] AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq
attribute [-instance] ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory
attribute [-simp] AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app
attribute [-simp] PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_ideal_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
    {A : Type u} [CommRing A] [IsNoetherianRing A] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of A))
    [IsProper c] [Flat c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra A B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap A B)))).appTop)
    (N InvariantUnderN : X.Modules) (hN : Scheme.Modules.IsInvertible N) (hInvariantUnderN : Scheme.Modules.IsInvertible InvariantUnderN)
    (exists_place_above₆ : ∀ (K : Type u) [Field K] [Algebra A K],
      (∃ s : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N, ⊤), s ≠ 0) →
      (∃ t : Γ((Scheme.Modules.pullback
          (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj InvariantUnderN, ⊤), t ≠ 0) →
        Nonempty ((Scheme.Modules.pullback
            (Limits.pullback.fst c (Spec.map (CommRingCat.ofHom (algebraMap A K))))).obj N ≅
          SheafOfModules.unit (Limits.pullback c (Spec.map (CommRingCat.ofHom (algebraMap A K)))).ringCatSheaf))
    (hinv : ∀ (Y : Scheme.{u}) (g : Y ⟶ X),
      Nonempty ((Scheme.Modules.pullback g).obj N ≅ SheafOfModules.unit Y.ringCatSheaf) →
        Nonempty ((Scheme.Modules.pullback g).obj InvariantUnderN ≅ SheafOfModules.unit Y.ringCatSheaf)) :
    ∃ I : Ideal A, ∀ {T' : Scheme.{u}} (ψ : T' ⟶ Spec (CommRingCat.of A)),
      (∃ z : T' ⟶ Spec (CommRingCat.of (A ⧸ I)), z ≫ Spec.map (CommRingCat.ofHom (algebraMap A (A ⧸ I))) = ψ) ↔
        Scheme.Modules.LocallyIsoOver (Limits.pullback.snd c ψ)
          ((Scheme.Modules.pullback (Limits.pullback.fst c ψ)).obj N)
          (SheafOfModules.unit (Limits.pullback c ψ).ringCatSheaf) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_ideal_forall_iff_locallyIsoOver_unit_of_flat_of_isProper.solution
end
