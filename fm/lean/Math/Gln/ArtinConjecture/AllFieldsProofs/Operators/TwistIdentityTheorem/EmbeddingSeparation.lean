import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped nonZeroDivisors
namespace ArtinAllFieldsProofs.EmbeddingSeparation
open ArtinSoluble.L.Loc ArtinSoluble.L.Vec

variable {p : ℕ} [Fact p.Prime]

attribute [local instance] FractionRing.liftAlgebra

theorem inc_injective : Function.Injective (algebraMap (Z2 p) ℂ_[p]) :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).injective.comp Subtype.val_injective

theorem sep_emb {O : Type} [CommRing O] [IsDomain O] [Algebra (Z2 p) O] [Module.Finite (Z2 p) O]
    (hO : Function.Injective (algebraMap (Z2 p) O)) {J : Type} [Fintype J] (b : J → ℂ_[p])
    (hb : LinearIndependent (Z2 p) b) (c : J → O)
    (h : ∀ ι : O →ₐ[Z2 p] ℂ_[p], Function.Injective ι → ∑ j, b j * ι (c j) = 0) : c = 0 := by
  classical
  haveI : FaithfulSMul (Z2 p) O := (faithfulSMul_iff_algebraMap_injective _ _).2 hO
  haveI : FaithfulSMul (Z2 p) ℂ_[p] := (faithfulSMul_iff_algebraMap_injective _ _).2 inc_injective
  haveI : FaithfulSMul (Z2 p) (FractionRing O) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq (Z2 p) O (FractionRing O)]
    exact (IsFractionRing.injective O (FractionRing O)).comp hO)
  haveI : Module.IsTorsionFree (Z2 p) O := ⟨fun r hr u v e => by
    have r0 : algebraMap (Z2 p) O r ≠ 0 := fun h0 => hr.ne_zero (hO (h0.trans (map_zero _).symm))
    simp only [Algebra.smul_def] at e
    exact mul_left_cancel₀ r0 e⟩
  haveI : Module.Free (Z2 p) O := Module.free_of_finite_type_torsion_free'
  haveI : Algebra.IsIntegral (Z2 p) O := Algebra.IsIntegral.of_finite (Z2 p) O
  haveI : Algebra.IsAlgebraic (Z2 p) O := Algebra.IsIntegral.isAlgebraic
  set K := FractionRing (Z2 p)
  set L := FractionRing O
  let o := Module.Free.chooseBasis (Z2 p) O
  let B : Module.Basis _ K L := o.localizationLocalization K (Z2 p)⁰ L
  haveI : FiniteDimensional K L := Module.Finite.of_basis B
  haveI : CharZero (Z2 p) := (RingHom.charZero_iff inc_injective).2 inferInstance
  haveI : CharZero K := (RingHom.charZero_iff (IsFractionRing.injective (Z2 p) K)).1 inferInstance
  haveI : Nonempty (L →ₐ[K] ℂ_[p]) := ⟨IsAlgClosed.lift⟩
  let ισ : (L →ₐ[K] ℂ_[p]) → (O →ₐ[Z2 p] ℂ_[p]) := fun σ =>
    (σ.restrictScalars (Z2 p)).comp (IsScalarTower.toAlgHom (Z2 p) O L)
  have ισ_inj : ∀ σ, Function.Injective (ισ σ) := fun σ =>
    σ.toRingHom.injective.comp (IsFractionRing.injective O L)
  let R : (L →ₐ[K] ℂ_[p]) → (_ → ℂ_[p]) := fun σ i => ισ σ (o i)
  have hR : LinearIndependent ℂ_[p] R := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hall : ∀ x : L, ∑ σ, g σ * σ x = 0 := by
      intro x
      rw [← B.sum_repr x]
      have : ∀ σ : L →ₐ[K] ℂ_[p], σ (∑ i, B.repr x i • B i) = ∑ i, algebraMap K ℂ_[p] (B.repr x i) * R σ i := by
        intro σ
        simp only [map_sum, Algebra.smul_def, B, Module.Basis.localizationLocalization_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, AlgHom.commutes]
        rfl
      simp only [this, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      calc ∑ σ, g σ * (algebraMap K ℂ_[p] (B.repr x i) * R σ i)
          = algebraMap K ℂ_[p] (B.repr x i) * ∑ σ, g σ * R σ i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
        _ = 0 := by rw [hi, mul_zero]
    have ded := (linearIndependent_monoidHom L ℂ_[p]).comp (fun σ : L →ₐ[K] ℂ_[p] => (σ : L →* ℂ_[p]))
      (fun σ τ e => AlgHom.ext fun x => DFunLike.congr_fun e x)
    exact (Fintype.linearIndependent_iff.1 ded) g (funext fun x => by simpa [Finset.sum_apply] using hall x)
  have hcard : Fintype.card (L →ₐ[K] ℂ_[p]) = Module.finrank ℂ_[p] (Module.Free.ChooseBasisIndex (Z2 p) O → ℂ_[p]) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let BR := basisOfLinearIndependentOfCardEqFinrank hR hcard
  let a : J → _ → Z2 p := fun j i => o.repr (c j) i
  let v : _ → ℂ_[p] := fun i => ∑ j, a j i • b j
  have hv : v = 0 := by
    let φ : (Module.Free.ChooseBasisIndex (Z2 p) O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := ∑ i, v i • LinearMap.proj i
    have ec : ∀ σ j, ισ σ (c j) = ∑ i, algebraMap (Z2 p) ℂ_[p] (a j i) * R σ i := fun σ j => by
      conv_lhs => rw [← o.sum_repr (c j)]
      simp only [map_sum, Algebra.smul_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, AlgHom.commutes]
    have hφ : φ = 0 := BR.ext fun σ => by
      have e1 : φ (BR σ) = ∑ i, v i * R σ i := by
        simp only [φ, BR, coe_basisOfLinearIndependentOfCardEqFinrank, LinearMap.sum_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, smul_eq_mul]
      rw [e1, LinearMap.zero_apply, ← h (ισ σ) (ισ_inj σ)]
      simp only [ec, Finset.mul_sum, v, Finset.sum_mul, Algebra.smul_def]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    funext i
    have := LinearMap.congr_fun hφ (Pi.single i 1)
    simpa [φ, Pi.single_apply] using this
  funext j
  refine o.repr.injective (Finsupp.ext fun i => ?_)
  have := congrFun hv i
  simp only [v] at this
  have := Fintype.linearIndependent_iff.1 hb (fun j => a j i) this j
  simpa [a] using this

end ArtinAllFieldsProofs.EmbeddingSeparation
