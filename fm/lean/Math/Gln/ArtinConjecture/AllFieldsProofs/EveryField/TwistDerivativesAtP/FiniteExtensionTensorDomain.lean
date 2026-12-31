import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.ScalarExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.KuranishiAtP
open TensorProduct ArtinAllFields.EF.MC ArtinSoluble.CA IsLocalRing

theorem 𝕆_indep {Λ K K' : Type} [CommRing Λ] [IsCNL Λ] [IsDomain Λ] [Field K] [Algebra Λ K] [IsFractionRing Λ K]
    [CommRing K'] [Algebra K K'] [Algebra Λ K'] [IsScalarTower Λ K K'] (Λ'' : Subalgebra Λ K') [IsCNL Λ'']
    [IsLocalHom (algebraMap Λ Λ'')] {ι : Type} [Fintype ι] (e : ι → Λ'')
    (he : LinearIndependent K fun i => (e i : K')) (c : ι → 𝕆 Λ)
    (h : ∑ i, 𝕆.map (algebraMap Λ Λ'') (c i) * algebraMap Λ'' (𝕆 Λ'') (e i) = 0) : ∀ i, c i = 0 := by
  intro i
  refine 𝕆.ext fun k => ?_
  let φ : 𝕆 Λ'' →ₗ[Λ''] Λ'' := IsLinearMap.mk' _ (𝕆.isLinear_coeff k)
  have hφ : ∀ j, Λ''.val (φ (𝕆.map (algebraMap Λ Λ'') (c j) * algebraMap Λ'' (𝕆 Λ'') (e j))) =
      algebraMap Λ K (𝕆.coeff k (c j)) • (e j : K') := by
    intro j
    have : φ (𝕆.map (algebraMap Λ Λ'') (c j) * algebraMap Λ'' (𝕆 Λ'') (e j)) =
        e j * algebraMap Λ Λ'' (𝕆.coeff k (c j)) := by
      rw [mul_comm, ← Algebra.smul_def, map_smul]
      simp [φ, 𝕆.coeff_map]
    rw [this, map_mul, Subalgebra.coe_val, Subalgebra.coe_algebraMap, Algebra.smul_def, mul_comm,
      IsScalarTower.algebraMap_apply Λ K K']
  have h1 : ∑ j, algebraMap Λ K (𝕆.coeff k (c j)) • (e j : K') = 0 := by
    have := congrArg (fun x => Λ''.val (φ x)) h
    simp only [map_sum, map_zero] at this
    simpa only [hφ] using this
  have h2 := Fintype.linearIndependent_iff.1 he _ h1 i
  have h3 : 𝕆.coeff k (c i) = 0 := IsFractionRing.injective Λ K (by rw [h2, map_zero])
  rw [h3]
  exact ((𝕆.isLinear_coeff (R := Λ) k).mk' _).map_zero.symm

theorem isDomain_tensor_finite {Λ K L K' : Type} [CommRing Λ] [IsCNL Λ] [IsDomain Λ] [Field K] [Algebra Λ K]
    [IsFractionRing Λ K] [Field L] [Algebra (𝕆 Λ) L] [IsFractionRing (𝕆 Λ) L] [Algebra K L]
    (hL : ∀ a : Λ, algebraMap K L (algebraMap Λ K a) = algebraMap (𝕆 Λ) L (algebraMap Λ (𝕆 Λ) a))
    [CommRing K'] [Algebra K K'] [Module.Finite K K'] (hK' : IsField K') : IsDomain (K' ⊗[K] L) := by
  classical
  have : IsDomain K' := by let := hK'.toField; infer_instance
  let : Algebra Λ K' := ((algebraMap K K').comp (algebraMap Λ K)).toAlgebra
  have : IsScalarTower Λ K K' := IsScalarTower.of_algebraMap_eq' rfl
  have injK : Function.Injective (algebraMap K K') := by let := hK'.toField; exact (algebraMap K K').injective
  have injΛK' : Function.Injective (algebraMap Λ K') := injK.comp (IsFractionRing.injective Λ K)
  let b := Module.Free.chooseBasis K K'
  have hint : ∀ i, ∃ y : Λ, y ≠ 0 ∧ IsIntegral Λ (y • b i) := fun i =>
    ((IsFractionRing.isAlgebraic_iff Λ K K').2 (Algebra.IsAlgebraic.isAlgebraic (b i))).exists_integral_multiple
  choose y hy0 hyi using hint
  have hyK : ∀ i, algebraMap Λ K (y i) ≠ 0 := fun i => (map_ne_zero_iff _ (IsFractionRing.injective Λ K)).2 (hy0 i)
  let e : Module.Basis _ K K' := b.unitsSMul fun i => Units.mk0 _ (hyK i)
  have he : ∀ i, e i = y i • b i := by
    intro i
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0, algebraMap_smul]
  let Λ'' : Subalgebra Λ K' := Algebra.adjoin Λ (Set.range e)
  have mem : ∀ i, e i ∈ Λ'' := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have hfin : Module.Finite Λ Λ'' := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range e)
    (by rintro _ ⟨i, rfl⟩; rw [he]; exact hyi i)
  have : IsCNL Λ'' := isCNL_of_finite_of_isDomain (algebraMap Λ Λ'') (RingHom.finite_algebraMap.2 hfin)
  have : Algebra.IsIntegral Λ Λ'' := Algebra.IsIntegral.of_finite Λ Λ''
  have : IsLocalHom (algebraMap Λ Λ'') :=
    ((IsLocalRing.local_hom_TFAE (algebraMap Λ Λ'')).out 1 5).2
      (IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (maximalIdeal Λ'')))
  have injΛΛ : Function.Injective (algebraMap Λ Λ'') := fun u v h => injΛK' (by
    rw [← Subalgebra.coe_algebraMap Λ'' u, ← Subalgebra.coe_algebraMap Λ'' v, h])
  let ι := algebraMap Λ Λ''
  have injO : Function.Injective (𝕆.map ι) := fun u v h =>
    𝕆.ext fun k => injΛΛ (by rw [← 𝕆.coeff_map, ← 𝕆.coeff_map, h])
  have injC : Function.Injective (algebraMap Λ'' (𝕆 Λ'')) := fun u v h => by
    have := congrArg (𝕆.coeff 0) h
    simpa [← 𝕆.of_C, 𝕆.coeff_of] using this
  have injJ : Function.Injective (algebraMap (𝕆 Λ'') (FractionRing (𝕆 Λ''))) := IsFractionRing.injective _ _
  let gL : L →+* FractionRing (𝕆 Λ'') :=
    IsFractionRing.lift (g := (algebraMap (𝕆 Λ'') (FractionRing (𝕆 Λ''))).comp (𝕆.map ι)) (injJ.comp injO)
  have : IsFractionRing Λ'' K' := by
    let := hK'.toField
    have : FaithfulSMul Λ'' K' := (faithfulSMul_iff_algebraMap_injective Λ'' K').2 Subtype.val_injective
    refine IsFractionRing.of_field Λ'' K' fun z => ?_
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors Λ) (Finset.univ.image (e.repr z))
    choose a ha using fun i => hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hs0 : algebraMap Λ K' (s : Λ) ≠ 0 := (map_ne_zero_iff _ injΛK').2 (nonZeroDivisors.coe_ne_zero s)
    have key : z * algebraMap Λ K' s = ∑ i, algebraMap Λ K' (a i) * e i := by
      conv_lhs => rw [← e.sum_repr z]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [IsScalarTower.algebraMap_apply Λ K K' (a i), ha i, IsScalarTower.algebraMap_apply Λ K K' (s : Λ)]
      simp only [Algebra.smul_def, map_mul]
      ring
    refine ⟨∑ i, algebraMap Λ Λ'' (a i) * ⟨e i, mem i⟩, algebraMap Λ Λ'' s, ?_⟩
    rw [eq_div_iff (by simpa using hs0)]
    simpa using key
  have quatJUnit : ∀ w : nonZeroDivisors Λ'',
      IsUnit (((algebraMap (𝕆 Λ'') (FractionRing (𝕆 Λ''))).comp (algebraMap Λ'' (𝕆 Λ''))) w) := fun w =>
    IsUnit.mk0 _ ((map_ne_zero_iff ((algebraMap (𝕆 Λ'') (FractionRing (𝕆 Λ''))).comp (algebraMap Λ'' (𝕆 Λ'')))
      (by rw [RingHom.coe_comp]; exact injJ.comp injC)).2 (nonZeroDivisors.coe_ne_zero w))
  let fK : K' →+* FractionRing (𝕆 Λ'') := IsLocalization.lift (M := nonZeroDivisors Λ'') quatJUnit
  have agree : ∀ s : K, gL (algebraMap K L s) = fK (algebraMap K K' s) := by
    have : gL.comp (algebraMap K L) = fK.comp (algebraMap K K') := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors Λ) (RingHom.ext fun a => ?_)
      simp only [RingHom.comp_apply]
      rw [hL, IsFractionRing.lift_algebraMap, RingHom.comp_apply, BoundaryRing₂.mapAlg,
        ← IsScalarTower.algebraMap_apply Λ K K', IsScalarTower.algebraMap_apply Λ Λ'' K', IsLocalization.lift_eq]
      rfl
    exact fun s => RingHom.congr_fun this s
  obtain ⟨r, hr1, hr2⟩ := ArtinSoluble.CA.exists_tensor_lift (O := K) (T := L) (W := K') gL fK agree
  have hr : Function.Injective r := by
    refine (injective_iff_map_eq_zero r).2 fun z hz => ?_
    let B := Algebra.TensorProduct.basis L e
    have hrB : ∀ (l : L) i, r (l • B i) = gL l * fK (e i) := by
      intro l i
      have : l • B i = (l ⊗ₜ[K] (1 : K')) * ((1 : L) ⊗ₜ[K] e i) := by
        rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this, map_mul, hr1, hr2]
    have hz2 : ∑ i, gL (B.repr z i) * fK (e i) = 0 := by
      rw [← hz]
      conv_rhs => rw [← B.sum_repr z]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (hrB _ i).symm
    obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝕆 Λ))
      (Finset.univ.image (B.repr z))
    choose c hc using fun i => ht _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hsum : ∑ i, 𝕆.map ι (c i) * algebraMap Λ'' (𝕆 Λ'') ⟨e i, mem i⟩ = 0 := by
      apply injJ
      rw [map_zero, map_sum]
      have : ∀ i, algebraMap (𝕆 Λ'') (FractionRing (𝕆 Λ'')) (𝕆.map ι (c i) * algebraMap Λ'' (𝕆 Λ'') ⟨e i, mem i⟩) =
          gL (algebraMap (𝕆 Λ) L (t : 𝕆 Λ)) * (gL (B.repr z i) * fK (e i)) := by
        intro i
        rw [← mul_assoc, ← map_mul gL, ← Algebra.smul_def, ← hc i, IsFractionRing.lift_algebraMap, map_mul]
        congr 1
        exact (IsLocalization.lift_eq (M := nonZeroDivisors Λ'') quatJUnit ⟨e i, mem i⟩).symm
      rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum, hz2, mul_zero]
    have hc0 := 𝕆_indep (K := K) Λ'' (fun i => (⟨e i, mem i⟩ : Λ'')) e.linearIndependent c hsum
    have hl : ∀ i, B.repr z i = 0 := by
      intro i
      have h1 : (t : 𝕆 Λ) • B.repr z i = 0 := by rw [← hc i, hc0 i, map_zero]
      rw [Algebra.smul_def] at h1
      exact (mul_eq_zero.1 h1).resolve_left
        ((map_ne_zero_iff _ (IsFractionRing.injective (𝕆 Λ) L)).2 (nonZeroDivisors.coe_ne_zero t))
    exact B.repr.map_eq_zero_iff.1 (Finsupp.ext hl)
  have : IsDomain (L ⊗[K] K') := Function.Injective.isDomain r hr
  exact MulEquiv.isDomain (L ⊗[K] K') (Algebra.TensorProduct.comm K K' L).toMulEquiv

end ArtinAllFieldsProofs.KuranishiAtP
