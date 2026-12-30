import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.WeightSupport
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FactorPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NormalizedDiagonalPreservesLattice
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

lemma le_last (i : Fin D.N) : i ≤ lastIndex₂ D := by
  have := i.isLt
  change i.val ≤ D.N - 1
  omega

def tv (w : PlP D) (π : w.1.adicCompletion D.K) (i : Fac D) : Ql B.p :=
  if h : i.1 = w then i.2.1 (cast (by rw [h]) π) else 1

lemma tv_apply_self (w : PlP D) (π : w.1.adicCompletion D.K) (σ : {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ}) :
    tv w π ⟨w, σ⟩ = σ.1 π := by simp [tv]

lemma uniformizerFactorValue_ne_zero {w : PlP D} {π : w.1.adicCompletion D.K} (hπ : IsUnif π) (i : Fac D) : tv w π i ≠ 0 := by
  by_cases h : i.1 = w
  · obtain ⟨w', σ⟩ := i
    subst h
    rw [tv_apply_self]
    refine (map_ne_zero σ.1).2 fun h0 => ?_
    rw [IsUnif, h0, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  · simp [tv, h]

lemma tv_mem_Zbp_of_isUnif {w : PlP D} {π : w.1.adicCompletion D.K} (hπ : IsUnif π) (i : Fac D) : tv w π i ∈ Zbp B := by
  have h1 : ‖tv w π i‖ ≤ 1 := by
    by_cases h : i.1 = w
    · obtain ⟨w', σ⟩ := i
      subst h
      rw [tv_apply_self]
      refine (norm_map_lt σ.1 σ.2 ?_).le
      rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    · simp [tv, h]
  change Valued.v (tv w π i) ≤ 1
  rw [PadicAlgCl.valuation_def]
  exact_mod_cast h1

lemma factorComponent_val_eq_diagonal {w : PlP D} {π : w.1.adicCompletion D.K} {g : PadicGeneralLinearProduct D} (hπ : IsUnif π) (hg : IsUniformiserDiagonalElement w π g) (i : Fac D) :
    (embeddingFactorHom D i g).val = DiagonalWithOneAt (lastIndex₂ D) (tv w π i) := by
  by_cases h : i.1 = w
  · obtain ⟨w', σ⟩ := i
    subst h
    rw [tv_apply_self]
    by_cases hs : Str D w'.1
    · have hu : Fac.Up (⟨w', σ⟩ : Fac D) := (up_iff _).2 hs
      simp only [embeddingFactorHom, if_pos hu, MonoidHom.comp_apply]
      change (g w').val.map σ.1 = _
      rw [hg.2, Matrix.diagonal_map (map_zero _)]
      simp [DiagonalWithOneAt, hs, apply_ite σ.1]
    · have hu : ¬ Fac.Up (⟨w', σ⟩ : Fac D) := fun e => hs ((up_iff _).1 e)
      simp only [embeddingFactorHom, if_neg hu, MonoidHom.comp_apply]
      change ((Matrix.GeneralLinearGroup.map σ.1 (g w'))⁻¹).valᵀ = _
      rw [Matrix.coe_units_inv]
      change ((g w').val.map σ.1)⁻¹ᵀ = _
      rw [hg.2, Matrix.diagonal_map (map_zero _)]
      have h0 : σ.1 π ≠ 0 := by have := uniformizerFactorValue_ne_zero hπ ⟨w', σ⟩; rwa [tv_apply_self] at this
      rw [Matrix.inv_eq_left_inv (B := DiagonalWithOneAt (lastIndex₂ D) (σ.1 π))]
      · simp [DiagonalWithOneAt]
      · rw [DiagonalWithOneAt, Matrix.diagonal_mul_diagonal]
        rw [← Matrix.diagonal_one]
        congr 1
        funext j
        by_cases hj : j = lastIndex₂ D <;> simp [hj, hs, h0]
  · have h1 : embeddingFactorHom D i g = 1 := by
      by_cases hu : i.Up <;> simp [embeddingFactorHom, hu, hg.1 i.1 h]
    rw [h1]
    simp [DiagonalWithOneAt, tv, h, Matrix.diagonal_one]

def ex (D : Datum B) : ℤ :=
  ∑ i : Fin D.N, if i = lastIndex₂ D then 0 else (B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val)

variable [Fintype (Fac D)]

lemma lowestWeightEigenvalue_eq (w : PlP D) (π : w.1.adicCompletion D.K) : lowestWeightEigenvalue (basic D) w π = ∏ i, tv w π i ^ ex D := by
  rw [lowestWeightEigenvalue, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [finprod_eq_dif]
  by_cases h : i.1 = w
  · rw [dif_pos h, tv, dif_pos h]
    rfl
  · rw [dif_neg h, tv, dif_neg h, _root_.one_zpow]

variable (W0 : BasicWeightData D) (w : PlP D) (π : w.1.adicCompletion D.K) (g : PadicGeneralLinearProduct D)

lemma T_tprod (f : ∀ i : Fac D, TensorPowerDetModel (Ql B.p) D.N W0.m) :
    (lowestWeightEigenvalue (basic D) w π)⁻¹ • WeylModulePadicRepresentation (WFb W0) g (PiTensorProduct.tprod (Ql B.p) f) =
      PiTensorProduct.tprod (Ql B.p) fun i => (tv w π i ^ ex D)⁻¹ • W0.ξ (embeddingFactorHom D i g) (f i) := by
  rw [MultilinearMap.map_smul_univ, Finset.prod_inv_distrib, ← lowestWeightEigenvalue_eq]
  simp only [WeylModulePadicRepresentation, MonoidHom.comp_apply, PiTensorProduct.mapMonoidHom_apply]
  erw [PiTensorProduct.map_tprod]
  rfl

lemma inv_lowestWeightEigenvalue_smul_mem_lattice (hπ : IsUnif π) (hg : IsUniformiserDiagonalElement w π g) (x : AmbientWeightTensorSpace (WFb W0)) (hx : x ∈ WeylModuleLattice (Zbp B) (WFb W0)) :
    (lowestWeightEigenvalue (basic D) w π)⁻¹ • WeylModulePadicRepresentation (WFb W0) g x ∈ WeylModuleLattice (Zbp B) (WFb W0) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨f, hf, rfl⟩
    rw [T_tprod W0 w π g f]
    exact Submodule.subset_span ⟨_, fun i => lat_diag W0 (lastIndex₂ D) le_last (Zbp B) (uniformizerFactorValue_ne_zero hπ i) (tv_mem_Zbp_of_isUnif hπ i)
      (embeddingFactorHom D i g) (factorComponent_val_eq_diagonal hπ hg i) (f i) (hf i), rfl⟩
  · simp
  · intro y z _ _ hy hz
    rw [map_add, smul_add]
    exact add_mem hy hz
  · intro r y _ hy
    rw [Subring.smul_def, map_smul, smul_comm, ← Subring.smul_def]
    exact Submodule.smul_mem _ _ hy

def PureTensorImageFactors₂ (i : Fac D) (F : ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j) : ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j
  | .inl q => (DiagonalWithOneAt (lastIndex₂ D) (tv w π i) *ᵥ (show Fin D.N → Ql B.p from F (.inl q)) : Fin D.N → Ql B.p)
  | .inr _ => ((tv w π i ^ ex D)⁻¹ * ((DiagonalWithOneAt (lastIndex₂ D) (tv w π i)).det ^ (-(W0.k : ℤ)) * (show Ql B.p from F (.inr ()))) : Ql B.p)

omit [Fintype (Fac D)] in
lemma smul_rep_tprod_eq_tprod_pureTensorImageFactors₂ (hπ : IsUnif π) (hg : IsUniformiserDiagonalElement w π g) (i : Fac D) (F : ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j) :
    (tv w π i ^ ex D)⁻¹ • W0.ξ (embeddingFactorHom D i g) (PiTensorProduct.tprod (Ql B.p) F) =
      PiTensorProduct.tprod (Ql B.p) (PureTensorImageFactors₂ W0 w π i F) := by
  rw [WeylData.ξ, tensorPowerDetRep_tprod, factorComponent_val_eq_diagonal hπ hg i]
  generalize hG : (fun j => _ : ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j) = G
  have h := MultilinearMap.map_update_smul (PiTensorProduct.tprod (Ql B.p) (s := TensorModelFactor (Ql B.p) D.N W0.m)) G (.inr ())
    ((tv w π i ^ ex D)⁻¹) (G (.inr ()))
  rw [Function.update_eq_self] at h
  rw [← h]
  congr 1
  funext j
  subst hG
  rcases j with q | u
  · rw [Function.update_of_ne (by simp)]
    rfl
  · rw [Function.update_self]
    rfl

lemma T_pure (hπ : IsUnif π) (hg : IsUniformiserDiagonalElement w π g) (m : ∀ i : Fac D, ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j) :
    (lowestWeightEigenvalue (basic D) w π)⁻¹ • WeylModulePadicRepresentation (WFb W0) g
        (PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (m i)) =
      PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (PureTensorImageFactors₂ W0 w π i (m i)) := by
  refine (T_tprod W0 w π g _).trans ?_
  congr 1
  funext i
  exact smul_rep_tprod_eq_tprod_pureTensorImageFactors₂ W0 w π g hπ hg i (m i)

omit [Fintype (Fac D)] in
lemma pureTensorImageFactors_galois_comm (c : Coef B) (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) (w' : PlP D)
    (σ σ' : {σ : w'.1.adicCompletion D.K →+* Ql B.p // Continuous σ}) (h : (s : Ql B.p →+* Ql B.p).comp σ'.1 = σ.1)
    (F : ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j) :
    PureTensorImageFactors₂ W0 w π ⟨w', σ⟩ (sT s.toRingEquiv.toRingHom F) = sT s.toRingEquiv.toRingHom (PureTensorImageFactors₂ W0 w π ⟨w', σ'⟩ F) := by
  have ht : tv w π ⟨w', σ⟩ = s (tv w π ⟨w', σ'⟩) := by
    by_cases hw : w' = w
    · subst hw
      rw [tv_apply_self, tv_apply_self, ← h]
      rfl
    · simp [tv, hw]
  funext j
  rcases j with q | u
  · funext r
    change (DiagonalWithOneAt (lastIndex₂ D) (tv w π ⟨w', σ⟩) *ᵥ fun r => s ((show Fin D.N → Ql B.p from F (.inl q)) r)) r =
      s ((DiagonalWithOneAt (lastIndex₂ D) (tv w π ⟨w', σ'⟩) *ᵥ (show Fin D.N → Ql B.p from F (.inl q))) r)
    rw [DiagonalWithOneAt, DiagonalWithOneAt, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, map_mul, apply_ite s, map_one, ht]
  · change (tv w π ⟨w', σ⟩ ^ ex D)⁻¹ * ((DiagonalWithOneAt (lastIndex₂ D) (tv w π ⟨w', σ⟩)).det ^ (-(W0.k : ℤ)) * s _) =
      s ((tv w π ⟨w', σ'⟩ ^ ex D)⁻¹ * ((DiagonalWithOneAt (lastIndex₂ D) (tv w π ⟨w', σ'⟩)).det ^ (-(W0.k : ℤ)) * _))
    rw [det_diagonal_eq_pow_pred, det_diagonal_eq_pow_pred, map_mul, map_mul, map_inv₀, map_zpow₀, map_zpow₀, map_pow, ht]

lemma gal_comm (c : Coef B) (hπ : IsUnif π) (hg : IsUniformiserDiagonalElement w π g) (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) (f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0))
    (hf : IsGalV c W0 s f) (x : AmbientWeightTensorSpace (WFb W0)) :
    f ((lowestWeightEigenvalue (basic D) w π)⁻¹ • WeylModulePadicRepresentation (WFb W0) g x) = (lowestWeightEigenvalue (basic D) w π)⁻¹ • WeylModulePadicRepresentation (WFb W0) g (f x) := by
  set T : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0) := (lowestWeightEigenvalue (basic D) w π)⁻¹ • WeylModulePadicRepresentation (WFb W0) g with hT
  change f (T x) = T (f x)
  have hpure : ∀ m : ∀ i : Fac D, ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j,
      f (T (PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (m i))) =
        T (f (PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (m i))) := by
    intro m
    let m' : ∀ i : Fac D, ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j := fun i =>
      if h : ∃ σ', (s : Ql B.p →+* Ql B.p).comp σ'.1 = i.2.1 then sT s.toRingEquiv.toRingHom (m ⟨i.1, h.choose⟩) else m i
    have hm : ∀ (w : PlP D) (σ σ' : {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ}),
        (s : Ql B.p →+* Ql B.p).comp σ'.1 = σ.1 → m' ⟨w, σ⟩ = sT s.toRingEquiv.toRingHom (m ⟨w, σ'⟩) := by
      intro w σ σ' h
      have hex : ∃ σ'' : {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ},
          (s : Ql B.p →+* Ql B.p).comp σ''.1 = σ.1 := ⟨σ', h⟩
      simp only [m', dif_pos hex]
      have : hex.choose = σ' := Subtype.ext (RingHom.ext fun y => s.injective
        (RingHom.congr_fun (hex.choose_spec.trans h.symm) y))
      rw [this]
    have hTe : ∀ z, T z = (lowestWeightEigenvalue (basic D) w π)⁻¹ • WeylModulePadicRepresentation (WFb W0) g z := fun z => LinearMap.congr_fun hT z
    rw [hTe, hTe, T_pure W0 w π g hπ hg m, hf.2 m m' hm]
    refine Eq.trans ?_ (T_pure W0 w π g hπ hg m').symm
    refine hf.2 _ _ fun w' σ σ' h => ?_
    rw [hm w' σ σ' h]
    exact pureTensorImageFactors_galois_comm W0 w π c s w' σ σ' h _
  have hspan : x ∈ Submodule.span (Ql B.p) (Set.range fun m : ∀ i : Fac D, ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j =>
      (PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (m i) : AmbientWeightTensorSpace (WFb W0))) := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r F =>
      refine Submodule.smul_mem _ _ ?_
      have hF : F = fun i => ∑ d, co d (F i) • StandardTensor d := funext fun i => expand (F i)
      rw [hF, MultilinearMap.map_sum]
      refine Submodule.sum_mem _ fun d _ => ?_
      rw [MultilinearMap.map_smul_univ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => StandardTensorFactors (d i), rfl⟩)
    | add y z hy hz => exact add_mem hy hz
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
  · rintro y ⟨m, rfl⟩
    exact hpure m
  · simp
  · intro y z _ _ hy hz
    simp only [map_add, hy, hz]
  · intro r y _ hy
    rw [map_smul, hf.1, hf.1, hy, map_smul]

end ArtinGaloisProofs.NormalizedDiagonalPreservesLattice

namespace ArtinGalois.Fam
open ArtinGaloisProofs.NormalizedDiagonalPreservesLattice

theorem normalisedDiagonalPreservesLattice_holds {B : Base} : NormalisedDiagonalPreservesLattice (B := B) := by
  intro D c W0 w π g _ hπ hg x hx
  have : Fintype (Fac D) := Fintype.ofFinite _
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨hy, hgal⟩
    refine Submodule.subset_span ⟨inv_lowestWeightEigenvalue_smul_mem_lattice W0 w π g hπ hg y hy, fun s f hf => ?_⟩
    rw [LinearMap.smul_apply, gal_comm W0 w π g c hπ hg s f hf, hgal s f hf]
  · simp
  · intro y z _ _ hy hz
    rw [map_add]
    exact add_mem hy hz
  · intro r y _ hy
    rw [Subring.smul_def, map_smul, ← Subring.smul_def]
    exact Submodule.smul_mem _ _ hy

theorem diagonalPreservesLatticeAllBases_holds : DiagonalPreservesLatticeAllBases := fun _ => normalisedDiagonalPreservesLattice_holds

end ArtinGalois.Fam
