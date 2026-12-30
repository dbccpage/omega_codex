import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DegreeDecomposition.DoubleCosetProducts
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.DegreeDecomposition
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetDisjointPlaces
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.CuspidalCohomologyInputs ArtinGalois.Aut
open ArtinGaloisProofs.DoubleCosetLeftReps (loc localComponent_loc_self localComponent_loc_of_ne)
open ArtinGaloisProofs.GlobalHeckeOperator (comp_eq)

theorem exists_functional {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (y : M ⊗[ℂ] N) (hy : y ≠ 0) :
    ∃ φ : M →ₗ[ℂ] ℂ, TensorProduct.lid ℂ N (TensorProduct.map φ LinearMap.id y) ≠ 0 := by
  by_contra h
  push Not at h
  let b := Module.Free.chooseBasis ℂ M
  have key : ∀ (z : M ⊗[ℂ] N) j, TensorProduct.equivFinsuppOfBasisLeft b z j =
      TensorProduct.lid ℂ N (TensorProduct.map (b.coord j) LinearMap.id z) := by
    intro z j
    induction z with
    | zero => simp
    | tmul m n => simp
    | add a c ha hc => simp [map_add, ha, hc]
  apply hy
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  exact Finsupp.ext fun j => (key y j).trans (h _)

theorem lid_natural {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (φ : M →ₗ[ℂ] ℂ) (T : N →ₗ[ℂ] N) (y : M ⊗[ℂ] N) :
    TensorProduct.lid ℂ N (TensorProduct.map φ LinearMap.id (TensorProduct.map LinearMap.id T y)) =
      T (TensorProduct.lid ℂ N (TensorProduct.map φ LinearMap.id y)) := by
  induction y with
  | zero => simp
  | tmul m n => simp
  | add a c ha hc => simp [map_add, ha, hc]

theorem step_comm {H Hb M N : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup Hb] [Module ℂ Hb] [AddCommGroup M]
    [Module ℂ M] [AddCommGroup N] [Module ℂ N] {G : Submodule ℂ H} {Gb : Submodule ℂ Hb} (e : G ≃ₗ[ℂ] M ⊗[ℂ] N)
    (eb : Gb ≃ₗ[ℂ] N) (φ : M →ₗ[ℂ] ℂ) (L : H →ₗ[ℂ] Hb) (E : H →ₗ[ℂ] H) (Eb : Hb →ₗ[ℂ] Hb) (T : N →ₗ[ℂ] N)
    (hL : ∀ x : G, L x.1 = (eb.symm (TensorProduct.lid ℂ N (TensorProduct.map φ LinearMap.id (e x))) : Hb))
    (he : ∀ y, E (e.symm y : H) = (e.symm (TensorProduct.map LinearMap.id T y) : H))
    (heb : ∀ y, Eb (eb.symm y : Hb) = (eb.symm (T y) : Hb)) (y : H) (hy : y ∈ G) :
    E y ∈ G ∧ L (E y) = Eb (L y) := by
  have k1 := he (e ⟨y, hy⟩)
  rw [LinearEquiv.symm_apply_apply] at k1
  refine ⟨by rw [k1]; exact Submodule.coe_mem _, ?_⟩
  rw [k1, hL, LinearEquiv.apply_symm_apply, hL ⟨y, hy⟩, heb, lid_natural]

theorem degTr_of (hD : DegDec) (h2 : ∀ {B : Base} (D : Datum B), ArtinGalois.CuspidalCohomologyInputs.BottomDegreeDescription D) : ArtinGalois.Fam.DegTr := by
  unfold ArtinGalois.Fam.DegTr
  intro B D lam V _ _ σ hσ U Uw S g A hn hL hsph hsat i z hz hz0
  have hne : GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥ := fun h => hz0 (by simpa [h] using hz)
  obtain ⟨-, hwt, hfix⟩ := h2 D lam σ hσ U Uw S g A hn hL.2.1 hL hsph hsat
  choose σw hσw using fun w => ArtinGalois.CuspidalOccurrence.locEx_holds D g hn hsph w
  obtain ⟨eb, heb⟩ := hfix σw hσw (hwt ⟨i, hne⟩)
  obtain ⟨M, _, _, e, he⟩ := hD D lam σ hσ U Uw S g A hn hL.2.1 hL hsph hsat i hne σw hσw
  obtain ⟨φ, hφ⟩ := exists_functional (e ⟨z, hz⟩) fun h => hz0 (congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff e).1 h))
  let L0 : GeneralisedHeckeEigenspace₂ D U σ S A i →ₗ[ℂ] HcV D U σ D.β := (GeneralisedHeckeEigenspace₂ D U σ S A D.β).subtype ∘ₗ eb.symm.toLinearMap ∘ₗ
    (TensorProduct.lid ℂ _).toLinearMap ∘ₗ (TensorProduct.map φ LinearMap.id) ∘ₗ e.toLinearMap
  obtain ⟨L, hLe⟩ := LinearMap.exists_extend L0
  have Lx : ∀ x : GeneralisedHeckeEigenspace₂ D U σ S A i, L x.1 =
      (eb.symm (TensorProduct.lid ℂ _ (TensorProduct.map φ LinearMap.id (e x))) : HcV D U σ D.β) :=
    fun x => LinearMap.congr_fun hLe x
  refine ⟨L, ?_, fun x hx => ?_, ?_⟩
  · intro h0
    rw [Lx ⟨z, hz⟩, Submodule.coe_eq_zero, LinearEquiv.map_eq_zero_iff] at h0
    exact hφ h0
  · rw [Lx ⟨x, hx⟩]; exact Submodule.coe_mem _
  suffices key : ∀ (s : Finset (RamanujanSelberg.Pl D.K)), (s : Set (RamanujanSelberg.Pl D.K)) ⊆ S → ∀ t : FiniteAdelicGL₁₁ D,
      (∀ w, w ∉ s → atW D w t ∈ Uw w) → ∀ ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ), IsDoubleCosetHeckeOperator₃ D U σ t ψ →
      ∀ x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i, CohomologyEndomorphism₂ D U σ ψ i x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ∧ L (CohomologyEndomorphism₂ D U σ ψ i x) = CohomologyEndomorphism₂ D U σ ψ D.β (L x) by
    intro t ψ ht hψ
    refine key hL.2.1.toFinset (by simp) t (fun w hw => ?_) ψ hψ
    obtain ⟨h, hh, he'⟩ := ht w (fun h => hw (hL.2.1.mem_toFinset.2 h))
    rwa [show atW D w t = h from Units.ext (he'.trans (comp_eq D t w)).symm]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ t ht ψ hψ x hx
    have hm : t ∈ U := (ArtinGaloisProofs.GlobalHeckeOperator.mem_U D hL.1 t).2 fun w => ht w (by simp)
    rw [cohomologyEnd_apply_of_mem_level hm hψ, cohomologyEnd_apply_of_mem_level hm hψ]
    exact ⟨hx, rfl⟩
  | insert w s hws ih =>
    intro hsub t ht ψ hψ
    rw [Finset.coe_insert, Set.insert_subset_iff] at hsub
    let t1 : FiniteAdelicGL₁₁ D := loc w D.N (atW D w t)
    let t2 : FiniteAdelicGL₁₁ D := t1⁻¹ * t
    have a1 : ∀ v, v ≠ w → atW D v t1 = 1 := fun v hv => localComponent_loc_of_ne hv _
    have a2 : atW D w t2 = 1 := by simp [t2, t1, localComponent_loc_self]
    obtain ⟨ψ1, h1⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U Uw S hL t1
    obtain ⟨ψ2, h2'⟩ := ArtinGalois.CuspidalOccurrence.globalHeckeOperatorExists_holds D σ U Uw S hL t2
    have ht2 : ∀ v, v ∉ s → atW D v t2 ∈ Uw v := by
      intro v hv
      by_cases hvw : v = w
      · subst hvw; rw [a2]; exact (Uw v).one_mem
      · simp only [t2, map_mul, map_inv, a1 v hvw, inv_one, one_mul]
        exact ht v (by simp [hvw, hv])
    have hprod : IsDoubleCosetHeckeOperator₃ D U σ (t1 * t2) (ψ2 ≫ ψ1) := isHecke_mul₂ hL w t1 t2 a1 a2 h1 h2'
    rw [show t1 * t2 = t from mul_inv_cancel_left t1 t] at hprod
    obtain rfl := isHecke_unique hψ hprod
    obtain ⟨Tw, hTw⟩ := localHeckeResCorIdentity_ex (σw w) (Uw w) (hL.2.2.2.1 w).1 (hL.2.2.2.1 w).2 (atW D w t)
    let w' : hL.2.1.toFinset := ⟨w, hL.2.1.mem_toFinset.2 hsub.1⟩
    have c1 : ∀ v : RamanujanSelberg.Pl D.K, v ≠ w'.1 → comp D t1 v = 1 := fun v hv => by rw [comp_eq, a1 v hv]; rfl
    have c2 : comp D t1 w'.1 = (atW D w t).val := by rw [comp_eq]; exact congrArg Units.val (localComponent_loc_self w _)
    intro x hx
    obtain ⟨hy, hLy⟩ := ih hsub.2 t2 ht2 ψ2 h2' x hx
    rw [cohomologyEnd_comp, cohomologyEnd_comp, ← hLy]
    exact step_comm e eb φ L (CohomologyEndomorphism₂ D U σ ψ1 i) (CohomologyEndomorphism₂ D U σ ψ1 D.β) _ Lx (he w' t1 (atW D w t) ψ1 Tw c1 c2 h1 hTw)
      (heb w' t1 (atW D w t) ψ1 Tw c1 c2 h1 hTw) _ hy

end ArtinGaloisProofs.DoubleCosetDisjointPlaces
