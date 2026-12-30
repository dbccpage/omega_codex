import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystem
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.CommutingEndomorphismGrowth
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.IntermediateStatements
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.WeakTensorSatake
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TensorProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.NumberFieldModels
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
open CharactersWithLocalConditions (Fld)
section
variable (K : Type) [Field K] [NumberField K]
def TemperedTensorProducts : Prop := ∀ A B : UC K, RamanujanSelberg.IsTemperedAlmostEverywhere₄ A → RamanujanSelberg.IsTemperedAlmostEverywhere₄ B → ∃ S : Multiset (UC K),
  (∀ᶠ v in cofinite, S.bind (sat · v) = tn (sat A v) (sat B v)) ∧
  ∀ τ, S.bind (inf · τ) = (inf A τ).bind fun z => (inf B τ).map (z + ·)
def SatakeTensorDeterminesPairing : Prop := ∀ S T S' T' : Multiset (UC K), (∀ᶠ v in cofinite, tn (S.bind (sat · v)) ((T.bind (sat · v)).map (·⁻¹)) =
  tn (S'.bind (sat · v)) ((T'.bind (sat · v)).map (·⁻¹))) → prC S T = prC S' T'
def TrivialDualCentralCharacterExist : Prop := (∀ᶠ v in cofinite, sat (UC.one K) v = {1}) ∧ ∀ A : UC K,
  (∃ B : UC K, ∀ᶠ v in cofinite, sat B v = (sat A v).map (·⁻¹)) ∧ ∃ B : UC K, ∀ᶠ v in cofinite, sat B v = {(sat A v).prod}
def StandardLFunctionRegularNonvanishing : Prop := ∀ A : UC K, 2 ≤ A.1.1 ∨ ((¬ ∀ᶠ v in cofinite, sat A v = {1}) ∧
  ∃ r : ℕ, 0 < r ∧ ∀ᶠ v in cofinite, ∀ z ∈ sat A v, z ^ r = 1) → Nice (PlaceNorm₃ K) (sat A) 0
def TemperedCalculus : Prop := TemperedTensorProducts K ∧ SatakeTensorDeterminesPairing K ∧ (∃ o : UC K, ∀ᶠ v in cofinite, sat o v = {1}) ∧ (∀ A : UC K,
  (∃ B : UC K, ∀ᶠ v in cofinite, sat B v = (sat A v).map (·⁻¹)) ∧ ∃ B : UC K, ∀ᶠ v in cofinite, sat B v = {(sat A v).prod}) ∧
  StandardLFunctionRegularNonvanishing K ∧ R3 K
end
def TemperedTensorOfInputs : Prop := TensorProductLocalParameters.T2 → TotallyRealFunctoriality.SatakeTensorOverCMFields → CMBaseChange.Uni → ArchimedeanWhittakerTheory.WeakTensorInfinitesimalCharacter → (∀ (F : Fld) [NumberField F] [IsTotallyReal F], R2 F) →
  ∀ (k : Fld) [NumberField k], TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → TemperedTensorProducts k
def UnitaryCuspidalCalculusOfPair : Prop := ArtinSatoTate.Pair → ∀ (k : Fld) [NumberField k], SatakeTensorDeterminesPairing k ∧ TrivialDualCentralCharacterExist k ∧ StandardLFunctionRegularNonvanishing k
def TemperedCalculusTransport : Prop := Tr → ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K), TemperedCalculus k → TemperedCalculus K
def TotallyRealCMModelsLowRank : Prop := TotallyRealFunctorialityTheorem → (∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F ∨ IsCMField F →
    ∃ (k : Fld) (_ : NumberField k), TotallyRealFunctoriality.IsTotallyRealOrCM₂ k ∧ Nonempty (k ≃+* F))
def SysOf : Prop := DnF → Up → RkL → ∀ (K : Type) [Field K] [NumberField K], TemperedCalculus K → Nonempty (Sys K)
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg
open CharactersWithLocalConditions (Fld)
namespace TemperedTensorCases
variable {k : Fld} [NumberField k]
theorem lift (B : AutomorphicTensorProduct.Isob k) (u : AutomorphicTensorProduct.Unit B) : ∃ S : Multiset (UC k), S.map TotallyRealFunctoriality.ofUnitaryCusp = B := by
  refine ⟨B.attach.map fun p => ⟨p.1.1, p.1.2, u p.1 p.2⟩, ?_⟩
  exact (Multiset.map_map _ _ _).trans ((Multiset.map_congr rfl fun p _ => rfl).trans (Multiset.attach_map_val B))
theorem isobaricSatake_map_ofUnitaryCusp (S : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.satI (S.map TotallyRealFunctoriality.ofUnitaryCusp) v = S.bind (sat · v) := by
  rw [AutomorphicTensorProduct.satI, Multiset.bind_map]; rfl
theorem archimedeanParam_map_ofUnitaryCusp (S : Multiset (UC k)) (τ : k →+* ℂ) : BaseChangeAndInduction.isobaricInfinitesimalCharacter (S.map TotallyRealFunctoriality.ofUnitaryCusp) τ = S.bind (inf · τ) := by
  rw [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.bind_map]; rfl
theorem isobaricSatake_singleton_ofUnitaryCusp (π : UC k) (v : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.satI {TotallyRealFunctoriality.ofUnitaryCusp π} v = sat π v := Multiset.singleton_bind _ _
theorem archimedeanParam_singleton_ofUnitaryCusp (π : UC k) (τ : k →+* ℂ) : BaseChangeAndInduction.isobaricInfinitesimalCharacter {TotallyRealFunctoriality.ofUnitaryCusp π} τ = inf π τ := Multiset.singleton_bind _ _
theorem spherical_singleton_ofUnitaryCusp {π : UC k} {v : AutomorphicTensorProduct.Pl k} (h : sph π v) : AutomorphicTensorProduct.SphI {TotallyRealFunctoriality.ofUnitaryCusp π} v := fun p hp => by
  rw [Multiset.mem_singleton] at hp; subst hp; exact h
theorem eventually_cofinite_conjPlace₄ [IsCMField k] {P : AutomorphicTensorProduct.Pl k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ v in cofinite, P (AutomorphicTensorProduct.cv v) := by
  rw [eventually_cofinite] at h ⊢
  exact h.preimage fun a _ b _ e => by rw [← AutomorphicTensorProduct.conjPlace_conjPlace₂ a, e, AutomorphicTensorProduct.conjPlace_conjPlace₂]
theorem tr_case (h : R2 k) : TemperedTensorProducts k := fun A B hA hB => by
  obtain ⟨S, sp, hS⟩ := h A B
  obtain ⟨u, hi⟩ := hS (Or.inl hA)
  refine ⟨S.map Prod.fst, (hA.and hB).mono fun v e => ?_, fun τ => ?_⟩
  · have := (sp v e.1.1 e.2.1).2
    refine Eq.trans ?_ this.symm
    rw [Multiset.bind_map]
    refine Multiset.bind_congr fun p hp => ?_
    simp [u p hp]
  · rw [← hi τ, Multiset.bind_map, isobaricInfChar]
    refine Multiset.bind_congr fun p hp => ?_
    simp [u p hp]
theorem cm_case [IsCMField k] (t1 : TotallyRealFunctoriality.SatakeTensorOverCMFields) (un : CMBaseChange.Uni) (it : ArchimedeanWhittakerTheory.WeakTensorInfinitesimalCharacter) : TemperedTensorProducts k := fun A B hA hB => by
  obtain ⟨C, -, sp, -⟩ := t1 k {TotallyRealFunctoriality.ofUnitaryCusp A} {TotallyRealFunctoriality.ofUnitaryCusp B} (TotallyRealFunctoriality.unitary_singleton_unitaryCusp A) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp B)
  have w : AutomorphicTensorProduct.IsWeakTensorProduct₂ {TotallyRealFunctoriality.ofUnitaryCusp A} {TotallyRealFunctoriality.ofUnitaryCusp B} C :=
    (((hA.and hB).and (eventually_cofinite_conjPlace₄ (PolarisedDeformation.mm2.sph_ae' _)))).mono fun v e =>
      (sp v e.2 (spherical_singleton_ofUnitaryCusp e.1.1.1) (spherical_singleton_ofUnitaryCusp e.1.2.1)).2
  have tp : CMBaseChange.IsTemperedAlmostEverywhere₃ ({TotallyRealFunctoriality.ofUnitaryCusp A} : AutomorphicTensorProduct.Isob k) := hA.mono fun v e =>
    ⟨spherical_singleton_ofUnitaryCusp e.1, fun a ha => e.2 a (by rwa [isobaricSatake_singleton_ofUnitaryCusp] at ha)⟩
  have uC := un k _ _ C (TotallyRealFunctoriality.unitary_singleton_unitaryCusp A) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp B) tp w
  obtain ⟨S, rfl⟩ := lift C uC
  refine ⟨S, w.mono fun v e => ?_, fun τ => ?_⟩
  · rw [isobaricSatake_map_ofUnitaryCusp, isobaricSatake_singleton_ofUnitaryCusp, isobaricSatake_singleton_ofUnitaryCusp] at e; exact e
  · have := it k _ _ _ (TotallyRealFunctoriality.unitary_singleton_unitaryCusp A) (TotallyRealFunctoriality.unitary_singleton_unitaryCusp B) uC w τ
    rwa [archimedeanParam_map_ofUnitaryCusp, archimedeanParam_singleton_ofUnitaryCusp, archimedeanParam_singleton_ofUnitaryCusp] at this
end TemperedTensorCases
theorem temperedTensorOfInputs_holds : TemperedTensorOfInputs := fun _ t1 un it r k _ h => by
  rcases h with h | h
  · exact TemperedTensorCases.tr_case (r k)
  · exact TemperedTensorCases.cm_case t1 un it
theorem modQ : TotallyRealCMModelsLowRank := fun _ F _ _ h => by
  obtain ⟨f, k, _, _, nk, _, s, σ, -, -, hr, hc⟩ := RamanujanSelberg.mod.1 ℚ F
  exact ⟨k, nk, h.imp hr hc, ⟨σ⟩⟩
end CyclicBaseChange
end
end
