import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.PrimeFieldConstants

noncomputable section

namespace PadicSections
namespace G
namespace ConjugatePartnersLevelZero

open HE ConstantsValuationRigidity PartnerTransport PrimeConstantsFixed

variable {p : ℕ} [hp : Fact p.Prime]

theorem gLa_le {K : Type} [Field K] (l : ℕ) (D : Datum K) (hmono : Monotone D.Km) {m m' : ℕ}
    (hm : m ≤ m') (b : ℕ) : GLa l D m' b ≤ (D.Km m).fixingSubgroup :=
  IntermediateField.fixingSubgroup_antitone ((hmono hm).trans le_sup_left)

theorem pairs_conj {K : Type} [Field K] (l : ℕ) (D : Datum K) (hc : (p : D.Om) = 0)
    (hmono : Monotone D.Km) (e1 : D.Om → RatFuncZModClosure p) (he : IsConstantFieldEmbedding p D e1) (t : D.Om) (m m' b : ℕ)
    (hm : m ≤ m') (c : RatFuncZModGaloisGroup p) (S : Set (ValuationSubring K)) (q : GK K × RatFuncZModGaloisGroup p)
    (hq : q ∈ {q : GK K × RatFuncZModGaloisGroup p | q.1 ∈ GLa l D m' b ∧ q.2 ∈ ConstantsFixingSubgroup₂ p D e1 (LevelConstants p l D m' b) ∧
      ∃ u ∈ D.PL, below u ∉ S ∧ ∃ n, CPartner p D e1 t (LevelConstants p l D m' b) q.1 u n q.2}) :
    (q.1, c * q.2 * c⁻¹) ∈ {q : GK K × RatFuncZModGaloisGroup p | q.1 ∈ (D.Km m).fixingSubgroup ∧
      q.2 ∈ ConstantsFixingSubgroup₂ p D e1 (CkP p D) ∧
      ∃ u ∈ D.PL, below u ∉ S ∧ ∃ n, CPartner p D e1 t (CkP p D) q.1 u n q.2} := by
  obtain ⟨hq1, -, u, hu, hus, n, hFr, i, hti, hk, W, hW, cc, hcc, hcv, j, hj, hjr, hjz, hjc⟩ := hq
  refine ⟨gLa_le l D hmono hm b hq1, mem_fixingGroup_primeField D e1 he _, u, hu, hus, n, ?_⟩
  have := partner_transport D e1 t (CkP p D) q.1 u n q.2 c⁻¹ i i W cc j hFr hti
    (fun z hz => hk z (primeField_subset_levelConstants l D hc m' b hz)) hW hcc hcv hj hjr hjc rfl
    (fun z hz => by rw [apply_constantsEmbedding_primeField D e1 he _ z hz]; exact hjz z (primeField_subset_levelConstants l D hc m' b hz))
  simpa using this

theorem conj_mem_levelZero_section {K : Type} [Field K] (l : ℕ) (D : Datum K) (hc : (p : D.Om) = 0)
    (hmono : Monotone D.Km) (e1 : D.Om → RatFuncZModClosure p) (he : IsConstantFieldEmbedding p D e1) (t : D.Om) (m m' b : ℕ)
    (hm : m ≤ m') (g : GK K) (y : RatFuncZModGaloisGroup p) (hy : y ∈ CorrespondenceFibre₂ (PartnerPairLimitSetOfLevel p l D e1 t m' b) g)
    (c : RatFuncZModGaloisGroup p) : c * y * c⁻¹ ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) g := by
  have hy0 : (g, y) ∈ PartnerPairLimitSet p D e1 t (GLa l D m' b) (LevelConstants p l D m' b) := hy
  show (g, c * y * c⁻¹) ∈ PartnerPairLimitSet p D e1 t (D.Km m).fixingSubgroup (CkP p D)
  unfold PartnerPairLimitSet at hy0 ⊢
  refine Set.mem_iInter₂.mpr (fun S hS => ?_)
  have hy' := Set.mem_iInter₂.mp hy0 S hS
  let f : GK K × RatFuncZModGaloisGroup p → GK K × RatFuncZModGaloisGroup p := fun q => (q.1, c * q.2 * c⁻¹)
  have hf : Continuous f := by fun_prop
  have h1 : f (g, y) ∈ f '' closure _ := Set.mem_image_of_mem f hy'
  refine closure_mono ?_ (image_closure_subset_closure_image hf h1)
  rintro _ ⟨q, hq, rfl⟩
  exact pairs_conj l D hc hmono e1 he t m m' b hm c S q hq

end ConjugatePartnersLevelZero
end G
end PadicSections

end
