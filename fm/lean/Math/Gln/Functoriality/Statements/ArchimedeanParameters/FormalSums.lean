import Gln.Functoriality.Statements.ArchimedeanExactness.TransportStatement
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
open NumberField Complex Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.FormalSumsOnModel
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open AdmissibleField.In (atEm isobaricFamily)
open AutomorphicRepComparison (famC InfPar)
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem real_iff (σ : k ≃+* K) (τ : K →+* ℂ) :
    ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := by
  rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, ComplexEmbedding.isReal_iff]
  constructor
  · intro h
    ext x
    exact congrArg (fun f : K →+* ℂ => f (σ x)) h
  · intro h
    ext x
    have := congrArg (fun f : k →+* ℂ => f (σ.symm x)) h
    simpa using this
theorem card_at (hd : AutomorphicRepComparison.ArchimedeanDictionary) {n : ℕ} (π : Cusp k (Fin n)) (t : k →+* ℂ) : (atEm (famC π) t).card = n :=
  (hd.tr k k (RingEquiv.refl k) n π π (AutomorphicRepresentationsGL.isConj_refl π)).2 t
theorem bind_univ {α : Type} {r : ℕ} (f : Fin r → CF k) (g : CF k → Multiset α) :
    (Finset.univ.val.map f).bind g = ∑ i, g (f i) := by
  rw [Multiset.bind_map]; rfl
theorem realTrace_sum (w : W5) {r : ℕ} (φ : Fin r → RealParameter₃) : trR (∑ i, φ i) = ∑ i, trR (φ i) :=
  map_sum (AddMonoidHom.mk' trR w.2.2.2.2.1 : RealParameter₃ →+ (Quaternion ℝ)ˣ → ℂ) φ Finset.univ
theorem complexTrace_sum (w : W5) {r : ℕ} (φ : Fin r → ComplexParameter₄) : trC (∑ i, φ i) = ∑ i, trC (φ i) :=
  map_sum (AddMonoidHom.mk' trC w.2.2.2.2.2.1 : ComplexParameter₄ →+ (Quaternion ℝ)ˣ → ℂ) φ Finset.univ
theorem conj_complexParameter_sum {r : ℕ} (φ : Fin r → ComplexParameter₄) : AdmissibleField.In.cjC (∑ i, φ i) = ∑ i, AdmissibleField.In.cjC (φ i) :=
  map_sum (Multiset.mapAddMonoidHom fun a : ℤ × ℂ => (-a.1, a.2)) φ Finset.univ
variable {r : ℕ} {m : Fin r → ℕ} (π : ∀ i, Cusp k (Fin (m i))) (hn : ∀ i, 0 < m i)
def isobaricSumOfFamily₂ : AutomorphicTensorProduct.Isob k := Finset.univ.val.map fun i => cf (π i) (hn i)
theorem realParameterOfSum_isobaricSumOfFamily (w : RP k) : realParameterOfSum (isobaricSumOfFamily₂ π hn) w = ∑ i, (π i).parR w := bind_univ _ _
theorem complexParameterOfSum_isobaricSumOfFamily (w : CP k) : coI (isobaricSumOfFamily₂ π hn) w = ∑ i, (π i).parC w := bind_univ _ _
theorem satake_isobaricSumOfFamily (v : AutomorphicTensorProduct.Pl k) : satI (isobaricSumOfFamily₂ π hn) v = ∑ i, AutomorphicTensorProduct.sat ((π i).loc v) := bind_univ _ _
theorem atEm_sum (t : k →+* ℂ) (h : ¬ (InfinitePlace.mk t).IsReal) :
    atEm (isobaricFamily (isobaricSumOfFamily₂ π hn)) t = ∑ i, atEm (famC (π i)) t := by
  simp only [atEm, dif_neg h]
  by_cases e : t = (InfinitePlace.mk t).embedding
  · simp only [if_pos e]
    exact complexParameterOfSum_isobaricSumOfFamily π hn _
  · simp only [if_neg e]
    exact (congrArg AdmissibleField.In.cjC (complexParameterOfSum_isobaricSumOfFamily π hn _)).trans (conj_complexParameter_sum _)
theorem cls_sum (h : ArchimedeanWeilGroupFacts) (τ : K →+* ℂ) (t : k →+* ℂ) (a : ∀ i, ArchimedeanLanglandsParameter.Param τ (m i))
    (ha : ∀ i, InfPar t (a i) (famC (π i))) :
    (∀ g : (InfinitePlace.mk t).IsReal, Cls (Representation.directSum a) (trR (realParameterOfSum (isobaricSumOfFamily₂ π hn) ⟨_, g⟩))) ∧
      (¬ (InfinitePlace.mk t).IsReal → Cls (Representation.directSum a) (trC (atEm (isobaricFamily (isobaricSumOfFamily₂ π hn)) t))) := by
  refine ⟨fun g => ?_, fun g => ?_⟩
  · rw [realParameterOfSum_isobaricSumOfFamily, realTrace_sum h.w5]
    exact h.w4s K τ (Fin r) _ a _ fun i => (ha i).1 g
  · rw [atEm_sum π hn t g, complexTrace_sum h.w5]
    exact h.w4s K τ (Fin r) _ a _ fun i => (ha i).2 g
theorem ae_pull (σ : k ≃+* K) {n : ℕ} (π' : Cusp k (Fin n)) (hn : 0 < n) :
    ∀ᶠ v in cofinite, (π'.loc (plE σ v)).Sph := by
  have a := BaseChangeAndInduction.ae_sph BaseChangeAndInduction.Main.glob ({cf π' hn} : AutomorphicTensorProduct.Isob k)
  have b : ∀ᶠ v in cofinite, (π'.loc v).Sph := a.mono fun v h => h _ (Multiset.mem_singleton_self _)
  exact (plE σ).injective.tendsto_cofinite.eventually b
theorem back (ht : TrS) (σ : k ≃+* K) {n : ℕ} (π' : Cusp k (Fin n)) (hn : 0 < n) (hu : π'.Unitary) :
    ∃ ρ : AutomorphicRepresentation.Rep K n, ρ.Cuspidal ∧ ρ.Unitary ∧ ∀ᶠ v in cofinite, ρ.HasSatakeParameters v (AutomorphicTensorProduct.sat (π'.loc (plE σ v))) := by
  obtain ⟨π0, hj⟩ := (ht k K σ n).2.1 π'
  have hT := (ht k K σ n).2.2 π' π0 hj
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨ρ, hof⟩ := AutomorphicRepComparison.upR K n e he hn π0
  obtain ⟨hc, -, hU, -, -, hS, -⟩ := AutomorphicRepComparison.ofR K n e he hn ρ π0 hof
  refine ⟨ρ, hc, hU.2 (hT.1.1 hu), ?_⟩
  filter_upwards [ae_pull σ π' hn] with v hv
  have s := (hT.2 v).1.1 hv
  exact (hS v _).2 ⟨s, ((hT.2 v).2 s).symm⟩
end ArchimedeanWeilGroup.FormalSumsOnModel
namespace ArchimedeanWeilGroup
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open FormalSumsOnModel
theorem cuspidalRepOnModel_of_dictionary (hd : AutomorphicRepComparison.ArchimedeanDictionary) (ht : TrS) : CuspidalRepOnModel := by
  intro k _ K _ _ σ n π hc hu
  have hn := hc.1
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨π0, hof⟩ := AutomorphicRepComparison.dnR K n e he π hc
  obtain ⟨π', hj⟩ := (ht k K σ n).1 π0
  obtain ⟨-, -, hU, -, -, hS, -⟩ := AutomorphicRepComparison.ofR K n e he hn π π0 hof
  have hT := (ht k K σ n).2.2 π' π0 hj
  refine ⟨π', hn, hT.1.2 (hU.1 hu), ?_, fun τ a => hd.rc AutomorphicRepComparison.e0 AutomorphicRepComparison.e2 AutomorphicRepComparison.ofR k K σ n e π π0 π' τ a hn he hof hj⟩
  filter_upwards [ae_pull σ π' hn] with v hv c
  have s := (hT.2 v).1.1 hv
  rw [hS, (hT.2 v).2 s]
  exact ⟨fun h => h.2.symm ▸ rfl, fun h => ⟨s, h.symm⟩⟩
theorem unitarySumOnModel_of_dictionary (h : ArchimedeanWeilGroupFacts) (hd : AutomorphicRepComparison.ArchimedeanDictionary) (hr : CuspidalRepOnModel) : UnitarySumOnModel := by
  intro k _ K _ _ σ S
  choose π' hn hU hS hR using fun i => hr k K σ (S.m i) (S.σ i) (S.cusp i).1 (S.cusp i).2
  refine ⟨isobaricSumOfFamily₂ π' hn, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    exact hU i
  · filter_upwards [eventually_all.2 hS] with v hv c
    rw [satake_isobaricSumOfFamily]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact Finset.sum_congr rfl fun i _ => (hv i _).1 (hb i)
    · rintro rfl
      exact ⟨_, fun i => (hv i _).2 rfl, rfl⟩
  · intro τ V _ _ R
    constructor
    · rintro ⟨a, ha, ⟨E⟩⟩
      have c := cls_sum π' hn h τ _ a fun i => (hR i τ (a i)).1 (ha i)
      exact ⟨fun g => ((h.w4a K τ _ _ _ (c.1 g)).2.2.2.2 V R).1 ⟨E.symm⟩,
        fun g => ((h.w4a K τ _ _ _ (c.2 g)).2.2.2.2 V R).1 ⟨E.symm⟩⟩
    · rintro ⟨hA, hB⟩
      have ex : ∀ i, ∃ a : ArchimedeanLanglandsParameter.Param τ (S.m i), AutomorphicRepComparison.InfPar (τ.comp σ.toRingHom) a (AutomorphicRepComparison.famC (π' i)) := fun i =>
        (hd.ex k K τ _ (S.m i) _ (real_iff σ τ)).1 (card_at hd (π' i) _)
      choose a ha using ex
      refine ⟨a, fun i => (hR i τ (a i)).2 (ha i), ?_⟩
      have c := cls_sum π' hn h τ _ a ha
      by_cases g : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal
      · exact h.w2 K τ V R _ _ _ (hA g) (c.1 g)
      · exact h.w2 K τ V R _ _ _ (hB g) (c.2 g)
theorem unitarySumFromIsobaric_of_transport (ht : TrS) : UnitarySumFromIsobaric := by
  intro k _ K _ _ σ A hA
  have key := fun i : Fin A.toList.length =>
    back ht σ (A.toList[i.1]).f (A.toList[i.1]).2 (hA _ (Multiset.mem_toList.1 (List.getElem_mem _)))
  choose ρ c u s using key
  refine ⟨⟨A.toList.length, fun i => (A.toList[i.1]).rk, ρ, fun i => ⟨c i, u i⟩⟩, ?_⟩
  filter_upwards [eventually_all.2 s] with v hv
  refine ⟨fun i => AutomorphicTensorProduct.sat ((A.toList[i.1]).f.loc (plE σ v)), hv, ?_⟩
  show (A.map fun π => AutomorphicTensorProduct.sat (π.f.loc (plE σ v))).sum = _
  rw [← Multiset.sum_map_toList, ← Fin.sum_univ_fun_getElem]
end ArchimedeanWeilGroup
end
