import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.RetractData
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.OpenIdeals
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Part03
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UniformOperatorLevel
open ArtinGalois.Fam
open ArtinGaloisProofs.NebentypusWeightPart (normDetCharacter_eq Phi Phi_mul Phi_one Phi_one_of_mem fp_ratio fp_mem finite_In local_ratio weightGroup_mem_nhds_of_congr_one)

set_option maxHeartbeats 800000 in
theorem normDetCharacter_ratio {B : Base} (D : Datum B) (U : OpenSubgroup (WeightGroup D)) :
    ∃ c0, 1 ≤ c0 ∧ ∀ n cc, c0 ≤ cc → ∀ u ∈ LevelSubgroup D n cc, ∀ u' ∈ LevelSubgroup D n cc,
      normDetCharacter D (u * u') * (normDetCharacter D u * normDetCharacter D u')⁻¹ ∈ U := by
  have hm : ∀ w : RamanujanSelberg.Pl D.K, ∃ m : ℕ, ∀ (h : ∃ v : D.P, PlaceLiesAbove w v.1) (x : (w.adicCompletionIntegers D.K)ˣ)
      (y : (h.choose.1.adicCompletionIntegers D.F)ˣ),
      Valued.v (((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K) - 1) ≤ WithZero.exp (-(m : ℤ)) →
      IsNorm (D := D) ((x : w.adicCompletionIntegers D.K) : w.adicCompletion D.K)
        ((y : h.choose.1.adicCompletionIntegers D.F) : h.choose.1.adicCompletion D.F) →
      (QuotientGroup.mk (atv h.choose y) : WeightGroup D) ∈ U := by
    intro w
    by_cases h : ∃ v : D.P, PlaceLiesAbove w v.1
    · obtain ⟨k, hk⟩ := weightGroup_mem_nhds_of_congr_one U h.choose
      obtain ⟨_, _, hc3⟩ := locNorm_holds B D h.choose.1 w h.choose.2 h.choose_spec
      obtain ⟨m, hm⟩ := hc3 k
      exact ⟨m, fun _ x y h1 h2 => hk y (hm x y h1 h2)⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose mf hmf using hm
  obtain ⟨M, hM⟩ := ((finite_In (D := D)).image mf).bddAbove
  refine ⟨M + 1, Nat.succ_pos M, fun n cc hcc u hu u' hu' => ?_⟩
  have hcc1 : 1 ≤ cc := by omega
  have hset := (levelSubgroupOpenCompactAllBases_holds B D n cc hcc1).1
  have hJ : ∀ x ∈ LevelSubgroup D n cc, ∀ w, D.LiesAbovePlaceSet₂ D.P w → atW D w x ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
    intro x hx w hw
    have hx' : x ∈ LevelSubgroupConditions D n cc := by rw [← hset]; exact hx
    exact (hx' w).2.1 hw
  have hJi : ∀ x ∈ LevelSubgroup D n cc, ∀ w, D.LiesAbovePlaceSet₂ D.P w → (atW D w x)⁻¹ ∈ BlockCongruenceSubgroup D w (D.N - 1) cc := by
    intro x hx w hw
    rw [← map_inv]; exact hJ _ (inv_mem hx) w hw
  rw [normDetCharacter_eq, normDetCharacter_eq, normDetCharacter_eq, fp_ratio _ finite_In]
  apply fp_mem U.toSubgroup
  intro w hw
  have h : ∃ v : D.P, PlaceLiesAbove w v.1 := by
    obtain ⟨v, hv, hov⟩ := hw
    exact ⟨⟨v, hv⟩, hov⟩
  rw [dif_pos h, dif_pos h, dif_pos h, map_mul]
  have hle : mf w ≤ cc := by
    have := hM ⟨w, hw, rfl⟩
    omega
  refine local_ratio locNorm_holds h hcc1 (hJ u hu w hw) (hJi u hu w hw) (hJ u' hu' w hw) (hJi u' hu' w hw) ?_ ?_
    U.toSubgroup (mf w) hle (hmf w h)
  · rw [← map_mul]; exact hJ _ (mul_mem hu hu') w hw
  · rw [← map_mul]; exact hJi _ (mul_mem hu hu') w hw

set_option maxHeartbeats 800000 in
theorem exists_U {B : Base} (D : Datum B) (c : Coef B) (n j : ℕ) : ∃ U : OpenSubgroup (WeightGroup D),
    ∀ k, ∀ x : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U x = 0 → algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x ∈ aK D c n j k := by
  obtain ⟨-, m, ⟨e⟩⟩ := ArtinGaloisProofs.F8R_S.exists_weightGroup_equiv_padicInt_pi D
  have : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) := by
    have : T2Space (WeightGroup D) := e.toHomeomorph.symm.t2Space
    exact ArtinSoluble.IsFiniteZpModule.of_surjective (e.symm : Multiplicative (Fin m → ℤ_[B.p]) →ₜ* WeightGroup D) e.symm.surjective
  obtain ⟨hc, -⟩ := (ArtinGaloisProofs.F8R_S.ok_of_coefficientRingProperties coefficientRingProperties_holds c).fin
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.OpenIdealsIwasawaAlgebra.exists_open_pow e j
  refine ⟨U, fun k x hx => ?_⟩
  have hle : ArtinSoluble.Iwasawa.augIdeal c.O (U : Set (WeightGroup D)) ≤ (aK D c n j k).comap (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n)) :=
    ArtinSoluble.Iwasawa.augIdeal_le.2 fun g hg => by
      obtain ⟨g', rfl⟩ := hU g hg
      rw [Ideal.mem_comap, map_sub, map_one]
      exact Ideal.mem_sup_left (Ideal.subset_span (Or.inl ⟨g', rfl⟩))
  exact hle (ArtinSoluble.Iwasawa.mem_augIdeal_iff.2 fun V hV => by
    rw [← ArtinSoluble.Iwasawa.transition_proj (show U ≤ V from hV) x, hx, map_zero])

theorem Phi_normDetCharacter {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {U : OpenSubgroup (WeightGroup D)}
    (hU : ∀ x : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U x = 0 → algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x ∈ 𝔞) {u u' : FiniteAdelicGL₁₁ D}
    (hq : normDetCharacter D (u * u') * (normDetCharacter D u * normDetCharacter D u')⁻¹ ∈ U) :
    Phi D c n 𝔞 (normDetCharacter D (u * u')) = Phi D c n 𝔞 (normDetCharacter D u) * Phi D c n 𝔞 (normDetCharacter D u') := by
  rw [← inv_mul_cancel_right (normDetCharacter D (u * u')) (normDetCharacter D u * normDetCharacter D u'), Phi_mul, Phi_one_of_mem hU hq, one_mul,
    Phi_mul]

theorem tw_unif {B : Base} (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (U : OpenSubgroup (WeightGroup D)) :
    ∃ c1, 1 ≤ c1 ∧ ∀ 𝔞 : Ideal (LevelWeightDiamondAlgebra D c n),
      (∀ x : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U x = 0 → algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) x ∈ 𝔞) → ∀ cc, c1 ≤ cc →
      TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1) := by
  obtain ⟨c0, hc0, hq⟩ := normDetCharacter_ratio D U
  refine ⟨c0, hc0, fun 𝔞 hU cc hcc => ?_⟩
  have hcc1 : 1 ≤ cc := hc0.trans hcc
  obtain ⟨l1, lm⟩ := logDetIsHomomorphism_holds B D n cc hcc1
  have key : ∀ u ∈ LevelSubgroup D n cc, ∀ v ∈ LevelSubgroup D n cc,
      inverseNebentypus D c n 𝔞 (u * v) = inverseNebentypus D c n 𝔞 u * inverseNebentypus D c n 𝔞 v := by
    intro u hu v hv
    rw [ArtinGaloisProofs.NebentypusUnitProduct.inverseNebentypus_eq, ArtinGaloisProofs.NebentypusUnitProduct.inverseNebentypus_eq, ArtinGaloisProofs.NebentypusUnitProduct.inverseNebentypus_eq]
    exact ArtinGaloisProofs.NebentypusUnitProduct.units_prod _ _ (Units.ext (Phi_normDetCharacter hU (hq n cc hcc u hu v hv))) (lm u hu v hv)
  have h1 : inverseNebentypus D c n 𝔞 1 = 1 := by
    have := key 1 (one_mem _) 1 (one_mem _)
    rwa [mul_one, left_eq_mul] at this
  apply ArtinGaloisProofs.TwistedLevelAction.twIsAct_of
  · intro u x hx
    exact descendedLatticeIntegralStableAllBases_holds B D c W0 _ (ArtinGaloisProofs.TwistedLevelAction.isIntegralAboveP_of_levelSubgroup levelSubgroupOpenCompactAllBases_holds hcc1 u.2) x hx
  · funext w; simp [pPart]
  · intro u v; funext w; simp [pPart]
  · simpa using h1
  · intro u v; exact key u.1 u.2 v.1 v.2

end ArtinGaloisProofs.UniformOperatorLevel

theorem ArtinGalois.Fam.opUnif_holds : ArtinGalois.Fam.OpUnif := by
  unfold ArtinGalois.Fam.OpUnif
  intro B D c W0 n j
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.UniformOperatorLevel.exists_U D c n j
  obtain ⟨c1, hc1, h⟩ := ArtinGaloisProofs.UniformOperatorLevel.tw_unif D c W0 n U
  exact ⟨c1, fun k cc hcc => ⟨⟨k, U, Ideal.mem_sup_right (Ideal.subset_span rfl), hU k⟩, hc1.trans hcc,
    h _ (hU k) cc hcc⟩⟩
