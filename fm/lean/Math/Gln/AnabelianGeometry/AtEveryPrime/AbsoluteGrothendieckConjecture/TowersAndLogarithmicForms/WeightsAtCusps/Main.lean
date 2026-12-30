import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.CosetsAndCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightsAtCusps.CuspDistributions
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ Multiplicative

noncomputable section
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

theorem genusZeroCuspWeightNorm_holds_atEveryPrime : AbsoluteGrothendieck.CrossedProductTowers.GenusZeroCuspWeightNormAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ n α β x hyp hNS V g' n' α' β' y hV hM' hC H1 h1 ρ1 hH1 hρ1 w φ hφ1 hφ d0 ν ζ hν hζ
  have hp : 2 ≤ p := hyp.1.1
  have hP : ProP p F := hyp.1.2.2.1
  obtain ⟨hU, -, hW01⟩ := uniformWeightsOfNoStableClass_holds_atEveryPrime p H0 F ρ 0 n α β x hyp hNS
  choose e he he1 _ using hyp.2.2
  obtain ⟨κ, hκ⟩ := hU 1 le_rfl e he he1
  have hrel := weightFunctionRelations_cuspDistribution_atEveryPrime hyp (hW01 rfl) he he1 hκ
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have hy1 : ∀ d, (y d : F) ≠ 1 := fun d h =>
    (grp_cusp_max_atEveryPrime p hp (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP hV) hM' d).1 (Subtype.ext h)
  choose c t hct using hC.1
  choose k hk using fun d => exists_cuspLiesOver V (e (c d)) (he _) (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspDistribution.kap_inj p hyp.2.1 _ _ (he _) (he1 _))
    (hy1 d) (t := t d) (by rw [he1]; exact hct d)
  have hb := cuspCosetMap_bijective_atEveryPrime hp hP hyp.2.1 V hV hM' hC e he he1 c t k hk
  have hn' : 3 ≤ n' := by
    have h3 : Function.Surjective c := fun c0 => by
      obtain ⟨s, hs⟩ := hb.2 (c0, ((1 : F) : F ⧸ V))
      exact ⟨s.1, congrArg Prod.fst hs⟩
    have h4 := Fintype.card_le_of_surjective c h3
    have h5 := hyp.2.1.2.1
    simp only [Fintype.card_fin] at h4
    omega
  have hrule : ∀ (ψ : V →* ℂ_[p]ˣ), IsPPowerOrderChar p V ψ → ∀ (r : ℕ) (ks : Fin r → ℤ), HasCohomologyWeights p ρ V ψ r ks →
      ∑ d, φ d (ψ (y d)) = ((∑ i, ks i - w : ℤ) : ℂ_[p]) := fun ψ hψ r ks hW =>
    hφ (ψ.comp (⊤ : Subgroup V).subtype) r ks
      ⟨hψ.1.comp_continuous continuous_subtype_val, hψ.2.imp fun _ hm v => hm _⟩
      (hasCohomologyWeights_top_of_restrict ρ V h1 ρ1 hH1 hρ1 _ ψ (fun _ => rfl) hW)
  obtain ⟨r1, ks1, hW1⟩ := exists_hasCohomologyWeights_atEveryPrime hyp V hV 1 (isPPowerOrderChar_one₃ V)
  have hw1 := hrule 1 (isPPowerOrderChar_one₃ V) r1 ks1 hW1
  simp only [MonoidHom.one_apply, Units.val_one, hφ1, Finset.sum_const_zero] at hw1
  let T : Fin n' → (V →* ℂ_[p]ˣ) → ℂ_[p] := fun d ψ => κ (c d) ((p ^ k d) • cuspCharacterFunction V ψ (e (c d)) (t d))
  have hsum : ∀ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ → ∑ d, (φ d (ψ (y d)) - T d ψ) = 0 := fun ψ hψ => by
    obtain ⟨r, ks, hW⟩ := exists_hasCohomologyWeights_atEveryPrime hyp V hV ψ hψ
    have e1 := sum_weights_sub_eq_sum_cuspCharacterFunction_atEveryPrime hyp he hκ hV c t k hb ψ hψ hW hW1
    rw [Finset.sum_sub_distrib, hrule ψ hψ r ks hW, ← e1]
    push_cast at hw1 ⊢
    linear_combination -hw1
  let b : Fin n' → ℂ_[p] → ℂ_[p] := fun d u =>
    if h : ∃ ψ : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ ∧ (ψ (y d) : ℂ_[p]) = u then φ d u - T d h.choose else 0
  have hbv : ∀ d (ψ : V →* ℂ_[p]ˣ), IsPPowerOrderChar p V ψ → b d (ψ (y d)) = φ d (ψ (y d)) - T d ψ := fun d ψ hψ => by
    have h : ∃ ψ' : V →* ℂ_[p]ˣ, IsPPowerOrderChar p V ψ' ∧ (ψ' (y d) : ℂ_[p]) = ψ (y d) := ⟨ψ, hψ, rfl⟩
    simp only [b, T, dif_pos h]
    rw [cuspCharacterFunction_congr hV h.choose_spec.1.1 hψ.1 (he _) (hk d) (Units.ext h.choose_spec.2)]
  have hb1 : ∀ d, b d 1 = 0 := fun d => by
    have e1 : cuspCharacterFunction V 1 (e (c d)) (t d) = 0 := LocallyConstant.ext fun a => by
      rw [cuspCharacterFunction_apply hV (isPPowerOrderChar_one₃ V).1 (he _), charInvSubOneExtend]
      split_ifs <;> simp
    have := hbv d 1 (isPPowerOrderChar_one₃ V)
    simpa [T, e1, hφ1] using this
  have hζT : isPPowerRootOfUnity p ζ := ⟨ν, hζ.pow_eq_one⟩
  have hb0 := eq_zero_of_sum_eq_zero_on_roots_of_unity hn' b hb1 (fun z hz hz1 => by
    obtain ⟨ψ, hlc, hm, hψ⟩ := exists_character_with_cusp_values hM' z hz hz1
    rw [← hsum ψ ⟨hlc, hm⟩]
    exact Finset.sum_congr rfl fun d _ => by rw [← hψ d, hbv d ψ ⟨hlc, hm⟩]) d0 hζT
  obtain ⟨d1, h01, -⟩ := exists_ne_ne_of_three_le₂ hn' d0 d0
  obtain ⟨ψ, hlc, hm, hψ⟩ := exists_character_with_cusp_values hM' _ (T_z_of_three_points d0 d1 d1 hζT (isPPowerRootOfUnity_inv hζT) isPPowerRootOfUnity_one)
    (by rw [prod_threePointTuple, mul_one, mul_inv_cancel₀ (ne_zero_of_isPPowerRootOfUnity hζT)])
  have hψ0 : (ψ (y d0) : ℂ_[p]) = ζ := by rw [hψ]; simp [threePointTuple, h01]
  rw [← hψ0, hbv d0 ψ ⟨hlc, hm⟩, hψ0, sub_eq_zero] at hb0
  set w0 : V := ⟨_, ((hk d0).mem _).2 dvd_rfl⟩ with hw0
  have hη : IsPrimitiveRoot (ψ w0 : ℂ_[p]) (p ^ ν) := by
    rw [← hψ0, IsPrimitiveRoot.coe_units_iff] at hζ
    have e1 := orderOf_dvd_of_mem_zpowers (map_mem_zpowers_of_mem_cyc ψ hlc (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.mem_cyc_of_coe_mem_cyc w0 (y d0) (hk d0).gen))
    have e2 := orderOf_dvd_of_mem_zpowers (map_mem_zpowers_of_mem_cyc ψ hlc (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.mem_cyc_of_coe_mem_cyc (y d0) w0 (by
      rw [(hk d0).cyc]; exact ⟨conj_mem_procyclic_conj₂ _ (padicInt_hom_mem_cyc p _ (he _) _), w0.2⟩)))
    rw [IsPrimitiveRoot.coe_units_iff, hζ.eq_orderOf, Nat.dvd_antisymm e1 e2]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq (ψ w0 : ℂ_[p]) (pow_pos (Fact.out : p.Prime).pos (k d0))
  have hξT : isPPowerRootOfUnity p ξ := ⟨k d0 + ν, by rw [pow_add, pow_mul, hξ, hη.pow_eq_one]⟩
  obtain ⟨ω, hω⟩ := AbsoluteGrothendieck.PadicGaloisTowers.CyclotomicTower₂.exists_isPrimitiveRoot_prime_pow₃ (p := p) (k d0)
  have hR := hrel (c d0)
  choose ki hki using fun i : ℕ => hR.add hξT (isPPowerRootOfUnity_pow ⟨k d0, hω.pow_eq_one⟩ i)
  obtain ⟨k', hk'⟩ := hR.pow hξT (p ^ k d0)
  have e3 : φ d0 ζ = κ (c d0) (invPowSubOne (ψ w0 : ℂ_[p])) + ((∑ i ∈ Finset.range (p ^ k d0), ki i - k' : ℤ) : ℂ_[p]) := by
    rw [hb0]
    simp only [T]
    rw [smul_cuspCharacterFunction_eq_sum hV hlc (he _) (hk d0) hξT hξ hω, map_sum, ← hξ]
    simp only [map_sub] at hki hk' ⊢
    simp only [hki, hk', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    ring
  rw [e3]
  exact hR.nrm hν hη _

end

end AbsoluteGrothendieck.CrossedProductTowers.WeightsAtCusps
