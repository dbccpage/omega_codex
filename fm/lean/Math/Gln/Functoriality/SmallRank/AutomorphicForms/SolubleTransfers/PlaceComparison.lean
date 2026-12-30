import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.InducedPowerSums
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerInduction
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace InductionAlongTowers
theorem mem_of (I : In) {k : Fld} [NumberField k] (π : CF k) : ∃ p : UC k × ℝ, p.1.1.1 = π.rk ∧
    (π.f.Unitary → p.2 = 0 ∧ ∀ τ, RamanujanSelberg.inf p.1 τ = π.f.inf τ) ∧ ∀ v, (π.f.loc v).Sph → RamanujanSelberg.sph p.1 v ∧
      (RamanujanSelberg.sat p.1 v).map (fun z : ℂ => z * (RamanujanSelberg.q v ^ (-p.2) : ℝ)) = sat (π.f.loc v) := by
  by_cases hu : π.f.Unitary
  · refine ⟨(⟨π.1, π.2, hu⟩, 0), rfl, fun _ => ⟨rfl, fun _ => rfl⟩, fun v s => ⟨s, ?_⟩⟩
    show Multiset.map _ (sat (π.f.loc v)) = _
    simp
  · refine ⟨(⟨⟨π.rk, BaseChangeAndInduction.UnitarityOfLifts.uu π⟩, π.2, BaseChangeAndInduction.UnitarityOfLifts.unitaryNormalisation_unitary π⟩, BaseChangeAndInduction.UnitarityOfLifts.yy π), rfl, fun h => absurd h hu, fun v s => ?_⟩
    have s' := AutomorphicTensorProduct.Sl.sph_abs (BaseChangeAndInduction.UnitarityOfLifts.xu π : ℂ) s
    refine ⟨s', ?_⟩
    have q := AutomorphicTensorProduct.sat_twAbs I π.2 (BaseChangeAndInduction.UnitarityOfLifts.xu π : ℂ) s s'
    have hq : 0 < RamanujanSelberg.q v := lt_trans zero_lt_one (BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v)
    show (sat ((π.f.twAbs (BaseChangeAndInduction.UnitarityOfLifts.xu π)).loc v)).map (fun z : ℂ => z * (RamanujanSelberg.q v ^ (-(-BaseChangeAndInduction.UnitarityOfLifts.xu π)) : ℝ)) = _
    rw [q, Multiset.map_map]
    refine (Multiset.map_congr rfl fun a _ => ?_).trans (Multiset.map_id' _)
    have c0 : ((RamanujanSelberg.q v ^ (BaseChangeAndInduction.UnitarityOfLifts.xu π) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.rpow_pos_of_pos hq _).ne'
    have e : (SymplecticTransfer.qv v : ℂ) ^ (-(BaseChangeAndInduction.UnitarityOfLifts.xu π : ℂ)) = ((RamanujanSelberg.q v ^ (BaseChangeAndInduction.UnitarityOfLifts.xu π) : ℝ) : ℂ)⁻¹ := by
      rw [Complex.cpow_neg, Complex.ofReal_cpow hq.le]
      rfl
    simp only [Function.comp, neg_neg, e]
    field_simp
theorem alg_eq {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (a : Algebra k K) (hi : @RamanujanSelberg.Inc k K a) : a = (incl h).toAlgebra :=
  Algebra.algebra_ext _ _ fun x => Subtype.ext (hi x)
end InductionAlongTowers
theorem InductionAlongTowers.plD (I : In) : PlaceDictionary₃ := by
  intro k K _ _ alg h hi
  obtain rfl := InductionAlongTowers.alg_eq h alg hi
  letI : Algebra k K := (incl h).toAlgebra
  have hu : ∀ w : AutomorphicTensorProduct.Pl K, und h w = w.under (𝓞 k) := fun w => (AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).2 rfl
  refine ⟨fun w => ⟨hu w, BaseChangeAndInduction.Q.fd_eq h w⟩, rfl, ?_, ?_, ?_⟩
  · intro v H
    refine ⟨(BaseChangeAndInduction.Q.ramification_inertia_unramified_place h v).2 fun q hq => ?_, fun P hP e => ?_⟩
    · obtain ⟨w, hw⟩ := (BaseChangeAndInduction.Q.fib h v).surjective ⟨q, hq⟩
      have e : w.1.asIdeal = q := congrArg Subtype.val hw
      rw [← e]
      exact H w.1 ((hu w.1).symm.trans w.2)
    · have : P.IsMaximal := hP
      have st : IsScalarTower k K Qb := .of_algebraMap_eq fun a => rfl
      obtain ⟨w0, ov⟩ : ∃ w0 : AutomorphicTensorProduct.Pl K, P.under (𝓞 K) = w0.asIdeal := ⟨(PolarisedDeformation.pt K P hP).v, (PolarisedDeformation.pt K P hP).ov⟩
      have eu : w0.under (𝓞 k) = v := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        show w0.asIdeal.under (𝓞 k) = v.asIdeal
        rw [← ov, Ideal.under_under, ← e]
        exact (PolarisedDeformation.pt k P hP).ov
      have r := H w0 eu
      rw [← ov, ram_eq, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal] at r
      exact Subgroup.relIndex_eq_one.1 r
  · intro a b v ha hb
    have e : ∑ᶠ w ∈ {w : AutomorphicTensorProduct.Pl K | w.under (𝓞 k) = v}, (b w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 k))) =
        ∑ w ∈ ov h v, (b w).bind (nthRoots (fd h w)) := by
      have s : {w : AutomorphicTensorProduct.Pl K | w.under (𝓞 k) = v} = ((ov h v : Finset _) : Set _) := by
        ext w
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, BaseChangeAndInduction.mem_placesOver₆, hu]
      rw [s, finsum_mem_coe_finset]
      exact Finset.sum_congr rfl fun w _ => by rw [BaseChangeAndInduction.Q.fd_eq h w]
    rw [e]
    constructor
    · intro E
      exact CMBaseChange.eq_sum_bind_nthRoots_of_eulerPolynomial_eq _ b _ (fun w _ => BaseChangeAndInduction.fd_pos h w) (fun w hw c hc e0 => hb w (BaseChangeAndInduction.mem_placesOver₆.1 hw) (e0 ▸ hc)) a
        (fun c hc e0 => ha (e0 ▸ hc)) E
    · intro E
      rw [E, BaseChangeAndInduction.eulerPoly_sum₃]
      exact Finset.prod_congr rfl fun w _ => BaseChangeAndInduction.eulerPoly_bind_nthRoots (BaseChangeAndInduction.fd_pos h w) _
  · intro A
    choose m h1 h2 h3 using (InductionAlongTowers.mem_of I : ∀ π : CF k, _)
    refine ⟨A.map m, ?_, fun hU => ⟨?_, fun τ => ?_⟩, fun v hs => ⟨?_, ?_⟩⟩
    · simp only [RamanujanSelberg.rkS, rank, Multiset.map_map, Function.comp_def]
      congr 1
      exact Multiset.map_congr rfl fun π _ => h1 π
    · intro p hp
      obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hp
      exact (h2 π (hU π hπ)).1
    · rw [RamanujanSelberg.isobaricInfChar, Multiset.bind_map, isobaricInfinitesimalCharacter]
      refine Multiset.bind_congr fun π hπ => ?_
      obtain ⟨a, b⟩ := h2 π (hU π hπ)
      rw [a, b]
      simp
    · intro p hp
      obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hp
      exact (h3 π v (hs π hπ)).1
    · rw [Multiset.bind_map, satI]
      exact Multiset.bind_congr fun π hπ => ((h3 π v (hs π hπ)).2).symm
end SolubleTowers
end
end
section
open NumberField
noncomputable section
namespace SolubleTowers
theorem modelsInAlgClosure_of_towers (F : TwF) : ModelsInAlgClosure := InductionAlongTowers.modelsInAlgClosure_of_admissible F InductionAlongTowers.adm_of
theorem plD (I : AutomorphicTensorProduct.In) : PlaceDictionary₃ := InductionAlongTowers.plD I
theorem aIt (A : CyclicInductionAndBaseChange) (IA : CyclicTransferInfinitesimalCharacters) (F : TwF) : AIt := fun n k K _ _ h ad t B u => InductionAlongTowers.go A IA F n k K t h ad B u
end SolubleTowers
end
end
