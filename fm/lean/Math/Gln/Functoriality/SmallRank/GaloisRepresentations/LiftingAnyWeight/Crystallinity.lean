import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.LocalConditionAtEll
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.AutomorphicModule
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Crystallinity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ResidualFields

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace AutomorphyLifting.X
open AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
open AutomorphyLifting.X.SphericalBoxOccurrence

theorem minimalSystemAnyWeightDeepLevel_of_finiteIndex (hU : AutomorphyLifting.E.UnitaryFormsExistEveryRank) (hA : AutomorphyLifting.X.AutOfW) (hS : AutomorphyLifting.E.T.TaylorWilesSystemExistsEveryRank) (hO : AutomorphyLifting.E.T.Out0) (hF : _root_.TameTaylorWilesSystems.T.FinIdx)
    (hAt : AutomorphyLifting.E.At) (hG : BaseChangeAndInduction.Glob) (hFl : PolarisedDeformation.K.Fl) : MinimalSystemAnyWeightDeepLevel := by
  intro l a _ K _ ι wt π' R' D T lo hi hrg hw hbf hatt hIrrK hDv hDne hsph hCov hBox
  have ha : 0 < a := lt_trans zero_lt_one hrg.one
  have hfk : FiniteDimensional ℚ K := inferInstance
  have hu : π'.Unitary := hrg.conjSelfDual₂.1
  obtain ⟨Q, hq⟩ := _root_.TameTaylorWilesSystems.A2.exists_placeRepresentatives (T := ∅) (D := ∅) (W := D) hbf.fd hFl
    ⟨by simp, by simp, ⟨∅, by simp⟩, by simp⟩ (_root_.TameTaylorWilesSystems.A2.IsStableSplitPrimeSet.isStableSplitPrimeSet_of_dividing hDv) (by simp) (by simp) (by simp)
  obtain ⟨𝒢, -, -, h𝒢⟩ := hU l a K ι hrg.one hbf
  obtain ⟨𝒟⟩ := h𝒢 wt (AutomorphyLifting.AdmissibleWeightFixedVector.wtOk_of_conjSelfDual hrg.conjSelfDual₂ hw)
  have hm : ∀ w : Pl K, ∃ m, ∀ m', m ≤ m' → ∀ ψ : Gv w a → ℂ, (∀ g, ψ g = 1) →
      Iso (π'.loc w).π (SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) m') ψ ≠ ⊥ := fun w => UnitaryFormTowers.iso_deep (hG K a π' w ha).1
  choose mf hmf using hm
  set M := 1 + Q.sup mf
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  set J : ∀ w : Pl K, Subgroup (Gv w a) := fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) M
  obtain ⟨P₀, hP₀⟩ := hDne
  obtain ⟨w₀, hw₀, P₁, o₁, -⟩ := hq.cov P₀ hP₀
  have l₀ : (l : 𝓞 K) ∉ w₀.asIdeal := fun h => hDv.ne P₁ (hq.mem w₀ hw₀ P₁ o₁) ((UnitaryFormTowers.natCast_mem_iff_of_liesOver o₁ l).2 h)
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E₂, hE₂, hξ₂⟩ := 𝒟.int
  have hE₃ : FiniteDimensional ℚ_[l] (E₁ ⊔ E₂ : Cf l) := IntermediateField.finiteDimensional_sup E₁ E₂
  obtain ⟨E₀, hE₃₀, hE₀, -, hE₀'⟩ := HeckeEigensystems.exists_field K hfk hatt.1 (E₁ ⊔ E₂) hE₃ ∅ (2 ^ a)
  refine ⟨E₀, hE₀, fun E hE hRes => ?_⟩
  have hfE := hRes.fd
  have up : ∀ {E' : Cf l} {x : Ql l}, E' ≤ E₁ ⊔ E₂ → x ∈ OE E' → x ∈ OE E := fun h hx => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 hx
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (hE₃₀ (h this.1)), this.2⟩
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => up le_sup_left (hρ₁ g i j)
  have hξE : ∀ u ∈ 𝒢.U, ∀ i j, 𝒟.ξ u i j ∈ OE E := fun u hu i j => up le_sup_right (hξ₂ u hu i j)
  have hsm := UnitaryFormTowers.small 𝒢 E Q hq.gd hM1 hw₀ l₀
  have hTm : ∀ P ∈ T, P.IsMaximal := hRes.reps.1
  have hHT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q := fun P hP ho => by
    obtain ⟨h1, h2⟩ := (hCov P hP).1 ho
    exact ⟨fun P' hP' => absurd hP' (Finset.notMem_empty _), h2, fun w hw hov => h1 (hq.mem w hw P hov)⟩
  obtain ⟨D', -, hDp, hη⟩ := hA l a K ι T 𝒢 wt 𝒟 Q J E hrg.one hbf.fd (fun P hP ho => (hHT P hP ho).2) hTm hfE
    hρE hξE hsm hq.gd
  set η : ∀ w : Pl K, Gv w a → OE E := fun _ _ => 1
  have hAdm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)) :=
    ⟨fun w hw => ⟨hq.gd w hw, UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx M, by simp [η], fun _ _ _ _ => by simp [η], M, UnitaryFormTowers.principalCongruence_le_principalCongruenceGL M,
      fun _ _ => by simp [η]⟩, hq.apart⟩
  obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη η hAdm
  let A : AutomorphicModuleDataAnyWeight 𝒢 𝒟 Q J D' η := ⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2⟩
  have hQl : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P' := fun w hw P' h => hDv.ne P' (hq.mem w hw P' h)
  obtain ⟨y₀, hgy, hy₀⟩ := 𝒟.desc π' ⟨hrg.conjSelfDual₂, hw, fun P hP hn => hsph P hP fun h => hn (hDv.spl P h)⟩
  have hglob := 𝒟.glob y₀ Q J (fun w g => (η w g : Ql l)) hgy hAdm (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [hy₀]
    exact hmf w M ((Finset.le_sup hw).trans (Nat.le_add_left _ _)) _ fun _ => by simp [η]
  · rw [hy₀]
    obtain ⟨P, hP⟩ := S1.exists_liesOver₂ w
    obtain ⟨h1, h2⟩ := hsph P hP.1 (hq.back w P hP hgd hap).2
    rwa [S1.place_eq_of_over hP h1] at h2
  set x₀ := A.e.symm y₀
  have hex : A.e x₀ = y₀ := A.e.apply_symm_apply y₀
  have hocc : A.𝒜.OccursAtLevel ∅ 0 1 x₀ := (anyWeight_occurs_empty_iff hDp A x₀).2 (by rw [hex]; exact hglob)
  have hAx : IsAttachedHalfExponent π' ι (hf a) (A.𝒜.r x₀) := by
    have := 𝒟.att y₀ hgy
    rwa [hy₀, ← hex, ← A.hr] at this
  obtain ⟨-, hgi, hri⟩ := ((hAt l a K ι π' (hf a) R').2 ha hu hatt).2.2.2.1 _ hAx
  have hIso₀ := hgi (TensorProductLifting.irr_gen hIrrK)
  obtain ⟨X, hX⟩ := hri hIrrK
  have hCg : HasSameResidualTraces K (red R') (A.𝒜.r x₀) := HeckeEigensystems.cg_conj X hX fun _ _ => rfl
  obtain ⟨hE₀a, hE₀b⟩ := hE₀' E hE hfE
  obtain ⟨d, M₀, hSys, hM⟩ := hS l a E (PolarisedDeformation.kp K) K T (red R') 𝒢.Γ (𝒢.D.levelAtPlaces Q J) 𝒢.Δ D' _ Unit
    (fun _ => A.τ) (fun _ => A.𝒜) (fun _ P σ => (l : Zb) ∈ P → IsCrystallineWeightsIn a lo hi K P σ) hRes hE₀a hE₀b
    (fun _ _ u _ i j => by simp)
    (fun _ x Q' b χ hB hocc' σ hσ hiso P hPT hl =>
      isCrystallineWeightsIn_of_occurs hF hO hAt hbf hrg.one hBox hHT hDp hAdm hQl A hB hocc' hσ (MinimalSystemOccurrence.irr_lift hIrrK hσ) hiso hPT hl)
    ⟨(), x₀, hocc, hCg⟩
  obtain ⟨h1, h2⟩ := hM ()
  refine ⟨d, M₀, hSys, ?_, fun z => ?_⟩
  · obtain ⟨z, hz⟩ := h2 x₀ hocc hCg
    exact ⟨z, HeckeEigensystems.iso_trans hIso₀ (HeckeEigensystems.iso_symm hz)⟩
  · obtain ⟨x, hxo, hxi⟩ := h1 z
    have hb := hSys.base () z
    have hg := anyWeight_good_of_irreducible_reduction A (MinimalSystemOccurrence.irr_lift hIrrK hb.lift) hxi
    have hm' := 𝒟.mem _ hg
    exact ⟨𝒟.π (A.e x), hm'.conjSelfDual₂, hm'.wt, AutomorphyLifting.E.UnitaryLevelSystemAllRanks.isAttachedHalfExponent_of_iso_of_unitary hAt ha hm'.conjSelfDual₂.1 (𝒟.att _ hg) hb.lift.1
      (HeckeEigensystems.iso_symm (A.hr x ▸ hxi))⟩

theorem crystallineWeightBounds_of (h : Crystallinity.CrW) (hR : Crystallinity.Rmf) : CrystallineWeightBounds := by
  intro l n _ K _ ι wt
  obtain ⟨lo, hlo⟩ := (Set.finite_range fun p : (K →+* ℂ) × Fin n => wt p.1 p.2).bddBelow
  obtain ⟨hi, hhi⟩ := (Set.finite_range fun p : (K →+* ℂ) × Fin n => wt p.1 p.2).bddAbove
  refine ⟨lo, hi + n, fun π R h1 cs w att irr P hP hl hS => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨-, cm, hcj⟩ := cs
  obtain ⟨rep, B, hB⟩ := att
  have hm : 0 < m := by omega
  let v : UnitarySimilitudeShimura.Over K (PolarisedDeformation.pt K P hP).v := ⟨P, hP, rfl⟩
  have hw : (PolarisedDeformation.pt K P hP).v ∈ UnitaryTraceFormula.ovP K l := (UnitarySimilitudeShimura.Cg.nat_over v l).2 hl
  obtain ⟨_, hs⟩ := hS
  have rmf : Crystallinity.IsResiduallyMultiplicityFree (Gal K) R := (hR l _ (Gal K) R rep.1).1 irr
  obtain ⟨c, M, hM, hMw⟩ := h K l ι m π wt R hm ⟨⟨wt, w⟩, hcj⟩ w rep
    (Crystallinity.ResidualFieldFrobenius.semis (TensorProductLifting.irr_gen irr)) rmf (AutomorphyLifting.E.CrystallinityTowerBaseChange.ae_frob ι B hB) _ v hw hs
  refine ⟨c, M, hM, fun j hj x hx => ?_⟩
  obtain ⟨w1, w2⟩ := hMw j hj x hx
  have h3 : lo ≤ wt (ι.toRingHom.comp (j.comp (algebraMap K Qb))) (Fin.last m) := hlo ⟨(_, Fin.last m), rfl⟩
  have h4 : wt (ι.toRingHom.comp (j.comp (algebraMap K Qb))) 0 ≤ hi := hhi ⟨(_, 0), rfl⟩
  push_cast
  constructor <;> omega

end AutomorphyLifting.X
