import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.IntegralShift
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.OneAuxiliaryLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.DeterminantLevels
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix ArtinGalois.ZCoh
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
variable {L : NumberFieldOddRank} {U : Subgroup (FiniteAdelicGL₁₂ L)} {Uw : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)} {S : Set (RamanujanSelberg.Pl L.K)}

theorem lev_ell (hL : Lev L U Uw S) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    Lev L (DeterminantConditionLevel U (DeterminantCongruenceCondition L ℓ)) (UdW Uw (DeterminantCongruenceCondition L ℓ)) (S ∪ ↑(FinitePlacesAbove₂ L hℓ)) :=
  isLevel_determinantConditionLevel hL _ _ (fun w _ => Vc_open hℓ w) fun _ h => Vc_top hℓ h

theorem notMem_S {ℓ : ℕ} (hℓ : ℓ ≠ 0) (h : ∀ w ∈ S, (ℓ : 𝓞 L.K) ∉ w.asIdeal) {w : RamanujanSelberg.Pl L.K} (hw : w ∈ FinitePlacesAbove₂ L hℓ) : w ∉ S :=
  fun hS => h w hS ((above_finite hℓ).mem_toFinset.1 hw)

theorem det_mem_unitsCongruentOne_of_mem_localLevel (hL : Lev L U Uw S) (ℓ : ℕ) (w : RamanujanSelberg.Pl L.K) (u : GL' L w) (hu : u ∈ UdW Uw (DeterminantCongruenceCondition L ℓ) w) :
    GeneralLinearGroup.det u ∈ UnitsCongruentOne₂ ℓ w :=
  det_mem_unitsCongruentOne_of_condition (hL.2.2.2.1 w).2 hu.1 hu.2

theorem fix_ell (hL : Lev L U Uw S) (V : Cond L) {φ : RamanujanSelberg.G L.K L.N → ℂ} (pos : 0 < L.N) (hcu : RamanujanSelberg.IsCuspForm φ)
    (hsat : ∀ w ∉ S, ∃ a, RamanujanSelberg.Sat w φ a) (hV : ∀ w ∈ S, V w = ⊤) (τ : ∀ w, LocalCorrespondence.Irr (LocalCorrespondence.lf w) L.N)
    (hτ : ∀ w, ArtinGalois.Aut.Loc w φ (τ w)) :
    ∏ᶠ w, Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (τ w) (UdW Uw V w)) = ∏ᶠ w, Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix (τ w) (Uw w)) := by
  refine finprod_congr fun w => ?_
  by_cases hw : w ∈ S
  · rw [localDeterminantLevel_of_eq_top (hV w hw)]
  · obtain ⟨a, ha⟩ := hsat w hw
    obtain ⟨π, -, hπ⟩ := RamanujanSelberg.down L.K ⟨_, pos, φ, hcu⟩
    have h1 := ArtinGaloisProofs.FlathLocalFixedLines.line_link pos (hτ w) hπ ha
    rw [UdW, hL.2.2.1 w hw]
    exact congrArg (fun W : Submodule ℂ (τ w).V => Module.finrank ℂ W) (fix_det (τ w) (V w) h1)

end ArtinGaloisProofs.HalfIntegralShiftReduction

open ArtinGaloisProofs.HalfIntegralShiftReduction in
theorem ArtinGalois.ZCoh.halfShiftOfHeckeTwist_holds : ArtinGalois.ZCoh.HalfShiftOfHeckeTwist := by
  unfold ArtinGalois.ZCoh.HalfShiftOfHeckeTwist
  intro L _ hc hP m wt V _ _ σ hσ U Uw S f A hn hLev hsph hra hA hne
  obtain ⟨n, pos, φ, hcu⟩ := f
  dsimp only at hn
  subst hn
  dsimp only at hsph hA ⊢
  obtain ⟨ℓ, hp, hℓ, -, hℓS⟩ := exists_ell (L := L) S hLev.2.1 0
  obtain ⟨ℓ', hp', hℓ', hne', hℓS'⟩ := exists_ell (L := L) S hLev.2.1 ℓ
  have h0 := hp.ne_zero
  have h0' := hp'.ne_zero
  have hd : ∀ w ∈ FinitePlacesAbove₂ L h0, w ∉ S := fun w => notMem_S h0 hℓS
  have hd' : ∀ w ∈ FinitePlacesAbove₂ L h0', w ∉ S := fun w => notMem_S h0' hℓS'
  have hK : ∀ w ∈ FinitePlacesAbove₂ L h0, Uw w = RamanujanSelberg.KO w L.N := fun w h => hLev.2.2.1 w (hd w h)
  have hK' : ∀ w ∈ FinitePlacesAbove₂ L h0', Uw w = RamanujanSelberg.KO w L.N := fun w h => hLev.2.2.1 w (hd' w h)
  have top : ∀ w ∈ S, DeterminantCongruenceCondition L ℓ w = ⊤ := fun w h => Vc_top h0 fun e => hd w e h
  have top' : ∀ w ∈ S, DeterminantCongruenceCondition L ℓ' w = ⊤ := fun w h => Vc_top h0' fun e => hd' w e h
  have hsat : ∀ w ∉ S, ∃ a, RamanujanSelberg.Sat w φ a := fun w hw => let ⟨a, ha, _⟩ := hA w hw; ⟨a, ha⟩
  have hL1 := lev_ell hLev h0
  have hL2 := lev_ell hLev h0'
  have hN1 : Nice U (DeterminantConditionLevel U (DeterminantCongruenceCondition L ℓ)) := nice_determinantConditionLevel hLev _ _ (fun _ h => Vc_top h0 h) hK
  have hN2 : Nice U (DeterminantConditionLevel U (DeterminantCongruenceCondition L ℓ')) := nice_determinantConditionLevel hLev _ _ (fun _ h => Vc_top h0' h) hK'
  have off1 : ∀ w ∉ S ∪ ↑(FinitePlacesAbove₂ L h0), UdW Uw (DeterminantCongruenceCondition L ℓ) w = Uw w := fun w hw =>
    localDeterminantLevel_of_eq_top (Vc_top h0 fun e => hw (Or.inr e))
  have off2 : ∀ w ∉ S ∪ ↑(FinitePlacesAbove₂ L h0'), UdW Uw (DeterminantCongruenceCondition L ℓ') w = Uw w := fun w hw =>
    localDeterminantLevel_of_eq_top (Vc_top h0' fun e => hw (Or.inr e))
  obtain ⟨a1, a2, a3⟩ := one_level hc hP m σ hσ hLev hL1 hN1 Set.subset_union_left off1 hℓ
    (fun w h => Or.inr ((above_finite h0).mem_toFinset.2 h)) (det_mem_unitsCongruentOne_of_mem_localLevel hLev ℓ) hcu hsph hra hA hne
  refine ⟨fun i hi => ?_, fun d hd0 => ?_, fun W hW hWs => ?_⟩
  · rw [Submodule.eq_bot_iff]
    intro x hx
    have := GE_incl σ hLev hL1 hN1 Set.subset_union_left off1 hx
    rw [a1 i hi, Submodule.mem_bot] at this
    exact cohomologyMap_inclusion_injective σ hLev hL1 hN1.1 i (this.trans (map_zero _).symm)
  · obtain ⟨τ, hτ, hdτ⟩ := hd0
    have e1 := a2 d τ hτ (hdτ.trans (fix_ell hLev _ pos hcu hsat top τ hτ).symm)
    by_cases hX : GeneralisedEigenspace L U σ S A (β L) = ⊥
    swap
    · exact (descend σ hLev (FinitePlacesAbove₂ L h0) hL1 hN1 (fun w h => (hLev.2.2.1 w (hd w h)).trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL) hd off1 a3 hX).1.trans e1
    obtain ⟨-, b2, -⟩ := one_level hc hP m σ hσ hLev hL2 hN2 Set.subset_union_left off2 hℓ'
      (fun w h => Or.inr ((above_finite h0').mem_toFinset.2 h)) (det_mem_unitsCongruentOne_of_mem_localLevel hLev ℓ') hcu hsph hra hA hne
    have e2 := b2 d τ hτ (hdτ.trans (fix_ell hLev _ pos hcu hsat top' τ hτ).symm)
    have disj : ∀ w ∈ FinitePlacesAbove₂ L h0, w ∉ FinitePlacesAbove₂ L h0' := fun w h h' => by
      have m1 := (above_finite h0).mem_toFinset.1 h
      have m2 := (above_finite h0').mem_toFinset.1 h'
      obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hp').2 hne'.symm))
      refine w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      have e' : (a : 𝓞 L.K) * (ℓ : 𝓞 L.K) + (b : 𝓞 L.K) * (ℓ' : 𝓞 L.K) = 1 := by
        exact_mod_cast congrArg (Int.cast (R := 𝓞 L.K)) e
      rw [← e']
      exact add_mem (Ideal.mul_mem_left _ _ m1) (Ideal.mul_mem_left _ _ m2)
    have t1 : ∀ w ∈ FinitePlacesAbove₂ L h0', UdW Uw (DeterminantCongruenceCondition L ℓ) w = RamanujanSelberg.KO w L.N := fun w h =>
      (localDeterminantLevel_of_eq_top (Vc_top h0 fun e => disj w e h)).trans (hK' w h)
    have t2 : ∀ w ∈ FinitePlacesAbove₂ L h0, UdW Uw (DeterminantCongruenceCondition L ℓ') w = RamanujanSelberg.KO w L.N := fun w h =>
      (localDeterminantLevel_of_eq_top (Vc_top h0' fun e => disj w h e)).trans (hK w h)
    let V12 : Cond L := fun w => DeterminantCongruenceCondition L ℓ w ⊓ DeterminantCongruenceCondition L ℓ' w
    let P12 := FinitePlacesAbove₂ L h0 ∪ FinitePlacesAbove₂ L h0'
    have tV : ∀ w ∉ P12, V12 w = ⊤ := fun w h => by
      simp only [P12, Finset.mem_union, not_or] at h
      simp only [V12, Vc_top h0 h.1, Vc_top h0' h.2, inf_top_eq]
    have hd12 : ∀ w ∈ P12, w ∉ S := fun w h => (Finset.mem_union.1 h).elim (hd w) (hd' w)
    have lieTransportOfStructure₃ : Lev L (DeterminantConditionLevel U V12) (UdW Uw V12) (S ∪ ↑P12) :=
      isLevel_determinantConditionLevel hLev V12 P12 (fun w _ => (Vc_open h0 w).inter (Vc_open h0' w)) tV
    have off12 : ∀ w ∉ S ∪ ↑P12, UdW Uw V12 w = Uw w := fun w hw => localDeterminantLevel_of_eq_top (tV w fun e => hw (Or.inr e))
    have hN12 : Nice U (DeterminantConditionLevel U V12) := nice_determinantConditionLevel hLev _ _ tV fun w h => hLev.2.2.1 w (hd12 w h)
    obtain ⟨-, c2, -⟩ := one_level hc hP m σ hσ hLev lieTransportOfStructure₃ hN12 Set.subset_union_left off12 hℓ
      (fun w h => Or.inr (Finset.mem_union_left _ ((above_finite h0).mem_toFinset.2 h)))
      (fun w u hu => det_mem_unitsCongruentOne_of_condition (hLev.2.2.2.1 w).2 hu.1 hu.2.1) hcu hsph hra hA hne
    have e12 := c2 d τ hτ (hdτ.trans (fix_ell hLev _ pos hcu hsat (fun w h => tV w fun e => hd12 w e h) τ hτ).symm)
    have q1 : DeterminantConditionLevel U V12 = DeterminantConditionLevel (DeterminantConditionLevel U (DeterminantCongruenceCondition L ℓ)) (DeterminantCongruenceCondition L ℓ') := by
      ext g
      simp only [mem_determinantConditionLevel, V12, Subgroup.mem_inf]
      exact ⟨fun h => ⟨⟨h.1, fun w => (h.2 w).1⟩, fun w => (h.2 w).2⟩, fun h => ⟨h.1.1, fun w => ⟨h.1.2 w, h.2 w⟩⟩⟩
    have q2 : DeterminantConditionLevel U V12 = DeterminantConditionLevel (DeterminantConditionLevel U (DeterminantCongruenceCondition L ℓ')) (DeterminantCongruenceCondition L ℓ) := by
      ext g
      simp only [mem_determinantConditionLevel, V12, Subgroup.mem_inf]
      exact ⟨fun h => ⟨⟨h.1, fun w => (h.2 w).2⟩, fun w => (h.2 w).1⟩, fun h => ⟨h.1.1, fun w => ⟨h.2 w, h.1.2 w⟩⟩⟩
    have hM1 : Nice (DeterminantConditionLevel U (DeterminantCongruenceCondition L ℓ)) (DeterminantConditionLevel U V12) := q1 ▸ nice_determinantConditionLevel hL1 _ _ (fun _ h => Vc_top h0' h) t1
    have hM2 : Nice (DeterminantConditionLevel U (DeterminantCongruenceCondition L ℓ')) (DeterminantConditionLevel U V12) := q2 ▸ nice_determinantConditionLevel hL2 _ _ (fun _ h => Vc_top h0 h) t2
    have hd00 : d = 0 := two_levels σ hLev hL1 hL2 lieTransportOfStructure₃ hN1 hN2 hM1 hM2
      (fun g g1 g2 => mem_determinantConditionLevel.2 ⟨(mem_determinantConditionLevel.1 g1).1, fun w => ⟨(mem_determinantConditionLevel.1 g1).2 w, (mem_determinantConditionLevel.1 g2).2 w⟩⟩)
      (fun w => if h : w ∈ FinitePlacesAbove₂ L h0 then Or.inr (localDeterminantLevel_of_eq_top (Vc_top h0' (disj w h))) else Or.inl (localDeterminantLevel_of_eq_top (Vc_top h0 h)))
      (Set.union_subset_union_right _ (Finset.coe_subset.2 Finset.subset_union_left))
      (Set.union_subset_union_right _ (Finset.coe_subset.2 Finset.subset_union_right))
      (fun w hw => if h : w ∈ FinitePlacesAbove₂ L h0 then Or.inr fun e => e.elim hw (disj w h) else Or.inl fun e => e.elim hw h)
      off1 off2
      (fun w hw => (off12 w hw).trans (off1 w fun e => hw (e.imp id (Finset.mem_union_left _))).symm)
      (fun w hw => (off12 w hw).trans (off2 w fun e => hw (e.imp id (Finset.mem_union_right _))).symm)
      e1 e2 e12 hX
    rw [hX, finrank_bot, hd00]
  · by_cases hX : GeneralisedEigenspace L U σ S A (β L) = ⊥
    · exact Or.inl (le_bot_iff.1 (hX ▸ hW))
    · exact (descend σ hLev (FinitePlacesAbove₂ L h0) hL1 hN1 (fun w h => (hLev.2.2.1 w (hd w h)).trans RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL) hd off1 a3 hX).2 W hW hWs
