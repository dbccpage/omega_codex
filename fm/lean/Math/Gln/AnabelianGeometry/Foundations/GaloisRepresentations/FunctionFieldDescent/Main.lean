import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.OddPrimes
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldDescent.TorsionFree
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldDescent.CongruenceSubgroup
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldDescent.GaloisSubextension
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldDescent.Mobius
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldDescent.Frobenius
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.CoordinateStatements

noncomputable section

namespace PadicSections
namespace G

theorem algebraMap_moebius_X_eq (F : Type) [Field F] (L : IntermediateField (RatFunc F) (HE.Cl (RatFunc F)))
    (φ : HE.Cl L ≃+* HE.Cl (RatFunc F))
    (hφ : ∀ x : L, φ (algebraMap L (HE.Cl L) x) = (x : HE.Cl (RatFunc F))) :
    φ (@algebraMap (RatFunc F) (HE.Cl L) _ _ (@AlgebraicClosure.instAlgebra L _ (RatFunc F) _
      ((algebraMap (RatFunc F) L).comp (moebiusXDivXSubOneEquiv F).toRingEquiv.toRingHom).toAlgebra)
      RatFunc.X) = HE.ratFuncVariableInClosure (F := F) / (HE.ratFuncVariableInClosure (F := F) - 1) := by
  have e : (@algebraMap (RatFunc F) (HE.Cl L) _ _ (@AlgebraicClosure.instAlgebra L _ (RatFunc F) _
      ((algebraMap (RatFunc F) L).comp (moebiusXDivXSubOneEquiv F).toRingEquiv.toRingHom).toAlgebra)
      RatFunc.X) = algebraMap L (HE.Cl L) (algebraMap (RatFunc F) L (moebiusXDivXSubOneEquiv F RatFunc.X)) := rfl
  rw [e, hφ]
  show algebraMap (RatFunc F) (HE.Cl (RatFunc F)) (moebiusXDivXSubOneEquiv F RatFunc.X) = _
  rw [moebiusXDivXSubOneEquiv_X, map_div₀, map_sub, map_one]
  rfl

theorem moebiusCoord_z1 (F : Type) [Field F] : HE.ratFuncVariableInClosure (F := F) - 1 ≠ 0 := by
  show algebraMap (RatFunc F) (HE.Cl (RatFunc F)) RatFunc.X - 1 ≠ 0
  rw [← map_one (algebraMap (RatFunc F) (HE.Cl (RatFunc F))), ← map_sub]
  exact (_root_.map_ne_zero _).2 (ratFunc_X_sub_one_ne_zero F)

theorem rankTwoRepLevelCoverDescent_holds : RankTwoRepLevelCoverDescent := by
  intro l p _ hp hlp PP hPP hR
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, _, _, _, E, _, _, _, _, _, ι, V, hV, hInf, hT0, hT1⟩ := hR
  obtain ⟨hVc, -, hVun⟩ := hV
  let N : Subgroup (HE.GK (RatFunc F)) := (principalCongruenceSubgroup l E 2).comap V
  have hNo : IsOpen (N : Set (HE.GK (RatFunc F))) := isOpen_comap_principalCongruenceSubgroup V hVc 2
  obtain ⟨L, hLfd, hLgal, hLN⟩ := exists_finite_isGalois_fixingSubgroup_le N hNo
  obtain ⟨φ, hφ, Φ, hΦc, -, hΦ⟩ := galois_group_transport (RatFunc F) L L (RingEquiv.refl L)
  have hφ' : ∀ x : L, φ (algebraMap L (HE.Cl L) x) = (x : HE.Cl (RatFunc F)) := fun x => hφ x
  obtain ⟨hfd2, hgal2⟩ := finiteDimensional_and_isGalois_comp_aut (A := RatFunc F) (B := L) (moebiusXDivXSubOneEquiv F).toRingEquiv
  have hX := algebraMap_moebius_X_eq F L φ hφ'
  have hmemN : ∀ g : HE.GK L, V (Φ g : HE.GK (RatFunc F)) ∈ principalCongruenceSubgroup l E 2 :=
    fun g => hLN (Φ g).2
  refine ⟨F, inferInstance, inferInstance, inferInstance, L, inferInstance,
    ((algebraMap (RatFunc F) L).comp (moebiusXDivXSubOneEquiv F).toRingEquiv.toRingHom).toAlgebra, hfd2, hgal2,
    E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ι,
    V.comp (L.fixingSubgroup.subtype.comp Φ.toMonoidHom), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j
    exact (hVc i j).comp (continuous_subtype_val.comp hΦc)
  · intro w hw g hg
    have hs : w.comap φ.symm.toRingHom ≠ ⊤ := comap_ringEquiv_ne_top φ.symm w hw
    have hgi := inertAt_map_comap_symm φ Φ hΦ w g hg
    show V (Φ g : HE.GK (RatFunc F)) = 1
    by_cases hinf : 1 < (w.comap φ.symm.toRingHom).valuation (HE.ratFuncVariableInClosure (F := F))
    · obtain ⟨k, hk, hpow⟩ := exists_map_pow_eq_one_of_finite_image V {h | HE.InertAt h (w.comap φ.symm.toRingHom)}
        (Φ g : HE.GK (RatFunc F)) (hInf _ hs hinf) (inertAt_pow hgi)
      exact principalCongruenceSubgroup_two_torsionFree (hmemN g) hk hpow
    · exact hVun _ hs hinf _ hgi
  · intro g i j
    exact inPrimeSqIntegralClosure_sub_one_of_mem_congruence (hmemN g) i j
  · intro w hw g hg
    have hs : w.comap φ.symm.toRingHom ≠ ⊤ := comap_ringEquiv_ne_top φ.symm w hw
    have hgM := (frobAt_iff_isFrobeniusOverIntermediate φ Φ hφ' hΦ w g).mp hg
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · have h0' : (w.comap φ.symm.toRingHom).valuation (HE.ratFuncVariableInClosure (F := F) / (HE.ratFuncVariableInClosure (F := F) - 1)) < 1 := by
        rw [comap_valuation_lt_one_iff₁₂, ← hX, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.symm_apply_apply]
        exact h0
      have hz0 := valuation_lt_one_of_div_sub_one_lt_one _ _ (moebiusCoord_z1 F) h0'
      obtain ⟨Fr, hFr, hiff⟩ := isAlgebraicIntegralAt_tau_iff_frobenius p F L (Φ g) _ hs hgM ι PP V
        (fun i hi => hVun _ hs (not_one_lt_valuation_of_lt_one _ _ hz0) i hi)
      exact hiff.mpr (hT0 _ hs hz0 Fr hFr)
    · have h1' : 1 < (w.comap φ.symm.toRingHom).valuation (HE.ratFuncVariableInClosure (F := F) / (HE.ratFuncVariableInClosure (F := F) - 1)) := by
        rw [one_lt_comap_valuation_iff, ← hX, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.symm_apply_apply]
        exact h1
      have hz1 := valuation_sub_one_lt_one_of_one_lt_div _ _ h1'
      obtain ⟨Fr, hFr, hiff⟩ := isAlgebraicIntegralAt_tau_iff_frobenius p F L (Φ g) _ hs hgM ι PP V
        (fun i hi => hVun _ hs (not_one_lt_valuation_of_sub_one_lt_one _ _ hz1) i hi)
      intro hI
      exact hT1 _ hs hz1 Fr hFr (hiff.mp hI)

end G
end PadicSections
