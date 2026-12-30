import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisImplications
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.QuadraticExtension
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.WeierstrassTwists
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.AuxiliaryField
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.OldFormDetection
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

variable {B : Base} {D : Datum B}

instance isScalarTower_fields_algClosure : IsScalarTower D.F D.K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
instance isScalarTower_integers_integralClosure : IsScalarTower (𝓞 D.F) (𝓞 D.K) Zb := IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl

theorem asIdeal_under_eq_of_liesOver {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) : w.asIdeal.under (𝓞 D.F) = v.asIdeal := by
  obtain ⟨P, -, h1, h2⟩ := h
  rw [← h1, ← h2, Ideal.under_under]

theorem eq_of_liesOver_of_liesOver {w : RamanujanSelberg.Pl D.K} {v v' : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) (h' : PlaceLiesAbove w v') : v = v' :=
  HeightOneSpectrum.ext ((asIdeal_under_eq_of_liesOver h).symm.trans (asIdeal_under_eq_of_liesOver h'))

theorem under_eq_of_liesOver₃ {w : RamanujanSelberg.Pl D.K} {v : RamanujanSelberg.Pl D.F} (h : PlaceLiesAbove w v) : w.under (𝓞 D.F) = v :=
  HeightOneSpectrum.ext (asIdeal_under_eq_of_liesOver h)

theorem ramificationIdx_eq_one_of_liesOver {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} {n : ℕ} (h : PlaceLiesAbove w (D.q i n)) :
    w.asIdeal.ramificationIdx (𝓞 D.F) = 1 := by
  obtain ⟨P, hP, h1, h2⟩ := h
  haveI := hP
  haveI := hP.isPrime
  rw [← h1, WeilDeligneTheory.ram_eq, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]
  exact Subgroup.relIndex_eq_one.2 fun g hg => D.q_splitsCompletely i n P hP h2 ⟨CharactersWithLocalConditions.Ine_le_Dec P hg.1, hg.2⟩

theorem ext_exists {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} {n : ℕ} (h : PlaceLiesAbove w (D.q i n)) :
    ∃ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w), e.Over := by
  rw [← under_eq_of_liesOver₃ h]
  exact (WeilDeligneDictionary.gExt D.F D.K).1 w

theorem e_unif {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} {n : ℕ} (h : PlaceLiesAbove w (D.q i n))
    (e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w)) (he : e.Over) :
    Valued.v (e.f (D.unif i n) : (LocalCorrespondence.lf w).K) = WithZero.exp (-1 : ℤ) := by
  haveI : w.asIdeal.LiesOver (D.q i n).asIdeal := ⟨(asIdeal_under_eq_of_liesOver h).symm⟩
  have hr : (D.q i n).asIdeal.ramificationIdx' w.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (D.q i n).ne_bot]
    exact ramificationIdx_eq_one_of_liesOver h
  have hb : IsOpen {z : (LocalCorrespondence.lf w).K | ‖z‖ < (LocalCorrespondence.lf w).q ^ (-1 : ℤ)} := isOpen_lt continuous_norm continuous_const
  have hb' : IsOpen {z : (D.q i n).adicCompletion D.F | ‖z‖ < ‖D.unif i n‖} := isOpen_lt continuous_norm continuous_const
  have h0 : (0 : ℝ) < ((LocalCorrespondence.lf w).q : ℝ) ^ (-1 : ℤ) := zpow_pos (zero_lt_one.trans (ArtinGaloisProofs.l4.q_gt _)) _
  have hu0 : D.unif i n ≠ 0 := fun e0 => by
    have := D.hunif i n
    simp [e0] at this
    exact WithZero.exp_ne_zero this.symm
  let O : Set ((D.q i n).adicCompletion D.F) :=
    (fun z => D.unif i n - z) ⁻¹' ({z | ‖z‖ < ‖D.unif i n‖} ∩ e.f ⁻¹' {z | ‖z‖ < (LocalCorrespondence.lf w).q ^ (-1 : ℤ)})
  have hO : IsOpen O := (hb'.inter (hb.preimage e.cont)).preimage (continuous_const.sub continuous_id)
  have hne : O.Nonempty := ⟨D.unif i n, by simpa [O, sub_self, norm_pos_iff] using And.intro (zero_lt_iff.2 (show Valued.v (D.unif i n) ≠ 0 by rw [D.hunif]; exact WithZero.exp_ne_zero)) h0⟩
  obtain ⟨y', hy1, hy2⟩ := (HeightOneSpectrum.denseRange_algebraMap D.F (D.q i n)).exists_mem_open hO hne
  have hu : Valued.v (D.unif i n) = WithZero.exp (-1 : ℤ) := D.hunif i n
  have hy : Valued.v (algebraMap D.F ((D.q i n).adicCompletion D.F) y') = WithZero.exp (-1 : ℤ) := by
    have h3 : Valued.v (D.unif i n - algebraMap D.F ((D.q i n).adicCompletion D.F) y') < Valued.v (D.unif i n) :=
      Valued.toNormedField.norm_lt_iff.1 hy1
    have := Valuation.map_sub_eq_of_lt_left _ h3
    rw [sub_sub_cancel, hu] at this
    exact this
  have hy' : Valued.v (algebraMap D.K (w.adicCompletion D.K) (algebraMap D.F D.K y')) = WithZero.exp (-1 : ℤ) := by
    have e1 := HeightOneSpectrum.valuation_liesOver (K := D.F) D.K (D.q i n) w y'
    rw [hr, pow_one] at e1
    rw [show Valued.v (algebraMap D.F ((D.q i n).adicCompletion D.F) y') = (D.q i n).valuation D.F y' from
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (D.q i n) y'] at hy
    rw [show Valued.v (algebraMap D.K (w.adicCompletion D.K) (algebraMap D.F D.K y')) = w.valuation D.K (algebraMap D.F D.K y') from
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _, ← e1, hy]
  have hz : Valued.v (e.f (D.unif i n - algebraMap D.F ((D.q i n).adicCompletion D.F) y') : (LocalCorrespondence.lf w).K) <
      Valued.v (algebraMap D.K (w.adicCompletion D.K) (algebraMap D.F D.K y')) := by
    refine Valued.toNormedField.norm_lt_iff.1 ?_
    rw [show ‖algebraMap D.K (w.adicCompletion D.K) (algebraMap D.F D.K y')‖ = ((LocalCorrespondence.lf w).q : ℝ) ^ (-1 : ℤ) from
      ArtinGaloisProofs.l4.norm_unif (x := LocalCorrespondence.lf w) (Units.mk0 (algebraMap D.K (w.adicCompletion D.K) (algebraMap D.F D.K y'))
        (fun e0 => by simp [e0] at hy'; exact WithZero.exp_ne_zero hy'.symm)) hy']
    exact hy2
  have := Valuation.map_add_eq_of_lt_left _ hz
  rw [map_sub, show e.f (algebraMap D.F ((D.q i n).adicCompletion D.F) y') = algebraMap D.K (w.adicCompletion D.K) (algebraMap D.F D.K y') from he y', add_sub_cancel, hy'] at this
  exact this

theorem deg_of_unif {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} {n : ℕ} (h : PlaceLiesAbove w (D.q i n))
    (e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w)) (he : e.Over) {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) {g : (LocalCorrespondence.lf w).W}
    (hg : (a (LocalCorrespondence.lf w) g : (LocalCorrespondence.lf w).K) = e.f (D.unif i n)) : LocalCorrespondence.LF.deg g = -1 :=
  ArtinGaloisProofs.l4.deg_Phi ha (a (LocalCorrespondence.lf w) g) (by rw [RamanujanSelberg.Unif]; rw [hg]; exact e_unif h e he) g rfl

theorem phi_exists {w : RamanujanSelberg.Pl D.K} {i : Fin D.r} {n : ℕ} (h : PlaceLiesAbove w (D.q i n))
    (e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w)) (he : e.Over) {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) :
    ∃ (x : (LocalCorrespondence.lf w).Kˣ) (g : (LocalCorrespondence.lf w).W), (x : (LocalCorrespondence.lf w).K) = e.f (D.unif i n) ∧ a (LocalCorrespondence.lf w) g = x ∧
      LocalCorrespondence.LF.deg g = -1 := by
  have h0 : (e.f (D.unif i n) : (LocalCorrespondence.lf w).K) ≠ 0 := fun e0 => by
    have := e_unif h e he
    simp [e0] at this
    exact WithZero.exp_ne_zero this.symm
  obtain ⟨g, hg⟩ := (ha (LocalCorrespondence.lf w)).1 (Units.mk0 _ h0)
  exact ⟨Units.mk0 _ h0, g, rfl, hg, deg_of_unif h e he ha (by rw [hg]; rfl)⟩

end ArtinGaloisProofs.OldFormDetection
