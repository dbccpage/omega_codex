import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Conjugates.Jets
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.GoodReductionProperties

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Conjugates
open Matrix MvPowerSeries ProP.Family
open ProP.Count (Mat IsLocal)
open ProP.Comparison (ThetaSystem ThetaLaw IsTangent)
open ProP.Comparison.Model (map_pderiv map_along pair)
open Reduction.Fock (toReal toReal_apply)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω Ω' : Mat g ℂ} {σ : ℂ ≃+* ℂ}

theorem map_law {Q κ : Type} [CommRing Q] [Algebra ℚ Q] [Fintype κ] {S S' : ThetaSystem Q κ g} (N : S.IsNormalised)
    (N' : S'.IsNormalised) (φ : Q →+* Q) (e : ∀ j, map φ (S.form j) = S'.form j) :
    (∀ i, map φ (N.law.quasiLog i) = N'.law.quasiLog i) ∧ ∀ a, map φ (N.law.add a) = N'.law.add a := by
  have inv : map φ S.inv = S'.inv :=
    inv_unique (by rw [← e, ← map_mul, N.form_mul_inv, map_one]) N'.form_mul_inv
  have par (a) : map φ (S.parameter a) = S'.parameter a := by simp only [ThetaSystem.parameter, map_mul, e, inv]
  have log (a) : map φ (N.isTangent.inverse a) = N'.isTangent.inverse a := N'.isTangent.bijective.1 <| by
    rw [N'.isTangent.subst_inverse, ← funext par, ← map_subst N.isTangent.hasSubst, N.isTangent.subst_inverse, map_X]
  have both (i) : map φ (pair N.isTangent.inverse i) = pair N'.isTangent.inverse i := by
    cases i <;> simp [pair, map_along, log]
  refine ⟨Fin.addCases (fun a => ?first) fun a => ?second, fun a => ?add⟩ <;>
    simp only [ThetaLaw.quasiLog, ThetaSystem.IsNormalised.law, Fin.append_left, Fin.append_right]
  case first => exact log a
  case second =>
    rw [IsTangent.expand_apply, IsTangent.expand_apply, map_subst N.isTangent.isTangent_inverse.hasSubst]
    simp only [log, ThetaSystem.zeta, map_mul, map_pderiv, e, inv]
  case add =>
    simp only [IsTangent.operation, IsTangent.expandPair_apply, map_subst N.isTangent.hasSubst_pair_inverse, both,
      map_along, par]

theorem exists_conjugation {M : Model ι Ω} {M' : Model ι Ω'} (h : M.Conjugates σ M') :
    ∃ K : Conjugation σ Ω Ω', ∀ j, K.form (M.r j) = M'.r j :=
  ⟨.of M.isPeriodMatrix M'.isPeriodMatrix h.1, fun j => (Conjugation.form_eq_iff _).2 (h.2 j)⟩

theorem Conjugation.areParameters (K : Conjugation σ Ω Ω') (hσ : IsLocal ι σ) (H : HasCoordinates ι Ω)
    (M : Model ι Ω) : AreParameters ι Ω' fun j => K.form (M.r j) where
  value j := by simp [← (K.takes_form _).origin, M.parameters.value]
  even := (K.takes_form _).even M.parameters.even
  integral j := ((K.takes_form _).supLE_iff hσ).2 (M.parameters.integral j)
  span := K.form_surjective.forall.2 fun s int value => by
    obtain ⟨c, le, hc⟩ := exists_sub_sum_mem H (K.ofDegree_le_agreeing_zero (per := 1) (per' := 1) H) M
      (((K.takes_form s).supLE_iff hσ).1 int) (by simpa [← (K.takes_form s).origin] using value)
    refine ⟨fun a => σ (c a), fun a => (hσ _).trans_le (le a), ?_⟩
    convert (K.takes_form _).fderiv_eq_zero hc using 3
    ext
    simp [Conjugation.form, sub_mul, Finset.sum_mul, mul_assoc]

variable (coordinates : CoordinatesExist ι)
include coordinates

theorem jetsAreRational : JetsAreRational ι := by
  intro g Ω M F hF s hs d
  refine (Subfield.closure_le (t := F.toSubfield.comap (ι : ℂ →+* ℂ_[2]))).2 ?_ (mem_closure_of_fixed
    (((Polynomial.nthRootsFinset 32 (1 : ℂ)).countable_toSet.union
      (Set.countable_range fun p : _ × _ × _ => M.r p.1 p.2.1 * null Ω p.2.2)).union
      (Set.countable_range fun p : _ × _ => s p.1 * null Ω p.2)) fun σ fix => ?_)
  · rintro _ ((h | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    exacts [hF.1 _ ((Polynomial.mem_nthRootsFinset (by decide) _).1 h), hF.2 .., hs ..]
  have hr (j β β') : σ (M.r j β * null Ω β') = M.r j β * null Ω β' := fix _ (.inl (.inr ⟨(j, β, β'), rfl⟩))
  obtain ⟨β, ne⟩ := Function.ne_iff.1 (show M.r none ≠ 0 from fun h => by simpa [h] using M.parameters.value none)
  obtain ⟨K, hK⟩ := exists_conjugation (M := M) (M' := M) (σ := σ)
    ⟨⟨fun ζ h => fix _ (.inl (.inl ((Polynomial.mem_nthRootsFinset (by decide) _).2 h))),
      Varieties.proportional_of_map_ratio (Varieties.null_ne_zero M.isPeriodMatrix) fun a b => by
        rw [← mul_div_mul_left _ _ ne, map_div₀, hr, hr]⟩, hr⟩
  have := K.map_frameGerm (coordinates g Ω M.isPeriodMatrix M.good) hK s
  rw [K.form_eq_iff.2 fun β β' => fix (s β * _) (.inr ⟨(β, β'), rfl⟩)] at this
  exact congrArg (coeff d) this

theorem conjugatesExist (models : ParametersGiveModels ι) (good : GoodReductionOfConjugate (ι : ℂ →+* ℂ_[2])) :
    ConjugatesExist ι := by
  intro g Ω Ω' M σ hΩ' hσ k
  have K := Conjugation.of M.isPeriodMatrix hΩ' k
  obtain ⟨M', e⟩ := models g Ω' _ hΩ' ((good g Ω Ω' σ K.source hΩ' hσ k).1 M.good)
    (K.areParameters hσ (coordinates g Ω K.source M.good) M)
  exact ⟨M', k, fun j => K.form_eq_iff.1 (congrFun e j).symm⟩

theorem lawsAreConjugate : LawsAreConjugate ι := by
  intro g Ω Ω' M M' σ hσ k
  obtain ⟨K, hK⟩ := exists_conjugation k
  have H := coordinates g Ω K.source M.good
  refine and_assoc.1 ⟨map_law M.isNormalised M'.isNormalised _ fun j => ?_, fun x x' c h => ?_⟩
  · rw [system_form, system_form, form, form, ← hK, ← K.map_frameGerm H hK]
    ext
    simp
  have unit := K.norm_div_factor hσ H (coordinates g Ω' K.target M'.good) h
  have e := K.map_thetaForm h
  generalize c / K.factor = u at unit e
  refine ⟨fun hx => K.form_surjective.forall.2 fun s int value => ?_, funext fun a => ?_⟩
  · have := hx s (((K.takes_form s).supLE_iff hσ).1 int) (by simpa [← (K.takes_form s).origin] using value)
    rwa [← hσ, e, map_mul, norm_mul, unit, one_mul] at this
  · simp [point, form, e, hK, mul_div_mul_left _ _ (norm_ne_zero_iff.1 (ne_zero_of_eq_one unit))]

theorem inertiaRepresents (congruences : CongruencesRepresent ι) : InertiaRepresents ι := by
  intro g l _ Ω Ω' M M' σ γ hl hσ k tate
  obtain ⟨K, hK⟩ := exists_conjugation k
  have (a) (t : Fin (g + g) → ℤ_[l]) : ∃ u, ‖ι u‖ = 1 ∧ ∀ s, SupLE ι 1 (thetaForm Ω s) →
      ‖ι (thetaForm Ω s (labelPoint a t) - u * thetaForm Ω' (K.form s) (labelPoint a (γ *ᵥ t)))‖ < 1 := by
    obtain ⟨c, h⟩ := tate a (fun i => (PadicInt.toZModPow a (t i)).val)
      (fun i => (PadicInt.toZModPow a ((γ *ᵥ t) i)).val) (by
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
        exact funext ((PadicInt.toZModPow a).map_mulVec γ t))
    have e (Ω : Mat g ℂ) (m : Fin (g + g) → ℕ) :
        torsionPoint Ω (l ^ a) (fun i => m i) = coord Ω (toReal fun i => 8 * m i / l ^ a) :=
      congrArg (coord Ω) (funext fun i => by simp [toReal_apply])
    rw [e, e] at h
    refine ⟨_, K.norm_div_factor hσ.1 (coordinates g Ω K.source M.good) (coordinates g Ω' K.target M'.good) h,
      fun s int => ?_⟩
    rw [labelPoint, labelPoint, ← K.map_thetaForm h, map_sub, norm_sub_rev]
    exact hσ.2 _ (int _)
  choose u unit near using this
  refine congruences g l Ω Ω' M M' γ u hl unit (fun j a t => hK j ▸ near a t _ (M.parameters.integral j))
    (K.form_surjective.forall.2 fun s int => ?_)
  rw [(K.takes_form s).supLE_iff hσ.1] at int
  exact ⟨s, int, fun a t => near a t s int⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Conjugates
