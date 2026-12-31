import Gln.ArtinConjecture.GaloisFields.Families.GermData.LimitUnit
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField Pointwise
open Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8
open ArtinSoluble.Main (Data MiddleAt FamilyTheorems Ground)
noncomputable section
namespace ArtinGaloisProofs.GermDataExistence
open ArtinGalois.JG ArtinSoluble

variable (U : At)

theorem eventually_tame_ne (w : Place U.B.p) {v : ℕ → QPlace} {t0 : ℕ → GQ} (hw : w = Place.ofSeq U.B.p v)
    (hm : w.IsMoving) (hT : w.IsTau U.M.S.K (ofSeq U.B.p t0)) :
    (∀ᶠ n in NatHyperfilter, PadicInt.toZModPow 1 (Qb.kummer U.B.p (v n).char (t0 n)) ≠ 0) ∧
      ∀ᶠ n in NatHyperfilter, (v n).char ≠ U.B.p := by
  subst hw
  refine ⟨?_, (Cheb.isMoving_iff.1 hm U.B.p).mono fun n h => (Nat.ne_of_gt h)⟩
  obtain ⟨σ, hσ, h1⟩ := Place.tame_surjOn (p := U.B.p) (w := Place.ofSeq U.B.p v) (Place.IsMoving.not_mem_pPlaces (p := U.B.p) hm) (1 : ℤ_[U.B.p])
  have hu : IsUnit ((Place.ofSeq U.B.p v).tame (ofSeq U.B.p t0)) :=
    isUnit_of_dvd_one (h1 ▸ hT.2 σ ⟨hσ, I_le_K U hm hσ⟩)
  rw [Place.tame_ofSeq] at hu
  refine (eventually_apply_ultralimit (Qb.isLocallyConstant_toZModPow (p := U.B.p) 1)
    fun m => Qb.kummer U.B.p (v m).char (t0 m)).mono fun n hn => ?_
  rw [hn]
  intro h0
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p] at h0
  exact h0 hu

theorem exists_diamond_operator_eq (q : U.Δ.d11.gs) (i : Fin U.Gr.D.r)
    (hL : ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.Lies (indexedPlaceOver U q n).ideal (U.Gr.D.q i n)) :
    ∃ z : ℤ_[U.B.p], IsUnit z ∧
      U.M.e (U.M.Y.δ ⟨Place.ofSeq U.B.p (indexedPlaceOver U q), ofSeq U.B.p fun n => (U.Q n).τ q, ofSeq U.B.p fun n => (U.Q n).φ q⟩) =
        algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra U.Gr.D U.c) U.Gr.fam.TT
          (ArtinSoluble.Iwasawa.of U.c.O (1, Multiplicative.ofAdd (Pi.single i z))) := by
  have hR : Place.ofSeq U.B.p (indexedPlaceOver U q) ∈ U.M.S.R := (U.M.fits.R _).2 ⟨i, hL⟩
  have hO := isOver_marked_ofSeq_placeOver U q hL
  obtain ⟨j, w, τ, Φ, hov, hM, -, ar, ε, r, δ, hLL, hD, he⟩ := U.M.blocks _ hR hO
  obtain ⟨hd, v, t0, f, ⟨g, hgK, hg⟩, hI⟩ := hM
  obtain ⟨t, l, ht, hl, rfl⟩ := hD
  have hgS : g ∈ U.M.S.K.toSubgroup :=
    (U.M.fits.K g).2 hgK
  have hO' := hO.conj (g := g) (Place.Aux.conj_iff hgS)
  rw [hg] at hO'
  obtain ⟨hne, hp⟩ := eventually_tame_ne U _ rfl hO'.moving hO'.isTau
  have hu : IsUnit l := l_unit U j w τ v t0 ar hLL.1 l t hov (.of_forall fun n => (hd n).1)
    (hI.mono fun n ⟨hl, k⟩ => ⟨hl, by
      obtain ⟨ι, hι, -, himg, -⟩ := k
      exact ⟨ι, hι, himg⟩⟩) hne hp ht hl
  have hpr : ∀ᶠ n in NatHyperfilter, v n ∈ Z.primeOf (Gal U.Gr.D.K) (indexedPlaceOver U q n) :=
    ((fieldSeq_K U).prime (indexedPlaceOver U q) v).1 ⟨g, hgS, congrArg Marked.w hg⟩
  have hji : j = i := by
    obtain ⟨n, ⟨σ, hσ, e⟩, hov, hI, hL⟩ := (hpr.and (hov.and (hI.and hL))).exists
    refine (Prod.ext_iff.1 (U.Gr.D.hq (a₁ := (j, n)) (a₂ := (i, n)) (IsDedekindDomain.HeightOneSpectrum.ext ?_))).1
    show (U.Gr.D.q j n).asIdeal = (U.Gr.D.q i n).asIdeal
    have h2 : (U.Gr.D.q j n).asIdeal = (v n).ideal.under (𝓞 U.Gr.D.F) := by
      rw [← ArtinGaloisProofs.F8_blocks.under_q hov, IsDedekindDomain.HeightOneSpectrum.under_asIdeal, ← hI.1.2]
      ext x
      simp only [Ideal.mem_comap]
      rfl
    rw [h2, ← e, QPlace.smul_ideal, under_smul (gal_K_le_gal_F₂ U hσ), hL.2]
  subst hji
  refine ⟨_, ?_, he⟩
  split_ifs
  exacts [hu, hu.neg]

end ArtinGaloisProofs.GermDataExistence
