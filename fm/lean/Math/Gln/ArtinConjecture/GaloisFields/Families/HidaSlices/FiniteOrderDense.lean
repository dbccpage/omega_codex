import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.FiniteOrderPoints
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.ClassicalDensity
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.FiniteOrderPointDensity

theorem dense_ev {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {O : Subring K} {G : Type} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (x : ArtinSoluble.Iwasawa O G) (hx : x ≠ 0) :
    ∃ f : ArtinSoluble.Iwasawa O G →+* K, (∀ o, f (algebraMap O _ o) = o) ∧
      (∀ g, IsOfFinOrder (f (ArtinSoluble.Iwasawa.of O g))) ∧ f x ≠ 0 := by
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, ArtinSoluble.Iwasawa.proj U x ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx (ArtinSoluble.Iwasawa.ext fun U => by rw [hc U, map_zero])
  let Q := G ⧸ U.toSubgroup
  have : Finite Q := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen'
  have : NeZero (Monoid.exponent Q) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent Q : ℕ) : K) := NeZero.charZero
  let v : Q → ((Q →* Kˣ) →* K) := fun q => (Units.coeHom _).comp (MonoidHom.eval q)
  have hv : Function.Injective v := by
    intro q r hqr
    by_contra hne
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q K
      (a := q / r) (by simpa [div_eq_one] using hne)
    refine hφ ?_
    rw [map_div, div_eq_one]
    exact Units.ext (DFunLike.congr_fun hqr φ)
  have li := (linearIndependent_monoidHom (Q →* Kˣ) K).comp v hv
  set z := ArtinSoluble.Iwasawa.proj U x with hz
  obtain ⟨φ, hφ⟩ : ∃ φ : Q →* Kˣ, (z.coeff.sum fun q a => (a : K) * v q φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : z.coeff.mapRange O.subtype O.subtype.map_zero = 0 := by
      refine linearIndependent_iff.1 li _ ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      funext φ
      simpa [Finsupp.sum, Finset.sum_apply] using hc φ
    exact hU (by
      apply MonoidAlgebra.coeff_injective
      ext q
      simpa using DFunLike.congr_fun h0 q)
  let η : G →* Kˣ := φ.comp (QuotientGroup.mk' U.toSubgroup)
  have hη : ∀ g ∈ U, η g = 1 := fun g hg => by
    have : (g : Q) = 1 := (QuotientGroup.eq_one_iff g).2 hg
    show φ (g : Q) = 1
    rw [this, map_one]
  refine ⟨(ArtinSoluble.Iwasawa.evalLevel O.subtype η U hη).comp (ArtinSoluble.Iwasawa.proj U).toRingHom, fun o => ?_,
    fun g => ?_, fun he => hφ (Eq.trans ?_ he)⟩
  · change ArtinSoluble.Iwasawa.evalLevel _ η U hη (ArtinSoluble.Iwasawa.proj U (algebraMap O _ o)) = _
    rw [ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.evalLevel_single]; simp
  · change IsOfFinOrder (ArtinSoluble.Iwasawa.evalLevel _ η U hη (ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.of O g)))
    rw [ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.evalLevel_single, map_one, one_mul]
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.card Q, Nat.card_pos, ?_⟩
    show (φ (g : Q) : K) ^ Nat.card Q = 1
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  · change _ = ArtinSoluble.Iwasawa.evalLevel O.subtype η U hη z
    conv_rhs => rw [show z = z.coeff.sum fun q a => MonoidAlgebra.single q a from (MonoidAlgebra.sum_coeff_single z).symm]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | _ g => rw [ArtinSoluble.Iwasawa.evalLevel_single]; rfl

theorem foDenseC [ArtinGalois.Fam.CanP] (hsl : ArtinGalois.Fam.SliceBasicProperties) : ArtinGalois.ZW.FiniteOrderPointsDense₂ := by
  unfold ArtinGalois.ZW.FiniteOrderPointsDense₂ ArtinGalois.ZW.AllSl
  intro J D c A 𝔊 φ0 𝓕 a b Sl Bz hseed _ _ g hg
  obtain ⟨-, -, h, hh0, hh⟩ := hsl J D c A 𝔊 φ0 𝓕 a hseed b Sl
  by_contra hg0
  let ι : A.IW b.c' →+* Sl.Λ := algebraMap _ _
  have : Module.Finite (A.IW b.c') Sl.Λ := Sl.fin
  have : IsDomain (A.IW b.c') := Function.Injective.isDomain ι Sl.inj
  have hint : ι.IsIntegral := fun t => Algebra.IsIntegral.isIntegral t
  obtain ⟨s, hs, hdvd⟩ := ArtinGaloisProofs.ClassicalPointsDense.exists_dvd ι hint (g * h) (mul_ne_zero hg0 hh0)
  have : CharZero (ArtinGalois.Fam.PadicComplexUltrapower J.p) := (RingHom.charZero_iff (ArtinGalois.Fam.cstQ J.p).injective).1 inferInstance
  obtain ⟨f, hfA, hfG, hfs⟩ := dense_ev s hs
  obtain ⟨X, hX⟩ := ArtinGaloisProofs.ClassicalPointsDense.exists_lift ι Sl.inj hint f
  have hFo : Sl.IsFiniteOrderSlicePoint X := ⟨fun o => (DFunLike.congr_fun hX _).trans (hfA o),
    fun w => (show X (ι _) = f _ from DFunLike.congr_fun hX _) ▸ hfG w⟩
  refine hfs ?_
  rw [← hX, RingHom.comp_apply]
  refine zero_dvd_iff.1 ?_
  have hgh : X (g * h) = 0 := by
    rw [map_mul]
    by_cases hXh : X h = 0
    · rw [hXh, mul_zero]
    · rw [hg X hFo (hh X hFo hXh), zero_mul]
  exact hgh ▸ map_dvd X hdvd

end ArtinGaloisProofs.FiniteOrderPointDensity

theorem ArtinGalois.FiniteOrderPointsDense.finiteOrderDenseAll_holds : ArtinGalois.FiniteOrderPointsDense.FiniteOrderDenseAll := by
  unfold ArtinGalois.FiniteOrderPointsDense.FiniteOrderDenseAll ArtinGalois.ZW.FiniteOrderDenseAll
  intro _ hsl _
  exact ArtinGaloisProofs.FiniteOrderPointDensity.foDenseC hsl
