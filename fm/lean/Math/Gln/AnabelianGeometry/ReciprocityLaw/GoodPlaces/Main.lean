import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.DualGraphs.Defs
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Action
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Frobenius
import Gln.AnabelianGeometry.ReciprocityLaw.LocalToGlobal
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Words

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
open NumberField Filter Polynomial

variable {K : Type} [Field K] [NumberField K]

theorem frequently_placesOver (L : Type) [Field L] [NumberField L] [Algebra K L] {S : Set (Place K)}
    (h : ∃ᶠ v in cofinite, v ∈ S) : ∃ᶠ w in cofinite, w ∈ placesOver L S := by
  rw [frequently_cofinite_iff_infinite] at h ⊢
  refine fun fin => h (((fin.image fun w => w.asIdeal.under (𝓞 K)).preimage
    (f := fun v : Place K => v.asIdeal) fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext).subset
    fun v hv => ?_)
  obtain ⟨P, hP, lies⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L)
  exact ⟨⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩,
    ⟨v, hv, lies⟩, lies.over.symm⟩

theorem naturalDensityOne_mono (h : Step.Density) {S T : Set (Place K)} (hS : NaturalDensityOne S)
    (hT : ∀ᶠ v in cofinite, v ∈ S → v ∈ T) : NaturalDensityOne T :=
  h.natural K K S T hS (hT.mono fun w hw ⟨v, hv, lies⟩ =>
    hw ((IsDedekindDomain.HeightOneSpectrum.ext lies.over : v = w) ▸ hv))

theorem hasGoodPlaces_of (h : IntegralRep.Main) (weil : Step.GoodReduction)
    (criterion : Degeneration.GoodReductionCriterion) (K : Type) [Field K] [NumberField K]
    (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime] (hX : X.IsClosedSurface)
    (hW : ∀ᶠ v in cofinite, X.WeightsAt v) (hℓ : X.Nondegenerate ℓ) : X.HasGoodPlaces := by
  obtain ⟨Y, T, hY, curve, unramified, detect⟩ := criterion K X hX
  obtain ⟨V⟩ := hX.isHyperbolic.nonempty_layer Y ℓ
  obtain ⟨ρ, hρ⟩ := V.exists_extendsTo hX.isHyperbolic hY
  obtain ⟨g, hg⟩ := (hρ.exists_rootPart_iff ⊥).2 (hℓ Y V)
  have hT : ∀ᶠ v in cofinite,
      (∀ e, IsFrobenius v (X.proj e) → rootPart (ρ e).val = ⊥) → v ∈ T := by
    filter_upwards [detect ℓ V ρ hρ, hW] with v hv hW h0
    obtain ⟨e, he⟩ := X.surjective.exists.1 (Galois.exists_isFrobenius v)
    exact hv hW e he (h0 e he)
  have many : ∃ᶠ v in cofinite,
      v ∈ {v ∈ T | ∀ w : Place Y.L, w.asIdeal.LiesOver v.asIdeal → UnramifiedAt V.ρ w} := by
    refine (frequently_isGeneric h hρ.eventually_eq_one).mp ?_
    filter_upwards [hT, unramified ℓ Y V] with v hT hV generic
    have := hT fun e he => (generic e he).eq_bot hg
    exact ⟨this, hV this⟩
  obtain ⟨w, ⟨v, hv, lies⟩, good, hw⟩ := ((frequently_placesOver Y.L many).and_eventually
    ((weil K X hX.isHyperbolic Y ℓ V).and (eventually_natCast_notMem Y.L ℓ))).exists
  obtain ⟨P, hP, frobenius⟩ := good ⟨v, curve hv.1, lies⟩ (hv.2 w lies)
  obtain ⟨r, hr⟩ := Y.surjective.exists.1 (Galois.exists_isFrobenius w)
  obtain ⟨ι⟩ := (h K ℓ).basics.embedding
  have expanding : IsExpanding ρ (ι.comp (algebraMap _ _)) r := fun z hz => by
    rw [hρ.apply_coe, (frobenius ℓ V hw).2 _ hr, Polynomial.map_map,
      RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ ℂ)] at hz
    rw [hP.2 z hz, Real.lt_sqrt zero_le_one]
    linarith [Galois.PrimeSums.two_le_absNorm w]
  refine fun Y' V' => naturalDensityOne_mono (Galois.density h)
    (expanding.naturalDensityOne h hρ.eventually_eq_one) ?_
  filter_upwards [hT, unramified 2 Y' V'] with v hT hV hv using ⟨curve (hT hv), hV (hT hv)⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.GoodPlaces
