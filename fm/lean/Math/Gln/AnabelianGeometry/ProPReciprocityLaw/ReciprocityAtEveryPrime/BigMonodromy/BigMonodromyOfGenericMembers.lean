import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.BigMonodromy.IndependenceOfConjugatePrymParts
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.BigMonodromy.BigImageStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.GenericMembersAreBig

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
open Filter Topology Module AnabelianReciprocityLaw
open Eigenforms (InInertia)
open Eigenforms.Big hiding frequently_inertia membersAreBig

variable {p : ℕ} [Fact p.Prime]

theorem frequently_inertia {K : Type} [Field K] [NumberField K] {X : Extension K} (V : OpenNormalSubgroup X.Δ)
    (ι : AlgebraicClosure K →+* PadicAlgCl p) (h : HasBigLevels p X) :
    ∃ᶠ a in 𝓝 1, a ∉ torelliPart p (levelAction V) ∧ ∃ τ, InInertia τ ∧ (a, τ) ∈ compatiblePairs V ι := by
  refine fun none => one_ne_zero (Density.tateInertia p 1 ?_)
  filter_upwards [localGalois_le_globalGalois <| eventually_exists_lift X ι <|
    inter_mem ((normaliser V).isOpen.isOpenMap_subtype_val.image_mem_nhds none) h.cyclotomic]
  rintro τ ⟨_, ⟨⟨a, none, rfl⟩, cyclotomic⟩, above⟩ inertial s - -
  replace cyclotomic := cyclotomic <| mem_torelliPart_of_levelAction V <| by_contra fun moves =>
    none ⟨moves, τ, ⟨AddMonoidHomClass.isometry_of_norm τ inertial.1, inertial.2⟩, above⟩
  suffices (cyclotomicCharacter (PadicAlgCl p) p τ).1 = cyclotomicCharacter _ p (X.proj a).toRingEquiv by
    rw [this, cyclotomic]
    simp
  refine PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p ^ n)
  have hξ := hζ.map_of_injective ι.injective
  refine hξ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← cyclotomicCharacter.spec p τ _ hξ.pow_eq_one, ← map_pow, ← cyclotomicCharacter.spec p _ _ hζ.pow_eq_one]
  exact (above ζ).symm

theorem membersAreBig (library : WeilHasBigLevels p) : MembersAreBig p := by
  intro g K _ _ X ι Ψ hX hΨ
  have layers := library g K X hX
  have hg := hX.genus
  filter_upwards [eventually_index hX.surface hg, layers.bigImage] with V ⟨six, dvd⟩ big
  have := compactSpace_of_isOpen (V := V.toSubgroup) V.isOpen
  have := compactSpace_of_isOpen (V := (normaliser V).toSubgroup) (normaliser V).isOpen
  obtain ⟨h, hα, dvd⟩ : ∃ h, IsSurfaceAction p h (levelAction V) ∧ p ∣ 2 * h - 2 :=
    ⟨_, ⟨hX.surface.of_isOpen (by omega) V.isOpen, Nat.succ_le_succ (Nat.mul_pos (by omega) (by omega)),
      continuous_levelAction V⟩, (dvd.mul_right (g - 1)).trans ⟨2, by omega⟩⟩
  replace big := big six _ _ (le_normaliser V) (coe_levelAction V)
  obtain ⟨a, ⟨moves, τ, inertia, pair⟩, unlinked⟩ :=
    ((frequently_inertia V ι layers).and_eventually (eventually_not_isLinked hα big dvd)).exists
  have hh := hα.genus
  refine ⟨2 * h - 2, τ, by omega, inertia, fun e => ?_⟩
  filter_upwards [hα.eventually_hasGram big, (Set.finite_Ioc 0 e).eventually_all.2 fun i hi => unlinked moves i hi.1]
    with t ⟨ht, ne, gram⟩ unlinked
  have := hα.surface.finiteDimensional_cohomology ht
  have b := finBasisOfFinrankEq _ _ (hα.surface.finrank_member ht ne)
  exact ⟨b, isFull_memberMatrix hΨ ht b (hα.isFull b ht dvd (by omega) gram),
    fun i pos le => mt (isLinked_actionMatrix hΨ ht b pair) (unlinked i ⟨pos, le⟩ b)⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
