import Gln.AnabelianGeometry.CoveringTowers.Action.Main
import Gln.AnabelianGeometry.CoveringTowers.Exponent.Main
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Main
import Gln.AnabelianGeometry.CoveringTowers.Unique.Main
import Gln.AnabelianGeometry.CoveringTowers.Unique.Uniqueness

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

namespace Lifting

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} {V : Family p X.group}

theorem eventuallyEq_of_similarAt {S S' : System X} {U : Cover X}
    {τ τ' : ∀ U : Subgroup X.group, X.group → Iwasawa p (Layer U)} (hS : S.HasTraces τ)
    (hS' : S'.HasTraces τ') (h : S.SimilarAt S' U) :
    τ U.subgroup =ᶠ[large p X.group] τ' U.subgroup := by
  obtain ⟨e, ψ, he⟩ := h
  filter_upwards [hS U, hS' U,
    Large.eventually_character_eq_one (Large.mem_of_isOpen U.isOpen_normalizer) ψ]
  rintro n ⟨_, f, hf, htrace⟩ ⟨_, f', hf', htrace'⟩ ⟨_, hψ⟩
  rw [Crowell.hasTrace_iff] at htrace htrace'
  rw [← htrace, ← htrace']
  exact (Crowell.trace_eq_of_linearEquiv e fun v => by rw [hf, hf', he, hψ, one_smul]).symm

variable (h : Standing ρ X) (hk : 2 ≤ k) (hV : IsIntegralFamily ρ X V)

include h hk hV

theorem exists_lift : ∃ L : Lift X, IsGenericTwist X V L.family := by
  obtain ⟨m, S, τ, hS, hτ⟩ := actionStep h hk V hV
  obtain ⟨L, S', hS', hsimilar⟩ := groupStep h S
  have hL : IsAdamsImage X m V.interpolant L.family.interpolant := fun U => by
    obtain ⟨f, hf, hfτ⟩ := hτ U
    refine ⟨f, hf, ?_⟩
    filter_upwards [hfτ, eventuallyEq_of_similarAt hS (memberStep h L S' hS').1 (hsimilar U)]
      with n hn hn'
    rw [hn, hn']
  obtain rfl := exponentStep h hk V hV L m hL
  refine ⟨L, ((genericStep h hk V hV).2 _ (lefschetzStep h L)).2 fun U => ?_⟩
  have := (S.complex U).isFree
  obtain ⟨f, hf, hfL⟩ := hL U
  rwa [hf.eq_id, Iwasawa.map_id] at hfL

theorem exists_system {L : Lift X} (hL : IsGenericTwist X V L.family) :
    ∃ S : System X, S.IsAlexander L ∧ S.HasTraces V.interpolant := by
  obtain ⟨S, hS⟩ := alexanderStep h L
  refine ⟨S, hS, fun U => ?_⟩
  filter_upwards [(memberStep h L S hS).1 U, ((genericStep h hk V hV).2 _ (lefschetzStep h L)).1 hL U]
    with n hn heq
  rwa [heq]

theorem isomorphic {L L' : Lift X} (hL : IsGenericTwist X V L.family)
    (hL' : IsGenericTwist X V L'.family) : L.Isomorphic L' := by
  obtain ⟨S, hS, htrace⟩ := exists_system h hk hV hL
  obtain ⟨S', hS', htrace'⟩ := exists_system h hk hV hL'
  exact uniquenessStep h L L' S S' hS hS' (rigidityStep h hk V hV S S' htrace htrace')

end Lifting

theorem liftingTheorem : LiftingTheorem := by
  intro p g k _ G ρ X hg hp hk hX
  have h : Standing ρ X := ⟨hg, hp, by omega, hX⟩
  refine ⟨lefschetzStep h, fun V hV => ⟨?_, (genericStep h hk V hV).1⟩⟩
  obtain ⟨L, hL⟩ := Lifting.exists_lift h hk hV
  exact ⟨L, hL, fun _ => Lifting.isomorphic h hk hV hL⟩

end MainClauses.AnabelianReciprocity.Tower
