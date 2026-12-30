import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionUniqueness.ReductionOfPlaces
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def ConstantGenericPlacesExist : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F], IsBaseChangeFunctionField k L A F →
    (∀ V : HPlace k L, ∃ P : HPlace A F, P.1.comap (algebraMap L F) = V.1) ∧
    ∃ P : HPlace A F, ∀ a : L,
      P.1.valuation (algebraMap L F a - algebraMap A F (algebraMap L A a)) < 1

theorem twUnramOff_of_places_subset {k K L A : Type} [Field k] [Field K] [Field L] [Algebra k L]
    [Algebra K L] [Field A] [Algebra L A]
    (hKk : ∀ b : K, ∃ c : k, algebraMap K L b = algebraMap k L c)
    (S : Set (HPlace k L)) (S' : Set (HPlace K L))
    (hS : ∀ U : ValuationSubring L, (∃ V ∈ S', V.1 = U) → (∃ V ∈ S, V.1 = U))
    (E : IntermediateField L A) (h : twUnramOff K L A S' E) : twUnramOff k L A S E := by
  intro W hW hk hnot
  refine h W hW (fun b => ?_) (fun ⟨V, hV, hWV⟩ => hnot ?_)
  · obtain ⟨c, hc⟩ := hKk b
    rw [hc]; exact hk c
  · obtain ⟨V', hV', e⟩ := hS _ ⟨V, hV, rfl⟩
    exact ⟨V', hV', hWV.trans e.symm⟩

theorem reduction_constantGenericPlaces_set (hC : ConstantReductionRankOne) (hEx : ConstantGenericPlacesExist)
    {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F] (hb : IsBaseChangeFunctionField k L A F)
    (S : Set (HPlace k L)) (z : HPlace k L)
    (O : ValuationSubring A) [Algebra (IsLocalRing.ResidueField O) L]
    (hO : O.comap (algebraMap L A) = z.1)
    (hc : ∀ (c : k) (h : algebraMap k A c ∈ O),
        algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) =
          algebraMap k L c)
    (G : GoodRed A O F L) (hG : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    (R : GoodReductionWithPlaces A O F L (ConstantAndGenericPlaces k L A F S)) (hRG : R.Gr = G) :
    ∀ U : ValuationSubring L, (∃ V ∈ insert z S, V.1 = U) ↔ (∃ W ∈ R.redSet, W.1 = U) := by
  obtain ⟨hkc0, hLf, hAc, hLA, hkc, hli, hgen⟩ := hb
  have : IsAlgClosed k := hkc0
  have : IsAlgClosed A := hAc
  obtain ⟨hset, hkO, hres⟩ := rank_one_over_place k L A hkc0 hLf hAc hLA O z hO
  obtain ⟨G0, hG0, -, -, hxi, hQ⟩ := hC k A O hset hkO hres L hc hLf F hkc hli hgen
  obtain ⟨hA, hr⟩ := goodRed_unique hkc hgen hres hc G0 G hG0 hG
  have hall : AllDegOne A F := (CBaseT_base A F G.fun_F).2.2.2.2.2.1
  let toR : HPlace k L → HPlace (IsLocalRing.ResidueField O) L := fun V =>
    ⟨V.1, fun b => by
      obtain ⟨c, hc0, rfl⟩ := hres b
      rw [hc]; exact V.2.1 c, V.2.2⟩
  have hred : ∀ P ∈ ConstantAndGenericPlaces k L A F S, ∃ V : HPlace k L, V ∈ insert z S ∧ G.RedAt P (toR V) := by
    intro P hP
    rcases hP with ⟨V, hV, hPV⟩ | hPe
    · exact ⟨V, Set.mem_insert_of_mem _ hV,
        (redAt_iff_of_red_eq G0 G hA hr P (toR V)).1 (hQ P (toR V) hPV)⟩
    · exact ⟨z, Set.mem_insert _ _, (redAt_iff_of_red_eq G0 G hA hr P (toR z)).1
        (hxi (IsScalarTower.toAlgHom k L A) P hPe (toR z) hO.symm)⟩
  subst hRG
  intro U
  constructor
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨hex1, hex2⟩ := hEx k L A F ⟨hkc0, hLf, hAc, hLA, hkc, hli, hgen⟩
    rcases hV with rfl | hVS
    · obtain ⟨P, hP⟩ := hex2
      exact ⟨toR V, ⟨P, Or.inr hP, (redAt_iff_of_red_eq G0 R.Gr hA hr P (toR V)).1
        (hxi (IsScalarTower.toAlgHom k L A) P hP (toR V) hO.symm)⟩, rfl⟩
    · obtain ⟨P, hP⟩ := hex1 V
      exact ⟨toR V, ⟨P, Or.inl ⟨V, hVS, hP⟩, (redAt_iff_of_red_eq G0 R.Gr hA hr P (toR V)).1
        (hQ P (toR V) hP)⟩, rfl⟩
  · rintro ⟨W, ⟨P, hP, hPW⟩, rfl⟩
    obtain ⟨V, hV, hPV⟩ := hred P hP
    have e1 : toR V = W := (R.h P (hall P)).2 _ _ hPV hPW
    exact ⟨V, hV, congrArg Subtype.val e1⟩

end G
end PadicSections
