import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.CurveOpenSubgroups

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable {k k' G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group G] [TopologicalSpace G]

theorem nonempty_place_of_genus {K : Type} [Field K] [Algebra k K] {E : IntermediateField k K} {n : ℕ} (h : IsFunctionFieldOfGenus k E n) :
    Nonempty (Place k K) := by
  obtain ⟨_, _, _, -⟩ := h
  letI : Algebra (RatFunc k) K := (E.val.toRingHom.comp (algebraMap (RatFunc k) E)).toAlgebra
  haveI : IsScalarTower k (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun c => by
    show _ = (algebraMap (RatFunc k) E (algebraMap k _ c)).1
    rw [← IsScalarTower.algebraMap_apply]; rfl
  exact nonempty_place_of_ratFunc_algebra k K

def meetsBranchOrbits (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (af : G →* RingAut K) (S : Finset (Place k K)) : Prop :=
  ∀ O d, d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O0 O

section
omit [CharZero k] [IsAlgClosed k] [CharZero k'] [IsAlgClosed k']
variable {ι : k →+* k'} {K U : Type} [Field K] [Algebra k K] [Field U] [Algebra k' U] {J : K →+* U}
  (hC : Cx ι J) (hR : AllPlacesRational k K) (hR' : AllPlacesRational k' U) {af : G →* RingAut K} {bf : G →* RingAut U} (ha : ProfiniteSurfaceGroupLocal.Lin k af)
  (hb : ProfiniteSurfaceGroupLocal.Lin k' bf) (hi : Function.Injective af) (he : ∀ d z, J (af d z) = bf d (J z))
include hC hR hR' ha hb hi he

theorem exists_place_extension_meetsBranchOrbits_image : ∃ g : Place k K → Place k' U, ∀ [DecidableEq (Place k' U)] (S : Finset (Place k K)),
    meetsBranchOrbits k af S → meetsBranchOrbits k' bf (S.image g) := by
  have f := constantExtension_ramification k k' G ι K U J hC af bf hR hR' ha hb hi he
  choose g hg using fun O => (constantExtension_existsUnique_place k k' ι K U J hC hR O).exists
  refine ⟨g, fun S h P d hd hP => ?_⟩
  obtain ⟨O, hO⟩ := (f d).1 P hd hP
  obtain ⟨O0, h0, e, h1⟩ := h O d hd (((f d).2 O O P P hO hO).2 hP)
  exact ⟨g O0, Finset.mem_image_of_mem g h0, e, ((f e).2 O0 O _ P (hg O0) hO).1 h1⟩

theorem exists_place_restriction_meetsBranchOrbits_image [Nonempty (Place k K)] : ∃ g : Place k' U → Place k K, ∀ [DecidableEq (Place k K)] (S : Finset (Place k' U)),
    meetsBranchOrbits k' bf S → meetsBranchOrbits k af (S.image g) := by
  have f := constantExtension_ramification k k' G ι K U J hC af bf hR hR' ha hb hi he
  choose! g hg using fun (P : Place k' U) (h : ∃ O : Place k K, P.1.comap J = O.1) => h
  refine ⟨g, fun S h O d hd hO => ?_⟩
  obtain ⟨P, hP, -⟩ := constantExtension_existsUnique_place k k' ι K U J hC hR O
  obtain ⟨P0, h0, e, h1⟩ := h P d hd (((f d).2 O O P P hP hP).1 hO)
  have h2 : ∃ O0 : Place k K, P0.1.comap J = O0.1 := by
    refine ⟨⟨P0.1.comap J, fun c => ?_, fun ht => O.2.2 (eq_top_iff.2 fun z _ => ?_)⟩, rfl⟩
    · rw [ValuationSubring.mem_comap, hC.cst]; exact P0.2.1 _
    · have h3 : (af e).symm z ∈ P0.1.comap J := by rw [ht]; trivial
      have h4 := (h1 _).1 (ValuationSubring.mem_comap.1 h3)
      rw [← he, RingEquiv.apply_symm_apply] at h4
      rw [← hP]; exact h4
  exact ⟨g P0, Finset.mem_image_of_mem g h0, e, ((f e).2 _ O P0 P (hg P0 h2) hP).2 h1⟩
end

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {ι : k →+* k'} {T : BranchedGaloisCover k G} {U : BranchedGaloisCover k' G} {J : T.KK →+* U.KK} (e : T.Ext ι U J)
include e

theorem gn_iff_constant_extension (n : ℕ) : IsFunctionFieldOfGenus k (fx k T.af ⊤) n ↔ IsFunctionFieldOfGenus k' (fx k' U.af ⊤) n := by
  have c := kex_holds k k' G ι T U J e
  have h4 := (constantExtensionFixedField_holds k k' G ι _ _ J c T.af U.af T.lin U.lin.1 e.eqv).2
  obtain ⟨m, hm⟩ := T.curveCondition
  obtain ⟨J', c', -⟩ := (constantExtension_subfield k k' ι _ _ J c (fx k T.af ⊤)).2
  have hm' : IsFunctionFieldOfGenus k' (fx k' U.af ⊤) m := h4 ⊤ ▸ constantExtension_genus k k' ι _ _ J' c' m hm
  rw [(gn_holds₂ k _ _ m hm).1 (.refl _) (.refl _) (fun _ => rfl) n, (gn_holds₂ k' _ _ m hm').1 (.refl _) (.refl _) (fun _ => rfl) n]

theorem largestTower_iff_of_constantExtension (r : ℕ) : Max T r ↔ Max U r := by
  classical
  have c := kex_holds k k' G ι T U J e
  have r1 := Rs_tower_of_rationalResidueOfAlgebraic k G (rational_residue_of_isAlgebraic k) T
  have r2 := Rs_tower_of_rationalResidueOfAlgebraic k' G (rational_residue_of_isAlgebraic k') U
  constructor
  · rintro ⟨n, S, h1, h2, h3, h4⟩
    obtain ⟨g, hg⟩ := exists_place_extension_meetsBranchOrbits_image c r1 r2 T.lin U.lin T.inj e.eqv
    exact ⟨n, S.image g, (gn_iff_constant_extension e n).1 h1, h2.image g, by have := S.card_image_le (f := g); omega, hg S h4⟩
  · rintro ⟨n, S, h1, h2, h3, h4⟩
    haveI := nonempty_place_of_genus T.curveCondition.choose_spec
    obtain ⟨g, hg⟩ := exists_place_restriction_meetsBranchOrbits_image c r1 r2 T.lin U.lin T.inj e.eqv
    exact ⟨n, S.image g, (gn_iff_constant_extension e n).2 h1, h2.image g, by have := S.card_image_le (f := g); omega, hg S h4⟩

theorem unramified_iff_of_constantExtension : Unr T ↔ Unr U := by
  obtain ⟨n, hn⟩ := T.curveCondition
  have h := (glu_holds₂ k k' G ι T T U U J J e e).2.2.2.2 n
  exact ⟨fun u => (h.1 ⟨hn, u⟩).2, fun u => (h.2 ⟨(gn_iff_constant_extension e n).1 hn, u⟩).2⟩
end ProPGrothendieck.FreeGroupTowers
