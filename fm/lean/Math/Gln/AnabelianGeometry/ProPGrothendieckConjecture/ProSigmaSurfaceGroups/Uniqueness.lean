import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.EquivariantEmbeddingUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Main

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

variable {k Q F : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ}

omit [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] in
theorem ful_quotient_of_level (hg : 1 ≤ g) {S : BranchedGaloisCover k Q} (hS : S.IsFreeOnPlacesWithGenus g) {V : Subgroup Q} {q : V →* F} (hV : IsOpen (V : Set Q))
    (hc : Continuous q) (hs : Function.Surjective q) {S1 : BranchedGaloisCover k F} {j : S1.KK →ₐ[k] S.KK} (h : Quo S V q S1 j) :
    S1.IsFreeOnPlacesWithGenus (V.index * (g - 1) + 1) := by
  refine ⟨genus_fixedField_top_of_genus_fixedField hs h.1 h.2 (inF.gn k) (genus_fixedField_openSubgroup_fullTower inF S hS V hV _ ?_), fun P d hd => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hg
    rw [Nat.add_sub_cancel]
    ring
  · obtain ⟨v, rfl⟩ := hs d
    obtain ⟨O, hO⟩ := (quo_orb h.2 hV hc).1 P
    obtain ⟨w, hw, hm⟩ := quo_up h.1 h.2 hV hc hO hO hd
    rw [← hw, show w = 1 from Subtype.ext (hS.2 O w.1 hm), map_one]

theorem surface_sol_comap_level_quotient (hg : 1 ≤ g) {T : BranchedGaloisCover k Q} {K1 : IntermediateField k T.KK} (hK : T.Sol g K1) {V : Subgroup Q} {q : V →* F}
    (hV : IsOpen (V : Set Q)) (hc : Continuous q) (hs : Function.Surjective q) {T1 : BranchedGaloisCover k F} {i : T1.KK →ₐ[k] T.KK}
    (h : Quo T V q T1 i) : T1.Sol (V.index * (g - 1) + 1) (K1.comap i) := by
  obtain ⟨S, θ, hS, hθ, rfl⟩ := hK
  obtain ⟨S1, j, hj⟩ := allQuotientTowerExists_holds k F Q S V q hV hc hs
  obtain ⟨ψ, hψ⟩ := exists_algHom_lift_of_forall_mem_range i (θ.comp j) fun z => (h.2 _).2 fun v hv =>
    (hθ v.1 (j z)).symm.trans (congrArg θ ((hj.2 _).1 ⟨z, rfl⟩ v hv))
  have hψ' : ∀ z, i (ψ z) = θ (j z) := hψ
  refine ⟨S1, ψ, ful_quotient_of_level hg hS hV hc hs hj, fun d z => i.toRingHom.injective ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := hs d
    show i _ = i _
    rw [h.1, hψ', hψ', hj.1]
    exact hθ _ _
  · ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨j w, (hψ' w).symm⟩
    · rintro ⟨y, hy⟩
      have hy' : θ y = i z := hy
      obtain ⟨w, rfl⟩ := (hj.2 y).2 fun v hv => θ.toRingHom.injective (by
        show θ _ = θ _
        rw [hθ, hy']
        exact (h.2 _).1 ⟨z, rfl⟩ v hv)
      exact ⟨w, i.toRingHom.injective ((hψ' w).trans hy')⟩

theorem aUNQ_of_aLV_surface (lv : aLV) : allProSigmaSurfaceSolutionUnique := by
  intro p _ P k _ _ _ Q _ _ _ _ _ _ g a b hS hι T K1 h1
  have hg : 1 ≤ g := le_trans one_le_two hS.2.2.1.1
  refine ⟨fun F _ _ _ _ _ _ V q T1 i hV _ hq h => ⟨_, surface_sol_comap_level_quotient hg h1 hV hq.1 hq.2.1 h⟩, fun K2 h2 => ?_⟩
  ext z
  obtain ⟨V, hz⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (T.lin.2 z)
    (show T.af 1 z = z by rw [map_one]; rfl)
  have hV : IsOpen (V.toSubgroup : Set Q) := V.isOpen
  obtain ⟨F, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V.toSubgroup hV).1
  obtain ⟨T1, i, h⟩ := allQuotientTowerExists_holds k F Q T V.toSubgroup q hV hq.1 hq.2.1
  obtain ⟨-, α, β, hF, -⟩ := lv p P Q F a b hS V.toSubgroup q hV inferInstance hq
  have e := unq_holds_surface p k F α β hF hι T1 _ _ (surface_sol_comap_level_quotient hg h1 hV hq.1 hq.2.1 h) (surface_sol_comap_level_quotient hg h2 hV hq.1 hq.2.1 h)
  obtain ⟨w, rfl⟩ := (h.2 z).2 fun v _ => hz v.2
  exact SetLike.ext_iff.1 e w

end ProPGrothendieck.ProSigmaSurfaceGroups
