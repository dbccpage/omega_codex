import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (p : ℕ) [Fact p.Prime] (k k' G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem place_stabilizers_closure_eq_extension (ι : k →+* k') (T : BranchedGaloisCover k G) (U : BranchedGaloisCover k' G) (J : T.KK →+* U.KK) (e : T.Ext ι U J) (V : Subgroup G) :
    Subgroup.closure {v : V | ∃ O : Place k T.KK, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af (v : G) O O} =
      Subgroup.closure {v : V | ∃ O : Place k' U.KK, ProfiniteSurfaceGroupLocal.MapsPlaceTo U.af (v : G) O O} := by
  have c := kex_holds k k' G ι T U J e
  have r := Rs_tower_of_rationalResidueOfAlgebraic k G (rational_residue_of_isAlgebraic k) T
  have f := constantExtension_ramification k k' G ι _ _ J c T.af U.af r (Rs_tower_of_rationalResidueOfAlgebraic k' G (rational_residue_of_isAlgebraic k') U) T.lin U.lin T.inj e.eqv
  refine le_antisymm (Subgroup.closure_mono ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro v ⟨O, hd⟩
    obtain ⟨P, hP, -⟩ := constantExtension_existsUnique_place k k' ι _ _ J c r O
    exact ⟨P, ((f v).2 O O P P hP hP).1 hd⟩
  · rintro v ⟨P, hd⟩
    by_cases hne : (v : G) = 1
    · have : v = 1 := Subtype.ext hne
      rw [this]; exact one_mem _
    · obtain ⟨O, hO⟩ := (f v).1 P hne hd
      exact Subgroup.subset_closure ⟨O, ((f v).2 O O P P hO hO).2 hd⟩

theorem lev_of_constant_extension (ι : k →+* k') (T : BranchedGaloisCover k G) (U : BranchedGaloisCover k' G) (J : T.KK →+* U.KK) (e : T.Ext ι U J) (V : Subgroup G)
    (h : Lev p T V) : Lev p U V := by
  obtain ⟨Q, _, _, _, _, _, _, g, a, b, q, T1, i, hs, hc, hq, hf, ⟨h1, h2⟩, hk⟩ := h
  obtain ⟨U1, J1, e1⟩ := bcx_holds k k' Q ι T1
  have c := kex_holds k k' G ι T U J e
  have c1 := kex_holds k k' Q ι T1 U1 J1 e1
  obtain ⟨τ, ⟨t1, t2⟩, -⟩ := constantExtension_map k k' ι _ _ J c ι _ _ J1 c1 rfl i.toRingHom (.refl k) (.refl k') i.commutes (fun _ => rfl)
  let i' : U1.KK →ₐ[k'] U.KK := { τ with commutes' := t2 }
  have s1 : ∀ z, i' (J1 z) = J (i z) := t1
  have eq : ∀ (v : V) z, i' (U1.af (q v) z) = U.af v (i' z) := by
    intro v z
    have hz : z ∈ adjoin k' (Set.range J1) := e1.gen ▸ trivial
    induction hz using adjoin_induction with
    | mem x hx => obtain ⟨w, rfl⟩ := hx; rw [← e1.eqv, s1, s1, h1, e.eqv]
    | algebraMap c => rw [U1.lin.1, i'.commutes, U.lin.1]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | inv x _ hx => simp only [map_inv₀, hx]
    | mul x y _ _ hx hy => simp only [map_mul, hx, hy]
  refine ⟨Q, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, g, a, b, q, U1, i', hs, hc, hq,
    ((glu_holds₂ k k' Q ι T1 T1 U1 U1 J1 J1 e1 e1).2.2.2.2 g).1 hf, ⟨eq, fun y => ⟨?_, fun hy => ?_⟩⟩, ?_⟩
  · rintro ⟨z, rfl⟩ v hv
    rw [← eq, MonoidHom.mem_ker.1 hv, map_one]; rfl
  · have hy' : y ∈ fx k' U.af (q.ker.map V.subtype) := subset_adjoin _ _ (by rintro _ ⟨v, hv, rfl⟩; exact hy v hv)
    rw [(constantExtensionFixedField_holds k k' G ι _ _ J c T.af U.af T.lin U.lin.1 e.eqv).2] at hy'
    have le : adjoin k' (J '' fx k T.af (q.ker.map V.subtype)) ≤ i'.fieldRange := by
      rw [adjoin_le_iff]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨w, rfl⟩ := (h2 x).2 fun v hv => ((finiteOrbitsTranscendenceOne_holds k G T.KK T.af T.lin).2.1 _ x).1 hx v ⟨v, hv, rfl⟩
      exact ⟨J1 w, s1 w⟩
    exact le hy'
  · rw [← place_stabilizers_closure_eq_extension k k' G ι T U J e V]; exact hk

theorem placeStabilizersUnchanged_holds : PlaceStabilizersUnchanged p k k' G := fun ι T U J e h N hN =>
  let ⟨V, h1, h2, h3, h4⟩ := h N hN
  ⟨V, h1, h2, h3, lev_of_constant_extension p k k' G ι T U J e V h4⟩
end ProPGrothendieck
