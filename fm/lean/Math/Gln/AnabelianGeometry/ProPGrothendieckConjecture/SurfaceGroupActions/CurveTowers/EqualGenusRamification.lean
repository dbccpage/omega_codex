import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.ProfiniteStabiliserCounts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.GaloisStableSubfieldAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res MulAction
section
variable {k L Q : Type} [Field k] [Field L] [Algebra k L] [Group Q] (af : Q →* RingAut L)
  (hc : ∀ d c, af d (algebraMap k L c) = algebraMap k L c)

@[reducible] def placeAction₂ : MulAction Q (Place k L) where
  smul d O := ⟨O.1.comap (af d⁻¹ : L →+* L), fun c => by
      change af d⁻¹ _ ∈ O.1
      rw [hc]; exact O.2.1 c, fun e => O.2.2 (top_le_iff.1 fun z _ => by
      have : af d z ∈ O.1.comap (af d⁻¹ : L →+* L) := by rw [e]; trivial
      change af d⁻¹ _ ∈ O.1 at this
      rwa [gal_inv] at this)⟩
  one_smul O := Subtype.ext (SetLike.ext fun z => by
    change af 1⁻¹ z ∈ O.1 ↔ _
    rw [inv_one, map_one]; rfl)
  mul_smul d e O := Subtype.ext (SetLike.ext fun z => by
    change af (d * e)⁻¹ z ∈ O.1 ↔ af e⁻¹ (af d⁻¹ z) ∈ O.1
    rw [mul_inv_rev, gal_mul])

theorem moves_place_iff (d : Q) (O O' : Place k L) : ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O' ↔ (letI := placeAction₂ af hc; d • O = O') := by
  refine ⟨fun h => Subtype.ext (SetLike.ext fun z => ?_), fun h z => ?_⟩
  · change af d⁻¹ z ∈ O.1 ↔ _
    rw [h, gal_inv']
  · rw [← h]
    change _ ↔ af d⁻¹ _ ∈ O.1
    rw [gal_inv]

theorem rm_iff_place_action [TopologicalSpace Q] [CharZero k] [IsAlgClosed k] (S : Finset (Place k L)) :
    IsRamifiedOnlyOver af S ↔ (letI := placeAction₂ af hc; meetsNonfreeOrbits Q S) := by
  let := placeAction₂ af hc
  simp only [IsRamifiedOnlyOver, meetsNonfreeOrbits, moves_place_iff af hc]
  refine ⟨fun h x hx => ?_, fun h x d hd e => h x fun e' => hd ?_⟩
  · obtain ⟨d, h1, h2⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left hx
    exact h x d h2 h1
  · exact Subgroup.mem_bot.1 (e' ▸ e)

theorem setOf_mv_eq_stabilizer (O : Place k L) : {d | ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O} = (letI := placeAction₂ af hc; (stabilizer Q O : Set Q)) :=
  Set.ext fun d => moves_place_iff af hc d O O

theorem isClosed_setOf_mv [TopologicalSpace Q] [IsTopologicalGroup Q] (h : ProfiniteSurfaceGroupLocal.Lin k af) (O : Place k L) : IsClosed {d | ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O} := by
  simp only [ProfiniteSurfaceGroupLocal.MapsPlaceTo, Set.ofPred_forall]
  exact isClosed_iInter fun z => ⟨isLocallyConstant_orbit_map₂ h.2 z {w | z ∈ O.1 ↔ w ∈ O.1}ᶜ⟩
end

variable {k L Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] [Group Q] [TopologicalSpace Q]
  [IsTopologicalGroup Q] [CompactSpace Q]

theorem gn_of_mem_iff_intermediateField {A B : IntermediateField k L} {E : IntermediateField k B} (hl : A ≤ B) (hz : ∀ z : B, z ∈ E ↔ z.1 ∈ A) {n : ℕ}
    (h : IsFunctionFieldOfGenus k A n) : IsFunctionFieldOfGenus k E n :=
  let φ : A ≃+* E :=
    { toFun := fun z => ⟨⟨z, hl z.2⟩, (hz _).2 z.2⟩
      invFun := fun z => ⟨z.1.1, (hz _).1 z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  ((genusBasicProperties_holds k _ _ _ h).1 (RingEquiv.refl k) φ (fun _ => rfl) _).2 rfl

theorem stabiliser_counts_of_level_genus (hF : FX) (af : Q →* RingAut L) (h : ProfiniteSurfaceGroupLocal.Lin k af) (hi : Function.Injective af) (N : Subgroup Q) [N.Normal] (hN : IsOpen (N : Set Q))
    (g : Subgroup (Q ⧸ N) → ℕ) (hg : ∀ U, IsFunctionFieldOfGenus k (fx k af (U.comap (QuotientGroup.mk' N))) (g U)) :
    letI := placeAction₂ af h.1
    ∃ (Y : Type) (_ : MulAction (Q ⧸ N) Y) (r : Place k L → Y), isOrbitSet N r ∧
      (∀ y : Y, IsCyclic (stabilizer (Q ⧸ N) y)) ∧ {y : Y | stabilizer (Q ⧸ N) y ≠ ⊥}.Finite ∧
      ∀ U : Subgroup (Q ⧸ N), 2 * g ⊥ + 2 * Nat.card U = 2 + Nat.card U * (2 * g U) +
        ∑ᶠ d ≠ (1 : U), {y : Y | d.1 ∈ stabilizer (Q ⧸ N) y}.ncard := by
  let := placeAction₂ af h.1
  have : Finite (Q ⧸ N) := N.quotient_finite_of_isOpen hN
  have hm := gal_mem af h.1
  have hs : ∀ d, ∀ z ∈ fx k af N, af d z ∈ fx k af N := fun d z hz => (hm _ _).2 fun o ho => by
    have := (hm _ _).1 hz _ ((inferInstance : N.Normal).conj_mem' o ho d)
    rw [mul_assoc, gal_mul] at this
    rw [← gal_mul, ← gal_inv' af d (af (o * d) z), this]
  obtain ⟨bf, hb⟩ : ∃ bf : Q ⧸ N →* RingAut (fx k af N), ∀ (d : Q) z, (bf d z : L) = af d z :=
    ⟨QuotientGroup.lift N (gal_res af _ hs) fun o ho => RingEquiv.ext fun z => Subtype.ext ((hm _ _).1 z.2 o ho), fun _ _ => rfl⟩
  have hbc : ∀ d c, bf d (algebraMap k _ c) = algebraMap k _ c := fun d c => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective d
    exact Subtype.ext ((hb d _).trans (h.1 d c))
  have hbi : Function.Injective bf := (injective_iff_map_eq_one _).2 fun d hd => by
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective d
    obtain ⟨o, ho, e⟩ := exists_mem_closed_subgroup_eq_of_fixes h.2 N (N.isClosed_of_isOpen hN) (af d) fun z hz => by
      rw [← hb d ⟨z, (hm _ _).2 hz⟩, hd]; rfl
    exact (QuotientGroup.eq_one_iff d).2 (hi e ▸ ho)
  have h0 : IsFunctionFieldOfGenus k (fx k af N) (g ⊥) := by
    have := hg ⊥
    rwa [MonoidHom.comap_bot, QuotientGroup.ker_mk'] at this
  have hU : ∀ U : Subgroup (Q ⧸ N), IsFunctionFieldOfGenus k (fx k (bf.comp U.subtype) ⊤) (g U) := fun U => by
    have hz : ∀ z : fx k af N, z ∈ fx k (bf.comp U.subtype) ⊤ ↔ z.1 ∈ fx k af (U.comap (QuotientGroup.mk' N)) := fun z => by
      rw [hm, gal_mem _ fun d : U => hbc d]
      refine ⟨fun e d hd => (hb d z).symm.trans (congrArg Subtype.val (e ⟨d, hd⟩ trivial)), fun e ⟨d, hd⟩ _ => ?_⟩
      obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective d
      exact Subtype.ext ((hb d z).trans (e d hd))
    have hl : fx k af (U.comap (QuotientGroup.mk' N)) ≤ fx k af N := fun z hz =>
      (hm _ _).2 fun o ho => (hm _ _).1 hz o (QuotientGroup.le_comap_mk' N U ho)
    exact gn_of_mem_iff_intermediateField hl hz (hg U)
  have hX := fun U : Subgroup (Q ⧸ N) => hF k _ U (bf.comp U.subtype) _ _ (hbi.comp U.subtype_injective) (fun d => hbc d) h0 (hU U)
  let := placeAction₂ bf hbc
  have hv : ∀ (U : Subgroup (Q ⧸ N)) (d : U) y, ProfiniteSurfaceGroupLocal.MapsPlaceTo (bf.comp U.subtype) d y y ↔ d.1 ∈ stabilizer (Q ⧸ N) y :=
    fun U d y => moves_place_iff bf hbc d.1 y y
  simp only [hv] at hX
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN).isCompact
  obtain ⟨a1, a2, a3⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ N L (af.comp N.subtype) (fx k af N).val
    ⟨fun f c => h.1 f c, fun z => (h.2 z).preimage continuous_subtype_val⟩ fun z =>
    ⟨fun e => ⟨⟨z, (hm _ _).2 fun d hd => e ⟨d, hd⟩⟩, rfl⟩, by rintro ⟨m, rfl⟩ f; exact (hm _ _).1 m.2 f f.2⟩
  choose r hr using a2
  refine ⟨Place k (fx k af N), placeAction₂ bf hbc, r, ⟨?_, fun y => ?_, fun d x => ?_, fun x y e => ?_⟩, fun y => ?_, ?_, fun U => (hX U).2.2⟩
  · obtain ⟨_, _, _, -⟩ := h0
    exact FunctionFieldAdelesRiemannRoch.infinite_places
  · obtain ⟨x, e⟩ := a1 y
    exact ⟨x, Subtype.ext ((hr x).symm.trans e)⟩
  · refine ((moves_place_iff bf hbc _ _ _).1 fun z => ?_).symm
    rw [← hr, ← hr]
    change z.1 ∈ x.1 ↔ (bf d z).1 ∈ (d • x).1
    rw [hb]
    exact (moves_place_iff af h.1 d x _).2 rfl z
  · obtain ⟨o, ho⟩ := (a3 x y).1 (by rw [hr, hr, e])
    exact ⟨o, o.2, (moves_place_iff af h.1 _ _ _).1 ho⟩
  · obtain ⟨u, hu⟩ := (hX (stabilizer _ y)).1 y
    exact ⟨u, fun d => (hu d).1 d.2⟩
  · refine ((Set.toFinite {d : (⊤ : Subgroup (Q ⧸ N)) | d ≠ 1}).biUnion (hX ⊤).2.1).subset fun y hy => ?_
    obtain ⟨d, h1, h2⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left hy
    exact Set.mem_iUnion₂.2 ⟨⟨d, trivial⟩, fun e => h2 (congrArg Subtype.val e), h1⟩

theorem curveTower_CM : FX → CyclicStabilizersFixedPointCount → EqualGenusEqualRamification := by
  intro hF hG p _ k Q _ _ _ _ _ _ _ _ _ _ _ k₀ L _ _ _ _ _ T af h hi hg
  let := placeAction₂ af h.1
  let := placeAction₂ T.af T.lin.1
  have hP : equalStabiliserCountsAllLevels Q (Place k L) (Place k₀ T.KK) := fun O => by
    have ho : ∀ U : Subgroup (Q ⧸ O.toSubgroup), IsOpen (U.comap (QuotientGroup.mk' O.toSubgroup) : Set Q) := fun U =>
      Subgroup.isOpen_mono (QuotientGroup.le_comap_mk' _ U) O.isOpen
    choose g e using fun U => ((towerGaloisCorrespondence_holds k₀ Q T).2.1 _ (ho U)).1
    obtain ⟨Y, _, r, a1, a2, a3, a4⟩ := stabiliser_counts_of_level_genus hF af h hi _ O.isOpen g fun U => hg ⟨_, ho U⟩ _ (e U)
    obtain ⟨Y', _, r', b1, b2, b3, b4⟩ := stabiliser_counts_of_level_genus hF T.af T.lin T.inj _ O.isOpen g e
    exact ⟨Y, Y', _, _, r, r', a1, b1, a3, b3, hG _ _ _ _ _ a2 b2 a3 b3 fun U => Nat.add_left_cancel ((a4 U).symm.trans (b4 U))⟩
  have h1 : ∀ S₀, IsRamifiedOnlyOver (k := k₀) T.af S₀ → ∃ S, S.card = S₀.card ∧ IsRamifiedOnlyOver (k := k) af S := fun S₀ hS => by
    simpa only [rm_iff_place_action af h.1] using exists_meetsNonfreeOrbits_card_eq hP S₀ ((rm_iff_place_action _ T.lin.1 _).1 hS)
  obtain ⟨S₀, hS₀⟩ := T.ram
  obtain ⟨S, -, hS⟩ := h1 S₀ hS₀
  have c1 := fun x => setOf_mv_eq_stabilizer af h.1 x ▸ isClosed_setOf_mv af h x
  have c2 := fun x => setOf_mv_eq_stabilizer T.af T.lin.1 x ▸ isClosed_setOf_mv T.af T.lin x
  refine ⟨h1, Set.ext fun H => ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, e⟩ := exists_stabilizer_eq_of_meetsNonfreeOrbits hP c1 c2 S₀ ((rm_iff_place_action _ T.lin.1 _).1 hS₀) x
    exact ⟨y, by rw [setOf_mv_eq_stabilizer af h.1, setOf_mv_eq_stabilizer T.af T.lin.1, e]⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, e⟩ := exists_stabilizer_eq_of_meetsNonfreeOrbits (equalStabiliserCountsAllLevels_symm hP) c2 c1 S ((rm_iff_place_action _ h.1 _).1 hS) x
    exact ⟨y, by rw [setOf_mv_eq_stabilizer af h.1, setOf_mv_eq_stabilizer T.af T.lin.1, e]⟩
end ProPGrothendieck.TowerLevels₃
