import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem fix_fixedField_top (T : BranchedGaloisCover k G) : ProfiniteSurfaceGroupLocal.Fix T.af (fx k T.af ⊤).val := fun z =>
  ⟨fun h => ⟨⟨z, ((ga_holds₂ k G T).1 ⊤ z).2 fun d _ => h d⟩, rfl⟩, by
    rintro ⟨m, rfl⟩ f
    exact ((ga_holds₂ k G T).1 ⊤ _).1 m.2 f trivial⟩

theorem riemannHurwitz_level_orbits (T : BranchedGaloisCover k G) (g0 : ℕ) (hg0 : IsFunctionFieldOfGenus k (fx k T.af ⊤) g0) (S : Finset (Place k (fx k T.af ⊤)))
    (hS : ∀ (O : Place k T.KK) (W : Place k (fx k T.af ⊤)), O.1.comap ((fx k T.af ⊤).val : _ →+* T.KK) = W.1 → W ∉ S →
      ∀ f : G, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O O → f = 1) (V : Subgroup G) (hV : IsOpen (V : Set G)) :
    ∃ (n : ℕ) (A : Type) (_ : Finite A) (u : A → Place k T.KK), IsFunctionFieldOfGenus k (fx k T.af V) n ∧
      2 * (n : ℤ) - 2 + Nat.card A = V.index * (2 * (g0 : ℤ) - 2 + S.card) ∧ (S.Nonempty → Nonempty A) ∧
      (∀ s, ∃ W ∈ S, (u s).1.comap ((fx k T.af ⊤).val : _ →+* T.KK) = W.1) ∧
      ∀ s t, ∀ v ∈ V, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af v (u s) (u t) → s = t := by
  have hfx := (ga_holds₂ k G T).1
  have hj := fix_fixedField_top T
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨hup, -, -⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ G T.KK T.af _ T.lin hj
  obtain ⟨i1, i2, i3, e0⟩ := hg0
  obtain ⟨M', _, _, _, _, _, j', i, S', hj', hi, hS', hRH⟩ :=
    ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.riemannHurwitzOpenSubgroup_of_place_orbits ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ G T.KK T.af _ V ⊥ S T.lin hj hV inferInstance bot_le
      (fun f hf => T.inj (hf.trans (map_one _).symm)) hS
  have hlin : ProfiniteSurfaceGroupLocal.Lin k (T.af.comp V.subtype) :=
    ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩
  obtain ⟨hup', hdn', horb'⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k M' V T.KK _ j' hlin hj'
  choose up' hup' using hup'
  have hr : j'.fieldRange = fx k T.af V := by
    ext z
    rw [hfx, AlgHom.mem_fieldRange, ← hj' z]
    exact ⟨fun h d hd => h ⟨d, hd⟩, fun h d => h d d.2⟩
  let E : M' ≃ₐ[k] fx k T.af V := (AlgEquiv.ofInjectiveField j').trans (IntermediateField.equivOfEq hr)
  refine ⟨FunctionFieldAdelesRiemannRoch.gen k M', S', inferInstance, fun s => up' s,
    ((gn_holds₂ k M' _ _ ⟨_, inferInstance, inferInstance, rfl⟩).1 (RingEquiv.refl k) E.toRingEquiv
      (fun c => E.commutes c) _).2 rfl, ?_, fun ⟨W, hW⟩ => ?_, fun s => ?_, fun s t v hv h => ?_⟩
  · rw [Nat.card_eq_finsetCard, ← e0]
    exact hRH
  · obtain ⟨O, hO⟩ := hup W
    obtain ⟨W', hW'⟩ := hdn' O
    refine ⟨⟨W', (hS' W').2 ⟨W, hW, ?_⟩⟩⟩
    rw [← hO, ← hW']
    ext m
    simp only [ValuationSubring.mem_comap, RingHom.coe_coe, hi]
  · obtain ⟨W, hW, e⟩ := (hS' s).1 s.2
    refine ⟨W, hW, ?_⟩
    rw [← e, ← hup']
    ext m
    simp only [ValuationSubring.mem_comap, RingHom.coe_coe, hi]
  · have h4 := (horb' (up' s) (up' t)).2 ⟨⟨_, hv⟩, h⟩
    rw [hup', hup'] at h4
    exact Subtype.ext (Subtype.ext h4)
end

example (p : ℕ) [Fact p.Prime] (k G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ) :
    (∀ (T : BranchedGaloisCover k G) (V : OpenSubgroup G) (S : Finset (Place k T.KK)) (n : ℕ), 0 < S.card → 2 * n + S.card - 1 ≤ r →
      IsFunctionFieldOfGenus k (fx k T.af ⊤) n → (∀ O, (∀ O0 ∈ S, ∀ f, ¬ ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af f O0 O) → ∀ d, ProfiniteSurfaceGroupLocal.MapsPlaceTo T.af d O O → d = 1) → Fr p G r →
      ∃ m, IsFunctionFieldOfGenus k (fx k T.af V.toSubgroup) m ∧ 2 * m < V.toSubgroup.index * (r - 1) + 2) ↔ FreeTowerLevelGenusBound p k G r := by
  constructor
  · rintro h hF T ⟨n, S, a, b, c, d⟩ V hV
    obtain ⟨m, x, y⟩ := h T ⟨V, hV⟩ S n b.card_pos (by omega) a (fun O hO f hf => by
      by_contra e
      obtain ⟨O0, h0, g, hg⟩ := d O f e hf
      exact hO O0 h0 g hg) hF
    exact ⟨m, Nat.lt_succ_iff.1 y, x⟩
  · intro h T V S n b c a d hF
    obtain ⟨m, x, y⟩ := h hF T ⟨n, S, a, Finset.card_pos.1 b, by omega, fun O f e hf => by
      by_contra q
      push Not at q
      exact e (d O q f hf)⟩ V.toSubgroup V.isOpen
    exact ⟨m, y, Nat.lt_succ_iff.2 x⟩

theorem allTowerLowerBound_holds : allTowerLowerBound := by
  classical
  rintro p _ k _ _ _ G _ _ _ _ _ _ r hF T ⟨g0, S0, hg0, hne, hb, hS0⟩ V hV
  obtain ⟨-, hdn, horb⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k _ G T.KK T.af _ T.lin (fix_fixedField_top T)
  choose dn hdn using hdn
  obtain ⟨n, A, _, u, hn, hRH, hA, -, -⟩ := riemannHurwitz_level_orbits T g0 hg0 (S0.image dn) (fun O W e hW f hf => by
    by_contra h1
    obtain ⟨O0, h0, g, hg⟩ := hS0 O f h1 hf
    refine hW (Finset.mem_image.2 ⟨O0, h0, Subtype.ext ?_⟩)
    rw [← hdn O0, ← e]
    exact (horb _ _).2 ⟨g, hg⟩) V hV
  have := hA (hne.image dn)
  have h1 : 0 < Nat.card A := Nat.card_pos
  have h2 : (S0.image dn).card ≤ S0.card := Finset.card_image_le
  refine ⟨n, ?_, hn⟩
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := hF.2.2.1; omega⟩
  have h3 : (V.index : ℤ) * (2 * (g0 : ℤ) - 2 + (S0.image dn).card) ≤ V.index * r :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  simp only [rk, Nat.add_sub_cancel]
  zify
  omega
end ProPGrothendieck.FreeGroupTowers
