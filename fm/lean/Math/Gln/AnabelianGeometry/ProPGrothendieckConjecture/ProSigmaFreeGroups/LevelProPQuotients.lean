import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Theorems

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (FreeAll Up)

section
variable {P : Set ℕ} {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {r : ℕ}
omit [T2Space Q] in
theorem mem_of_isClosed_of_free_generators_mem {a : Fin r → Q} (h : FeP P a) (hP : ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P)
    (D : Subgroup Q) (hD : IsClosed (D : Set Q)) (ha : ∀ i, a i ∈ D) (y : Q) : y ∈ D := by
  by_contra hy
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun n => y * n) ⁻¹' (D : Set Q)ᶜ)
    (hD.isOpen_compl.preimage (continuous_const.mul continuous_id)) (by simpa using hy)
  let m := QuotientGroup.mk' N.toSubgroup
  have : Finite (Q ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := h (D.map m) (fun q hq hd => hP N q hq (hd.trans (Subgroup.card_subgroup_dvd_card _)))
    (fun i => ⟨m (a i), _, ha i, rfl⟩)
  have e := (h _ (hP N) (m ∘ a)).unique (y₁ := (D.map m).subtype.comp t) (y₂ := m)
    ⟨t1.comp Subtype.val, funext fun i => congrArg Subtype.val (congrFun t2 i)⟩ ⟨ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ _ N.isOpen, rfl⟩
  obtain ⟨d, hd, hm⟩ := (t y).2
  have h2 : m y = m d := ((DFunLike.congr_fun e y).symm.trans hm.symm :)
  exact hN (QuotientGroup.eq.1 h2) (by simpa using hd)
theorem exists_map_from_free_profinite_group {α : Fin r → G} {a : Fin r → Q} (h0 : FeP Set.univ α) (h : FeP P a)
    (hP : ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) :
    ∃ c : G →* Q, Continuous c ∧ Function.Surjective c ∧ c ∘ α = a ∧
      ∀ W : Subgroup G, W.Normal → IsOpen (W : Set G) → (∀ q, q.Prime → q ∣ W.index → q ∈ P) → c.ker ≤ W := by
  let S : Set (G × Q) := Set.range fun i => (α i, a i)
  let H := (Subgroup.closure S).topologicalClosure
  have : CompactSpace H := isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact
  have m : ∀ z ∈ S, z ∈ H := fun z hz => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hz)
  let f := (MonoidHom.fst G Q).comp H.subtype
  have fc : Continuous f := continuous_fst.comp continuous_subtype_val
  obtain ⟨c, rc, hr⟩ := CurveSurfaceGroup.as_lift f ((MonoidHom.snd G Q).comp H.subtype) fc
    (mem_of_isClosed_of_free_generators_mem h0 (fun _ _ _ _ => trivial) f.range (isCompact_range fc).isClosed (fun i => ⟨⟨_, m _ ⟨i, rfl⟩⟩, rfl⟩))
    (continuous_snd.comp continuous_subtype_val) (by
    rintro ⟨⟨x, y⟩, hz⟩ (rfl : x = 1)
    show y = 1
    by_contra hy
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ({y} : Set Q)ᶜ) isOpen_compl_singleton (Ne.symm hy)
    let k := QuotientGroup.mk' N.toSubgroup
    have : Finite (Q ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
    have := QuotientGroup.discreteTopology (N := N.toSubgroup) N.isOpen
    obtain ⟨t, ⟨t1, t2⟩, -⟩ := h0 _ (fun _ _ _ => trivial) (k ∘ a)
    have : H ≤ (t.comp (MonoidHom.fst G Q)).eqLocus (k.comp (MonoidHom.snd G Q)) := Subgroup.topologicalClosure_minimal _
      ((Subgroup.closure_le _).2 (by
        rintro _ ⟨i, rfl⟩
        exact congrFun t2 i))
      (isClosed_eq (t1.continuous.comp continuous_fst) (QuotientGroup.continuous_mk.comp continuous_snd))
    have e : t 1 = k y := this hz
    rw [map_one] at e
    exact hN ((QuotientGroup.eq_one_iff y).1 e.symm) rfl)
  have ra : c ∘ α = a := funext fun i => hr ⟨_, m _ ⟨i, rfl⟩⟩
  refine ⟨c, rc, mem_of_isClosed_of_free_generators_mem h hP c.range (isCompact_range rc).isClosed (fun i => ⟨_, congrFun ra i⟩), ra, fun W _ hW hi x hx => ?_⟩
  let k := QuotientGroup.mk' W
  have : Finite (G ⧸ W) := Subgroup.quotient_finite_of_isOpen _ hW
  obtain ⟨t, ⟨t1, t2⟩, -⟩ := h _ hi (k ∘ α)
  have e := (h0 _ (fun _ _ _ => trivial) (k ∘ α)).unique (y₁ := t.comp c) (y₂ := k)
    ⟨t1.comp_continuous rc, by rw [← t2, ← ra]; rfl⟩ ⟨ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ _ hW, rfl⟩
  refine (QuotientGroup.eq_one_iff x).1 ((DFunLike.congr_fun e x).symm.trans ?_)
  rw [MonoidHom.comp_apply, show c x = 1 from hx, map_one]
end

theorem freeProP_univ_of_freeAll {G : Type} [Group G] [TopologicalSpace G] {r : ℕ} {e : Fin r → G} (h : FreeAll e) : FeP Set.univ e := fun H _ _ _ α => by
  obtain ⟨t, ⟨h1, h2⟩, hu⟩ := h H α
  exact ⟨t, ⟨h1, funext h2⟩, fun u ⟨k1, k2⟩ => hu u ⟨k1, congrFun k2⟩⟩

example (p : ℕ) [Fact p.Prime] (P : Set ℕ) (Q F : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (r : ℕ) :
    (∀ (a : Fin r → Q) (V : OpenNormalSubgroup Q) (q : V.toSubgroup →* F), p ≠ 2 → p ∈ P → 1 < r → FeP P a →
      (∀ U : Subgroup Q, U.Normal → IsOpen (U : Set Q) → ∀ l, l.Prime → l ∉ P → ¬ l ∣ U.index) → Up p V.toSubgroup q →
      ProP p F ∧ 0 < V.toSubgroup.index * (r - 1) ∧ (∃ e, FreeSys p (⊤ : Subgroup F) (V.toSubgroup.index * (r - 1) + 1) e) ∧
        ∀ s ∉ V.toSubgroup, ∃ u : V.toSubgroup, q ⟨s * u * s⁻¹, V.isNormal'.conj_mem _ u.2 s⟩ ≠ q u) ↔ FreeLevelProPQuotients p P Q F r := by
  constructor
  · rintro h ⟨a, b, ⟨e, c, d⟩, f⟩ V q hV hN hq
    obtain ⟨x, y, z, w⟩ := h e ⟨⟨V, hV⟩, hN⟩ q a b c d (fun U h1 h2 l hl hn hd => hn (f ⟨⟨U, h2⟩, h1⟩ l hl hd)) hq
    refine ⟨⟨a, x, Nat.succ_le_succ y, z⟩, fun s hs => by_contra fun hn => ?_⟩
    obtain ⟨u, hu⟩ := w s hn
    exact hu (hs _ _ rfl)
  · intro h e V q a b c d f hq
    obtain ⟨⟨-, x, y, z⟩, w⟩ := h ⟨a, b, ⟨e, c, d⟩, fun U l hl hd => by_contra fun hn => f _ U.isNormal' U.isOpen l hl hn hd⟩
      V.toSubgroup q V.isOpen V.isNormal' hq
    refine ⟨x, Nat.le_of_succ_le_succ y, z, fun s hs => by_contra fun hn => hs (w s fun u u' hu => by_contra fun k => hn ⟨u, ?_⟩)⟩
    rwa [show u' = ⟨s * u * s⁻¹, V.isNormal'.conj_mem _ u.2 s⟩ from Subtype.ext hu] at k

theorem aLV_holds_proSigmaFree : aLV := by
  intro p _ P Q _ _ _ _ _ _ F _ _ _ _ _ _ r ⟨hp2, hp, ⟨a, hr, hS⟩, hP⟩ V q hV hN hq
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨_, E, _, _, _, _, _, _, π, α, β, x, -, hπ, -, h0, -⟩ := CurveGroupType.existsGraphMovingExtension_holds p hp2 0 (m + 2) (by omega) (by omega)
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (show IsClosed {x | π x = 1} from isClosed_eq hπ continuous_const).isCompact
  have H := ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr _ 0 (m + 2) α β x (by omega) h0
  rw [show 2 * 0 + (m + 2) - 1 = m + 1 by omega] at H
  obtain ⟨e, he⟩ := H
  obtain ⟨c, rc, rs, -, ck⟩ := exists_map_from_free_profinite_group (freeProP_univ_of_freeAll he) hS hP
  have hU : IsOpen (V.comap c : Set π.ker) := hV.preimage rc
  have hq' := ProSigmaSurfaceGroups.proP_quotient_comap hp c rc rs ck V hV (hP ⟨⟨V, hV⟩, hN⟩) q hq
  have := Subgroup.quotient_finite_of_isOpen _ hV
  have hi : V.index ≠ 0 := V.index_ne_zero_of_finite
  have H := (ProfiniteSurfaceGroupLocal.rankStatement_holds p _ m e _ F _ he hU hq').1
  rw [V.index_comap_of_surjective rs] at H
  refine ⟨⟨hp2, ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V hV).2 F q hq).1, Nat.succ_le_succ (Nat.mul_pos (Nat.pos_of_ne_zero hi) (by omega)), H⟩, fun s hs => ?_⟩
  obtain ⟨s, rfl⟩ := rs s
  exact ProfiniteSurfaceGroupLocal.faithfulActionStatement_holds p _ 0 (m + 2) α β x _ F _ (by omega) (by omega) h0 hU inferInstance hq' s fun u u' e => hs _ _ (by
    show c u' = c s * c u * (c s)⁻¹
    rw [e, map_mul, map_mul, map_inv])

theorem exists_free_level_proP_quotient (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (r : ℕ) (hr : 2 ≤ r) : ∃ (Q F : Type) (_ : Group Q) (_ : TopologicalSpace Q)
    (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q) (_ : Group F) (_ : TopologicalSpace F)
    (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (V : Subgroup Q) (q : V →* F),
    IsFreeProSigmaOfRank p Set.univ Q r ∧ IsOpen (V : Set Q) ∧ V.Normal ∧ Up p V q := by
  obtain ⟨_, E, _, _, _, _, _, _, π, α, β, x, -, hπ, -, h0, -⟩ := CurveGroupType.existsGraphMovingExtension_holds p hp2 0 (r + 1) (by omega) (by omega)
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (show IsClosed {x | π x = 1} from isClosed_eq hπ continuous_const).isCompact
  have H := ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr _ 0 (r + 1) α β x (by omega) h0
  rw [show 2 * 0 + (r + 1) - 1 = r by omega] at H
  obtain ⟨e, he⟩ := H
  obtain ⟨F, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p π.ker ⊤ isOpen_univ).1
  exact ⟨π.ker, F, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, _, inferInstance, inferInstance, inferInstance,
    inferInstance, ⊤, q, ⟨hp2, trivial, ⟨e, hr, freeProP_univ_of_freeAll he⟩, fun _ _ _ _ => trivial⟩, isOpen_univ, inferInstance, hq⟩
end ProPGrothendieck.ProSigmaFreeGroups
