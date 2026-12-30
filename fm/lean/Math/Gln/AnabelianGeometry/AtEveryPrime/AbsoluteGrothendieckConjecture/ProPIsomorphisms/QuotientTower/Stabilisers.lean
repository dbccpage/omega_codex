import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.QuotientTower.Stabilisers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.PlacesOverCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.RiemannHurwitz.PlaceCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableSubfield.CuspPlaces

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.QuotientTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine AbsoluteGrothendieck.W83.TowerRiemannHurwitz₂ AbsoluteGrothendieck.ProPCurveIsomorphisms.StableSubfield

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem index_pos_of_isOpen_atEveryPrime {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) : 0 < V.index := by
  have : Finite (X.F ⧸ V) := V.quotient_finite_of_isOpen hV
  exact Nat.pos_of_ne_zero V.index_ne_zero_of_finite

theorem exists_ne_one_mem_open_inf_cyc_atEveryPrime (hZ : Zen_Cut_atEveryPrime p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hN : V.Normal) (c : Fin X.n)
    (t : X.F) : ∃ d ∈ V, d ∈ Cyc (t * X.x c * t⁻¹) ∧ d ≠ 1 :=
  ⟨_, V.pow_index_mem (t * X.x c * t⁻¹), pow_mem (self_mem_cyc₅ _) _, fun k =>
    (hZ X).1 c (by simpa using eq_one_of_pow_eq_one_torsionFree_atEveryPrime hZ (index_pos_of_isOpen_atEveryPrime hV) k)⟩

def stabilizerEqInfAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) (C : Subgroup X.F) : Prop :=
  ∀ d ∈ V, T.MapsPlaceTo₃ d O O ↔ d ∈ C

structure placesOverCuspsAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) {n : ℕ} (y : Fin n → V)
    (lab : Place (Qb p) T.KK → Fin n → Prop) : Prop where
  h1 : ∀ O, (∀ d ∈ V, T.MapsPlaceTo₃ d O O → d = 1) ∨ ∃ c, lab O c
  h2 : ∀ O c, lab O c → ∃ t ∈ V, stabilizerEqInfAtEveryPrime T V O (Cyc (t * y c * t⁻¹))
  h3 : ∀ O O' c, lab O c → lab O' c → ∃ v ∈ V, T.MapsPlaceTo₃ v O O'
  h4 : ∀ c, ∃ O, lab O c
  h5 : ∀ c c' : Fin n, ∀ t : V, Cyc (y c) = Cyc (t * y c' * t⁻¹) → c = c'
variable {T : Pre0AtEveryPrime A} {V : Subgroup X.F} {n : ℕ} {y : Fin n → V} {lab : Place (Qb p) T.KK → Fin n → Prop}

theorem place_eq_of_stabilizerEqInf_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (hE : T.E = ⊤) (hV : IsOpen (V : Set X.F)) (hN : V.Normal)
    (hL : placesOverCuspsAtEveryPrime T V y lab) {c : Fin X.n} {t : X.F} {O O' : Place (Qb p) T.KK}
    (k : stabilizerEqInfAtEveryPrime T V O (Cyc (t * X.x c * t⁻¹))) (k' : stabilizerEqInfAtEveryPrime T V O' (Cyc (t * X.x c * t⁻¹))) : O = O' := by
  obtain ⟨d, d1, d2, d3⟩ := exists_ne_one_mem_open_inf_cyc_atEveryPrime hZ hV hN c t
  obtain ⟨e, he⟩ := (hL.h1 O).resolve_left fun q => d3 (q d d1 ((k d d1).2 d2))
  obtain ⟨e', he'⟩ := (hL.h1 O').resolve_left fun q => d3 (q d d1 ((k' d d1).2 d2))
  obtain ⟨s, s1, s2⟩ := hL.h2 O e he
  obtain ⟨s', s1', s2'⟩ := hL.h2 O' e' he'
  have q : e = e' := hL.h5 e e' ⟨s⁻¹ * s', V.mul_mem (V.inv_mem s1) s1'⟩ (Subgroup.ext fun g => by
    have g1 : s * g * s⁻¹ ∈ V := hN.conj_mem _ g.2 s
    have g2 := ((s2 _ g1).symm.trans ((k _ g1).trans (k' _ g1).symm)).trans (s2' _ g1)
    rw [mem_cyc_conj_iff₃, mem_cyc_conj_iff₃, show s⁻¹ * (s * g * s⁻¹) * s = g by group] at g2
    rw [mem_cyc_subgroup_iff_coe, mem_cyc_subgroup_iff_coe, g2]
    show _ ↔ (g : X.F) ∈ Cyc ((s⁻¹ * s') * y e' * (s⁻¹ * s')⁻¹)
    rw [mem_cyc_conj_iff₃, show (s⁻¹ * s')⁻¹ * g * (s⁻¹ * s') = s'⁻¹ * (s * g * s⁻¹) * s' by group])
  subst q
  obtain ⟨v, v1, v2⟩ := hL.h3 O O' e he he'
  have v3 := (k _ (V.mul_mem (V.mul_mem (V.inv_mem v1) d1) v1)).1 ((mv_self_iff_mv_conj_self_atEveryPrime T hE v2 d).1 ((k' d d1).2 d2))
  have v4 := (TowerFormsPoints.genusZeroGroupCentreless_holds_atEveryPrime p h.w.w X c t d d2 d3).2.2 v⁻¹ (by rwa [inv_inv])
  exact place_move_unique_atEveryPrime T ((k v v1).2 (inv_mem_iff.1 v4)) v2

theorem moves_place_image_atEveryPrime (hE : T.E = ⊤) (f : X.F) (O : Place (Qb p) T.KK) : T.MapsPlaceTo₃ f O (lnPAtEveryPrime T hE f O) :=
  (moves_place_iff_lineAction_atEveryPrime T hE _ _ _).2 fun z => by rw [mem_translatedPlace_atEveryPrime, line_action_inv_apply_apply_atEveryPrime]

theorem moves_self_iff_mem_cyc_of_stabilizerEqInf_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (hE : T.E = ⊤) (hV : IsOpen (V : Set X.F)) (hN : V.Normal)
    (hL : placesOverCuspsAtEveryPrime T V y lab) {c : Fin X.n} {t : X.F} {O : Place (Qb p) T.KK}
    (k : stabilizerEqInfAtEveryPrime T V O (Cyc (t * X.x c * t⁻¹))) (f : X.F) : T.MapsPlaceTo₃ f O O ↔ f ∈ Cyc (t * X.x c * t⁻¹) := by
  constructor
  · intro hf
    obtain ⟨d, d1, d2, d3⟩ := exists_ne_one_mem_open_inf_cyc_atEveryPrime hZ hV hN c t
    have v3 := (k _ (hN.conj_mem' d d1 f)).1 ((mv_self_iff_mv_conj_self_atEveryPrime T hE hf d).1 ((k d d1).2 d2))
    exact inv_mem_iff.1 ((TowerFormsPoints.genusZeroGroupCentreless_holds_atEveryPrime p h.w.w X c t d d2 d3).2.2 f⁻¹ (by rwa [inv_inv]))
  · intro hf
    have q : O = lnPAtEveryPrime T hE f O := place_eq_of_stabilizerEqInf_atEveryPrime h hZ hE hV hN hL k fun g hg => by
      rw [stabilizes_translatedPlace_iff_atEveryPrime, k _ (hN.conj_mem' g hg f), mul_mem_cancel_right hf, mul_mem_cancel_left (inv_mem hf)]
    have q2 := moves_place_image_atEveryPrime hE f O
    rwa [← q] at q2

theorem isFullTower_of_placesOverCusps_atEveryPrime (h : InAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (hE : T.E = ⊤) (hV : IsOpen (V : Set X.F)) (hN : V.Normal)
    (hL : placesOverCuspsAtEveryPrime T V y lab) (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y) : IsFullTowerAtEveryPrime T := by
  refine ⟨hE, fun c t => ?_, fun O => ?_⟩
  · obtain ⟨e, v, -, v2⟩ := hC.2 c t
    obtain ⟨O, hO⟩ := hL.h4 e
    obtain ⟨s, -, s2⟩ := hL.h2 O e hO
    have k : stabilizerEqInfAtEveryPrime T V (lnPAtEveryPrime T hE (v * s⁻¹) O) (Cyc (t * X.x c * t⁻¹)) := fun g hg => by
      have q := SetLike.ext_iff.1 v2 g
      rw [Subgroup.mem_inf, and_iff_left hg] at q
      rw [stabilizes_translatedPlace_iff_atEveryPrime, s2 _ (hN.conj_mem' g hg _), q, mem_cyc_conj_iff₃, mem_cyc_conj_iff₃,
        show s⁻¹ * ((v * s⁻¹)⁻¹ * g * (v * s⁻¹)) * s = v⁻¹ * g * v by group]
    exact ⟨_, moves_self_iff_mem_cyc_of_stabilizerEqInf_atEveryPrime h hZ hE hV hN hL k, fun O' hO' => place_eq_of_stabilizerEqInf_atEveryPrime h hZ hE hV hN hL (fun d _ => hO' d) k⟩
  · rcases hL.h1 O with q | ⟨e, he⟩
    · refine Or.inl fun d hd => eq_one_of_pow_eq_one_torsionFree_atEveryPrime hZ (index_pos_of_isOpen_atEveryPrime hV) (q _ (V.pow_index_mem d) ?_)
      generalize V.index = m
      induction m with
      | zero => rw [pow_zero]; exact place_move_one_atEveryPrime T O
      | succ m ih => rw [pow_succ]; exact place_move_mul_atEveryPrime T hd ih
    · obtain ⟨s, -, s2⟩ := hL.h2 O e he
      obtain ⟨c, u, hu⟩ := hC.1 e
      refine Or.inr ⟨c, s * u, moves_self_iff_mem_cyc_of_stabilizerEqInf_atEveryPrime h hZ hE hV hN hL fun g hg => ?_⟩
      rw [s2 g hg, mem_cyc_conj_iff₃, hu, Subgroup.mem_inf, and_iff_left (hN.conj_mem' g hg s), mem_cyc_conj_iff₃, mem_cyc_conj_iff₃,
        show (s * u)⁻¹ * g * (s * u) = u⁻¹ * (s⁻¹ * g * s) * u by group]

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.QuotientTower
