import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Embedding
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.WeightOneCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.RatiosAgree


namespace AbsoluteGrothendieck.W83.CuspMultiplicityOne
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X}

theorem at_eqv_atEveryPrime (h : InAtEveryPrime p) (z : PtAtEveryPrime M) {x x' : z.G.CC} (e : Eqv z.β x x') {y : Fin (M.d + 1) → z.G.CC}
    (a : z.HasBlockPointAt x' y) : z.HasBlockPointAt x y := by
  unfold PtAtEveryPrime.HasBlockPointAt PtAtEveryPrime.E at a ⊢
  rwa [(((h.w.cl X M z).2.2.2.2.2.2.1 x).2.2.2.1 x' e).2] at a

theorem cusp_class_multiplicity_one_aux_atEveryPrime (h : InAtEveryPrime p) (hTr : Trf_Cut_atEveryPrime p) (T : PreAtEveryPrime A) (hE : T.E = ⊤) (hNS : NoStableNoncuspidalClass p X.ρ X.x) (h3 : N3AtEveryPrime X M.V)
    (z : PtAtEveryPrime M) (hl : z.Level) {g : Fin (M.d + 1) → T.KK} {B : Finset T.KK} {U : Subgroup (padicInertiaSubgroup p)}
    (hd : DatAtEveryPrime T.toPre0AtEveryPrime z g B U) (W : Subgroup X.F) (hW : ∀ m ∈ W, ∀ j, T.a m (g j) = g j)
    (hdis : ∀ io x q io' x' q', IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io → IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io' → IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q →
      IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io' x' q' → Eqv z.β x x' → ∀ a ∈ T.M M.V, io' a = io a)
    (hwt : ∀ (XX : Finset z.G.CC) (y : Fin (M.d + 1) → z.G.CC) (x' : z.G.CC) (w : ℕ), z.Reps XX → z.Cl x' →
      z.HasBlockPointAt x' y → w < M.R → (∀ i k, z.etaAt XX y i k = w * z.eta x' i k) → wAtAtEveryPrime z XX y = w)
    {io1 : T.KK →+* z.G.CC} {x1 : z.G.CC} {q1 : z.G.De → X.F} (a1 : IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io1)
    (a2 : IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io1 x1 q1) (a3 : ∀ XX, z.Reps XX → wAtAtEveryPrime z XX (fun j => io1 (g j)) ≤ M.V.relIndex W)
    (a4 : ∀ x'', z.Cl x'' → z.HasBlockPointAt x'' (fun j => io1 (g j)) → z.eta x'' = z.eta x1)
    {io : T.KK →+* z.G.CC} {x : z.G.CC} {q : z.G.De → X.F} (b1 : IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g io)
    (b2 : IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q) : z.m x = 1 := by
  classical
  obtain ⟨hf, hz, hg, hg0, hB, hU⟩ := id hd
  obtain ⟨XX, hX⟩ := (h.w.cl X M z).2.2.2.1
  have hS := (h.w.cl X M z).2.2.2.2.1 XX hX
  have hat := fun io x q c => (weight_one_coordinates_of_hypotheses_atEveryPrime h X A T M z g B U io x q hz hg hg0 c).1
  have hw0 : wAtAtEveryPrime z XX (fun j => io1 (g j)) ≠ 0 := by
    obtain ⟨x0, c1, c2⟩ := hX.2.2 x1 a2.1
    have c3 := Finset.single_le_sum (f := z.m) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨c1, at_eqv_atEveryPrime h z c2 (hat _ _ _ a2)⟩ :
        x0 ∈ XX.filter fun x => z.HasBlockPointAt x fun j => io1 (g j))
    exact ((hX.1 x0 c1).trans_le c3).ne'
  have hw1 : wAtAtEveryPrime z XX (fun j => io1 (g j)) < M.R := by
    have : wAtAtEveryPrime z XX (fun j => io1 (g j)) ≤ ∑ x ∈ XX, z.m x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  have h1 := hwt XX _ x _ hX b2.1 (hat _ _ _ b2) hw1 (hTr X A T M z g B U io1 io x1 x q1 q XX _ hNS h3 hl hd a1 b1
    a2 b2 hX hw0 fun i k => by
      rw [PtAtEveryPrime.etaAt, wAtAtEveryPrime, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y hy => by
        rw [a4 y (hX.1 y (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2])
  have h2 := h1.trans_le (a3 XX hX)
  have hc : ∀ m : W, ∃ x0 ∈ XX.filter fun x => z.HasBlockPointAt x fun j => io (g j), ∃ x' q',
      IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g (io.comp (LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE m).toRingHom) ∧
      IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U (io.comp (LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE m).toRingHom) x' q' ∧ Eqv z.β x0 x' := fun m => by
    have e : ∀ j, io.comp (LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE m).toRingHom (g j) = io (g j) := fun j =>
      congrArg io ((LN.action_eq_lineAction_atEveryPrime _ hE _ _).symm.trans (hW m m.2 j))
    have c1 : IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime z g (io.comp (LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE m).toRingHom) :=
      ⟨fun s => (congrArg io (LN.lineAction_algebraMap_atEveryPrime _ hE m s)).trans (b1.1 s), by simpa only [e] using b1.2⟩
    obtain ⟨x', q', c2⟩ := hyperplanePointGivesClass_holds₄_atEveryPrime p h.w X A T M z g B U _ hz hg hg0 hB hU c1.1 c1.2
    obtain ⟨x0, c3, c4⟩ := hX.2.2 x' c2.1
    exact ⟨x0, Finset.mem_filter.mpr ⟨c3, at_eqv_atEveryPrime h z c4 (by simpa only [e] using hat _ _ _ c2)⟩, x', q', c1, c2, c4⟩
  choose r r1 x' q' r2 r3 r4 using hc
  have h4 : M.V.relIndex W ≤ (XX.filter fun x => z.HasBlockPointAt x fun j => io (g j)).card := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun c : W ⧸ M.V.subgroupOf W => (⟨r c.out, r1 _⟩ : {y // y ∈ _}))
      fun c c' e => ?_
    have e1 : r c.out = r c'.out := congrArg Subtype.val e
    have e2 := hdis _ _ _ _ _ _ (r2 _) (r2 _) (r3 c.out) (r3 c'.out)
      (eqv_beta_trans₂_atEveryPrime z (eqv_beta_symm₂_atEveryPrime z (r4 _)) (e1 ▸ r4 c'.out))
    rw [← c.out_eq, ← c'.out_eq]
    refine QuotientGroup.eq.mpr (mem_of_fixes_fixedField_atEveryPrime h.w.gal T.toPre0AtEveryPrime hE M.ex.1 fun a ha => ?_)
    have e3 : LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE c'.out a = LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE c.out a := io.injective (e2 a ha)
    rw [LN.action_eq_lineAction_atEveryPrime _ hE, Subgroup.subtype_apply, Subgroup.coe_mul, LN.lineAction_mul_atEveryPrime, e3, Subgroup.coe_inv, LN.line_action_inv_apply_apply_atEveryPrime]
  obtain ⟨x0, c1, c2⟩ := hX.2.2 x b2.1
  rw [(((h.w.cl X M z).2.2.2.2.2.2.1 x0).2.2.2.1 x c2).1]
  by_contra c3
  have c4 : 0 < z.m x0 := hX.1 x0 c1
  have c5 := Finset.sum_lt_sum (s := XX.filter fun x => z.HasBlockPointAt x fun j => io (g j)) (f := fun _ => 1) (g := z.m)
    (fun y hy => hX.1 y (Finset.mem_filter.mp hy).1)
    ⟨x0, Finset.mem_filter.mpr ⟨c1, at_eqv_atEveryPrime h z c2 (hat _ _ _ b2)⟩, by omega⟩
  rw [← Finset.card_eq_sum_ones] at c5
  exact absurd (h2.trans h4) (not_le.mpr c5)

theorem cusp_class_multiplicity_one_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) (hT : T3_Cut_atEveryPrime p) (hFx : Fix_Cut_atEveryPrime p) (hL : ExistsSingleClassLevelAtEveryPrime p) (hD : Dis_Cut_atEveryPrime p)
    (hFs : First_Cut_atEveryPrime p) (hTr : Trf_Cut_atEveryPrime p) (hWt : Wt_Cut_atEveryPrime p) : One_Cut_atEveryPrime p := by
  classical
  intro X A c0 T hat hn hNS hF
  have hW := h.w
  obtain ⟨M, z, g, io, x, hLo⟩ := hL X A c0 T hat hn hF
  obtain ⟨hf, hlev, hz, h3, norms_le_uniformBound, hfix, -⟩ := id hLo
  obtain ⟨k0, hk0⟩ := hWt X M z hf hlev
  obtain ⟨M', z', s, hk, hf', hz', hst⟩ := hW.stepEx X A M z hz k0
  have hVo : IsOpen (M'.V : Set X.F) := M'.ex.1
  have h3' := ((hT X).2 M.V M.ex.1 h3).2.1 M'.V fun v hv => ((s.hV v).mp hv).1
  obtain ⟨-, ⟨W, hWe⟩, -, h2, -, hfx⟩ := hFx X A T M'.V hn hF hVo h3'
  have hw := (algebraicFormsSpan_holds₉_atEveryPrime p hW X A M' z' hz').1
  choose g' hg' using fun l => exists_characterDifferential_atEveryPrime hW.gal hW.om T hVo (hw l)
  obtain ⟨l, hl⟩ : ∃ l, g' l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨g1, a1, g2, -, a2⟩ := h2
    obtain ⟨b, hb⟩ := exists_eq_sum_of_mem_forms_atEveryPrime hW (algebraicFormsSpan_holds₉_atEveryPrime p hW) T z' hf' hz' hg' a1
    exact a2.ne_zero 0 (by simpa [hcon] using hb)
  obtain ⟨B, U1, -, hB⟩ := generatorsOpenStabiliser_holds₄_atEveryPrime p hW X A T.toPre0AtEveryPrime M'.V ∅ hVo (by simp)
  obtain ⟨U2, hU2, -⟩ := (hW.cl X M' z').2.2.2.2.2.2.2.1
  have hUo : IsOpen ((U1 ⊓ U2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hB.1.inter hU2.1
  have hDat : ∀ N, DatAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (fun l => algebraMap (Qb p) T.KK (scaledLatticeFactor p (Set.range s.ι) N l) * g' l) B
      (U1 ⊓ U2) := fun N => ⟨hf', alg_scale_atEveryPrime z' _ N hz', pointDifferentials_scale_atEveryPrime hW.gal hW.om T z' hw hg' _ N, fun h1 => hl
    ((mul_eq_zero.mp (congrFun h1 l)).resolve_left ((map_ne_zero _).mpr (scaledLatticeFactor_ne_zero _ N l))),
    gens_of_le_of_isOpen_atEveryPrime _ hB hUo inf_le_left, scale_grp_atEveryPrime z' _ N (grp_of_le_of_isOpen_atEveryPrime z' hU2 hUo inf_le_right)⟩
  obtain ⟨N, ⟨io1, x1, q1, a1, a2, a3, a4⟩, b1, b2⟩ := ((hFs X A T M M' z z' s g io x B _ _ W hn hF hLo hDat hWe).and
    (((hk0 M' z' s hf' hk.ge (hst hf)).and ((hW.step X M M' z z' s).2.2 hlev)).filter_mono
      Nat.hyperfilter_le_atTop)).exists
  have hdis := fun io x q io' x' q' => hD X A T M M' s.k (s.pt N) _ B _ io io' x x' q q' hn hF h3 norms_le_uniformBound hfix s.hV
    (hDat N)
  refine ⟨M', s.pt N, _, B, _, h3', hDat N, fun io2 x2 q2 c1 c2 => ⟨?_, fun io3 x3 q3 c3 c4 =>
    hdis _ _ _ _ _ _ c1 c3 c2 c4⟩⟩
  exact cusp_class_multiplicity_one_aux_atEveryPrime h hTr T hF.1 hNS ((hT X).2 _ hVo h3').1 (s.pt N) b2 (hDat N) W (fun m hm j =>
    (hfx m (hWe ▸ hm)).1 _ ⟨_, (algebraicFormsSpan_holds₉_atEveryPrime p hW X A M' _ (hDat N).2.1).1 j, (hDat N).2.2.1 j⟩) hdis b1 a1 a2 a3 a4 c1 c2

end

end AbsoluteGrothendieck.W83.CuspMultiplicityOne
