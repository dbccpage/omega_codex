import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.FrameData

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData trivialModPSubgroup)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
theorem existsUnique_hom_of_handles_and_marks_succ {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {g n : ℕ} {a b : Fin g → Q} {x : Fin (n + 1) → Q} (h : CuspedSurfaceGroupWeights.MarkSys p a b x)
    (P : Type) [Group P] [Finite P] (o : IsPGroup p P) (α : HandleIndex g ⊕ Fin n → P) : ∃! t : Q →* P, IsLocallyConstant t ∧ t ∘ Sum.elim (Sum.elim a b) (fun c => x c.succ) = α := by
  refine (existsUnique_congr fun t => and_congr_right fun _ => ⟨fun e => funext ?_, ?_⟩).1 (h.2.2.2 P o (α ∘ .inl ∘ .inl) (α ∘ .inl ∘ .inr)
    (Fin.cons ((rel (α ∘ .inl ∘ .inl) (α ∘ .inl ∘ .inr))⁻¹ * (List.ofFn (α ∘ .inr)).prod⁻¹) (α ∘ .inr)) (by simp [CuspedSurfaceGroupWeights.rel, rel, List.ofFn_succ, Function.comp_def]))
  · rintro ((i | i) | c)
    exacts [e.1 i, e.2.1 i, e.2.2 c.succ]
  rintro rfl
  refine ⟨fun _ => rfl, fun _ => rfl, Fin.cases (eq_inv_mul_of_mul_eq (eq_inv_of_mul_eq_one_left ?_)) fun _ => rfl⟩
  simpa [CuspedSurfaceGroupWeights.rel, rel, List.ofFn_succ, map_list_prod, List.map_ofFn, Function.comp_def, mul_assoc] using congrArg t h.2.2.1
theorem freeGeneratorClaim_of_lemmas (mo : MotionFiniteIndexNotInner) (w1 : W1) (wb : WeightsOnMarkedFrame) (oz : MarksLargeOrbits) (nf : LargeOrbitsNotFinite) : CoreWeightsZeroOne := by
  intro p _ M Γ E _ _ _ _ _ _ _ _ _ r B In j π κ P cj ij cπ sπ kπ i1 ine st mv
  replace w1 := w1 p M Γ E r B In j π κ P cj ij cπ sπ kπ i1 ine st mv
  have := sπ.compactSpace cπ
  have ck : Continuous fun x : E × M.Q => κ x.1 x.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, i1]; fun_prop)
  have i2 : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by simp [i1])
  have i3 : ∀ q, π (j q) = 1 := fun q => kπ.ge ⟨q, rfl⟩
  have hx : (M.u · (.ofAdd 1)) = M.x := funext fun c => (M.lop c).2
  obtain ⟨fi, U', hU⟩ := (mo p M).2 E κ _ ck st
  let U := U'.toSubgroup
  have o : IsOpen (U : Set E) := U'.isOpen
  have : CompactSpace U := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  let jU : M.Q →* U := j.codRestrict U fun q => (hU _).2 ⟨fun l _ y => by simp [i2], q, 1, ⟨ck.comp (Continuous.prodMk_right _), fun c => by simp [i2, i3, (M.lop c).2]⟩, by simp⟩
  have ms : CuspedSurfaceGroupWeights.MarkSys p M.a M.b (M.u · (.ofAdd 1)) := hx ▸ M.mk'
  have D : isFrameData r B In (Sum.elim (Sum.elim M.a M.b) fun c : Fin M.n => M.u c.succ (.ofAdd 1)) (κ.comp U.subtype) (π.comp U.subtype) := ⟨M.Y.odd, M.pro, existsUnique_hom_of_handles_and_marks_succ ms, P,
    ck.comp (continuous_subtype_val.prodMap continuous_id), cπ.comp continuous_subtype_val, (π.isOpenMap_of_sigmaCompact sπ cπ).comp o.isOpenMap_subtype_val,
    fun e => ((hU _).1 e.2).1, fun e h => let ⟨q, k⟩ := ine _ h; ⟨jU q, i3 q, k.trans (i2 q).symm⟩⟩
  have : Nontrivial (HandleIndex M.g ⊕ Fin M.n) := Fintype.one_lt_card_iff_nontrivial.1 (by have := ms.2.1; simp; omega)
  have cG : IsClosed ((r.comp π).ker : Set E) := isClosed_singleton.preimage (P.cr.comp cπ)
  have := U.quotient_finite_of_isOpen o
  have m1 := fi (r.comp π).ker (U ⊓ (r.comp π).ker) cG ((U.isClosed_of_isOpen o).inter cG) inf_le_right (by
    rw [Subgroup.inf_relIndex_right]
    exact ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero_of_finite (U.relIndex_dvd_index_of_normal _)) mv
  let N : FrameMarks (quotientFrame D) :=
    { g := M.g, n := M.n, e := .refl _, v := M.u, i := jU.codRestrict _ i3, con := fun c => (M.lop c).1, gen := fun _ => rfl, ms := ms
      fu := ⟨(cj.subtype_mk _).subtype_mk _, fun y => (kπ.le y.2).imp fun q k => Subtype.ext (Subtype.ext k),
        QuotientGroup.mk_surjective.forall.2 fun e q => ⟨congrArg (QuotientGroup.mk' _) (show jU _ = e * jU q * e⁻¹ from Subtype.ext (i1 e q)), i2 q⟩⟩
      sm := QuotientGroup.mk_surjective.forall.2 fun e => let ⟨q, τ, a, b⟩ := ((hU _).1 e.2).2; ⟨q, fun c => ⟨τ c, b c, MarkedSurfaceGroups.map_loop_power_eq_conj a c⟩⟩
      mo := by
        rw [← hx] at m1
        refine (congrArg (MarkedSurfaceGroups.MovesEnough p M.a M.b _) (?_ : ((quotientFrame D).κ · : _ → M.Q → M.Q) '' (quotientFrame D).G = _)).mpr m1
        refine Set.ext fun k => ⟨fun ⟨a, m, e⟩ => ?_, fun ⟨a, m, e⟩ => ⟨QuotientGroup.mk ⟨a, m.1⟩, m.2, e⟩⟩
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
        exact ⟨a.1, ⟨a.2, m⟩, e⟩ }
  refine ⟨fun O f cf => Submodule.span_mono ?_ (wb p _ Γ U r B In _ _ _ (frameData_Dd_holds D) N (fun g c O F a b d => Submodule.span_mono ?_ ((hx ▸ w1 g) c O F a b d)) O f cf), fun y _ n W => ?_⟩
  · rintro ψ ⟨v1, v2, l, v3, v4⟩
    refine ⟨v1, v2, l, v3, ?_⟩
    filter_upwards [o.isOpenMap_subtype_val.image_mem_nhds v4]
    rintro _ ⟨e, k, rfl⟩
    exact k
  · exact fun ψ ⟨v1, l, v2, v3⟩ => ⟨v1, l, v2, (continuous_subtype_val.tendsto' (1 : U) 1 rfl).eventually v3⟩
  obtain ⟨_, ⟨e, m, rfl⟩, k⟩ := nf p _ N.S (isClosed_iUnion_of_finite fun c => (isCompact_range (N.con c)).isClosed) (oz p _ N) y (fun (q : M.Q) h => by
      obtain ⟨c, s, e⟩ := Set.mem_iUnion.1 h
      replace e : M.u c s = q * y * q⁻¹ := e
      have := CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p ((MulAut.conj q⁻¹).toMonoidHom.comp (M.u c)) ((continuous_const.mul (M.lop c).1).mul continuous_const) s
      exact n ⟨c, q⁻¹, by simpa [e, (M.lop c).2, mul_assoc] using this⟩)
    ⟨(W.toSubgroup.comap U.subtype).map (QuotientGroup.mk' _), QuotientGroup.isOpenMap_coe _ (W.isOpen.preimage continuous_subtype_val)⟩
  exact ⟨e, m, fun q h => k q ((Subgroup.mem_map_iff_mem ij).1 ((i1 e y).symm ▸ h))⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
