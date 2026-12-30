import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.OuterActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Descent

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
theorem commutator_le_common_kernel_Ho {Q A : Type} [Group Q] [TopologicalSpace Q] [AddCommGroup A] [TopologicalSpace A] {O O' : Subgroup Q} (mem : ∀ y, y ∈ O' ↔ y ∈ O ∧ ∀ f : Q → A, IsZeroExtendedHom O f → f y = 0) : ⁅O, O⁆ ≤ O' := by
  refine Subgroup.commutator_le.2 fun u hu v hv => (mem _).2 ⟨mul_mem (mul_mem (mul_mem hu hv) (inv_mem hu)) (inv_mem hv), fun f hf => ?_⟩
  let T : O →* Multiplicative A := .mk' (fun x => ofAdd (f x)) fun u v => congrArg ofAdd (hf.2.2 _ u.2 _ v.2)
  have : T (⟨u, hu⟩ * ⟨v, hv⟩ * (⟨u, hu⟩ : O)⁻¹ * (⟨v, hv⟩ : O)⁻¹) = 1 := by simp only [map_mul, map_inv]; rw [mul_comm (T _) (T _)]; group
  exact this
theorem irreducibleLayerChain_of (gn : TorsionPointsOffHypersurfaceGenerate) (y1 : Y1) (y2 : Y2) (g3 : G3) (g4 : G4) (t2 : T2) (r3 : R3) (vb : SmallLayersNoCommutingPowers) : IrreducibleLayerChain := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG E _ _ _ _ κ M₀ O₀ O₁ h₀ x₀ χ₀ ck eG c0 c1 l0 u0 m0 i0 gl
  have DN : ∀ (O : Subgroup Q) h (x : Fin h ⊕ Fin h → O) (χ : O →* SurfacePowerSeriesRing p h), IsOpenCharacteristicSubgroup O → IsUniversalSurfaceCharacter x χ → ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D := fun O h x χ cr uv => by
    have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cr.1).isCompact
    have hO : ProP p O := fun N n _ => by
      obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ pp ⟨N.map O.subtype, cr.1.isOpenMap_subtype_val _ n⟩
      exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
    exact fun D c m => SurfaceGroupOuterActions.M.mk_dense hO uv.2.1 D c (by rintro (i | i) <;> exact m _)
  let R : Subgroup Q → Prop := fun O => IsOpenCharacteristicSubgroup O ∧ ActsIrreduciblyOnLayer p (cs G) O ∧ R2 p (cs G) O ∧ LiesInFrattiniSubgroup p O
  have s0 : ∃ O, R O := by
    obtain ⟨P, mem, cr, k⟩ := exists_frattini_sublayer (p := p) x₀ c0 (DN _ _ _ _ c0 u0) le_rfl
    obtain ⟨U, hU⟩ := vb p Q g a b G hp pp sf inn hG E κ M₀ O₀ O₁ h₀ x₀ χ₀ ck eG c0 c1 l0 u0 m0 i0
    obtain ⟨O, le, ch, ir⟩ := gl (U ⊓ ⟨P, cr.1⟩)
    have co : IsOpenCharacteristicSubgroup O.toSubgroup := ⟨O.isOpen, ch⟩
    have ph : LiesInFrattiniSubgroup p O.toSubgroup := fun t ct y m =>
      k _ (t.comp O₀.subtype) (by simp) ((IsLocallyConstant.iff_continuous _).2 (ct.comp continuous_subtype_val)) ⟨y, ((mem y).1 (le m).2).1⟩ (le m).2
    obtain ⟨h, x, χ, uv⟩ := universalStatement_holds p Q g a b G hp pp sf inn hG _ co.1
    obtain ⟨M, hM⟩ := exists_subgroup_fixing_additive_homs (p := p) G O.toSubgroup
    exact ⟨_, co, ir, r3 p Q g a b G hp pp sf inn hG E κ M _ _ h x χ ck eG co co le_rfl uv hM ir
      (t2 p Q g a b G hp pp sf inn hG E κ M _ _ h x χ ck eG co co le_rfl uv hM ir ph) (hU _ (fun y m => (le m).1) co), ph⟩
  have st : ∀ O : {O // R O}, ∃ O' : {O // R O}, O'.1 ≤ O.1 ∧ ⁅O.1, O.1⁆ ≤ O'.1 ∧
      ∀ (H : Type) [Group H] (t : O.1 →* H), Nat.card H = p → IsLocallyConstant t → ∀ y : O.1, y.1 ∈ O'.1 → t y = 1 := by
    rintro ⟨O, cr, ir, r2, ph⟩
    obtain ⟨h, x, χ, uv⟩ := universalStatement_holds p Q g a b G hp pp sf inn hG O cr.1
    have dn := DN O h x χ cr uv
    choose e ce he using fun s : Bool => exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (i, s)) fun i => by simp
    have hx : ∀ i, (e true).toMonoidHom.comp χ (x i) = 1 + X (i, true) ∧ (e false).toMonoidHom.comp χ (x i) = 1 + X (i, false) := fun i => by simp [uv.2.2.2, he]
    obtain ⟨f, f0, hf⟩ := y2 p Q g a b G hp pp sf inn hG O h x χ cr uv _ _ ((ce _).comp uv.2.2.1) ((ce _).comp uv.2.2.1) hx
      (y1 p Q g a b G hp pp sf inn hG O h x χ cr uv _ _ ((ce _).comp uv.2.2.1) ((ce _).comp uv.2.2.1) hx ir r2)
    obtain ⟨n, n1, hn⟩ := ((Filter.eventually_ge_atTop 1).and (gn p _ f f0)).exists
    obtain ⟨O', mem, cr', k⟩ := exists_frattini_sublayer (p := p) x cr dn n1
    have le : O' ≤ O := fun y m => ((mem y).1 m).1
    obtain ⟨M, hM⟩ := exists_subgroup_fixing_additive_homs (p := p) G O'
    have nt := t2 p Q g a b G hp pp sf inn hG E κ M O O' h x χ ck eG cr cr' le uv hM ir ph
    refine ⟨⟨O', cr', g3 p Q g a b G hp pp sf inn hG E κ M O O' h x χ ck eG cr cr' le uv hM ir n mem nt r2 (top_unique (hn.ge.trans (Subgroup.closure_mono ?_))),
      g4 p Q g a b G hp pp sf inn hG E κ M O O' h x χ ck eG cr cr' le uv hM ir n mem nt r2, fun t ct => le.trans (ph t ct)⟩, le, commutator_le_common_kernel_Ho mem, k⟩
    rintro z ⟨ev, cv, v1, v2⟩ ψ' χ' ψ d1 d2 d3 d4
    refine hf ev ψ' χ' ψ n cv v2 d1 d3 (MonoidHom.ext (dn ((ψ ^ p ^ n).eqLocus 1) (isClosed_eq (d2.pow _) continuous_const) fun i => ?_)) (fun i => (d4 i).1)
      (dn (ψ.eqLocus ((C.comp ev).toMonoidHom.comp χ)) (isClosed_eq d2 (WithPiTopology.continuous_C.comp (cv.comp uv.2.2.1))) fun i => ?_)
    · change ψ (x i) ^ p ^ n = 1
      rw [(d4 i).2, ← map_pow, (mem_rootsOfUnity' _ _).1 (z i).2, map_one]
    · change ψ (x i) = C (ev (χ (x i)))
      rw [(d4 i).2, uv.2.2.2, map_add, map_one, v1]
  choose s hs using st
  obtain ⟨O, r⟩ := s0
  let L : ℕ → {O // R O} := fun n => n.rec ⟨O, r⟩ fun _ => s
  refine ⟨fun n => (L n).1, fun n => ⟨(L n).2.1, (L n).2.2.1, (hs _).1, (hs _).2.1⟩, eq_bot_iff.2 fun y m => Subgroup.mem_bot.2 (by_contra fun ne => ?_)⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := y)) (Ne.symm ne)
  obtain ⟨_, le, n, rfl⟩ := exists_le_openSubgroup_of_frattini_descent pp (fun P => ∃ n, (L n).1 = P) (by rintro _ ⟨n, rfl⟩; exact ⟨_, (hs _).1, ⟨n + 1, rfl⟩, (hs _).2.2⟩) ⟨0, rfl⟩ N.toOpenSubgroup
  exact hN (le (Subgroup.mem_iInf.1 m n)) rfl
end ProPGrothendieck.IR
