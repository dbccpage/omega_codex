import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.DivisorStabiliser
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.TraceDirections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.NormalisingGroupDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.TrivialStepRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Action
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Traces.UnipotentMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Module Submodule Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
theorem layer_jtL_and_finrank_cocycles_const : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∀ U : Subgroup Q, IsOpen (U : Set Q) → jtL p U ∧ ∃ r, ∀ ψ : Pt p U, Continuous ψ → ψ ≠ 1 → finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = r := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨v, w, -⟩ := kf_holds p Q g a b G h1 h2 h3 h4 h5 U U o o
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U v
  have ks := fun M => saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds p Q g a b G h1 h2 h3 h4 h5 U (uc p U) M o fun _ _ => rfl
  have kz := fun (ψ : Pt p U) c => ((sectionsFoxVectorsFibres_holds p Q g a b G h1 h2 h3 h4 h5 U h x χ U u v (uc p U) ⟨id, 1, continuous_id, .const 1, fun _ _ => (mul_one _).symm⟩).2.2 ⟨ψ, c⟩ ψ rfl).2.1
  refine ⟨⟨v, w, holdsOffThinSet_ne_one_of_universal u, v.2.2.2.elim fun _ ⟨x, _, e⟩ => i1_fd x e.2.2, fun ψ θ c d => ?_, fun ψ c n => (kz ψ c n).1.le.trans (le_trans ?_ (sat_eq_coboundaries_sup_vs ⟨ψ, c⟩).ge), (ks TwistedCoboundaries fun _ _ => le_rfl).2.2.1 ⊥ bot_le fun Ψ => ?_,
    fun M r S ψ m t d e => ?_, fun M m => (ks M m).1, fun M M' s s' => ((ks M fun ψ _ => s ▸ le_sup_left).2.2.2 M' s s').2.imp_left fun t => holdsOffThinSubset_mono t fun _ _ _ => And.right⟩, _, fun ψ c n => (kz ψ c n).2⟩
  · obtain ⟨_, -, k⟩ := primitivesFromValuesAndPairing_holds p Q g a b G h1 h2 h3 h4 h5 U h x χ (U × U) u w ((uc p _).comp (.inl _ _)) ((uc p _).comp (.inr _ _)) ⟨_, 1, .prodMk_left 1, .const 1, fun _ _ => (mul_one _).symm⟩
      ⟨_, 1, .prodMk_right 1, .const 1, fun _ _ => (mul_one _).symm⟩
    exact (k ⟨ψ.coprod θ, (c.comp continuous_fst).mul (d.comp continuous_snd)⟩ ψ θ (MonoidHom.coprod_comp_inl ψ θ).symm (MonoidHom.coprod_comp_inr ψ θ).symm).2
  · exact le_sup_of_le_right (vs_mono₂ _ fun s m => mem_sc_iff.2 ⟨m, Th_of_forall_continuous fun θ _ d => mem_zs_uc_iff.1 m ⟨θ, d⟩⟩)
  · refine (sup_eq_left.2 (span_le.2 ?_)).symm
    rintro _ ⟨_, rfl, rfl⟩
    exact zero_mem (TwistedCoboundaries Ψ.1)
  · obtain ⟨W, -, -, -, -, f⟩ := (ks M m).2.1
    obtain ⟨f1, f2⟩ := f _ fun _ => .rfl
    obtain ⟨_, -, -, i, j⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain t f1)
    exact (e.2.2 _ (f2 S d)).trans (j.symm.trans i)
theorem divisorTraces_of_jumpDivisorsFiniteContainPolar : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion → LogarithmsOnPolynomialFunctions → DerivedLengthBounded → StableDivisorDichotomy → P1 → P2 → TracesOfConstantDeformations → JumpDivisorsFiniteContainPolar → ProjectorPolarDivisorsCondition := by
  rintro ⟨bf, -, -, pe, sw, -⟩ - - dv p1 p2 kt ja p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 Y m py ym tt M n pm hy cs U le o
  replace ja := ja p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y m py ym tt M n pm hy cs
  replace sw := sw p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  have tv := trivialStepCharacterConstant_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  replace p1 := p1 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  replace kt := kt p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  have ke := deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  have hb := eventually_commutator_of_eventually p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9
  have la := layer_jtL_and_finrank_cocycles_const p Q g a b G₀ h1 h2 h3 h4 h5
  obtain ⟨⟨n', pz⟩, -⟩ := (pe p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y).2 m py
  replace p2 := p2 p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le o _ n' pz
  have sm : ∀ k ∈ κ.range, Continuous k ∧ ∀ y, Tendsto (fun n : ℕ => (k ^ p ^ n) y) atTop (nhds y) := by
    rintro _ ⟨e, rfl⟩
    exact ⟨(h7 e).1, tendsto_aut_pow_apply h2 h3 (h7 e)⟩
  generalize κ.range = G at *
  obtain ⟨L, r, hr⟩ := la U o
  obtain ⟨d, hd⟩ := derivedSeries_fixes_of_finiteIndex_fixes r
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U L.v
  obtain ⟨O₁, d₁, c₁, y₁⟩ := (ym U le o).2
  obtain ⟨O₂, l₂, c₂⟩ := exists_cr_le_of_isOpen₂ h2 h3 o
  replace y₁ := y₁ _ inf_le_left _ (le_max_left d₁ d) (cr_inf₂ c₁ c₂)
  obtain ⟨kl, -, kr⟩ := (ke U le o).2 _ (inf_le_right.trans l₂) (cr_inf₂ c₁ c₂)
  obtain ⟨ρ, -, hρ⟩ := kr _ kl
  generalize HomologyTrivialStabilizer p G (O₁ ⊓ O₂) = K at *
  have su : HoldsOffThinSet fun ψ => ContinuousTwistedCocycles ψ ≤ Y U ψ ⊔ pp (Y U) ψ ∧ (M = Y ∨ pp (Y U) ψ = TwistedCoboundaries ψ) := by
    have s := th_cocycles_le_sup_pp L (py.1.2 U le o).1.1 (pz.1.2 U le o).1.1
    rcases cs with rfl | cs
    · exact holdsOffThinSubset_mono (s (hy U le o).2) fun _ _ _ e => ⟨e, .inl rfl⟩
    have L₀ := (la U₀ h9.1).1
    obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U₀ L₀.v
    have s₀ := (py.1.2 U₀ le_rfl h9.1).1.1
    obtain ⟨θ, -, c, ⟨e1, e2⟩, ⟨-, e3⟩, e4⟩ := exists_point_of_holdsOffThinSubset (Th_and_of_isDomain (Th_and_of_isDomain (pz.2 U₀ le_rfl h9.1) L₀.ne) (Th_and_of_isDomain (L₀.ks _ _ s₀ s₀).1 (th_inversePoint L₀.v cs)))
    beta_reduce at e1
    rw [e3 _ (inversePoint_mul_self θ), e4, (L₀.kp _ _ (continuous_inversePoint c) c (inversePoint_mul_self θ)).1, finrank_coboundaries_of_ne_one₂ e2, Subgroup.relIndex_self] at e1
    obtain rfl : n' = 0 := by omega
    have z : HoldsOffThinSet fun ψ => pp (Y U) ψ = TwistedCoboundaries ψ := holdsOffThinSubset_mono (Th_and_of_isDomain (pz.2 U le o) L.ne) fun ψ _ _ e =>
      have := FiniteDimensional.of_finrank_eq_succ e.1
      (eq_of_le_of_finrank_eq le_sup_left (by rw [finrank_coboundaries_of_ne_one₂ e.2, e.1, zero_mul])).symm
    exact Th_and_of_isDomain (s (holdsOffThinSubset_mono z fun ψ _ _ e => by rw [e]; exact inf_eq_right.2 ((py.1.2 U le o).1.1 ▸ le_sup_left))) (holdsOffThinSubset_mono z fun _ _ _ => .inr)
  obtain ⟨_, _, q, _, x, χ, v⟩ := L.v
  obtain ⟨T, t1, t2⟩ := generic_at_finiteOrder_and p2 ((bf p U _ x χ q v.1 v.2.1 v.2.2).2.1 _ (Th_and_of_isDomain (Th_and_of_isDomain L.ne y₁) su))
  refine ⟨T, t1, fun ψ ch u1 u2 O h e S mS => or_iff_not_imp_left.2 fun w c mc s cs' hs => ?_⟩
  obtain ⟨q2, ⟨n1, y1⟩, s1, s2⟩ := t2 ψ ch u1 u2
  have lO := h.2.1.trans le
  have L' := (la O h.1).1
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p O L'.v
  have ci : Continuous (Subgroup.inclusion h.2.1) := continuous_subtype_val.subtype_mk _
  have ad : ∀ c ∈ ContinuousTwistedCocycles ψ, Continuous (c ∘ Subgroup.inclusion h.2.1) ∧ ∀ u v, (c ∘ Subgroup.inclusion h.2.1) (u * v) = (c ∘ Subgroup.inclusion h.2.1) u + (c ∘ Subgroup.inclusion h.2.1) v := fun c m =>
    ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp ci, fun u v => by simp [(mem_continuousTwistedCocycles_iff₂.1 m).2, show ψ (Subgroup.inclusion h.2.1 u) = 1 from DFunLike.congr_fun e u]⟩
  refine mul_mem_of_trivial_on_stabiliserTranslationKernel L'.v mS.1 cs' fun y my => hs y ?_
  have b0 : TwistedCoboundaries ψ ≤ LinearMap.ker (LinearMap.proj (Subgroup.inclusion h.2.1 y)) := (span_singleton_le_iff_mem _ _).2 (sub_eq_zero.2 (DFunLike.congr_fun e y))
  refine s1.trans (sup_le (y1.ge.trans (sup_le b0 (span_le.2 ?_))) (s2.elim ?_ fun z => z.le.trans b0)) mc
  · rintro _ ⟨k', ⟨_, ⟨k, mk, rfl⟩, ek⟩, c, mc, rfl⟩
    have ko : ∀ (k : K) (z : O), k.1 z ∈ O := fun k z => by_contra fun o' => by
      obtain ⟨ζ, i⟩ := (card_characters_eq_relIndex_and_separate (p := p) h).2 (ρ k (Subgroup.inclusion h.2.1 z)) (by rwa [(hρ k).2.1])
      have j : O.subgroupOf U ≤ ζ.1.ker := fun y l => MonoidHom.mem_ker.2 (DFunLike.congr_fun ζ.2 (⟨y.1, l⟩ : O))
      exact i (((hρ k).2.2 _ (mem_finiteOrderCharacters_of_isOpen_le_ker (h.1.preimage continuous_subtype_val) j).continuous _).trans (DFunLike.congr_fun ζ.2 z))
    obtain ⟨A, hA⟩ : ∃ A : K →* MulAut O, ∀ k z, (A k z).1 = k.1 z := ⟨.mk' (fun g => ⟨⟨fun y => ⟨_, ko g y⟩, fun y => ⟨_, ko g⁻¹ y⟩, fun y => Subtype.ext (g.1.symm_apply_apply _), fun y => Subtype.ext (g.1.apply_symm_apply _)⟩,
      fun y z => Subtype.ext (map_mul g.1 y.1 z.1)⟩) fun _ _ => rfl, fun _ _ => rfl⟩
    have kg : ∀ k : K, k.1 ∈ G := fun k => (kl k.2).1
    have cA : ∀ k, Continuous (A k) := fun k => continuous_induced_rng.2 (((sm _ (kg k)).1.comp continuous_subtype_val).congr fun z => (hA k z).symm)
    obtain ⟨_, _, q', _, x', χ', v'⟩ := L'.v
    obtain ⟨D, _, _, hD⟩ := additive_invariant_on_stabiliserTranslationKernel (x := x') (χ := χ') ⟨‹_›, ‹_›, q', v'⟩ dv mS.1 w A cA
    have := (ja O lO h.1).1.to_subtype
    have : Finite (Function.End (JumpDivisors G (Y O))) := inferInstanceAs (Finite (_ → _))
    let F : K →* Function.End (JumpDivisors G (Y O)) := ⟨⟨fun k S => ⟨(·.comp (A k⁻¹).toMonoidHom) '' S.1, ho_nat (fun k m => (sm k m).1) le_rfl Subgroup.le_normalizer h.1 (py.1.2 O lO h.1).1.1 (ym O lO h.1).2 ⟨_, kg k⁻¹, hA k⁻¹⟩ S.2⟩, funext fun S => Subtype.ext (by
      simp only [inv_one, map_one]; exact Set.image_id' _)⟩, fun k k' => funext fun S => Subtype.ext (by simp only [mul_inv_rev, map_mul]; exact (Set.image_image (fun x : Pt p O => x.comp (A k⁻¹).toMonoidHom) (fun x : Pt p O => x.comp (A k'⁻¹).toMonoidHom) S.1).symm)⟩
    have := L.fd ψ
    refine sub_eq_zero.2 (.trans (congrArg c (show _ = Subgroup.inclusion h.2.1 (A k y) from Subtype.ext ((ek _).trans (hA k y).symm))) (hd p K O ((MulAut.toPerm O).comp A) ((ContinuousTwistedCocycles ψ).map (LinearMap.funLeft _ _ (Subgroup.inclusion h.2.1))) (D ⊓ F.toHomUnits.ker)
      ((finrank_map_le _ _).trans (hr ψ ch.continuous n1).le) ?_ y ?_ k (derivedSeries_antitone _ (le_max_right _ _) mk) _ ⟨c, mc, rfl⟩))
    · rintro k _ ⟨c, mc, rfl⟩
      exact ⟨⟨_, comp_aut_mem_zc (hρ k).1 ((hρ k).2.2 ψ ch.continuous) mc, funext fun z => congrArg c (Subtype.ext (((hρ k).2.1 _).trans (hA k z).symm))⟩,
        fun z => ((ad c mc).1.tendsto z).comp (tendsto_subtype_rng.2 (((sm _ (kg k)).2 z).congr fun i => (hA (k ^ p ^ i) z).symm))⟩
    · rintro k ⟨i, j⟩ _ ⟨c, mc, rfl⟩
      have j' : F k⁻¹ = 1 := congrArg Units.val (F.toHomUnits.ker.inv_mem j)
      exact hD k i (fun θ l => (congrArg Subtype.val (congrFun j' ⟨S, (ja O lO h.1).2 mS⟩)).le ⟨θ, l, by rw [inv_inv]⟩) _ (ad c mc).1 (ad c mc).2 y my
  rintro rfl c mc
  have ra := (py.1.2 O lO h.1).1
  have rz := (pz.1.2 O lO h.1).1
  have e0 : HoldsForDeepGroups p G O fun N => (hbN p N ∧ N ⊆ rs (HomologyTrivialStabilizer p G O) O) ∧ ∀ ψ : Pt p O, Continuous ψ → IsStableCocycleSubmodule N ψ (M O ψ) ∧ IsStableCocycleSubmodule N ψ (pp (M O) ψ) := by
    obtain ⟨O', l, c⟩ := exists_cr_le_of_isOpen₂ h2 h3 h.1
    refine ev_and₂ ⟨O', 0, c, fun W i d _ j => ?_⟩ (ev_mono₃ (ev_and₂ ra.2 rz.2) fun _ u ψ c => ⟨u.1 ψ c, u.2 ψ c⟩)
    have := (dr_le_self d).trans ((ke O lO h.1).2 W (i.trans l) j).1
    exact ⟨(hb O lO h.1).1 _ this, fun _ ⟨k, u, v⟩ => ⟨k, this u, v⟩⟩
  have mz : c ∈ ContinuousTwistedCocycles ψ := (show sat _ _ ≤ ContinuousTwistedCocycles _ from sup_le (bc_le_zc_of_continuous ch.continuous) (span_le.2 (by rintro _ ⟨s, -, b, -, rfl⟩; exact b _ ch.continuous))) mc
  obtain ⟨l, hl, el⟩ := exists_extension_of_additive_on_open h.1 _ (ad c mz).1 (ad c mz).2
  replace el : l ∘ ((↑) : O → Q) = c ∘ Subgroup.inclusion h.2.1 := funext el
  have yo := ev_mono₃ (ym O lO h.1).2 fun N t => holdsOffThinSubset_mono (R' := fun χ => yk N χ (ContinuousTwistedCocycles χ) ≤ M O χ) t fun _ _ _ => le_of_eq
  have k := kt O lO h.1 _ _ l ra ra le_rfl (ev_mono₃ (tt O lO h.1) fun N t => holdsOffThinSubset_mono t fun θ _ _ u S' c => by
      obtain ⟨f, f', i, i', j⟩ := u S' c
      obtain ⟨w, w1, w2⟩ := exists_extension_of_additive_on_open h.1 (f ∘ (↑)) (i.1.comp continuous_subtype_val) fun u v => i.2.2 _ (lO u.2) _ (lO v.2)
      obtain ⟨z, z1, z2⟩ := exists_extension_of_additive_on_open h.1 (f' ∘ (↑)) (i'.1.comp continuous_subtype_val) fun u v => i'.2.2 _ (lO u.2) _ (lO v.2)
      exact ⟨w, z, w1, z1, fun a b o => j a b (by convert o using 1; ext; simp [w2, z2])⟩)
    (ev_mono₃ (ev_and₂ (tv O lO h.1) yo) fun N t => holdsOffThinSubset_mono (Th_and_of_isDomain t.1 t.2) fun θ _ _ u S' S i c => not_r2_of_kw _ (u.1 S' S c (((movingPart_mono c.2.1.2.1).trans u.2).trans i))) hl
    (ev_mono₃ (q2 O h _ _ _ e ra ra ra le_rfl (tt O lO h.1) (tt O lO h.1) (ev_mono₃ (ev_and₂ e0 (p1 O lO h.1 M m py (ym O lO h.1).1)) fun N t => th_sq_pp_inl_inr L' t.1.1.1 ra.1 t.1.2
      (fun ψ χ ω A C D a b c d e f g i j => (sw O lO h.1 N t.1.1.2 ψ χ ω A C D a b c d e f g i j).2) t.2)) fun N t => holdsOffThinSubset_mono t fun _ _ _ ⟨B, u⟩ =>
        ⟨B, fun v i => u v ((span_singleton_le_iff_mem _ _).2 (show l ∘ (↑) ∈ (pp (M U) ψ).map (LinearMap.funLeft _ _ (Subgroup.inclusion h.2.1)) from ⟨c, mc, el.symm⟩) i)⟩) (.inl yo)
  obtain ⟨W, i, j, u⟩ := ev_and₂ (ev_and₂ e0 k) (ev_and₂ yo (ev_and₂ (tv O lO h.1) (hy O lO h.1).1))
  obtain ⟨⟨⟨⟨a1, -⟩, a2⟩, a3⟩, a4, a5, a6⟩ := u W le_rfl i le_rfl j
  exact eq_zero_on_stabiliserTranslationKernel_of_trace_invariant L' a1 ra.1 rz.1 a2 (py.2 O lO h.1) a4 (hy O lO h.1).2 (holdsOffThinSubset_mono (Th_and_of_isDomain a5 a6) fun _ _ _ u S' S i c j => not_r2_of_kw _ (u.1 S' S c j) (u.2 S' S i c)) mS.1 mS.2 w (ad c mz).1 (ad c mz).2 (el ▸ a3) y my
end ProPGrothendieck.VirtuallySolubleAction
