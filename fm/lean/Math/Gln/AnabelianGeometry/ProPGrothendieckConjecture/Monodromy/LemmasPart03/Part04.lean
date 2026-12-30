import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Combination

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E.B
open Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.L0 (Qb)
theorem layer_action_aux_of_trace_coefficient (na : LayerActionLemma4) (te : LayerRootLemma1) (ep : LayerRootLemma2) (t3 : T3) (wh : LayerRootLemma3) : K.ForallGroupExtensionData fun p _ _ _ _ P E _ _ _ _ _ _ _ _ j π o _ => o → LayerTraceIsCurveCoefficient p j π → IsMotivicExtension p j π → ∀ ι (N : Subgroup (E × padicAbsGaloisGroup p)) (k : N →* MulAut P), ↑N = MotivicMarkedExtensions.PairsOverPlace (p := p) π ι → (∀ z d, j (k z d) = z.1.1 * j d * z.1.1⁻¹) →
    MarkedSurfaceGroups.ActsAsOnCurve p k (·.1.2) Set.univ Set.univ {{1}} := by
  intro p _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b p2 x g2 pre o tq mt ι N k hN hk
  have W := wh p K κ P E j π p2 x g ⟨g2, a, b, pre⟩ tq ι N k hN hk
  obtain ⟨Q, E', _, _, _, _, _, _, X, r, φ, up, rc, φc, φs, fj, fp, sp, tx, mv, -⟩ := proP_quotient_surface_extension x g2 pre ⟨cyclotomicCharacter.continuous p K κ, o⟩ tq
  have rs : Surjective r := fun y => (up.2.1 y).elim fun u w => ⟨u, w⟩
  have as {R} (h : ForAllLayerActionSettingsVariant R) := h p K κ Q E' _ _ p2 ⟨X.j.continuous, X.inj, X.π.continuous, X.surj, Subgroup.ext X.ex⟩ (.inr sp)
  obtain ⟨N', k', cl, sub, op, ker, cj, fc⟩ := na p g 0 K κ Q E' X p2 (by omega) rfl (as ep (as te tx)).1 (mv mt) ι (exists_conj_action_on_kernel₂ t3 p2 X sp tx ι)
  obtain rfl : N = pairsOverEmbedding π ι := SetLike.coe_injective hN
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CompactSpace (pairsOverEmbedding π ι) := isCompact_iff_compactSpace.1 (isClosed_pairsOverEmbedding ι x.2.2.1).isCompact
  have : CompactSpace N' := isCompact_iff_compactSpace.1 cl.isCompact
  have : CompactSpace (⊤ : Subgroup P) := isCompact_iff_compactSpace.1 isCompact_univ
  obtain ⟨-, ⟨ψ, ho, n0, ev⟩, nf⟩ := MarkedSurfaceGroups.arithmeticGroup_holds p Q N' (((MonoidHom.inl _ _).comp X.j.toMonoidHom).codRestrict _ fun d => ((ker _).2 ⟨d, rfl⟩).1) k' ((MonoidHom.snd _ _).comp N'.subtype) p2
    ((X.j.continuous.prodMk continuous_const).subtype_mk _) (fun a b e => X.inj (congrArg (·.1.1) e)) (continuous_snd.comp continuous_subtype_val) (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact op) rfl
    (fun e q => Subtype.ext (Prod.ext (cj e q) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp))) (fun e u => ((ker e.1).1 ⟨e.2, u⟩).imp fun d w => MulEquiv.ext fun q => X.inj ((cj e q).trans (by simp [w]))) _ fc
  let f : pairsOverEmbedding π ι →* E' × padicAbsGaloisGroup p := (φ.prodMap (.id _)).comp (Subgroup.subtype _)
  have cf : Continuous f := (φc.prodMap continuous_id).comp continuous_subtype_val
  let R : OpenSubgroup (pairsOverEmbedding π ι) := ⟨N'.comap f, Subgroup.isOpen_mono (H₁ := (N'.map (.snd _ _)).comap ((MonoidHom.snd _ _).comp (Subgroup.subtype _))) (fun z ⟨y, u, v⟩ => by
    obtain ⟨d, w⟩ := (X.ex (φ z.1.1 * y.1⁻¹)).1 (by rw [map_mul, map_inv, mul_inv_eq_one, fp]; exact AlgEquiv.ext fun c => ι.injective ((z.2 c).trans ((DFunLike.congr_fun v _).symm.trans (sub u c).symm)))
    have := mul_mem ((ker _).2 ⟨d, rfl⟩).1 u
    rwa [show (X.j (id d), 1) * y = f z from Prod.ext (eq_mul_inv_iff_mul_eq.1 w) ((one_mul _).trans v)] at this) (op.preimage (continuous_snd.comp continuous_subtype_val))⟩
  let t : R →* N' := (f.comp R.toSubgroup.subtype).codRestrict _ fun z => z.2
  have ct : Continuous t := (cf.comp continuous_subtype_val).subtype_mk _
  have st : Surjective t := fun y => (φs y.1.1).elim fun e w => ⟨⟨⟨(e, y.1.2), fun c => by rw [← sub y.2 c, ← fp, w]; rfl⟩, show (φ e, y.1.2) ∈ N' from w ▸ y.2⟩, Subtype.ext (Prod.ext w rfl)⟩
  have kk : ∀ (z : R) u, r (k z u) = k' (t z) (r u) := fun z u => X.inj (by rw [← fj, hk, map_mul, map_mul, map_inv, fj]; exact (cj (t z) _).symm)
  let i : P →* pairsOverEmbedding π ι := ((MonoidHom.inl _ _).comp j).codRestrict _ fun q y => congrArg (fun s : κ ≃ₐ[K] κ => ι (s y)) (x.2.2.2.2.ge ⟨q, rfl⟩)
  obtain c | ⟨_, c, h⟩ := MarkedSurfaceGroups.lp_holds p P (pairsOverEmbedding π ι) i k ((MonoidHom.snd _ _).comp (Subgroup.subtype _)) p2 ((x.1.prodMk continuous_const).subtype_mk _) (fun a b e => x.2.1 (congrArg (·.1.1) e)) (continuous_snd.comp continuous_subtype_val)
    (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact isOpen_snd_image_pairsOverEmbedding ι x.2.2.2.1) rfl (fun e q => Subtype.ext (Prod.ext (hk e q) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)))
    (fun z u => (x.2.2.2.2.le (AlgEquiv.ext fun y => ι.injective ((z.2 y).trans (DFunLike.congr_fun u _)) : π z.1.1 = 1)).imp fun d w => MulEquiv.ext fun q => x.2.1 ((hk z q).trans (by simp [w])))
    g 0 a b _ ⟨by omega, pre⟩ (fun _ c => c.elim0) W fun _ => ⟨ψ ∘ r, ⟨ho.1.comp rc, fun y u => (u trivial).elim, fun u _ v _ => (congrArg ψ (map_mul r u v)).trans (ho.2.2 _ trivial _ trivial)⟩,
      fun e => n0 (funext (rs.forall.2 (congrFun e))), (MarkedSurfaceGroups.sl_up ct ev).mono (by rintro _ ⟨z, w, rfl⟩ _ u; exact (congrArg ψ (kk z u)).trans (w trivial _))⟩
  · simpa [MarkedSurfaceGroups.MarkInertiaGroups, comp_def] using c
  obtain ⟨⟨G, _, _, _, _, q, z, uq, mx, e⟩, -, U, hU⟩ := (h ⊤ _ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩).2 ⟨0, 1, rfl⟩
  obtain ⟨y, rfl⟩ := uq.2.1 z
  have cm : ∀ y, (Cyc (q y)).comap q = (Cyc (r y)).comap (r.comp (Subgroup.subtype ⊤)) := fun y => by
    rw [← map_procyclic_closure uq.1, show Cyc (r y) = _ from (map_procyclic_closure up.1 y).symm, Subgroup.comap_map_eq, Subgroup.comap_map_eq, show q.ker = (r.comp (Subgroup.subtype ⊤)).ker from Subgroup.ext fun u => (uq.2.2 u).trans (up.2.2 u).symm]
  have le : ∀ y y', Cyc (q y) ≤ Cyc (q y') ↔ Cyc (r y) ≤ Cyc (r y') := fun y y' => by rw [← Subgroup.comap_le_comap_of_surjective uq.2.1, cm, cm, Subgroup.comap_le_comap_of_surjective up.2.1]
  have n1 : r y ≠ 1 := fun w => mx.1 ((uq.2.2 y).2 ((up.2.2 y).1 w))
  refine (nf (r y) ⟨n1, up.2.1.forall.2 fun y' w => (le _ _).1 (mx.2 _ ((le _ _).2 w))⟩ (by simpa [MotivicMarkedExtensions.CuspGroups₄] using n1) ⟨⟨(U.toSubgroup.comap R.toSubgroup.subtype).map t, MarkedSurfaceGroups.isOpenMap_of_continuous_surjective ct st _ (U.isOpen.preimage continuous_subtype_val)⟩, ?_⟩).elim
  rintro _ ⟨z, u, rfl⟩ -
  obtain ⟨w, -, s⟩ := hU z u trivial
  rw [e, cm] at s
  obtain ⟨_, ⟨v, s1, rfl⟩, s2⟩ := s.ge ⟨y, ⟨y, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _), rfl⟩, rfl⟩
  refine ⟨r w, (map_procyclic_closure (t := (MulAut.conj (r w)).toMonoidHom) (show Continuous fun u => r w * u * (r w)⁻¹ by fun_prop) _).le ⟨_, s1, ?_⟩⟩
  rw [← kk, ← show w * v * w⁻¹ = k z y from s2]; simp
theorem layer_action_of_root_lemmas (na : LayerActionLemma4) (te : LayerRootLemma1) (ep : LayerRootLemma2) (ch : SecondHomologyCyclotomicVariant) (t3 : T3) (wh : LayerRootLemma3) (lo : LocalExtensionStatement) : LA := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π p2 x g ⟨g2, a, b, pre⟩ tq mt ι
  obtain ⟨R, k, _, _, _, j', φ, x', hj, aφ, t, cy'⟩ := exists_open_part_cyclotomic x te ep wh ch p2 g2 pre tq
  obtain ⟨kk, hk, -⟩ := k_act x'
  let k' := kk.comp ((MonoidHom.fst _ _).comp (pairsOverEmbedding φ ι).subtype)
  obtain ⟨Ω, _, _, _, M, h, gn, mc, S, hS⟩ := lo p g k κ P R j' φ a b p2 x' g2 pre ι _ k' rfl (fun z => hk _) (layer_action_aux_of_trace_coefficient na te ep t3 wh p g k κ P R j' φ a b p2 x' g2 pre cy'.2 t (T1.K.M.isMotivicExtension_open_part hj aφ x mt) ι _ k' rfl fun z => hk _)
  exact ⟨Ω, _, _, ‹_›, M, h, gn, mc, S, fun γ f1 f2 => (hS γ f1 f2).elim fun e ⟨⟨gg, q1, q2⟩, xr⟩ => ⟨e.1, ⟨gg, q1, fun y => (congrArg ι (aφ e y)).symm.trans (q2 y)⟩, fun u => (xr u).imp fun v o => ⟨o.1, by simpa [hj] using congrArg Subtype.val o.2⟩⟩⟩
theorem monodromy_final_of_lemmas (c1 : C1) (la : LA) (ab : LayerActionAuxiliaryStatement) (te : LayerRootLemma1) (ep : LayerRootLemma2) (ul : NoMonodromyStatement) (ui : InertiaActionStatement) (g0 : G0) (nc : K.NecessityAuxiliaryStatement) : MonodromyFinalStatementVariant := by
  intro K κ P E _ _ _ _ _ _ _ _ _ _ j π x nf g a b g2 pre
  refine ⟨fun ⟨l, _, gm⟩ => (Nat.infinite_setOfPred_prime.sdiff (Set.finite_singleton 2)).mono fun p o => ?_, fun s => c1 K κ P E j π x g ?_⟩
  · have : Fact p.Prime := ⟨o.1⟩
    have := IsAlgClosure.isAlgClosed K (K := κ)
    have lm := nc p g K κ P E j π a b o.2 x g2 pre l gm
    refine ⟨‹_›, ab p K κ P E j π o.2 x (.inl ⟨g, g2, a, b, pre⟩) (T1.K.M.layerCohomologyFromCurves_of_motivic x lm), fun O ψ Γ H η q _ h1 h2 => lm_main x.1 x.2.1 x.2.2.2.2 (by simp) lm O ψ Γ H η q h1 fun f => (h2 f).trans (and_congr_left' ?_)⟩
    exact ⟨fun w => ⟨w.1, w.2.1, fun y v => by rw [show y = 1 by simpa using v]; exact lq_one w⟩, fun w => ⟨w.1, w.2.1, nofun⟩⟩
  replace ul (l : ℕ) [Fact l.Prime] (n : l ≠ 2) (m : LayerTraceIsCurveCoefficient l j π) := have as {R} (h : ForAllLayerActionSettingsVariant R) := h l K κ P E j π n x (.inl ⟨g, g2, a, b, pre⟩); ul l K κ P E j π n x (.inl ⟨g, g2, a, b, pre⟩) (as ep (as te m)).1 (as ep (as te m)).2
  classical
  have := IsAlgClosure.isAlgClosed K (K := κ)
  obtain ⟨l, ⟨_, m, -⟩, b1⟩ := s.exists_gt (g + 1)
  obtain ⟨l', ⟨_, m', -⟩, b2⟩ := s.exists_gt (l * (g + 1))
  obtain ⟨c, u⟩ := ul l (by omega) m ⊤
  choose c' u' using ul l' (by nlinarith) m'
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 ((c.eventually_all.2 fun z _ => eventually_norm_le_one_of_isAlgebraic (isAlgebraic_int_of_algebraic_closure K z)).and (((k_fin pre l).eventually_all.2 fun O _ => (c' O).eventually_all.2 fun z _ => eventually_norm_le_one_of_isAlgebraic (isAlgebraic_int_of_algebraic_closure K z)).and (Filter.eventually_gt_atTop (l + l'))))
  refine (s.sdiff (Set.finite_lt_nat B)).mono ?_
  rintro p ⟨⟨hp, lm, mt⟩, o⟩
  obtain ⟨i1, i2, i3⟩ := hB p (not_lt.1 o)
  have p2 : p ≠ 2 := by omega
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  let ι := (IsAlgClosed.lift : κ →ₐ[ℚ] Qb p).toRingHom
  obtain ⟨Ω, _, _, _, M, h, gn, mc, loc⟩ := la p K κ P E j π p2 x g ⟨g2, a, b, pre⟩ lm mt ι
  have ui := ui p g Ω P M h p2 gn mc K κ E ι j π x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 loc
  exact ⟨hp, Ω, _, _, ‹_›, M, h, ι, gn, mc, loc, g0 p g Ω P M h p2 gn mc l l' (by omega) (by omega) b1 b2 (ui l ⊤ c M u (fun z w => i1 z w hp ι) ⟨le_rfl, fun s => iff_of_true trivial fun z o => s.1.commutes ⟨z, o⟩⟩)
    fun O L w y => ui l' O _ L (u' O) (fun z v => i2 O w z v hp ι) y, mt⟩
end ProPGrothendieck.MonodromyTensorLemmas.E.B
