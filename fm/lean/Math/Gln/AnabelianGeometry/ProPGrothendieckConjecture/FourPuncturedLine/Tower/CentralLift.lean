import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.ComparisonOfLifts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Hall

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
theorem a1_grp {p n : ℕ} [Fact p.Prime] {Q E G : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (S : CuspidalExtension.ProPSurfaceGroup p 0 n Q) (j : Q →* E) (κ : E →* MulAut Q) (π : E →* G) (jc : Continuous j) (ji : Function.Injective j)
    (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹) (πc : Continuous π) (πs : Function.Surjective π) (N : Subgroup G)
    (hN : ∀ e, π e ∈ N → ∀ i, ∃ w, κ e (S.c i (ofAdd 1)) = w * S.c i (ofAdd 1) * w⁻¹) (x : N)
    (hx : ∀ U : Subgroup N, U.Normal → IsOpen (U : Set N) → (∃ e, U.index = p ^ e) → (∀ e (s : N), π e = s → κ e = 1 → s ∈ U) → x ∈ U) : ∃ e, π e = x ∧ κ e = 1 := by
  have ind := (jc.isClosedEmbedding ji).isInducing
  have c1 : ∀ e, Continuous (κ e) := fun e => ind.continuous_iff.2 (((continuous_const.mul jc).mul continuous_const).congr fun q => (hκ e q).symm)
  have c2 : ∀ q, Continuous (κ · q) := fun q => ind.continuous_iff.2 (((continuous_id.mul continuous_const).mul continuous_inv).congr fun e => (hκ e q).symm)
  have dn : Dense (Subgroup.closure (Set.range fun i => S.c i (ofAdd 1)) : Set Q) := by simpa [Set.range_eq_empty] using S.dense
  obtain ⟨C, a1, a2, a3⟩ := TowerLevels₃.exists_antitone_characteristic_openNormal_basis (Q := Q) ⟨Finset.univ.image fun i => S.c i (ofAdd 1), by
    first
    | exact SetLike.coe_injective (by simpa using dn.closure_eq)
    | exact SetLike.coe_injective (by simpa using dn.closure_eq.symm)⟩
  let Z : ℕ → Set E := fun m => {e | ∀ q, (κ e q)⁻¹ * q ∈ C m}
  have zc : ∀ m, IsClosed (Z m) := fun m => by
    simp only [Z, Set.ofPred_forall]
    exact isClosed_iInter fun q => (C m).isClosed.preimage ((c2 q).inv.mul continuous_const)
  have ne : ∀ m, (π ⁻¹' {x.1} ∩ Z m).Nonempty := fun m => by
    have := finite_quotient_openNormalSubgroup (C m)
    have := (C m).isNormal'
    have mp : ∀ e, (C m).toSubgroup.map (κ e).toMonoidHom = (C m).toSubgroup := fun e => le_antisymm (by rintro _ ⟨q, a, rfl⟩; exact a2 m _ (c1 e) q a)
      fun q a => ⟨_, a2 m _ (c1 e⁻¹) q a, show κ e (κ e⁻¹ q) = q by simp⟩
    let α : E →* MulAut (Q ⧸ (C m).toSubgroup) := MonoidHom.mk' (fun e => QuotientGroup.congr _ _ (κ e) (mp e)) fun a b => MulEquiv.ext fun q => by
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
      exact congrArg QuotientGroup.mk (show κ (a * b) q = κ a (κ b q) by rw [map_mul]; rfl)
    have k : (α.ker : Set E) = Z m := Set.ext fun e => ⟨fun h q => QuotientGroup.eq.1 (MulEquiv.congr_fun h (q : Q ⧸ (C m).toSubgroup)), fun h => MulEquiv.ext fun q => by
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
      exact QuotientGroup.eq.2 (h q)⟩
    have nm : (α.ker.map π).Normal := Subgroup.Normal.map inferInstance π πs
    have : (α.ker.map π).FiniteIndex := ⟨fun z => Subgroup.FiniteIndex.index_ne_zero (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_map_dvd α.ker πs))⟩
    obtain ⟨e, h, r⟩ := hx ((α.ker.map π).subgroupOf N) inferInstance (Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (IsClosed.preimage continuous_subtype_val (((k ▸ zc m : IsClosed (α.ker : Set E)).isCompact.image πc).isClosed))) (IsPGroup.iff_card.1 fun g => by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
        obtain ⟨e, he⟩ := πs g
        obtain ⟨a, ha⟩ := MarkedExtensions₂.hall_exists_pow_prime_pow_eq_one_of_isPGroup (isPGroup_quotient_of_Pp S.pro (C m)) (α e) fun t q => by
          obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
          obtain ⟨l, -, hl⟩ := S.univ (Multiplicative (ZMod p)) (IsPGroup.of_card (n := 1) (by simp)) Fin.elim0 Fin.elim0 (fun i => t (S.c i (ofAdd 1) : Q)) (by
            simpa [CuspidalExtension.rel, map_list_prod, List.map_ofFn, Function.comp_def] using congrArg (t.comp (QuotientGroup.mk' _)) S.one)
          have lc := (isLocallyConstant_quotient_mk_openNormalSubgroup (C m)).comp t
          exact DFunLike.congr_fun ((hl ((t.comp (QuotientGroup.mk' _)).comp (κ e).toMonoidHom) ⟨lc.comp_continuous (c1 e), (·.elim0), (·.elim0), fun i => by
            obtain ⟨w, hw⟩ := hN e (he ▸ g.2) i
            simp [hw]⟩).trans (hl (t.comp (QuotientGroup.mk' _)) ⟨lc, (·.elim0), (·.elim0), fun _ => rfl⟩).symm) q
        exact ⟨a, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ⟨e ^ p ^ a, (map_pow α _ _).trans ha, by rw [map_pow, he]; rfl⟩⟩)
      fun e s r h => ⟨e, k.ge fun q => by simp [h], r⟩
    exact ⟨e, r, k.le h⟩
  have cl := fun m => (isClosed_singleton.preimage πc : IsClosed (π ⁻¹' {x.1})).inter (zc m)
  obtain ⟨e, he⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun m => π ⁻¹' {x.1} ∩ Z m) (fun m e h => ⟨h.1, fun q => a1 m.le_succ (h.2 q)⟩) ne (cl 0).isCompact cl
  rw [Set.mem_iInter] at he
  refine ⟨e, (he 0).1, MulEquiv.ext fun q => by_contra fun h => ?_⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (κ e q)⁻¹ * q)) fun z => h (inv_mul_eq_one.1 (Eq.symm z))
  obtain ⟨m, hm⟩ := a3 U.toOpenSubgroup
  exact hU (hm ((he m).2 q)) rfl
theorem a1_one {F : Type} [Field F] (V : ValuationSubring F) (x : F) : V.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ V ∧ x⁻¹ ∈ V := by
  rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, map_inv₀]
  exact ⟨fun h => ⟨fun z => by simp [z] at h, by simp [h]⟩, fun h => le_antisymm h.2.1 ((inv_le_one₀ ((Valuation.pos_iff _).2 h.1)).1 h.2.2)⟩
theorem a1_keep {F : Type} [Field F] (V : ValuationSubring F) (s : F ≃+* F) (h : ∀ a ∈ V, V.valuation (s a - a) < 1) (a : F) : s a ∈ V ↔ a ∈ V := by
  refine ⟨fun m => by_contra fun n => ?_, fun m => by simpa using V.add_mem _ _ ((V.valuation_le_one_iff _).1 (h a m).le) m⟩
  have a0 : a ≠ 0 := fun z => n (z ▸ V.zero_mem)
  have l : V.valuation a⁻¹ < 1 := by
    rw [map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 a0)]
    exact not_le.1 (mt (V.valuation_le_one_iff _).1 n)
  have := V.valuation.map_add_lt (h _ ((V.valuation_le_one_iff _).1 l.le)) l
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ ((Valuation.pos_iff _).2 (by simpa using a0))] at this
  exact this.not_ge ((V.valuation_le_one_iff _).2 m)
theorem a1_of (lf : LF) (cz : InertiaLiftsToCentraliser) : A1 := by
  intro p _ Ω Q _ _ _ _ _ _ S T t u P hp hk ln ht al
  refine ⟨normal_map_Nu _ _ _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have fx : ∀ s : Ω ≃ₐ[ℚ⟮t⟯] Ω, s.toRingEquiv t = t := fun s => s.commutes (AdjoinSimple.gen ℚ t)
  have l := fun s => (lf p Ω Q S T t u P hp hk ln).1 _ (fx s)
  obtain ⟨E, _, _, _, _, _, j, κ, π, jc, ji, hκ, πc, πk, πs, ov⟩ := MarkedSurfaceGroups.exists_group_extension_of_model T ℚ⟮t⟯ {u} (by simpa using ln.2.2.2.1) fun s => (l s).1.imp fun _ h => h.imp fun _ h => h.1
  refine Exists.elim (a1_grp S j κ π jc ji hκ πc πs (Ge ℚ⟮t⟯) (fun e m i => by
    obtain ⟨τ, o⟩ := ov e
    obtain ⟨w, hw, -⟩ := (l (π e)).2 τ _ i o
    rw [(MarkedSurfaceGroups.cyclotomicCharacter_eq_one_iff _).2 fun k z h => (mem_Ge_iff_fixes_algebraic _ _).1 m z (IsAlgebraic.of_pow (pow_pos (Fact.out : p.Prime).pos k) (h ▸ isAlgebraic_one))] at hw
    exact ⟨w, hw⟩) x fun U u1 u2 u3 u4 => Subgroup.mem_sInf.1 hx U ⟨u1, u2, u3, fun V pl hV s hs => ?_⟩) fun e ⟨r, h⟩ => ?_
  swap
  · obtain ⟨τ, o⟩ := ov e
    rw [r, h] at o
    exact ⟨τ, o⟩
  have v : V.valuation (t * (1 - t)) = 1 := by
    obtain ⟨a, b, c⟩ := (a1_one _ _).1 (not_not.1 hV)
    exact (a1_one _ _).2 ⟨fun z => a (Subtype.ext z), b, c⟩
  obtain ⟨τ, o⟩ := cz p Ω Q S T t u P hp hk ln V s.1.toRingEquiv ⟨by
    rw [mul_assoc, map_mul, v, mul_one]
    exact (a1_one _ _).2 ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero, pl.2 _ (isAlgebraic_natCast p), pl.2 _ (isAlgebraic_natCast p).inv⟩, by_contra fun n => by
      have g := not_le.1 (mt (V.valuation_le_one_iff _).1 n)
      rw [map_mul, V.valuation.map_sub_eq_of_lt_right (by rwa [map_one])] at v
      exact (one_lt_mul'' g g).ne' v⟩ (fx _) (a1_keep V _ hs) hs
  obtain ⟨e, r⟩ := πs s
  obtain ⟨τ', o'⟩ := ov e
  obtain ⟨d, -, hd⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ (τ⁻¹ * τ') fun z hz => by
    rw [← tower_mem_fixedField_iff, ← ln.2.2.2.1] at hz
    refine τ.symm_apply_eq.2 (show τ' z = τ z from ?_)
    induction hz using adjoin_induction with
    | mem y k => rw [o.2.2 y (by simpa using k), o'.2.2 y (by simpa using k)]
    | algebraMap y => rw [o.1, o'.1, r]; rfl
    | add _ _ _ _ a b => rw [map_add, map_add, a, b]
    | inv _ _ a => rw [map_inv₀, map_inv₀, a]
    | mul _ _ _ _ a b => rw [map_mul, map_mul, a, b]
  have w : ∀ z, τ' z = T.af d (τ z) := fun z => by
    refine Eq.trans ?_ (o.2.1 d z)
    rw [hd]; exact (τ.apply_symm_apply _).symm
  refine u4 ((j d)⁻¹ * e) s (by rw [map_mul, map_inv, show π (j d) = 1 from πk.ge ⟨d, rfl⟩, inv_one, one_mul, r]) ?_
  rw [map_mul, map_inv, inv_mul_eq_one]
  refine MulEquiv.ext fun q => (ji (by rw [hκ, map_mul, map_mul, map_inv]) : _ = d * q * d⁻¹).trans (mul_inv_eq_of_eq_mul (T.inj (RingEquiv.ext fun z => ?_)))
  obtain ⟨z, rfl⟩ := τ.surjective z
  rw [map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply, ← w, ← o'.2.1, w, o.2.1]
  rfl
end ProPGrothendieck.FourPuncturedLine.G
