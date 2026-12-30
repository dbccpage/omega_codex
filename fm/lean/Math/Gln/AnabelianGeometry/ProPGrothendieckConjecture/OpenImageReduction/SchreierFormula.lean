import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.LevelProPQuotients
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open AbsoluteGrothendieck Subgroup ProPGrothendieck.ProSigmaFreeGroups
variable {P : Set ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
theorem finiteIndex_normalCore_primes_mem (hP : ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) {V : Subgroup Q} (hV : IsOpen (V : Set Q)) :
    V.FiniteIndex ∧ ∀ q, q.Prime → q ∣ V.normalCore.index → q ∈ P :=
  have := quotient_finite_of_isOpen _ hV
  have : V.FiniteIndex := finiteIndex_of_finite_quotient
  ⟨this, hP ⟨⟨_, isOpen_of_isClosed_of_finiteIndex _ (normalCore_isClosed _ (isClosed_of_isOpen _ hV))⟩, inferInstance⟩⟩
theorem existsUnique_extension_from_freeGroup_comap [TotallyDisconnectedSpace Q] {r : ℕ} {a : Fin r → Q} (h : FeP P a)
    (hP : ∀ U : OpenNormalSubgroup Q, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P) {V : Subgroup Q} (hV : IsOpen (V : Set Q))
    (G : Type) [Group G] [Finite G] (hG : ∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) (τ : V.comap (FreeGroup.lift a) →* G) :
    ∃! t : V →* G, IsLocallyConstant t ∧ t.comp ((FreeGroup.lift a).subgroupComap V) = τ := by
  let φ := FreeGroup.lift a
  have dn : ∀ (X : Type) (f : V → X), IsLocallyConstant f → ∀ v, ∃ x, f (φ.subgroupComap V x) = f v := fun X f hf v => by
    obtain ⟨_, ⟨w, hw, rfl⟩, x, hx⟩ := mem_closure_iff.1 (mem_of_isClosed_of_free_generators_mem h hP _ φ.range.isClosed_topologicalClosure
      (fun i => le_topologicalClosure _ ⟨.of i, FreeGroup.lift_apply_of⟩) v) _ (hV.isOpenMap_subtype_val _ (hf.isOpen_fiber (f v))) ⟨v, rfl, rfl⟩
    exact ⟨⟨x, (hx ▸ w.2 : φ x ∈ V)⟩, (congrArg f (Subtype.ext hx)).trans hw⟩
  obtain ⟨_, hc⟩ := finiteIndex_normalCore_primes_mem hP hV
  let D := V.comap φ
  have : D.FiniteIndex := ⟨by rw [index_comap]; exact FiniteIndex.index_ne_zero⟩
  have : (τ.ker.map D.subtype).FiniteIndex := ⟨by rw [index_map_subtype]; exact mul_ne_zero FiniteIndex.index_ne_zero FiniteIndex.index_ne_zero⟩
  let C := (τ.ker.map D.subtype).normalCore
  obtain ⟨T, ⟨T1, T2⟩, -⟩ := h (_ ⧸ C) (fun q hq hd => by
    have := Fact.mk hq
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hd
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    have : q ∣ V.normalCore.index * Nat.card G := by
      rw [← hx, orderOf_dvd_iff_pow_eq_one, ← map_pow]
      refine (QuotientGroup.eq_one_iff _).2 fun s => ⟨⟨(s * x * s⁻¹) ^ V.normalCore.index, V.normalCore_le (by
        rw [map_pow]; exact V.normalCore.pow_index_mem _)⟩ ^ Nat.card G, (map_pow ..).trans pow_card_eq_one', ?_⟩
      rw [map_pow, subtype_apply, ← pow_mul, conj_pow]
    exact (hq.dvd_mul.1 this).elim (hc q hq) (hG q hq)) fun i => QuotientGroup.mk' C (.of i)
  have T3 : T.comp φ = QuotientGroup.mk' C := FreeGroup.ext_hom _ _ fun i => (congrArg T FreeGroup.lift_apply_of).trans (congrFun T2 i)
  let S := T.comp V.subtype
  have S1 : IsLocallyConstant S := T1.comp_continuous continuous_subtype_val
  let κ := S.rangeRestrict.comp (φ.subgroupComap V)
  have ks : Function.Surjective κ := fun ⟨_, v, e⟩ => (dn _ S S1 v).imp fun _ k => Subtype.ext (k.trans e)
  have kk : κ.ker ≤ τ.ker := fun x m => by
    obtain ⟨y, k, e⟩ := normalCore_le _ ((QuotientGroup.eq_one_iff (N := C) x.1).1 ((DFunLike.congr_fun T3 x.1).symm.trans (congrArg Subtype.val m)))
    exact Subtype.ext e ▸ k
  refine existsUnique_of_exists_of_unique ⟨(κ.liftOfSurjective ks ⟨τ, kk⟩).comp S.rangeRestrict,
    (IsLocallyConstant.desc S.rangeRestrict Subtype.val S1 Subtype.val_injective).comp (κ.liftOfSurjective ks ⟨τ, kk⟩), κ.liftOfRightInverse_comp _ (Function.rightInverse_surjInv ks) ⟨τ, kk⟩⟩ fun t u ⟨t1, t2⟩ ⟨u1, u2⟩ => ?_
  ext v
  obtain ⟨x, e⟩ := dn _ _ (t1.prodMk u1) v
  exact (congrArg Prod.fst e).symm.trans ((DFunLike.congr_fun (t2.trans u2.symm) x).trans (congrArg Prod.snd e))

theorem sf : ProSigmaFreeSchreier := by
  intro p _ P Q _ _ _ _ _ _ ⟨hp2, hp, hP⟩ V hV
  refine ⟨⟨hp2, hp, fun U q hq hd => (finiteIndex_normalCore_primes_mem hP (V := U.toSubgroup.map V.subtype) (hV.isOpenMap_subtype_val _ U.isOpen)).2 q hq
    ((hd.trans (by rw [index_map_subtype]; exact dvd_mul_right ..)).trans (index_dvd_of_le (normalCore_le _)))⟩, fun r a ⟨hr, hS⟩ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨_, E, _, _, _, _, _, _, π, α, β, x, -, hπ, -, h0, -⟩ := CurveGroupType.existsGraphMovingExtension_holds p hp2 0 (m + 2) (by omega) (by omega)
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (show IsClosed {x | π x = 1} from isClosed_eq hπ continuous_const).isCompact
  have H := ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr _ 0 (m + 2) α β x (by omega) h0
  rw [show 2 * 0 + (m + 2) - 1 = m + 1 by omega] at H
  obtain ⟨e, he⟩ := H
  obtain ⟨c, rc, rs, ca, -⟩ := exists_map_from_free_profinite_group (freeProP_univ_of_freeAll he) hS hP
  have hU : IsOpen (V.comap c : Set π.ker) := hV.preimage rc
  obtain ⟨F, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p _ _ hU).1
  have H := (ProfiniteSurfaceGroupLocal.rankStatement_holds p _ m e _ F _ he hU hq).2
  have X := existsUnique_extension_from_freeGroup_comap (freeProP_univ_of_freeAll he) (fun _ _ _ _ => trivial) hU (Multiplicative (ZMod p)) fun _ _ _ => trivial
  rw [V.index_comap_of_surjective rs, Nat.card_eq_of_bijective (fun χ => χ.1.comp ((FreeGroup.lift e).subgroupComap _))
    ((Function.bijective_iff_existsUnique _).2 fun τ => by
      obtain ⟨t, k, u⟩ := X τ
      exact ⟨⟨t, k.1⟩, k.2, fun y l => Subtype.ext (u _ ⟨y.2, l⟩)⟩), comap_comap,
    show c.comp (FreeGroup.lift e) = FreeGroup.lift a from FreeGroup.ext_hom _ _ fun i => by simp [← ca]] at H
  obtain ⟨ι, ⟨B⟩⟩ := IsFreeGroup.nonempty_basis (G := V.comap (FreeGroup.lift a))
  rw [← Nat.card_congr B.lift] at H
  have h1 := (Fact.out : p.Prime).one_lt
  have : Finite (ι → Multiplicative (ZMod p)) := Nat.finite_of_card_ne_zero (H ▸ pow_ne_zero _ (by omega))
  have : Finite ι := by
    classical
    exact .of_injective (fun i : ι => (Pi.mulSingle i (.ofAdd 1) : ι → Multiplicative (ZMod p))) fun i j k => by
      by_contra n
      simpa [n] using congrFun k i
  rw [Nat.card_fun, show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p] at H
  let B' := B.reindex (Finite.equivFinOfCardEq (Nat.pow_right_injective h1 H))
  refine ⟨fun i => (FreeGroup.lift a).subgroupComap V (B' i), Nat.succ_le_succ (Nat.mul_pos
    (Nat.pos_of_ne_zero (finiteIndex_normalCore_primes_mem hP hV).1.index_ne_zero) (by omega)), fun G _ _ hG γ => ?_⟩
  exact (existsUnique_congr fun t => and_congr_right' B'.lift.symm_apply_eq.symm).1 (existsUnique_extension_from_freeGroup_comap hS hP hV G hG (B'.lift γ))
end ProPGrothendieck.OpenImageReduction
