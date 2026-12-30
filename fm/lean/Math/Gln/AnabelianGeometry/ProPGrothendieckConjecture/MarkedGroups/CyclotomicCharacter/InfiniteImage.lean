import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ZariskiDenseImageDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Embedding
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable {p : ℕ} [hp : Fact p.Prime]

theorem false_of_subPadic_of_forall_isPrimitiveRoot {F : Type} [Field F] [CharZero F] (h : IsSubPadic p F) (a : ∀ m, ∃ z : F, IsPrimitiveRoot z (p ^ m)) : False := by
  let K := algebraicClosure ℚ F
  have s : IsSubPadic p K := by
    obtain ⟨L, _, _, fg, ⟨f⟩⟩ := h
    exact ⟨L, _, _, fg, ⟨f.comp (algebraMap K F)⟩⟩
  have : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ F
  have c : Countable K := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ K).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨ι, hι⟩ := (emb p (AlgebraicClosure K) K s).2 c
  set M := adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K (AlgebraicClosure K) c))
  obtain ⟨z, hz⟩ := a (Module.finrank ℚ_[p] M + 1)
  have p0 := pow_pos hp.out.pos (Module.finrank ℚ_[p] M + 1)
  let y : K := ⟨z, mem_algebraicClosure_iff'.2 ((hz.isIntegral p0).tower_top)⟩
  have hy : IsPrimitiveRoot y (p ^ (Module.finrank ℚ_[p] M + 1)) := IsPrimitiveRoot.of_map_of_injective (f := algebraMap K F) hz (algebraMap K F).injective
  let w : M := ⟨_, subset_adjoin _ _ ⟨y, rfl⟩⟩
  have e := SenTheoryCharts.minpoly_padic_primitiveRoot_eq_cyclotomic (Nat.le_add_left 1 _) (hy.map_of_injective (f := ι.comp (algebraMap K (AlgebraicClosure K))) (RingHom.injective _))
  have l := minpoly.natDegree_le (A := ℚ_[p]) w
  rw [← minpoly.algebraMap_eq (algebraMap M (L0.Qb p)).injective w] at l
  replace l := (congrArg Polynomial.natDegree e).ge.trans l
  rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out] at l
  have := Nat.lt_pow_self (n := Module.finrank ℚ_[p] M) hp.out.one_lt
  have := Nat.le_mul_of_pos_right (p ^ Module.finrank ℚ_[p] M) (Nat.sub_pos_of_lt hp.out.one_lt)
  omega

theorem cyclotomicCharacter_eq_one_iff {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : Ω ≃+* Ω) : cyclotomicCharacter Ω p s = 1 ↔ ∀ m (z : Ω), z ^ p ^ m = 1 → s z = z := by
  refine ⟨fun h m z e => ?_, fun h => Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_)⟩
  · rw [cyclotomicCharacter.spec p s z e, h, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ e, pow_one]
  · obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ m)
    have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    refine ZMod.val_injective _ (hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
    rw [← cyclotomicCharacter.spec p s z hz.pow_eq_one, Units.val_one, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hz.pow_eq_one, pow_one, h m z hz.pow_eq_one]

theorem infinite_range_cyclotomicCharacter_of_subPadic {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [CharZero Ω] [IsGalois F Ω] (h : IsSubPadic p F) :
    (Set.range fun s : Ω ≃ₐ[F] Ω => cyclotomicCharacter Ω p s.toRingEquiv).Infinite := fun f => by
  let χ := (cyclotomicCharacter Ω p).comp (MulSemiringAction.toRingAut (Ω ≃ₐ[F] Ω) Ω)
  have : Finite χ.range := f.to_subtype
  let L := fixedField χ.ker
  have : L.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_le (H := χ.ker) fun s m z => z.2 ⟨s, m⟩
  have : FiniteDimensional F L := .of_finrank_pos (by
    rw [finrank_eq_fixingSubgroup_index]; exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
  have : CharZero L := (algebraMap L Ω).charZero
  refine false_of_subPadic_of_forall_isPrimitiveRoot (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p F L h (fg_top_iff.2 inferInstance)) fun m => ?_
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ m)
  exact ⟨⟨z, fun s => (cyclotomicCharacter_eq_one_iff _).1 s.2 m z hz.pow_eq_one⟩, .of_map_of_injective (f := algebraMap L Ω) hz (algebraMap L Ω).injective⟩
omit hp

theorem positiveGenusSubPadicCriterion_of (ud : DenseImpliesOpenScalarSplits) (xt : AllTypesOverSubPadicField) : PositiveGenusSubPadicCriterion := by
  rintro p _ K _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hA hR hj hi hπ ho hk hu g n a b x G hs hpro - hG g1 hx ⟨dn, d2⟩
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := hK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have := isGalois_of_isAlgClosed_of_charZero F
  have : j.range.Normal := hk ▸ inferInstance
  obtain ⟨κ, ck, hκ⟩ := SurfaceGroupOuterActions.C.exists_continuous_conj_action_on_normal hj hi
  have hF : IsSubPadic p F := OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K _ hK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, hA.symm⟩))
  have pp : ProP p Q := fun N h _ => hpro ⟨N, h⟩
  choose w u cu u1 _ using fun c => MarkedGraphOfGroups.exists_padicPower pp (x c) 1
  have hx' : ∀ c e, ∃ q, e * j (x c) * e⁻¹ = j (q * u c (.ofAdd (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹) := fun c e => by
    obtain ⟨q, w, h, k⟩ := hx e c
    exact ⟨q, k.trans (by rw [MarkedGraphOfGroups.padicPower_unique h ⟨u c, cu c, u1 c, rfl⟩])⟩
  obtain ⟨Y, i, i', ρ, τ, o, hd, h1⟩ := doubleExists_holds p Q g n a b x hp pp hs
  let M : MarkedGroupWithDouble p :=
    { Q := Q, g := g, n := n, a := a, b := b, x := x, u := u, Y := Y, i := i, i' := i', r := ρ, t := τ, o := o, pro := pp, mk' := hs
      lop := fun c => ⟨cu c, u1 c⟩, dbl := hd, one := h1 }
  have nm : (Ge F).Normal := ⟨fun k a g => (_root_.mem_fixingSubgroup_iff _).2 fun x (b : IsAlgebraic K x) => by
    have : k (g.symm x) = g.symm x := (_root_.mem_fixingSubgroup_iff _).1 a _ (b.algHom (g.symm.restrictScalars K).toAlgHom)
    change g (k (g.symm x)) = x
    rw [this, g.apply_symm_apply]⟩
  have cl : IsClosed (Ge F : Set (Ω ≃ₐ[F] Ω)) := by
    rw [show (Ge F : Set (Ω ≃ₐ[F] Ω)) = ⋂ z ∈ {z : Ω | IsAlgebraic K z}, MulAction.stabilizer (Ω ≃ₐ[F] Ω) z from Set.ext fun s => by
      simp [Ge, _root_.mem_fixingSubgroup_iff]]
    exact isClosed_biInter fun z _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := F) z)
  have on : ∀ e ∈ (Ge F).comap π, cyclotomicCharacter Ω p (π e).toRingEquiv = 1 := fun e m => (cyclotomicCharacter_eq_one_iff _).2 fun k z h =>
    (_root_.mem_fixingSubgroup_iff _).1 m z (IsAlgebraic.of_pow (pow_pos (Fact.out : p.Prime).pos k) (h ▸ isAlgebraic_one))
  have eG : G = (fun e => (κ e : Q → Q)) '' (Ge F).comap π := hG.trans (Set.ext fun k => exists_congr fun e => and_congr Iff.rfl
    ⟨fun h => funext fun v => hi ((hκ e v).trans (h v).symm), fun h v => (congrArg j (congrFun h v)).symm.trans (hκ e v)⟩)
  have eG' : {k ∈ G | IsConj (x 0) (k (x 0))} = G := Set.sep_eq_self_iff_mem_true.2 (by
    rw [eG]
    rintro _ ⟨e, m, rfl⟩
    obtain ⟨q, h⟩ := hx' 0 e
    rw [on e m, Units.val_one, u1, ← hκ] at h
    exact isConj_iff.2 ⟨q, (hi h).symm⟩)
  obtain ⟨v1, v2⟩ := ud p M E κ (fun e => cyclotomicCharacter Ω p (π e).toRingEquiv) ((Ge F).comap π) ck (fun e => by
    choose q hq using fun c => hx' c e
    exact ⟨q, ck.comp (.prodMk_right e), fun c => hi ((hκ _ _).trans (hq c))⟩) (cl.preimage hπ) on
  rw [eG', eG] at dn
  have ob := v1.1 dn
  have d1 := (v2 (nm.comap π) (ho.range_comp (fun s : Ω ≃ₐ[F] Ω => cyclotomicCharacter Ω p s.toRingEquiv) ▸ infinite_range_cyclotomicCharacter_of_subPadic hF) ob).1 (eG ▸ d2)
  refine xt p K hp hK Ω Q E F A R g n a b x j π u hA hR hs hpro hj hi hπ ho hk hu (fun c => ⟨cu c, u1 c, hx' c⟩) ?_
  rw [← hG, eG]
  exact .inr ⟨g1, ob, d1⟩
end ProPGrothendieck.MarkedSurfaceGroups
