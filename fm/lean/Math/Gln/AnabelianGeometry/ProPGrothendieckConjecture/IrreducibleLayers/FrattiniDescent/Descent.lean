import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q}
theorem exists_injective_hom_zmod_prime_pow {H : Type} [Group H] (c : Nat.card H = p) {n : ℕ} (h : 1 ≤ n) : ∃ ι : H →* Multiplicative (ZMod (p ^ n)), Function.Injective ι := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨K, k⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative (ZMod (p ^ n))) p (n := 1) (by simpa using dvd_pow_self p (by omega))
  exact ⟨K.subtype.comp (mulEquivOfPrimeCardEq c (k.trans (pow_one p))).toMonoidHom, K.subtype_injective.comp (MulEquiv.injective _)⟩
theorem exists_frattini_sublayer {I : Type} [Finite I] (x : I → O) (cr : IsOpenCharacteristicSubgroup O) (dn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D) {n : ℕ} (h : 1 ≤ n) :
    ∃ O' : Subgroup Q, (∀ y, y ∈ O' ↔ y ∈ O ∧ ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0) ∧ IsOpenCharacteristicSubgroup O' ∧
      ∀ (H : Type) [Group H] (t : O →* H), Nat.card H = p → IsLocallyConstant t → ∀ y : O, y.1 ∈ O' → t y = 1 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let T : {f : Q → ZMod (p ^ n) // IsZeroExtendedHom O f} → O →* Multiplicative (ZMod (p ^ n)) := fun f => .mk' (fun x => ofAdd (f.1 x)) fun u v => congrArg ofAdd (f.2.2.2 _ u.2 _ v.2)
  have cT : ∀ f, Continuous (T f) := fun f => continuous_ofAdd.comp (f.2.1.comp continuous_subtype_val)
  have : Finite {f : Q → ZMod (p ^ n) // IsZeroExtendedHom O f} := .of_injective (fun f i => T f (x i)) fun f f' e => Subtype.ext (funext fun y => by
    by_cases m : y ∈ O
    · exact dn ((T f).eqLocus (T f')) (isClosed_eq (cT f) (cT f')) (congrFun e) ⟨y, m⟩
    · exact (f.2.2.1 y m).trans (f'.2.2.1 y m).symm)
  have mem : ∀ y, y ∈ (⨅ f, (T f).ker).map O.subtype ↔ y ∈ O ∧ ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0 := fun y =>
    ⟨by rintro ⟨y, m, rfl⟩; exact ⟨y.2, fun f a => Subgroup.mem_iInf.1 m ⟨f, a⟩⟩, fun a => ⟨⟨y, a.1⟩, Subgroup.mem_iInf.2 fun f => a.2 _ f.2, rfl⟩⟩
  refine ⟨_, mem, ⟨cr.1.isOpenMap_subtype_val _ ?_, fun κ hκ u hu => ?_⟩, fun H _ t c l y m => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun f => (isOpen_discrete {1}).preimage (cT f)
  · rw [mem] at hu ⊢
    refine ⟨cr.2 κ hκ u hu.1, fun f hf => ?_⟩
    obtain ⟨f', hf', e⟩ := exists_extension_of_additive_on_open cr.1 (fun x => f (κ x)) (hf.1.comp (hκ.comp continuous_subtype_val))
      fun x y => by rw [Subgroup.coe_mul, map_mul]; exact hf.2.2 _ (cr.2 κ hκ _ x.2) _ (cr.2 κ hκ _ y.2)
    exact (e ⟨u, hu.1⟩).symm.trans (hu.2 f' hf')
  · obtain ⟨ι, i⟩ := exists_injective_hom_zmod_prime_pow c h
    obtain ⟨f, hf, e⟩ := exists_extension_of_additive_on_open cr.1 (fun x => (ι (t x)).toAdd) (l.comp fun v => (ι v).toAdd).continuous fun x y => by simp
    exact i (((e y).symm.trans (((mem _).1 m).2 f hf) : ι (t y) = 1).trans (map_one ι).symm)
theorem exists_le_openSubgroup_of_frattini_descent [CompactSpace Q] [TotallyDisconnectedSpace Q] (pp : ProP p Q) (R : Subgroup Q → Prop) (st : ∀ O, R O → ∃ O' ≤ O, R O' ∧
    ∀ (H : Type) [Group H] (t : O →* H), Nat.card H = p → IsLocallyConstant t → ∀ y : O, y.1 ∈ O' → t y = 1) (r : R O) (U : OpenSubgroup Q) : ∃ O ≤ U.toSubgroup, R O := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have : DiscreteTopology (Q ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  obtain ⟨e, he⟩ := pp N.toSubgroup N.isOpen N.isNormal'
  let q := QuotientGroup.mk' N.toSubgroup
  obtain ⟨_, ⟨O, r, rfl⟩, mn⟩ := (wellFounded_lt (α := Subgroup (Q ⧸ N.toSubgroup))).has_min (Subgroup.map q '' {O | R O}) ⟨_, O, r, rfl⟩
  obtain ⟨O', le, r', k⟩ := st O r
  have eq : O'.map q = O.map q := (Subgroup.map_mono le).eq_of_not_lt (mn _ ⟨O', r', rfl⟩)
  obtain ⟨_ | d, hd⟩ := IsPGroup.iff_card.1 ((IsPGroup.of_card (G := Q ⧸ N.toSubgroup) he).to_subgroup (O.map q))
  · refine ⟨O, fun y m => hN ((QuotientGroup.eq_one_iff y).1 ?_), r⟩
    exact (Subgroup.card_eq_one.1 hd).le ⟨y, m, rfl⟩
  have hp : p.Prime := Fact.out
  obtain ⟨K, c⟩ := Sylow.exists_subgroup_card_pow_prime (G := O.map q) p (n := d) (hd ▸ pow_dvd_pow p d.le_succ)
  have i : K.index = p := mul_left_cancel₀ (pow_ne_zero d hp.ne_zero) (by rw [← pow_succ, ← hd, ← c, K.card_mul_index])
  have : K.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [i, hd, hp.pow_minFac d.succ_ne_zero])
  refine (hp.ne_one (i.symm.trans (Subgroup.index_eq_one.2 (eq_top_iff.2 fun z _ => ?_)))).elim
  obtain ⟨y, m, a⟩ := eq.ge z.2
  have := k _ ((QuotientGroup.mk' K).comp (q.subgroupMap O)) i (((IsLocallyConstant.iff_continuous (q.subgroupMap O)).2
    ((QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _)).comp _) ⟨y, le m⟩ m
  exact (Subtype.ext a : q.subgroupMap O ⟨y, le m⟩ = z) ▸ (QuotientGroup.eq_one_iff _).1 this
omit [IsTopologicalGroup Q] in
theorem exists_subgroup_fixing_additive_homs (G : Subgroup (MulAut Q)) (O : Subgroup Q) : ∃ M : Subgroup (MulAut Q), ∀ k, k ∈ M ↔ k ∈ G ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l :=
  ⟨⟨⟨⟨{k | k ∈ G ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l}, fun {_ v} a b => ⟨mul_mem a.1 b.1, fun l o => (congrArg (· ∘ v) (a.2 l o)).trans (b.2 l o)⟩⟩, one_mem _, fun _ _ => rfl⟩,
    fun {u} a => ⟨inv_mem a.1, fun l o => funext fun y => by simpa using (congrFun (a.2 l o) (u⁻¹ y)).symm⟩⟩, fun _ => .rfl⟩
end
theorem cofinalIrreducibilityCriterion_of_steps (gn : TorsionPointsOffHypersurfaceGenerate) (y1 : Y1) (y2 : Y2) (g3 : G3) (g4 : G4) (t2 : T2) : CofinalIrreducibilityCriterion := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG E _ _ _ _ κ M₀ O₀ O₁ h₀ x₀ χ₀ ck eG c0 c1 l0 u0 m0 i0 r0 n0 U
  refine (exists_le_openSubgroup_of_frattini_descent pp (fun O => IsOpenCharacteristicSubgroup O ∧ ActsIrreduciblyOnLayer p (cs G) O ∧ R2 p (cs G) O ∧ (LiesInFrattiniSubgroup p O ∨ DetectsOrderPTranslations p (cs G) O)) ?_ ⟨c0, i0, r0, n0⟩ U).elim fun O H => ⟨⟨O, H.2.1.1⟩, H.1, H.2.1.2, H.2.2.1⟩
  rintro O ⟨cr, ir, r2, nt⟩
  obtain ⟨h, x, χ, uv⟩ := universalStatement_holds p Q g a b G hp pp sf inn hG O cr.1
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cr.1).isCompact
  have hO : ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ pp ⟨N.map O.subtype, cr.1.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  have dn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D := fun D c m => SurfaceGroupOuterActions.M.mk_dense hO uv.2.1 D c (by rintro (i | i) <;> exact m _)
  choose e ce he using fun s : Bool => exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (i, s)) fun i => by simp
  have hx : ∀ i, (e true).toMonoidHom.comp χ (x i) = 1 + X (i, true) ∧ (e false).toMonoidHom.comp χ (x i) = 1 + X (i, false) := fun i => by simp [uv.2.2.2, he]
  obtain ⟨f, f0, hf⟩ := y2 p Q g a b G hp pp sf inn hG O h x χ cr uv _ _ ((ce _).comp uv.2.2.1) ((ce _).comp uv.2.2.1) hx
    (y1 p Q g a b G hp pp sf inn hG O h x χ cr uv _ _ ((ce _).comp uv.2.2.1) ((ce _).comp uv.2.2.1) hx ir r2)
  obtain ⟨n, n1, hn⟩ := ((Filter.eventually_ge_atTop 1).and (gn p _ f f0)).exists
  obtain ⟨O', mem, cr', k⟩ := exists_frattini_sublayer (p := p) x cr dn n1
  have le : O' ≤ O := fun y m => ((mem y).1 m).1
  obtain ⟨M, hM⟩ := exists_subgroup_fixing_additive_homs (p := p) G O'
  replace nt := nt.elim (t2 p Q g a b G hp pp sf inn hG E κ M O O' h x χ ck eG cr cr' le uv hM ir) id
  refine ⟨O', le, ⟨cr', g3 p Q g a b G hp pp sf inn hG E κ M O O' h x χ ck eG cr cr' le uv hM ir n mem nt r2 (top_unique (hn.ge.trans (Subgroup.closure_mono ?_))),
    g4 p Q g a b G hp pp sf inn hG E κ M O O' h x χ ck eG cr cr' le uv hM ir n mem nt r2, .inl fun t ct y m =>
      k _ (t.comp O.subtype) (by simp) ((IsLocallyConstant.iff_continuous _).2 (ct.comp continuous_subtype_val)) ⟨y, le m⟩ m⟩, k⟩
  rintro z ⟨ev, cv, v1, v2⟩ ψ' χ' ψ d1 d2 d3 d4
  refine hf ev ψ' χ' ψ n cv v2 d1 d3 (MonoidHom.ext (dn ((ψ ^ p ^ n).eqLocus 1) (isClosed_eq (d2.pow _) continuous_const) fun i => ?_)) (fun i => (d4 i).1)
    (dn (ψ.eqLocus ((C.comp ev).toMonoidHom.comp χ)) (isClosed_eq d2 (WithPiTopology.continuous_C.comp (cv.comp uv.2.2.1))) fun i => ?_)
  · change ψ (x i) ^ p ^ n = 1
    rw [(d4 i).2, ← map_pow, (mem_rootsOfUnity' _ _).1 (z i).2, map_one]
  · change ψ (x i) = C (ev (χ (x i)))
    rw [(d4 i).2, uv.2.2.2, map_add, map_one, v1]
end ProPGrothendieck.IR
