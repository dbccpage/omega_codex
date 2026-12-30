import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.RankAndTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.GeneratedRelation

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
def functionStabilizer {Γ V R : Type} [Group Γ] [Group V] (a : Γ →* MulAut V) (χ : V → R) : Subgroup Γ where
  carrier := {g | ∀ y, χ (a g y) = χ y}
  one_mem' y := by simp
  mul_mem' s t y := by rw [map_mul, MulAut.mul_apply, s, t]
  inv_mem' {g} s y := by rw [← s, map_inv, MulAut.apply_inv_self]
theorem layer_action_mem_functionStabilizer : ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ (O : Subgroup Q) h (x : _ → O) (χ : O →* SurfacePowerSeriesRing p h), IsOpenCharacteristicSubgroup O → IsUniversalSurfaceCharacter x χ → (∀ y, ∃ α, IsSurfaceFoxVector x χ y α) ∧ (∀ w, mu X w = 0 → ∃ c ∈ ContinuousTwistedCocycles χ, c ∘ x = w) ∧ (∀ y, constantCoeff (χ y) = 1) ∧
    (∀ (R : Type) [Monoid R] [TopologicalSpace R] [T2Space R] (f f' : O →* R), Continuous f → Continuous f' → (∀ i, f (x i) = f' (x i)) → f = f') ∧
    (∃ l : _ → O →* Multiplicative ℤ_[p], ∀ i, Continuous (l i) ∧ ∀ k, l i (x k) = ofAdd (if i = k then 1 else 0)) ∧ ∃ a : G →* MulAut O, (functionStabilizer a χ).Normal ∧ ∀ g, (∀ y, a g y = g.1 y) ∧ Continuous (a g) ∧
      (g ∈ functionStabilizer a χ ↔ ⇑(a g) ∈ HomologyTrivialStabilizer₂ p (cs G) O) ∧ ((∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ g.1 = l) → g ∈ functionStabilizer a χ) := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨f1, f2, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨-, k, -⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cr.1).isCompact
  have q : ∀ y z, χ y = χ z ↔ χ (y * z⁻¹) = 1 := fun y z => ⟨fun e => by rw [map_mul, e, ← map_mul, mul_inv_cancel, map_one], fun e => by rw [← inv_mul_cancel_right y z, map_mul, e, one_mul]⟩
  have q' : ∀ y z, χ y = χ z ↔ ∀ l : O →* Multiplicative ℤ_[p], Continuous l → l y = l z := fun y z => by rw [q, (k _).2.1]; simp only [map_mul, map_inv, mul_inv_eq_one]
  have m : ∀ (g : G) (y : O), g.1 y ∈ O := fun g y => cr.2 _ (hG _ g.2).1 _ y.2
  let A : G →* MulAut O := .mk' (fun g => ⟨⟨fun y => ⟨_, m g y⟩, fun y => ⟨_, m g⁻¹ y⟩, fun y => Subtype.ext (g.1.symm_apply_apply _), fun y => Subtype.ext (g.1.apply_symm_apply _)⟩,
    fun y z => Subtype.ext (map_mul g.1 y.1 z.1)⟩) fun _ _ => rfl
  have c : ∀ g, Continuous (A g) := fun g => ((hG _ g.2).1.comp continuous_subtype_val).subtype_mk _
  refine ⟨fun y => (f1 y).imp fun _ => And.left, fun w => (f2 _ (.id _) continuous_id w).1, fun y => ?_, fun R _ _ _ f f' c c' e => MonoidHom.ext (SurfaceGroupOuterActions.M.mk_dense (proP_of_isOpen_subgroup₅ pp cr.1) u.2.1
    (f.eqLocus f') (isClosed_eq c c') (by rintro (i | i) <;> exact e _)), ?_, A, ⟨fun n s g y => ?_⟩, fun g => ⟨fun _ => rfl, c g,
      ⟨fun s => ⟨⟨_, ⟨_, g.2, rfl⟩, fun _ => rfl⟩, fun l t y => (q' _ _).1 (s y) l t⟩, fun s y => (q' _ _).2 fun l t => s.2 l t y⟩, fun s y => (q _ _).2 ((k _).2.2.2 fun l t => ?_)⟩⟩
  · obtain ⟨α, -, e⟩ := f1 y
    simpa [sub_eq_zero, eq_comm (a := (0 : ℤ_[p]))] using congrArg constantCoeff e
  · choose l cl h1 h2 using fun i : Fin h ⊕ Fin h => FinitelyGeneratedFields.et_ex u.2.1 (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
    exact ⟨l, fun i => ⟨cl i, by rintro (k | k); exacts [h1 i _, h2 i _]⟩⟩
  · refine (q' _ _).2 fun l t => ?_
    simpa using (q' _ _).1 (s (A g⁻¹ y)) (l.comp (A g).toMonoidHom) (t.comp (c g))
  · have := t.2.2 _ (A g y * y⁻¹).2 _ y.2
    rw [← Subgroup.coe_mul, inv_mul_cancel_right, show l (A g y) = l y from congrFun (s l t) y] at this
    simpa using this
theorem finite_continuousTwistedCocycles₂ {p h : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} (f1 : ∀ y, ∃ α, IsSurfaceFoxVector x χ y α)
    {R : Type} [CommRing R] [IsNoetherianRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {e : SurfacePowerSeriesRing p h →+* R} (c : Continuous e) : Module.Finite R (ContinuousTwistedCocycles (e.toMonoidHom.comp χ)) :=
  .of_injective ((LinearMap.funLeft R R x).domRestrict _) fun v w t => Subtype.ext (funext fun y => by
    obtain ⟨α, a⟩ := f1 y
    rw [a _ e c _ v.2, a _ e c _ w.2]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun t i))
theorem exists_quotient_characters_on_generators {p n : ℕ} [Fact p.Prime] {Q J : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Fintype J] [DecidableEq J] {O O' : Subgroup Q} (o : IsOpen (O : Set Q)) (cr : IsOpenCharacteristicSubgroup O')
    (mem : ∀ y, y ∈ O' ↔ y ∈ O ∧ ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0) (x : J → O) (dn : ∀ f f' : O →* ℂ_[p], Continuous f → Continuous f' → (∀ i, f (x i) = f' (x i)) → f = f')
    (l : J → O →* Multiplicative ℤ_[p]) (hl : ∀ i, Continuous (l i) ∧ ∀ k, l i (x k) = ofAdd (if i = k then 1 else 0)) : (O'.subgroupOf O).Normal ∧ (O'.subgroupOf O).index ≠ 0 ∧ (∀ y : O, y.1 ^ p ^ n ∈ O') ∧
    ∃ (I : Type) (_ : CommGroup I) (_ : Fintype I) (ψ : I →* O →* ℂ_[p]) (z : I →* J → rootsOfUnity (p ^ n) ℂ_[p]), Function.Injective ψ ∧ Function.Bijective z ∧
      (∀ i, ψ i ^ p ^ n = 1 ∧ Continuous (ψ i) ∧ O'.subgroupOf O ≤ (ψ i).ker ∧ ∀ k, ψ i (x k) = (z i k).1) ∧
      ∀ y, (y ∈ O'.subgroupOf O → ∑ i, ψ i y = (O'.subgroupOf O).index) ∧ (y ∉ O'.subgroupOf O → ∑ i, ψ i y = 0) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have : O'.Normal := ⟨fun y m g => cr.2 (MulAut.conj g) (by show Continuous fun y => g * y * g⁻¹; fun_prop) y m⟩
  have nm := this.subgroupOf O
  have op : IsOpen (O'.subgroupOf O : Set O) := cr.1.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ op
  have fi : (O'.subgroupOf O).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have k : ∀ y : O, (∀ t : O →* Multiplicative (ZMod (p ^ n)), t y = 1) → y.1 ∈ O' := fun y t => (mem _).2 ⟨y.2, fun f s =>
    t (.mk' (fun x => ofAdd (f x)) fun u v => congrArg ofAdd (s.2.2 _ u.2 _ v.2))⟩
  have pw : ∀ y : O, y.1 ^ p ^ n ∈ O' := fun y => k (y ^ p ^ n) fun t => by
    rw [map_pow, ← ofAdd_toAdd (t y), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  obtain ⟨I, _, _, ψ, i, s, t⟩ := exists_characters_of_finite_abelian_quotient (F := ℂ_[p]) (O'.subgroupOf O) fun a b => k (a * b * a⁻¹ * b⁻¹) fun t => by simp
  have e : ∀ i y, ψ i y ^ p ^ n = 1 := fun i y => (map_pow _ _ _).symm.trans ((s _).1 ⟨i, rfl⟩ (pw y))
  have c : ∀ i, Continuous (ψ i) := fun i => ((IsLocallyConstant.iff_exists_open _).2 fun y => ⟨_, op.preimage (continuous_const_mul y⁻¹), by simp, fun w m => by
    rw [← mul_inv_cancel_left y w, map_mul, show ψ i (y⁻¹ * w) = 1 from (s _).1 ⟨i, rfl⟩ m, mul_one]⟩).continuous
  let z : I →* J → rootsOfUnity (p ^ n) ℂ_[p] := .mk' (fun i k => rootsOfUnity.mkOfPowEq _ (e i (x k))) fun a b => funext fun k => Subtype.ext (Units.ext (by simp))
  refine ⟨nm, fi.1, pw, I, inferInstance, inferInstance, ψ, z, i, ⟨fun a b w => i (dn _ _ (c a) (c b) fun k => congrArg (·.1.1) (congrFun w k)), fun w => ?_⟩,
    fun i => ⟨MonoidHom.ext (e i), c i, (s _).1 ⟨i, rfl⟩, fun _ => rfl⟩, t⟩
  have w1 : ∀ k, (w k).1.1 ^ p ^ n = 1 := fun k => (mem_rootsOfUnity' _ _).1 (w k).2
  obtain ⟨a, r⟩ := (s ⟨⟨fun y => ∏ k, (w k).1.1 ^ (PadicInt.toZModPow n (l k y).toAdd).val, by simp⟩, fun u v => by
    simp only [map_mul, toAdd_mul, map_add, ZMod.val_add, ← pow_eq_pow_mod _ (w1 _), pow_add, Finset.prod_mul_distrib]⟩).2 fun y m => Finset.prod_eq_one fun k _ => by
      obtain ⟨f, f1, f2⟩ := exists_extension_of_continuous_additive₂ o (f := fun y => PadicInt.toZModPow n (l k y).toAdd) ((FinitelyGeneratedFields.et_cont_iff _).1 (continuous_toAdd.comp (hl k).1) n).continuous fun u v => by simp
      rw [← f2, ((mem y).1 m).2 f f1, ZMod.val_zero, pow_zero]
  refine ⟨a, funext fun k => Subtype.ext (Units.ext ((DFunLike.congr_fun r (x k)).trans ((Finset.prod_eq_single k (fun i _ d => by simp [(hl i).2, d]) (by simp)).trans ?_)))⟩
  rw [(hl k).2, if_pos rfl, toAdd_ofAdd, map_one, ← Nat.cast_one, ZMod.val_natCast, ← pow_eq_pow_mod _ (w1 _), pow_one]
end ProPGrothendieck.IR
