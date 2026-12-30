import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.DerivationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.UnbranchedTower

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
section
variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover k Q)
theorem div_mem_rt_of_mem_span {h : ℕ} (ω : Fin h → T.KK) (a b : T.KK) (ha : a ∈ Submodule.span k (Set.range ω)) (hb : b ∈ Submodule.span k (Set.range ω)) :
    a / b ∈ rt T ω := by
  have key : ∀ j, ∀ a ∈ Submodule.span k (Set.range ω), a / ω j ∈ rt T ω := fun j a ha => by
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact subset_adjoin _ _ ⟨i, j, rfl⟩
    | zero => rw [zero_div]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul c x _ hx => rw [Algebra.smul_def, mul_div_assoc]; exact mul_mem (IntermediateField.algebraMap_mem _ c) hx
  by_cases h0 : ∀ j, ω j = 0
  · have : Submodule.span k (Set.range ω) = ⊥ := Submodule.span_eq_bot.2 (by rintro _ ⟨j, rfl⟩; exact h0 j)
    rw [this, Submodule.mem_bot] at ha
    rw [ha, zero_div]; exact zero_mem _
  · obtain ⟨j, hj⟩ := not_forall.1 h0
    rw [← div_div_div_cancel_right₀ hj]
    exact div_mem (key j a ha) (key j b hb)
theorem af_mem_fx_of_mem_fx (V : Subgroup Q) [V.Normal] (d : Q) (z : T.KK) (hz : z ∈ fx k T.af V) : T.af d z ∈ fx k T.af V := by
  refine (tower_mem_fixedField_iff T _ _).2 fun e he => ?_
  have h1 := (tower_mem_fixedField_iff T _ z).1 hz _ (Subgroup.Normal.conj_mem' inferInstance e he d)
  conv_rhs => rw [← h1]
  rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
  congr 2
  group
def normalLevelAlgEquiv (V : Subgroup Q) [V.Normal] (d : Q) : fx k T.af V ≃ₐ[k] fx k T.af V where
  toFun z := ⟨T.af d z, af_mem_fx_of_mem_fx T V d z z.2⟩
  invFun z := ⟨T.af d⁻¹ z, af_mem_fx_of_mem_fx T V _ z z.2⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  map_mul' y z := Subtype.ext (map_mul (T.af d) y.1 z.1)
  map_add' y z := Subtype.ext (map_add (T.af d) y.1 z.1)
  commutes' c := Subtype.ext (T.lin.1 d c)
end
theorem exists_openSubgroup_notMem_and_sq_notMem {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)}
    (h : IsOddProPSurfaceGroup p a b) : ∃ (N : OpenSubgroup Q) (d : Q), d ∉ N ∧ d * d ∉ N := by
  obtain ⟨h2, -, hg, -, h⟩ := h
  obtain ⟨t, ⟨h1, h3, -⟩, -⟩ := h (Multiplicative (ZMod p)) (IsPGroup.of_card (n := 1) (by simp))
    (fun _ => Multiplicative.ofAdd 1) (fun _ => 1) (by simp)
  let i : Fin g := ⟨0, by omega⟩
  let s : Q →* Multiplicative (ZMod p) := t.comp Subgroup.topEquiv.symm.toMonoidHom
  have hs : s (a i) = Multiplicative.ofAdd 1 := h3 i
  refine ⟨⟨s.ker, (h1.comp_continuous (f := fun q : Q => (⟨q, trivial⟩ : (⊤ : Subgroup Q))) (by fun_prop)).isOpen_fiber 1⟩,
    a i, fun e => ?_, fun e => ?_⟩
  · have e : s (a i) = 1 := e
    rw [hs] at e
    exact one_ne_zero (α := ZMod p) e
  · have e : s (a i * a i) = 1 := e
    rw [map_mul, hs] at e
    have e : ((2 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_ofNat, ← one_add_one_eq_two]; exact e
    exact h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 e))
theorem allTowerPrimeProperty_holds : allTowerPrimeProperty := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b hS T hT
  obtain ⟨N, d, n1, n2⟩ := exists_openSubgroup_notMem_and_sq_notMem hS
  refine ⟨N, fun G _ r h ω t ho hle ⟨ht, D, hD, hC⟩ => le_antisymm (adjoin_le_iff.2 ?_) ?_⟩
  · rintro _ ⟨i, j, rfl⟩
    exact div_mem ((hC _).1 (Submodule.subset_span ⟨i, rfl⟩)).1 ((hC _).1 (Submodule.subset_span ⟨j, rfl⟩)).1
  have hg : 2 ≤ g := hS.2.2.1
  obtain ⟨i1, i2, i3, hn⟩ := mem_lev T hT hg r.ker ho
  have : Finite (Q ⧸ r.ker) := Subgroup.quotient_finite_of_isOpen _ ho
  have hi : 0 < r.ker.index * (g - 1) := Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (by omega)
  have : CompactSpace r.ker := isCompact_iff_compactSpace.1 (r.ker.isClosed_of_isOpen ho).isCompact
  obtain ⟨o1, o2, o3⟩ := ProfiniteSurfaceGroupLocal.place_orbits_holds k _ r.ker T.KK _ _ (lin_comp_subtype T.lin r.ker) (fix_comp_subtype_fx T.lin r.ker)
  have fr : ∀ e, e ∉ N → ∀ W : Place k (fx k T.af r.ker), ¬ ∀ z, z ∈ W.1 ↔ normalLevelAlgEquiv T r.ker e z ∈ W.1 := fun e he W hW => by
    obtain ⟨O, hO⟩ := o1 W
    obtain ⟨y, hy⟩ : ∃ y, y ∉ O.1 := not_forall.1 fun h => O.2.2 (top_le_iff.1 fun y _ => h y)
    obtain ⟨v, rfl⟩ := (T.af e).surjective y
    rw [← hO] at hW
    obtain ⟨c, hc⟩ := (o3 O (placeComapOfNeTop (T.af e : T.KK →+* T.KK) (T.lin.1 e) O v hy)).1 (ValuationSubring.ext _ _ hW)
    have := hT.2 O (e * c) fun z => by rw [map_mul]; exact hc z
    exact he (hle (by rw [eq_inv_of_mul_eq_one_left this]; exact inv_mem c.2))
  have hc := can_eq_top_of_no_fixed_place (normalLevelAlgEquiv T r.ker d) (by omega) (fr d n1) fun W hW => fr (d * d) n2 W fun z => by
    rw [hW z]
    exact Iff.of_eq (congrArg (· ∈ W.1) (Subtype.ext (by simp [normalLevelAlgEquiv])))
  obtain ⟨c, hd⟩ := exists_derivation_algebraMap_eq_dx_mul (F := fx k T.af r.ker) D
  let t' : fx k T.af r.ker := ⟨t, tower_fixedField_top_le T _ ht⟩
  have h1 : (dx k _ t').1 * c = 1 := (hd t').symm.trans hD
  have hw : ∀ f ∈ WW (0 : Dv k (fx k T.af r.ker)), f.1 * c ∈ Submodule.span k (Set.range ω) := fun f hf => by
    refine (hC _).2 ⟨mul_mem f.2 (by rw [eq_inv_of_mul_eq_one_right h1]; exact inv_mem (dx k _ t').2), fun P => ?_⟩
    obtain ⟨V, hV⟩ := o2 P
    obtain ⟨s, hs, h0, hr⟩ := (regular_iff V f).2 (hf.elim (fun e => by rw [e, ordw_zero_eq_zero]) fun e => e V)
    have hs' := (V.1.valuation_le_one_iff _).1 hs.2.1.le
    rw [← hV] at hr hs'
    refine ⟨s.1, hs', (f / dx k _ s).1, hr, ?_⟩
    rw [show D s.1 = (dx k _ s).1 * c from hd s, ← mul_assoc, ← IntermediateField.coe_mul, div_mul_cancel₀ _ h0]
  have : can k (fx k T.af r.ker) ≤ (rt T ω).comap (fx k T.af r.ker).val := adjoin_le_iff.2 <| by
    rintro _ ⟨f, hf, f', hf', rfl⟩
    have := div_mem_rt_of_mem_span T ω _ _ (hw f hf) (hw f' hf')
    rwa [mul_div_mul_right _ _ (right_ne_zero_of_mul_eq_one h1)] at this
  exact fun z hz => this (show (⟨z, hz⟩ : fx k T.af r.ker) ∈ _ from hc ▸ trivial)
theorem allTowerPrimeProperty_of_allTowerSecondProperty : allTowerSecondProperty → allTowerPrimeProperty := fun _ => allTowerPrimeProperty_holds
end ProPGrothendieck.SurfaceActionLimitTower.C
