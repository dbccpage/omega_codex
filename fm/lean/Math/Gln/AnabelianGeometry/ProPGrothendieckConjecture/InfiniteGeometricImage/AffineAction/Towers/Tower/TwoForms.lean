import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.LeastTower

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.C (proP_surfaceGroup exists_surface_generators_dual_basis)
open ProPGrothendieck.SO.U (IsSubgroupTower PreservesSubgroupFamily IsSaturatedLatticePreimage FrattiniTowerStep FrattiniTowerIntersection form_indicator_of_le₂ t0_nr t0_op t0_le frattiniTowerStep_succ_le t0_s t0_mp t0_of t0_one u_n)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q}
variable (X) in
def hasTwoIndependentKillingForms (U : Subgroup Y.Q) : Prop := ∃ l : Fin 2 → Y.Q → ℂ_[p], LinearIndependent ℂ_[p] l ∧ ∀ j, IsZeroExtendedHom U (l j) ∧ ∀ y ∈ X U, l j y = 0
variable (X) in
def killingFormStabilizer (V : Subgroup Y.Q) : Subgroup Y.Q where
  carrier := {g | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → (∀ y ∈ X V, l y = 0) → l ∘ MulAut.conj g = l}
  mul_mem' := fun {a b} u v l h k => by rw [map_mul]; exact (congrArg (· ∘ MulAut.conj b) (u l h k)).trans (v l h k)
  one_mem' := fun l _ _ => by rw [map_one]; rfl
  inv_mem' := fun {a} u l h k => (congrArg (· ∘ MulAut.conj a⁻¹) (u l h k)).symm.trans (funext fun y => congrArg l (by simp [mul_assoc]))
theorem map_conj_eq_of_conj_mem {O V : Subgroup Y.Q} (h : ∀ y ∈ V, ∀ g ∈ O, g * y * g⁻¹ ∈ V) {g} (m : g ∈ O) : V.map (MulAut.conj g).toMonoidHom = V :=
  le_antisymm (by rintro _ ⟨y, hy, rfl⟩; exact h y hy g m) fun y hy => ⟨g⁻¹ * y * g, by simpa using h y hy g⁻¹ (inv_mem m), by simp [mul_assoc]⟩
theorem rank_condition_of_le (T : SO.U.IsSubgroupTower X) {W V : Subgroup Y.Q} (oW : IsOpen (W : Set Y.Q)) (oV : IsOpen (V : Set Y.Q)) (le : V ≤ W) (h : hasTwoIndependentKillingForms X W) : hasTwoIndependentKillingForms X V := by
  obtain ⟨l, li, hl⟩ := h
  have := V.quotient_finite_of_isOpen oV
  refine ⟨fun j => (V : Set Y.Q).indicator (l j), Fintype.linearIndependent_iff.2 fun g e => Fintype.linearIndependent_iff.1 li g (funext fun y => ?_), fun j => ⟨form_indicator_of_le₂ (hl j).1 oV le, fun y m => ?_⟩⟩
  · by_cases w : y ∈ W
    · obtain ⟨n, n0, -, m⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := V) Subgroup.index_ne_zero_of_finite y
      have q := congrFun e (y ^ n)
      simp only [Finset.sum_apply, Pi.smul_apply, Set.indicator_of_mem (show y ^ n ∈ (V : Set Y.Q) from m), u_n (hl _).1 w, Pi.zero_apply] at q
      have r : (n : ℂ_[p]) * ∑ i, g i • l i y = 0 := by
        rw [Finset.mul_sum, ← q]
        exact Finset.sum_congr rfl fun i _ => by simp only [nsmul_eq_mul, smul_eq_mul]; ring
      simpa using (mul_eq_zero.1 r).resolve_left (Nat.cast_ne_zero.2 n0.ne')
    · simp [(hl _).1.2.1 y w]
  · show (V : Set Y.Q).indicator (l j) y = 0
    rw [Set.indicator_of_mem (show y ∈ (V : Set Y.Q) from (((T.1 V oV).1 y).1 m).1)]
    exact (hl j).2 y ((T.1 W oW).2 V le oV m)
theorem exists_comp_conj_eq_smul_of_rank_le_one (T : SO.U.IsSubgroupTower X) {V : Subgroup Y.Q} (n : V.Normal) (o : IsOpen (V : Set Y.Q)) (H : ¬ hasTwoIndependentKillingForms X V) {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom V l) (k : ∀ y ∈ X V, l y = 0) (g : Y.Q) : ∃ c : ℂ_[p], l ∘ MulAut.conj g = c • l := by
  by_cases l0 : l = 0
  · exact ⟨0, by rw [l0, zero_smul]; rfl⟩
  by_contra N
  have cj : IsZeroExtendedHom V (l ∘ MulAut.conj g) ∧ ∀ y ∈ X V, (l ∘ MulAut.conj g) y = 0 := ⟨⟨a.1.comp (show Continuous fun z => g * z * g⁻¹ by fun_prop), fun w nw => a.2.1 _ fun q => nw (by simpa [mul_assoc] using n.conj_mem _ q g⁻¹),
    fun u hu v hv => (congrArg l (map_mul (MulAut.conj g) u v)).trans (a.2.2 _ (n.conj_mem u hu g) _ (n.conj_mem v hv g))⟩, fun y m => k _ (by
      have := T.2 (MulAut.conj g) ⟨g, rfl⟩ V o y m
      rwa [map_conj_eq_of_conj_mem (O := ⊤) (fun y hy g _ => n.conj_mem y hy g) (Subgroup.mem_top g)] at this)⟩
  refine H ⟨![l, l ∘ MulAut.conj g], LinearIndependent.pair_iff.2 fun s t e => ?_, fun j => ?_⟩
  · have t0 : t = 0 := by_contra fun t0 => N ⟨-(t⁻¹ * s), by
      have r : l ∘ MulAut.conj g = t⁻¹ • (t • (l ∘ MulAut.conj g)) := by rw [smul_smul, inv_mul_cancel₀ t0, one_smul]
      rw [r, eq_neg_of_add_eq_zero_right e, smul_neg, smul_smul, neg_smul]⟩
    subst t0
    rw [zero_smul, add_zero] at e
    exact ⟨(smul_eq_zero.1 e).resolve_right l0, rfl⟩
  · fin_cases j
    exacts [⟨a, k⟩, cj]
theorem exists_isOpen_hasTwoIndependentKillingForms (T : SO.U.IsSubgroupTower X) (F : NoNormalSubgroupFixesQuotients X) : ∃ W : Subgroup Y.Q, IsOpen (W : Set Y.Q) ∧ hasTwoIndependentKillingForms X W := by
  by_contra H'
  have H : ∀ W : Subgroup Y.Q, IsOpen (W : Set Y.Q) → ¬ hasTwoIndependentKillingForms X W := fun W o r => H' ⟨W, o, r⟩
  have fx {V : Subgroup Y.Q} (n : V.Normal) (o : IsOpen (V : Set Y.Q)) {g} (hg : g ∈ killingFormStabilizer X V) {y} (hy : y ∈ V) : g * y * g⁻¹ * y⁻¹ ∈ X V :=
    ((T.1 V o).1 _).2 ⟨mul_mem (n.conj_mem y hy g) (inv_mem hy), fun l a k => by
      have e : l (g * y * g⁻¹) = l y := congrFun (hg l a k) y
      have r := a.2.2 (g * y * g⁻¹ * y⁻¹) (mul_mem (n.conj_mem y hy g) (inv_mem hy)) y hy
      rw [inv_mul_cancel_right, e] at r
      exact right_eq_add.1 r⟩
  have cm {V : Subgroup Y.Q} (n : V.Normal) (o : IsOpen (V : Set Y.Q)) : commutator Y.Q ≤ killingFormStabilizer X V := Subgroup.commutator_le.2 fun g₁ _ g₂ _ l a k => by
    obtain ⟨c₁, e₁⟩ := exists_comp_conj_eq_smul_of_rank_le_one T n o (H V o) a k g₁
    obtain ⟨c₂, e₂⟩ := exists_comp_conj_eq_smul_of_rank_le_one T n o (H V o) a k g₂
    obtain ⟨d₁, f₁⟩ := exists_comp_conj_eq_smul_of_rank_le_one T n o (H V o) a k g₁⁻¹
    obtain ⟨d₂, f₂⟩ := exists_comp_conj_eq_smul_of_rank_le_one T n o (H V o) a k g₂⁻¹
    have sc (c : ℂ_[p]) (f : Y.Q → ℂ_[p]) (w : Y.Q → Y.Q) : (c • f) ∘ w = c • (f ∘ w) := rfl
    have ml (g h : Y.Q) : l ∘ MulAut.conj (g * h) = (l ∘ MulAut.conj g) ∘ MulAut.conj h := by rw [map_mul]; rfl
    have i₁ : c₁ • d₁ • l = l := by
      have := ml g₁ g₁⁻¹
      rw [mul_inv_cancel, map_one, e₁, sc, f₁] at this
      exact this.symm
    have i₂ : c₂ • d₂ • l = l := by
      have := ml g₂ g₂⁻¹
      rw [mul_inv_cancel, map_one, e₂, sc, f₂] at this
      exact this.symm
    simp only [commutatorElement_def, ml, e₁, e₂, f₁, f₂, sc]
    rw [smul_comm c₂ d₁, i₂, i₁]
  have c0 := F (commutator Y.Q) inferInstance fun V n o g hg y hy => fx n o (cm n o hg) hy
  have t0 := F ⊤ inferInstance fun V n o g _ y _ => by
    have : g * y * g⁻¹ * y⁻¹ ∈ commutator Y.Q := Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top y)
    rw [c0, Subgroup.mem_bot] at this
    exact this ▸ one_mem _
  obtain ⟨h, x, l, s, b⟩ := exists_surface_generators_dual_basis Y (U := ⊤) (by rw [Subgroup.coe_top]; exact isOpen_univ)
  have i : Fin h ⊕ Fin h := .inl ⟨0, by have := s.1; omega⟩
  have e := (b.1 i).2.2 i
  have x1 : (x i).1 = 1 := Subgroup.mem_bot.1 (t0 ▸ Subgroup.mem_top _)
  rw [Function.comp_apply, x1, t0_one (b.1 i).1, if_pos rfl] at e
  exact zero_ne_one e
theorem exists_mem_not_mem_floor_one {V : Subgroup Y.Q} (o : IsOpen (V : Set Y.Q)) (h : hasTwoIndependentKillingForms X V) : ∃ y ∈ V, y ∉ FrattiniTowerStep X V 1 := by
  obtain ⟨l, li, hl⟩ := h
  obtain ⟨y, -, my⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : Y.Q), trivial⟩ (hl 0).1.1.norm.continuousOn
  have B : ∀ v, ‖l 0 v‖ ≤ ‖l 0 y‖ := fun v => my trivial
  have n0 : l 0 y ≠ 0 := fun e => li.ne_zero 0 (funext fun v => norm_le_zero_iff.1 ((B v).trans (by rw [e, norm_zero])))
  refine ⟨y, by_contra fun w => n0 ((hl 0).1.2.1 y w), fun w => ?_⟩
  exact absurd (t0_nr o (hl 0).1 (hl 0).2 (fun v _ => B v) w) (not_le.2 (mul_lt_of_lt_one_left (norm_pos_iff.2 n0) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.1.one_lt))))
theorem twoFormsKillEachFloor_of_forall_floor (T : SO.U.IsSubgroupTower X) {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) (R : ∀ i, hasTwoIndependentKillingForms X (FrattiniTowerStep X O i)) : TwoFormsKillEachFloor X O := by
  refine ⟨o, ⟨IR.proP_of_isOpen_subgroup₅ (proP_surfaceGroup Y) o, Subgroup.subgroupOf_self O, strictAnti_nat_of_succ_lt fun i => ?_, fun i => ⟨⟨fun n hn g => ?_⟩, (t0_op o i).preimage continuous_subtype_val⟩, fun y n n0 h => ?_⟩, R⟩
  · obtain ⟨y, m, w⟩ := exists_mem_not_mem_floor_one (t0_op o i) (R i)
    exact SetLike.lt_iff_le_and_exists.2 ⟨fun z hz => frattiniTowerStep_succ_le i hz, ⟨y, t0_le i m⟩, m, fun q => w (t0_s O i ▸ q)⟩
  · have e := t0_mp (X := X) o (show Continuous (MulAut.conj g.1) from (show Continuous fun z => g.1 * z * g.1⁻¹ by fun_prop)) (T.2 _ ⟨g.1, rfl⟩) (map_conj_eq_of_conj_mem (fun y hy g hg => mul_mem (mul_mem hg hy) (inv_mem hg)) g.2) i
    have q : MulAut.conj g.1 n.1 ∈ (FrattiniTowerStep X O i).map (MulAut.conj g.1).toMonoidHom := Subgroup.mem_map_of_mem _ hn
    rw [e] at q
    exact q
  · have H := (t0_of p Y X O T o).2.2 y.1 y.2 n n0 (Subgroup.mem_iInf.2 fun i => Subgroup.mem_iInf.1 h i)
    exact Subgroup.mem_iInf.2 fun i => Subgroup.mem_iInf.1 H i
theorem exists_open_twoFormsKillEachFloor : SmallLayersTwoFormsKillFloors := fun p _ Y X T F => by
  obtain ⟨W, oW, R⟩ := exists_isOpen_hasTwoIndependentKillingForms T F
  exact ⟨⟨W, oW⟩, fun O le o => twoFormsKillEachFloor_of_forall_floor T o fun i => rank_condition_of_le T oW (t0_op o i) ((t0_le i).trans le) R⟩
end ProPGrothendieck.SO.A.B
