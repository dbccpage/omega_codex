import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeavesPreserved.HighestVectors

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter Topology Module
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
theorem m2_lie {C L V : Type} [Field C] [CharZero C] [IsAlgClosed C] [LieRing L] [LieAlgebra C L] [AddCommGroup V] [Module C V] [LieRingModule L V] [LieModule C L V] [FiniteDimensional C V] [LieAlgebra.IsSolvable L]
    (M : LieSubmodule C L V) (t : M ≠ ⊤) : ∃ (v : V) (N : LieSubmodule C L V), M < N ∧ N.toSubmodule = M.toSubmodule ⊔ Submodule.span C {v} := by
  have : Nontrivial (V ⧸ M) := Submodule.Quotient.nontrivial_iff.2 (by simpa using t)
  obtain ⟨χ, n⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable C L (V ⧸ M)
  obtain ⟨⟨w, w1⟩, w0⟩ := exists_ne (0 : LieModule.weightSpace (V ⧸ M) χ)
  obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' M w
  have v0 : v ∉ M := fun o => w0 (Subtype.ext ((LieSubmodule.Quotient.mk_eq_zero _).2 o))
  have s := Submodule.mem_span_singleton_self (R := C) v
  refine ⟨v, ⟨M.toSubmodule ⊔ Submodule.span C {v}, fun {x m} o => (show M.toSubmodule ⊔ Submodule.span C {v} ≤ Submodule.comap (LieModule.toEnd C L V x) (M.toSubmodule ⊔ Submodule.span C {v}) from
    sup_le (fun _ o => Submodule.mem_sup_left (M.lie_mem o)) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)) o⟩, lt_of_le_of_ne (fun _ o => Submodule.mem_sup_left o) fun o => v0 (o.ge (Submodule.mem_sup_right s)), rfl⟩
  have : ⁅x, v⁆ - χ x • v ∈ M := (LieSubmodule.Quotient.mk_eq_zero _).1 (by rw [map_sub, map_smul, LieModuleHom.map_lie, (LieModule.mem_weightSpace _ _).1 w1, sub_self])
  exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (sub_add_cancel ⁅x, v⁆ (χ x • v)).symm (Submodule.add_mem_sup this (Submodule.smul_mem _ _ s)))
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G K : Subgroup (MulAut Q)} {X : Submodule ℂ_[p] (Q → ℂ_[p])}
section
omit [TopologicalSpace Q]
variable {L : G → End ℂ_[p] X} (hL : ∀ k φ, (L k φ).1 = lg k.1 φ.1)
include hL
theorem m2_r1 {A} (h : A ∈ Submodule.span ℂ_[p] (L '' {k | k.1 ∈ K})) : ∃ θ : MulAut Q →₀ ℂ_[p], (∀ k ∈ θ.support, k ∈ K) ∧ ∀ φ, (A φ).1 = lw θ φ.1 := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨k, m, rfl⟩ := h; exact ⟨.single k 1, fun _ o => Finset.mem_singleton.1 (Finsupp.support_single_subset o) ▸ m, fun φ => by simp [lw, hL]⟩
  | zero => exact ⟨0, by simp, by simp [lw]⟩
  | add _ _ _ _ u v =>
    obtain ⟨a, a1, a2⟩ := u
    obtain ⟨b, b1, b2⟩ := v
    exact ⟨a + b, fun k o => (Finset.mem_union.1 (Finsupp.support_add o)).elim (a1 k) (b1 k), fun φ => by
      rw [lw, Finsupp.sum_add_index' (by simp) (by simp [add_smul])]; exact congrArg₂ (· + ·) (a2 φ) (b2 φ)⟩
  | smul c _ _ u =>
    obtain ⟨a, a1, a2⟩ := u
    exact ⟨c • a, fun k o => a1 k (Finsupp.support_smul o), fun φ => by
      rw [lw, Finsupp.sum_smul_index' (by simp), LinearMap.smul_apply, Submodule.coe_smul, a2, lw, Finsupp.smul_sum]; simp [mul_smul]⟩
theorem m2_r0 {A} (h : A ∈ Submodule.span ℂ_[p] (Set.range L)) : ∃ θ : MulAut Q →₀ ℂ_[p], (∀ k ∈ θ.support, k ∈ G) ∧ ∀ φ, (A φ).1 = lw θ φ.1 := m2_r1 hL (by simpa using h)
theorem m2_r2 {θ : MulAut Q →₀ ℂ_[p]} (h : ∀ k ∈ θ.support, k ∈ G) : ∃ A ∈ Submodule.span ℂ_[p] (Set.range L), ∀ φ, (A φ).1 = lw θ φ.1 :=
  ⟨∑ k ∈ θ.support.attach, θ k • L ⟨k, h k k.2⟩, sum_mem fun _ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), fun φ => by
    rw [lw, Finsupp.sum, ← Finset.sum_attach θ.support]; simp [hL]⟩
omit hL
omit [Group Q] in
theorem lie_apply_val_eq_bracket {A B : End ℂ_[p] X} {a b} (u : ∀ φ, (A φ).1 = a φ.1) (v : ∀ φ, (B φ).1 = b φ.1) (φ) : (⁅A, B⁆ φ).1 = br a b φ.1 := by simp [Ring.lie_def, br, u, v]
theorem derived_le_and_succ_and_mono (d : ℕ) : dr K d ≤ K ∧ dr K (d + 1) = ⁅dr K d, dr K d⁆ ∧ (K ≤ G → dr K d ≤ dr G d) := by
  have s : ∀ (K : Subgroup (MulAut Q)) d, dr K (d + 1) = ⁅dr K d, dr K d⁆ := fun K d => Subgroup.map_commutator ..
  refine ⟨Subgroup.map_subtype_le _, s K d, fun h => ?_⟩
  induction d with
  | zero => simpa [dr, ← MonoidHom.range_eq_map] using h
  | succ d ih => rw [s, s]; exact Subgroup.commutator_mono ih ih
theorem comp_inv_eq_and_log_eq_zero_of_comp_eq {φ : Q → ℂ_[p]} {k : MulAut Q} (h : φ ∘ k = φ) : φ ∘ ⇑k⁻¹ = φ ∧ lg k φ = 0 := ⟨funext fun y => by simpa using (congrFun h (k⁻¹ y)).symm, funext fun y => by
  have : ∀ n : ℕ, φ ((k ^ n) y) = φ y := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ']; exact (congrFun h _).trans ih
  simpa [lg, this] using tendsto_const_nhds.limUnder_eq⟩
variable (X) in
def m2S : Subgroup (MulAut Q) where
  carrier := {k | ∀ φ ∈ X, φ ∘ k ∈ X ∧ φ ∘ ⇑k⁻¹ ∈ X}
  mul_mem' u v φ m := ⟨(v _ (u φ m).1).1, (u _ (v φ m).2).2⟩
  one_mem' _ m := ⟨m, m⟩
  inv_mem' u φ m := (u φ m).symm
theorem m2_up {v : Q → ℂ_[p]} (s : IsVirtuallySolubleOn G (X : Set (Q → ℂ_[p]))) (i : (m2S (X ⊔ Submodule.span ℂ_[p] {v})).relIndex G ≠ 0) : IsVirtuallySolubleOn G (↑(X ⊔ Submodule.span ℂ_[p] {v}) : Set (Q → ℂ_[p])) := by
  obtain ⟨K, k1, d, k2, k3⟩ := s
  have sup : ∀ l ∈ X ⊔ Submodule.span ℂ_[p] {v}, ∃ m ∈ X, ∃ c : ℂ_[p], l = c • v + m := fun l h => by
    obtain ⟨m, u, _, o, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 o
    exact ⟨m, u, c, add_comm _ _⟩
  let F (Z : Submodule ℂ_[p] (Q → ℂ_[p])) (h : Z ≤ X) : Subgroup (MulAut Q) :=
    { carrier := {k | (∀ m ∈ X, m ∘ k = m) ∧ v ∘ k - v ∈ Z}
      mul_mem' := fun {a b} u w => ⟨fun m o => (congrArg (· ∘ b) (u.1 m o)).trans (w.1 m o), by
        have := add_mem (w.1 _ (h u.2) ▸ u.2 :) w.2
        exact (sub_add_sub_cancel (v ∘ ⇑(a * b)) (v ∘ b) v) ▸ this⟩
      one_mem' := ⟨fun _ _ => rfl, (sub_self v).symm ▸ zero_mem Z⟩
      inv_mem' := fun {a} u => ⟨fun m o => (comp_inv_eq_and_log_eq_zero_of_comp_eq (u.1 m o)).1, by
        convert neg_mem ((comp_inv_eq_and_log_eq_zero_of_comp_eq (u.1 _ (h u.2))).1.symm ▸ u.2 :) using 1
        ext y; simp⟩ }
  have c : ∀ (a b : MulAut Q) (α β : ℂ_[p]), ∀ m ∈ X, ∀ n ∈ X, (∀ m ∈ X, m ∘ a = m) → (∀ m ∈ X, m ∘ b = m) → v ∘ a = α • v + m → v ∘ b = β • v + n →
      (∀ m ∈ X, m ∘ ⇑(a * b * a⁻¹ * b⁻¹) = m) ∧ v ∘ ⇑(a * b * a⁻¹ * b⁻¹) - v = α • n + m - (β • m + n) := fun a b α β m m1 n n1 u w a1 b1 => by
    have q : ∀ m ∈ X, ∀ y, m (a y) = m y ∧ m (b y) = m y := fun m o y => ⟨congrFun (u m o) y, congrFun (w m o) y⟩
    have a2 y : v (a y) = α * v y + m y := congrFun a1 y
    have b2 y : v (b y) = β * v y + n y := congrFun b1 y
    refine ⟨fun l o => funext ((b * a).surjective.forall.2 fun y => by simp [q l o]), funext ((b * a).surjective.forall.2 fun y => ?_)⟩
    simp [q m m1, q n n1, a2, b2]; ring
  have D := fun d => derived_le_and_succ_and_mono (K := K ⊓ m2S (X ⊔ Submodule.span ℂ_[p] {v})) (G := K) d
  have d1 : dr _ (d + 1) ≤ F X le_rfl := (D d).2.1 ▸ Subgroup.commutator_le.2 fun a u b w => by
    obtain ⟨m, m1, α, a1⟩ := sup _ (((D d).1 u).2 v (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))).1
    obtain ⟨n, n1, β, b1⟩ := sup _ (((D d).1 w).2 v (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))).1
    exact (c a b α β m m1 n n1 (k3 a ((D d).2.2 inf_le_left u)) (k3 b ((D d).2.2 inf_le_left w)) a1 b1).imp_right fun o => Set.mem_of_eq_of_mem o (sub_mem (add_mem (X.smul_mem _ n1) m1) (add_mem (X.smul_mem _ m1) n1))
  have d2 : dr _ (d + 1 + 1) ≤ F ⊥ bot_le := (D (d + 1)).2.1.trans_le (Subgroup.commutator_le.2 fun a u b w => by
    have o := c a b 1 1 _ (d1 u).2 _ (d1 w).2 (d1 u).1 (d1 w).1 (by simp) (by simp)
    exact ⟨o.1, o.2.trans (by simp [add_comm])⟩)
  refine ⟨K ⊓ m2S (X ⊔ Submodule.span ℂ_[p] {v}), inf_le_left.trans k1, d + 1 + 1, Subgroup.relIndex_inf_ne_zero k2 i, fun k h l o => ?_⟩
  obtain ⟨m, m1, α, rfl⟩ := sup l o
  exact congrArg₂ (α • · + ·) (sub_eq_zero.1 (d2 h).2) ((d2 h).1 m m1)
end
variable (p G) in
def hasLogarithmsOnFiniteSets : Prop := ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ (W : Submodule ℂ_[p] (Q → ℂ_[p])) (ρ L : G → Module.End ℂ_[p] W), (∀ φ ∈ S, φ ∈ W) ∧ FiniteDimensional ℂ_[p] W ∧ (∀ φ ∈ W, IsPolynomialAlongLayer φ) ∧
  (∀ k φ, (ρ k φ).1 = φ.1 ∘ k.1 ∧ (L k φ).1 = lg k.1 φ.1 ∧ ∀ y, Filter.Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (φ.1 ((k.1 ^ p ^ n) y) - φ.1 y)) Filter.atTop (nhds (lg k.1 φ.1 y))) ∧ (∀ k k', L k * L k' - L k' * L k ∈ Submodule.span ℚ_[p] (Set.range L)) ∧
  ∀ (O : Subgroup Q) (θ : G →₀ ℂ_[p]), IsOpen (O : Set Q) → (∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → (θ.sum fun k a => a • lg k.1 l) = 0) → (θ.sum fun k a => a • L k) ∈ Submodule.span ℂ_[p] (L '' {k | k.1 ∈ HomologyTrivialStabilizer p G O})
theorem tendsto_smul_comp_pow_sub_log (H : hasLogarithmsOnFiniteSets p G) {φ : Q → ℂ_[p]} (h : IsPolynomialAlongLayer φ) {k} (m : k ∈ G) : Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ • (φ ∘ ⇑(k ^ p ^ n) - φ)) atTop (𝓝 (lg k φ)) := by
  obtain ⟨W, ρ, L, a, -, -, b, -⟩ := H {φ} (by simpa)
  exact tendsto_pi_nhds.2 (b ⟨k, m⟩ ⟨φ, a φ (by simp)⟩).2.2
variable [FiniteDimensional ℂ_[p] X] (hX : ∀ φ ∈ X, IsPolynomialAlongLayer φ)
include hX
theorem m2_w (H : hasLogarithmsOnFiniteSets p G) (S : Finset (Q → ℂ_[p])) (h : ∀ φ ∈ S, IsPolynomialAlongLayer φ) : ∃ (W : Submodule ℂ_[p] (Q → ℂ_[p])) (L : G → Module.End ℂ_[p] W), X ≤ W ∧ (∀ φ ∈ S, φ ∈ W) ∧ (∀ k φ, (L k φ).1 = lg k.1 φ.1) ∧
    (∀ k k', L k * L k' - L k' * L k ∈ Submodule.span ℂ_[p] (Set.range L)) ∧ ∀ O : Subgroup Q, IsOpen (O : Set Q) → (∀ l, IsZeroExtendedHom O l → l ∈ X) → ∀ A ∈ Submodule.span ℂ_[p] (Set.range L), (∀ l : W, l.1 ∈ X → A l = 0) →
      ∃ θ : MulAut Q →₀ ℂ_[p], (∀ k ∈ θ.support, k ∈ HomologyTrivialStabilizer p G O) ∧ ∀ φ, (A φ).1 = lw θ φ.1 := by
  obtain ⟨T, rfl⟩ := (Submodule.fg_iff_finiteDimensional X).2 inferInstance
  obtain ⟨W, ρ, L, a, -, -, b, c, d⟩ := H (S ∪ T) fun φ o => (Finset.mem_union.1 o).elim (h φ) fun o => hX φ (Submodule.subset_span o)
  have le : Submodule.span ℂ_[p] T ≤ W := Submodule.span_le.2 fun φ o => a φ (Finset.mem_union_right _ o)
  refine ⟨W, L, le, fun φ o => a φ (Finset.mem_union_left _ o), fun k φ => (b k φ).2.1, fun k k' => Submodule.span_le_restrictScalars ℚ_[p] ℂ_[p] _ (c k k'), fun O o m A u z => m2_r1 (fun k φ => (b k φ).2.1) ?_⟩
  obtain ⟨θ, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 u
  exact d O θ o fun l t => by simpa [Finsupp.sum, (b _ _).2.1] using congrArg Subtype.val (z ⟨l, le (m l t)⟩ (m l t))
theorem exists_log_operators_commutator_mem_span (H : hasLogarithmsOnFiniteSets p G) (s : ∀ k ∈ G, ∀ φ ∈ X, lg k φ ∈ X) : ∃ Λ : G → End ℂ_[p] X, (∀ k φ, (Λ k φ).1 = lg k.1 φ.1) ∧ ∀ k k', Λ k * Λ k' - Λ k' * Λ k ∈ Submodule.span ℂ_[p] (Set.range Λ) := by
  obtain ⟨W, L, a, -, b, c, -⟩ := m2_w hX H ∅ (by simp)
  obtain ⟨Λ, h⟩ : ∃ Λ : G → End ℂ_[p] X, ∀ k φ, (Λ k φ).1 = lg k.1 φ.1 := ⟨fun k => (W.subtype ∘ₗ L k ∘ₗ Submodule.inclusion a).codRestrict X fun φ => Set.mem_of_eq_of_mem (b k ⟨φ, a φ.2⟩) (s k k.2 φ φ.2), fun k φ => b k _⟩
  refine ⟨Λ, h, fun k k' => ?_⟩
  obtain ⟨θ, t1, t2⟩ := m2_r0 b (c k k')
  obtain ⟨A, m, t3⟩ := m2_r2 h t1
  rwa [show Λ k * Λ k' - Λ k' * Λ k = A from LinearMap.ext fun φ => Subtype.ext ((lie_apply_val_eq_bracket (h k) (h k') φ).trans ((lie_apply_val_eq_bracket (b k) (b k') ⟨φ, a φ.2⟩).symm.trans ((t2 _).trans (t3 φ).symm)))]
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {κ : E →* MulAut Q}
omit hX [FiniteDimensional ℂ_[p] X] [TopologicalSpace Q] in
theorem relIndex_range_ne_zero_of_eventually_mem (h : ∀ᶠ g in 𝓝 1, κ g ∈ K) : K.relIndex κ.range ≠ 0 := by
  have := (K.comap κ).quotient_finite_of_isOpen (Subgroup.isOpen_of_mem_nhds _ h)
  exact Subgroup.index_comap K κ ▸ Subgroup.index_ne_zero_of_finite
variable (cκ : Continuous fun z : E × Q => κ z.1 z.2) (H : hasLogarithmsOnFiniteSets p κ.range)
include cκ H
theorem m2_st (i : K.relIndex κ.range ≠ 0) (s : ∀ k ∈ K, ∀ φ ∈ X, φ ∘ k ∈ X) : ∀ k ∈ κ.range, ∀ φ ∈ X, lg k φ ∈ X := by
  rintro _ ⟨g, rfl⟩ φ m
  have cl := X.closed_of_finiteDimensional
  have c : ∀ φ ∈ X, Continuous fun g => φ ∘ κ g := fun φ m => continuous_pi fun y => (hX φ m).1.comp (cκ.comp (.prodMk_left y))
  have : ((m2S X).comap κ).FiniteIndex := ⟨Subgroup.index_comap _ κ ▸ fun z => i (Subgroup.relIndex_eq_zero_of_le_left (show K ≤ m2S X from fun k o φ m => ⟨s k o φ m, s _ (inv_mem o) φ m⟩) z)⟩
  have o := ((m2S X).comap κ).isOpen_of_isClosed_of_finiteIndex (isClosed_of_closure_subset fun z h φ m => closure_minimal (t := {g | φ ∘ κ g ∈ X ∧ φ ∘ ⇑(κ g)⁻¹ ∈ X}) (fun g (o : κ g ∈ m2S X) => o φ m)
    ((cl.preimage (c φ m)).inter (by simp only [← map_inv]; exact cl.preimage ((c φ m).comp continuous_inv))) h)
  have e : ∀ᶠ n : ℕ in atTop, g ^ p ^ n ∈ (m2S X).comap κ := by_contra fun n => by
    obtain ⟨z, z1, z2⟩ := o.isClosed_compl.isCompact.exists_mapClusterPt_of_frequently (not_eventually.1 n)
    refine z1 fun φ m => ?_
    have t := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (m2_p (p := p)).2).smul (tendsto_smul_comp_pow_sub_log H (hX φ m) ⟨g, rfl⟩)).add_const φ
    simp only [smul_inv_smul₀ (pow_ne_zero _ (m2_p (p := p)).1), sub_add_cancel, zero_smul, zero_add, ← map_pow] at t
    have : φ ∘ κ z = φ := eq_of_nhds_neBot ((z2.continuousAt_comp (c φ m).continuousAt).clusterPt.mono t)
    rw [(comp_inv_eq_and_log_eq_zero_of_comp_eq this).1, this]; exact ⟨m, m⟩
  exact cl.mem_of_tendsto (tendsto_smul_comp_pow_sub_log H (hX φ m) ⟨g, rfl⟩) (e.mono fun n o => X.smul_mem _ (sub_mem (map_pow κ g _ ▸ (o φ m).1) m))
theorem isVirtuallySolubleOn_of_isSolvable_log (s : ∀ g, ∀ φ ∈ X, φ ∘ κ g ∈ X) (𝔤 : LieSubalgebra ℂ_[p] (End ℂ_[p] X)) [LieAlgebra.IsSolvable 𝔤] (Λ : κ.range → 𝔤) (h : ∀ k φ, ((Λ k).1 φ).1 = lg k.1 φ.1) : IsVirtuallySolubleOn κ.range (X : Set (Q → ℂ_[p])) := by
  obtain ⟨M, m, mx⟩ := (wellFounded_gt (α := LieSubmodule ℂ_[p] 𝔤 X)).has_min {M | IsVirtuallySolubleOn κ.range (M.toSubmodule.map X.subtype : Set (Q → ℂ_[p]))} ⟨⊥, _, le_rfl, 0, by simp, by simp⟩
  by_cases t : M = ⊤
  · simpa [t] using m
  obtain ⟨v, N, n1, n2⟩ := m2_lie M t
  have e : N.toSubmodule.map X.subtype = M.toSubmodule.map X.subtype ⊔ Submodule.span ℂ_[p] {v.1} := by simp [n2, Submodule.map_span]
  refine (mx N ?_ n1).elim
  rw [Set.mem_ofPred_eq, e]
  refine m2_up m (relIndex_range_ne_zero_of_eventually_mem ?_)
  let ρ (g : E) : End ℂ_[p] X := (LinearMap.funLeft ℂ_[p] ℂ_[p] (κ g)).restrict (s g)
  have r : ∀ g (n : ℕ) φ, ((ρ g ^ n) φ).1 = φ.1 ∘ ⇑(κ g ^ n) := fun g n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun φ => by rw [pow_succ, End.mul_apply, ih, pow_succ']; rfl
  have := m2_op ρ (fun g => Λ ⟨κ g, g, rfl⟩) (o := 1) (LinearMap.ext fun φ => Subtype.ext (show φ.1 ∘ κ 1 = φ.1 by rw [map_one]; rfl))
    (fun φ => continuous_pi fun y => (hX _ φ.2).1.comp (cκ.comp (.prodMk_left y))) (fun g φ => by simpa only [r, h] using tendsto_smul_comp_pow_sub_log H (hX _ φ.2) ⟨g, rfl⟩) N fun g φ o => N.lie_mem o
  filter_upwards [this, (continuous_inv.tendsto' 1 1 inv_one).eventually this] with g a b
  rw [← e]
  rintro _ ⟨φ, o, rfl⟩
  exact ⟨⟨_, a φ o, rfl⟩, map_inv κ g ▸ ⟨_, b φ o, rfl⟩⟩
end ProPGrothendieck.VirtuallySolubleAction
