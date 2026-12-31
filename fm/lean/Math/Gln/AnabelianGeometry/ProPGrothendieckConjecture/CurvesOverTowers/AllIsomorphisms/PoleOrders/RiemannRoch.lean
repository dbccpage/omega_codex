import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FunctionWithOnePole

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical
theorem relIndex_eq_relIndex_of_transitive {G : Type} [Group G] {J K H : Subgroup G} (kh : K ≤ H) (h : ∀ g ∈ H, ∃ s ∈ J, g * s ∈ K) : J.relIndex H = J.relIndex K := by
  refine (Nat.card_eq_of_bijective _ ⟨(Subgroup.quotientSubgroupOfEmbeddingOfLE J kh).injective, fun q => ?_⟩).symm
  induction q using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨s, a, b⟩ := h g g.2
    refine ⟨QuotientGroup.mk ⟨_, b⟩, ?_⟩
    rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk]
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using a)
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem one_le_dim_riemannRochSpace_of_mem {D : Dv k F} {f : F} (m : f ∈ RiemannRochSubspace₄ D) (f0 : f ≠ 0) : 1 ≤ dm k (LL D) := by
  have := riemannRochSpace_finiteDimensional D
  rw [dim_eq_finrank_riemannRochSpace]
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨f, m⟩, fun e => f0 (congrArg Subtype.val e)⟩
theorem dim_riemannRochSpace_add_single_le (E : Dv k F) (P : Place k F) : dm k (LL (E + Finsupp.single P 1)) ≤ dm k (LL E) + 1 := by
  have a : dm k (WW (E + Finsupp.single P 1)) ≤ dm k (WW E) := by
    have := finiteDimensional_WS E
    rw [dm_WW_eq_finrank_WS, dm_WW_eq_finrank_WS]
    refine Submodule.finrank_mono fun ω m => ?_
    rw [mem_formSubspaceOfDivisor_iff] at m ⊢
    refine m.imp id fun m V => le_trans ?_ (m V)
    rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> simp
  have r := riemann_roch₂ E
  have r' := riemann_roch₂ (E + Finsupp.single P 1)
  rw [deg_add, deg_single] at r'
  omega
def twoPointDivisor (P P' : Place k F) (n m : ℕ) : Dv k F := Finsupp.single P (n : ℤ) + Finsupp.single P' (-(m : ℤ))
theorem mem_riemannRochSpace_twoPointDivisor {P P' : Place k F} (ne : P ≠ P') {n m : ℕ} {h : F} (a : (m : ℤ) ≤ ord P' h) (b : -(n : ℤ) ≤ ord P h) (c : ∀ V, V ≠ P → 0 ≤ ord V h) : h ∈ RiemannRochSubspace₄ (twoPointDivisor P P' n m) := by
  refine (mem_riemannRochSpace_iff₆ _ _).2 (.inr fun V => ?_)
  rw [twoPointDivisor, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases e : P = V
  · subst e
    simpa [ne.symm] using b
  by_cases e' : P' = V
  · subst e'
    simpa [e] using a
  simpa [e, e'] using c V (Ne.symm e)
theorem exists_function_one_pole_maximal_zero {P P' : Place k F} (ne : P ≠ P') (N : ℕ) : ∃ (f : F) (m n : ℕ), f ≠ 0 ∧ N ≤ m ∧ 1 ≤ m ∧ n ≤ m + gen k F ∧ ord P' f = m ∧ -(n : ℤ) ≤ ord P f ∧ ord P f < 0 ∧ (∀ V, V ≠ P → 0 ≤ ord V f) ∧
    ∀ h : F, (m : ℤ) ≤ ord P' h → -(n : ℤ) ≤ ord P h → (∀ V, V ≠ P → 0 ≤ ord V h) → ∃ c : k, h = algebraMap k F c * f := by
  obtain ⟨n, hn⟩ : ∃ n, n = max N 1 + gen k F := ⟨_, rfl⟩
  have dg : ∀ m, deg (twoPointDivisor P P' n m) = n - m := fun m => by rw [twoPointDivisor, deg_add, deg_single, deg_single]; ring
  let Q : ℕ → Prop := fun m => 1 ≤ dm k (LL (twoPointDivisor P P' n m))
  have q0 : Q (max N 1) := by
    have := riemann_roch₂ (twoPointDivisor P P' n (max N 1))
    rw [dg] at this
    show 1 ≤ _
    omega
  have qb : ∀ m, Q m → m ≤ n := fun m q => by
    by_contra l
    have := dim_riemannRoch_eq_zero_of_deg_neg (dg m ▸ (by omega) : deg (twoPointDivisor P P' n m) < 0)
    have : 1 ≤ dm k (LL (twoPointDivisor P P' n m)) := q
    omega
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.findGreatest Q n := ⟨_, rfl⟩
  have qm : Q m := hm ▸ Nat.findGreatest_spec (qb _ q0) q0
  have le : max N 1 ≤ m := hm ▸ Nat.le_findGreatest (qb _ q0) q0
  have nq : ¬ Q (m + 1) := fun q => by
    have := Nat.le_findGreatest (qb _ q) q
    omega
  have st : twoPointDivisor P P' n m = twoPointDivisor P P' n (m + 1) + Finsupp.single P' 1 := by
    rw [twoPointDivisor, twoPointDivisor, add_assoc, ← Finsupp.single_add]
    congr 2
    push_cast
    ring
  have d1 : dm k (LL (twoPointDivisor P P' n m)) = 1 := by
    have := dim_riemannRochSpace_add_single_le (twoPointDivisor P P' n (m + 1)) P'
    rw [← st] at this
    have : 1 ≤ dm k (LL (twoPointDivisor P P' n m)) := qm
    have : ¬ 1 ≤ dm k (LL (twoPointDivisor P P' n (m + 1))) := nq
    omega
  rw [dim_eq_finrank_riemannRochSpace] at d1
  obtain ⟨⟨f, fm⟩, f0, sp⟩ := finrank_eq_one_iff'.1 d1
  replace f0 : f ≠ 0 := fun e => f0 (Subtype.ext e)
  have o := ((mem_riemannRochSpace_iff₆ _ _).1 fm).resolve_left f0
  have oP : -(n : ℤ) ≤ ord P f := by simpa [twoPointDivisor, ne.symm] using o P
  have oP' : (m : ℤ) ≤ ord P' f := by simpa [twoPointDivisor, ne] using o P'
  have oV : ∀ V, V ≠ P → 0 ≤ ord V f := fun V e => by
    by_cases e' : V = P'
    · subst e'
      omega
    simpa [twoPointDivisor, Ne.symm e, Ne.symm e'] using o V
  refine ⟨f, m, n, f0, by omega, by omega, by omega, le_antisymm ?_ oP', oP, ?_, oV, fun h a b c => ?_⟩
  · by_contra l
    exact nq (one_le_dim_riemannRochSpace_of_mem (mem_riemannRochSpace_twoPointDivisor ne (by push_cast; omega) oP oV) f0)
  · by_contra l
    have := one_le_dim_riemannRochSpace_of_mem (mem_riemannRochSpace_twoPointDivisor (n := 0) ne oP' (by simpa using l) oV) f0
    have := dim_riemannRoch_eq_zero_of_deg_neg (D := twoPointDivisor P P' 0 m) (by rw [twoPointDivisor, deg_add, deg_single, deg_single]; push_cast; omega)
    omega
  · obtain ⟨c, e⟩ := sp ⟨h, mem_riemannRochSpace_twoPointDivisor ne a b c⟩
    exact ⟨c, by rw [← Algebra.smul_def]; exact (congrArg Subtype.val e).symm⟩
end ProPGrothendieck.CurvesOverTowers
