import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part13

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ}

theorem transcendental_of_liesOverDiscBoundary {y : F} (g : LiesOverDiscBoundary p w y) : Transcendental (Qb p) y := by
  intro hy
  have hd := IsAlgClosed.degree_eq_one_of_irreducible (Qb p) (minpoly.irreducible hy.isIntegral)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) y hd
  have := g.2 c
  rw [hc, sub_self, map_zero] at this
  have h1 : (1 : ℝ) ≤ max 1 ‖c‖ := le_max_left _ _
  linarith

omit [Fact p.Prime] [Algebra (Qb p) F] in
theorem nonarchimedean_add_eq_left_of_lt (na : IsNonarchimedean w) {x y : F} (h : w y < w x) : w (x + y) = w x := by
  apply le_antisymm
  · exact (na x y).trans (max_le le_rfl h.le)
  · by_contra hn
    have h2 := na (x + y) (-y)
    rw [add_neg_cancel_right, w.map_neg] at h2
    exact absurd h2 (not_le.2 (max_lt (not_le.1 hn) h))
end

section
variable {p : ℕ} [Fact p.Prime] (X : Fr p) {w : AbsoluteValue X.T.KK ℝ}

theorem hasValueOfConstant_tower {y : X.T.KK} (g : LiesOverDiscBoundary p w y) (a : X.T.KK) (a0 : a ≠ 0) : hasValueOfConstant (p := p) w a := by
  have := T.B.isAlgebraic_adjoin_branchedGaloisCover X.T (transcendental_of_liesOverDiscBoundary g)
  exact hasValueOfConstant_of_isAlgebraic g a a0

def valueInertiaSubgroup (nv : NormalizedValueCondition p w) (vg : ∀ a : X.T.KK, a ≠ 0 → hasValueOfConstant (p := p) w a) : Subgroup X.P where
  carrier := X.TowerInertiaSet w
  one_mem' := fun a _ => by simp
  mul_mem' := by
    intro d e hd he a ha
    have h1 : w (X.T.af e a) ≤ 1 := (inertia_preserves_val nv vg _ (X.T.lin.1 e) he a).le.trans ha
    have := ProPGrothendieck.CurveTowers.F.st_lt nv.1 (hd _ h1) (he a ha)
    rw [sub_add_sub_cancel] at this
    rwa [map_mul]
  inv_mem' := by
    intro d hd a ha
    have e1 : X.T.af d (X.T.af d⁻¹ a) = a := by
      rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
    have h1 : w (X.T.af d⁻¹ a) ≤ 1 := by
      rw [← inertia_preserves_val nv vg _ (X.T.lin.1 d) hd, e1]
      exact ha
    have := hd _ h1
    rwa [e1, ← w.map_neg, neg_sub] at this

theorem isClosed_inertia₂ (w : AbsoluteValue X.T.KK ℝ) : IsClosed (X.TowerInertiaSet w) := by
  have e : X.TowerInertiaSet w = ⋂ a, (fun d => X.T.af d a) ⁻¹' {b | w a ≤ 1 → w (b - a) < 1} := by
    ext d
    simp [Fr.TowerInertiaSet]
  rw [e]
  exact isClosed_iInter fun a => ⟨by rw [← Set.preimage_compl]; exact isLocallyConstant_orbit_map₃ X.T.lin a _⟩

theorem inertia_prime_pow_fixes (nv : NormalizedValueCondition p w) (vg : ∀ a : X.T.KK, a ≠ 0 → hasValueOfConstant (p := p) w a) {σ : X.P} (hσ : σ ∈ X.TowerInertiaSet w)
    (a : X.T.KK) : ∃ k, X.T.af (σ ^ p ^ k) a = a := by
  obtain ⟨m, m0, hm⟩ := exists_pos_action_pow_fixed X.T.lin σ a
  obtain ⟨k, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0.ne' p (Fact.out : p.Prime).ne_one
  refine ⟨k, ?_⟩
  have hτ : σ ^ p ^ k ∈ X.TowerInertiaSet w := (valueInertiaSubgroup X nv vg).pow_mem hσ _
  let T : Module.End (Qb p) X.T.KK :=
    { toFun := X.T.af (σ ^ p ^ k), map_add' := map_add _, map_smul' := fun c x => by
        show X.T.af (σ ^ p ^ k) (c • x) = c • X.T.af (σ ^ p ^ k) x
        rw [Algebra.smul_def, map_mul, X.T.lin.1, Algebra.smul_def] }
  have hT : ∀ (j : ℕ) b, (T ^ j) b = X.T.af ((σ ^ p ^ k) ^ j) b := by
    intro j
    induction j with
    | zero => intro b; simp
    | succ j ih =>
      intro b
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, map_mul, RingAut.mul_apply]
      rfl
  have n0 : (n : Qb p) ≠ 0 := Nat.cast_ne_zero.2 fun h => hn (h ▸ dvd_zero p)
  exact apply_eq_self_of_pow_apply_eq_of_no_eigenvalue T n n0 (fun z b hz z1 hb => inertia_no_eigenvalue_order_coprime nv vg _ (X.T.lin.1 _) hτ hn z b hz z1 hb) a
    (by rw [hT, ← pow_mul]; exact hm)

theorem aux_value_lemma_of_constant_values (nv : NormalizedValueCondition p w) (vg : ∀ a : X.T.KK, a ≠ 0 → hasValueOfConstant (p := p) w a) {σ : X.P} (hσ : σ ∈ X.TowerInertiaSet w)
    (A : Finset X.T.KK) : ∃ k, ∀ a ∈ A, X.T.af (σ ^ p ^ k) a = a := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a A _ ih =>
    obtain ⟨k1, h1⟩ := ih
    obtain ⟨k2, h2⟩ := inertia_prime_pow_fixes X nv vg hσ a
    refine ⟨k1 + k2, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · rw [add_comm, pow_add, pow_mul]
      exact action_pow_fixed_of_fixed h2 _
    · rw [pow_add, pow_mul]
      exact action_pow_fixed_of_fixed (h1 b hb) _

theorem inertia_isProP (nv : NormalizedValueCondition p w) (vg : ∀ a : X.T.KK, a ≠ 0 → hasValueOfConstant (p := p) w a)
    (U : OpenSubgroup (valueInertiaSubgroup X nv vg)) : ∃ e, U.toSubgroup.index = p ^ e :=
  exists_index_eq_prime_pow_of_pow_mem _ (isClosed_inertia₂ X w) (fun σ hσ O hO h1 => by
    obtain ⟨A, hA⟩ := exists_finset_stabilizer_subset_of_isOpen₂ X.T.lin X.T.inj O hO h1
    obtain ⟨k, hk⟩ := aux_value_lemma_of_constant_values X nv vg hσ A
    exact ⟨k, hA _ hk⟩) U
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
