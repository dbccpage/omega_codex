import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.DoubleCosets
import Gln.AutomorphicForms.GeneralLinear.SymmetricFunctions.Statement

open NumberField IsDedekindDomain RamanujanSelberg RamanujanBound.Statement Matrix

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.SatakeParameters

variable {E : Type} [Field E] [NumberField E] {n : ℕ} (v : Pl E)

theorem ex_max (loc : St_loc) {p : Mat n (Ad E) → Prop} : (∃ k, Max (adeleAt v 1) k ∧ p k) ↔ ∃ h ∈ maximalCompact n v, p (matrixAt v h).val :=
  ⟨fun ⟨_, hk, hp⟩ => let ⟨h, hh, e⟩ := (max_iff v loc _).1 hk; ⟨h, hh, e ▸ hp⟩, fun ⟨h, hh, hp⟩ => ⟨_, (max_iff v loc _).2 ⟨h, hh, rfl⟩, hp⟩⟩
theorem all_max (loc : St_loc) {p : Mat n (Ad E) → Prop} : (∀ k, Max (adeleAt v 1) k → p k) ↔ ∀ h ∈ maximalCompact n v, p (matrixAt v h).val :=
  ⟨fun H h hh => H _ ((max_iff v loc _).2 ⟨h, hh, rfl⟩), fun H _ hk => let ⟨h, hh, e⟩ := (max_iff v loc _).1 hk; e ▸ H h hh⟩
theorem mul_J (g h : GL (Fin n) (v.adicCompletion E)) : mul (matrixAt v g).val (matrixAt v h).val = (matrixAt v (g * h)).val := by
  rw [map_mul]; exact mul_eq _ _

theorem reps_iff (loc : St_loc) (t : GL (Fin n) (v.adicCompletion E)) {r : ℕ} (y : Fin r → GL (Fin n) (v.adicCompletion E)) :
    Reps (adeleAt v 1) (matrixAt v t).val (fun i => (matrixAt v (y i)).val) ↔
    (Function.Injective fun i => (QuotientGroup.mk (y i) : _ ⧸ maximalCompact n v)) ∧
      Set.range (fun i => (QuotientGroup.mk (y i) : _ ⧸ maximalCompact n v)) = MulAction.orbit (maximalCompact n v) (QuotientGroup.mk t : _ ⧸ maximalCompact n v) := by
  rw [← reps_grp]
  refine and_congr (forall_congr' fun i => ?_) ((all_max v loc).trans (forall₂_congr fun k _ => exists_congr fun i => ?_))
  · refine (exists_congr fun k => exists_and_left).trans ((ex_max v loc).trans (exists_congr fun k => and_congr_right' ((ex_max v loc).trans ?_)))
    refine exists_congr fun k' => and_congr_right' ?_
    rw [mul_J, mul_J]; exact J_inj v
  · have (j : Fin r) : (∃ k', Max (adeleAt v 1) k' ∧ mul (matrixAt v k).val (matrixAt v t).val = mul (matrixAt v (y j)).val k') ↔ ∃ k' ∈ maximalCompact n v, k * t = y j * k' := by
      refine (ex_max v loc).trans (exists_congr fun k' => and_congr_right' ?_)
      rw [mul_J, mul_J]; exact J_inj v
    exact and_congr (this i) (forall_congr' fun j => imp_congr_left (this j))

theorem reps_ex (loc : St_loc) {t : GL (Fin n) (v.adicCompletion E)} {r : ℕ} {x : Fin r → Mat n (Ad E)} (h : Reps (adeleAt v 1) (matrixAt v t).val x) :
    ∃ y : Fin r → GL (Fin n) (v.adicCompletion E), x = fun i => (matrixAt v (y i)).val := by
  have (i : Fin r) : ∃ y, x i = (matrixAt v y).val := by
    obtain ⟨_, _, h1, h2, e⟩ := h.1 i
    obtain ⟨k, -, rfl⟩ := (max_iff v loc _).1 h1
    obtain ⟨k', -, rfl⟩ := (max_iff v loc _).1 h2
    exact ⟨_, by rw [e, mul_J, mul_J]⟩
  choose y hy using this
  exact ⟨y, funext hy⟩

theorem dia_ite_eq_matrixAt_heckeMatrix (ϖ : (v.adicCompletion E)ˣ) (j : ℕ) :
    (diagonalMatrix fun a => if a.val < j then 1 + -adeleAt v 1 + adeleAt v ϖ.1 else 1 : Mat n (Ad E)) = (matrixAt v (heckeMatrix ϖ j)).val := by
  have e : (heckeMatrix ϖ j : GL (Fin n) _).val = diagonal fun a => if a.val < j then ϖ.1 else 1 := congrArg diagonal (funext fun a => apply_ite Units.val _ _ _)
  rw [M_val, e, M, ← diagonal_one, ← diagonal_one, diagonal_sub, diagonal_map (map_zero _), diagonal_add]
  refine congrArg diagonal (funext fun a => ?_)
  split_ifs
  · rw [map_sub]; ring
  · simp

theorem fin (cos : SymmetricFunctions.St_cos) {ϖ : (v.adicCompletion E)ˣ} (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) {j : ℕ} (hj : j ≤ n) :
    (MulAction.orbit (maximalCompact n v) (QuotientGroup.mk (heckeMatrix ϖ j) : _ ⧸ maximalCompact n v)).Finite := by
  classical
  have e : (heckeMatrix ϖ j : GL (Fin n) _) = RamanujanSelberg.blockScalarDiagonal j ϖ := Units.ext (congrArg diagonal (funext fun a => apply_ite Units.val _ _ _))
  obtain ⟨U, -, h⟩ := cos E v n j ϖ hϖ hj
  rw [e]
  refine Set.Finite.of_surjOn _ h.surjOn (((Set.finite_univ.prod (Finset.univ.biUnion U).finite_toSet)).subset fun x hx => ⟨trivial, ?_⟩)
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx.2⟩)

theorem sum_J {φ : Mat n (Ad E) → ℂ} (g : G E n) {r : ℕ} (y : Fin r → GL (Fin n) (v.adicCompletion E)) :
    sum (List.ofFn fun i => φ (mul g.val (matrixAt v (y i)).val)) = ∑ i, φ (g * matrixAt v (y i)).val := by
  rw [sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => congrArg φ (mul_eq _ _)

theorem sat (cos : SymmetricFunctions.St_cos) (loc : St_loc) : St_sat := by
  intro E _ _ n v φ α
  have S (u : IsUnramified v fun g : G E n => φ g.val) (g : G E n) : ∀ a, ∀ k ∈ maximalCompact n v, φ (g * matrixAt v (a * k)).val = φ (g * matrixAt v a).val :=
    fun a k hk => by rw [map_mul, ← mul_assoc]; exact u k hk _
  constructor
  · rintro ⟨h1, h2⟩
    have u : IsUnramified v fun g : G E n => φ g.val := fun k hk g =>
      (congrArg φ (mul_eq _ _).symm).trans (h1 _ _ ((max_iff v loc _).2 ⟨k, hk, rfl⟩) ((inv_iff _).2 g.isUnit))
    refine ⟨u, fun ϖ hϖ j j1 jn g => ?_⟩
    obtain ⟨r, y, a1, a2⟩ := ex_grp _ _ (fin v cos hϖ jn)
    have := h2 _ ((loc E v _).2.2.2 ⟨ϖ, hϖ, rfl⟩) j j1 jn r _ ((dia_ite_eq_matrixAt_heckeMatrix v ϖ j).symm ▸ (reps_iff v loc _ y).2 ⟨a1, a2⟩) _ ((inv_iff _).2 g.isUnit)
    rw [sum_J, pow_eq, esym_ofFn] at this
    exact (sum_grp _ _ a1 a2 (f := fun a => φ (g * matrixAt v a).val) (S u g)).trans this
  · rintro ⟨u, h2⟩
    refine ⟨fun k g hk hg => ?_, fun p hp j j1 jn r x hx g hg => ?_⟩
    · obtain ⟨k, hk', rfl⟩ := (max_iff v loc _).1 hk
      obtain ⟨g, rfl⟩ := (inv_iff _).1 hg
      exact (congrArg φ (mul_eq _ _)).trans (u k hk' g)
    · obtain ⟨ϖ, hϖ, rfl⟩ := (loc E v _).2.2.1 hp
      obtain ⟨g, rfl⟩ := (inv_iff _).1 hg
      rw [dia_ite_eq_matrixAt_heckeMatrix] at hx
      obtain ⟨y, rfl⟩ := reps_ex v loc hx
      obtain ⟨a1, a2⟩ := (reps_iff v loc _ y).1 hx
      rw [sum_J, pow_eq, esym_ofFn]
      exact (sum_grp _ _ a1 a2 (f := fun a => φ (g * matrixAt v a).val) (S u g)).symm.trans (h2 ϖ hϖ j j1 jn g)

theorem main : SymmetricFunctions.St_cos → RamanujanBridge.St_loc → RamanujanBridge.St_sat := sat

end GeneralLinearForms.RamanujanBridge.SatakeParameters
