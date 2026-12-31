import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.ColumnEntries
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Tower.Coefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.NeighbourhoodVolume.FinitePlaceNets
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.SameField.CharactersOfDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation

section pure
variable {R : Type} [CommRing R] {m : ℕ}

theorem col_inv (x : Fin m → R) : (col m x : GL (Fin (m + 1)) R)⁻¹ = col m (-x) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← col_add, add_neg_cancel, col_zero]

theorem dec (hm : MatApi R (m + 1)) (p : GL (Fin (m + 1)) R) (hp : IsUnipotentFromRow m p) : ∃ (h0 : GL (Fin m) R) (x : Fin m → R),
    p = col m x * up m.le_succ h0 ∧ (∀ i j : Fin m, h0.val i j = p.val i.castSucc j.castSucc) ∧
    (∀ i j : Fin m, h0.inv i j = p.inv i.castSucc j.castSucc) ∧ ∀ i : Fin m, x i = p.val i.castSucc (Fin.last m) := by
  obtain ⟨y, a, hy, rfl⟩ := (hm.qz m m.le_succ p).1 hp
  obtain ⟨x, y', hy', rfl⟩ := hm.zc m y hy
  have e1 : y' = 1 := (hm.z0 y').2.2.2.1.1 hy'
  subst e1
  rw [one_mul]
  refine ⟨a, x, rfl, fun i j => ?_, fun i j => ?_, fun i => ?_⟩
  · rw [Units.val_mul, col_mul, up_apply, dif_pos ⟨i.2, j.2⟩, dif_pos (show (i.castSucc).val < m from i.2)]
    rw [Finset.sum_eq_zero, mul_zero, add_zero]; · rfl
    intro c _
    split_ifs with hc
    · rw [up_apply, dif_neg (by omega), if_neg]
      intro e; rw [e] at hc; exact absurd hc (ne_of_lt j.2)
    · rfl
  · show a.inv i j = ((col m x * up m.le_succ a)⁻¹ : GL (Fin (m + 1)) R).val i.castSucc j.castSucc
    rw [_root_.mul_inv_rev, col_inv, ← map_inv, Units.val_mul, mul_col, if_neg (show ¬ (j.castSucc).val = m from ne_of_lt j.2), add_zero, up_apply, dif_pos ⟨i.2, j.2⟩]
    rfl
  · rw [Units.val_mul, col_mul, up_apply, dif_neg (by simp), if_neg (ne_of_lt (Fin.castSucc_lt_last i)), zero_add,
      dif_pos (show (i.castSucc).val < m from i.2), Finset.sum_eq_single (Fin.last m)]
    · rw [if_pos (Fin.val_last m), up_apply, dif_neg (by simp), if_pos rfl, mul_one]; rfl
    · intro c _ hc
      rw [if_neg]; intro e; exact hc (Fin.ext e)
    · simp

theorem lst_map_sub {α : Type} [AddCommGroup α] (x y : Fin m → α) : lastEntry (x - y) = lastEntry x - lastEntry y := by
  unfold lastEntry
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

theorem map_lastEntry {α β : Type} [AddCommMonoid α] [AddCommMonoid β] (f : α →+ β) (x : Fin m → α) : f (lastEntry x) = lastEntry (f ∘ x) := by
  unfold lastEntry
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

theorem lastRow_unipotent_mul₇ (hm : MatApi R m) (y g : GL (Fin m) R) (hy : Uni y) : lastRow₄ (y * g) = lastRow₄ g := by
  rcases m.eq_zero_or_pos with h0 | h0
  · subst h0; funext i; exact i.elim0
  · have h1 : lastRow₄ y = lastRow₄ 1 := ((hm.z0 y).2.2.2.2.2.1 h0).1 fun a b _ hab => hy a b hab
    rw [hm.lrow, h1, ← hm.lrow, one_mul]
end pure

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem cof (T : Finset (Pl k)) (P : Pl k → Prop) (h : ∀ v ∉ T, P v) : ∀ᶠ v in cofinite, P v := by
  rw [Filter.eventually_cofinite]
  exact T.finite_toSet.subset fun v hv => by_contra fun hc => hv (h v hc)

theorem small (B : AdeleComponentProperties k) (v : Pl k) (ε : ℝ) (hε : 0 < ε) : ∃ t : (v.adicCompletion k)ˣ, ‖t.val‖ ≤ 1 ∧ ‖t.val‖ ≤ ε := by
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.unif_exists v
  have hlt : ‖ϖ.val‖ < 1 := by
    by_contra hc
    have h1 : ‖(1 : v.adicCompletion k)‖ ≤ ‖ϖ.val‖ := by simpa using hc
    rw [((B.nrm v 1).2.2 ϖ.val).1, hϖ, map_one, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    omega
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨ϖ ^ j, ?_, ?_⟩
  · rw [Units.val_pow_eq_pow_val, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hlt.le
  · rw [Units.val_pow_eq_pow_val, norm_pow]; exact hj.le

theorem exists_modulus_norm_le (B : AdeleComponentProperties k) (T : Finset (Pl k)) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : (Ad k)ˣ, IsModulus₂ (↑T) M ∧ ∀ v ∈ T, ‖pv v M.val‖ ≤ ε := by
  choose t ht1 ht2 using fun v : Pl k => small B v ε hε
  let f : ∀ v : Pl k, (v.adicCompletion k)ˣ := fun v => if v ∈ T then t v else 1
  obtain ⟨x, hx1, hx2⟩ := B.ex 1 (fun v => (f v).val) (cof T _ fun v hv => by simp [f, hv])
  obtain ⟨y, hy1, hy2⟩ := B.ex 1 (fun v => ((f v)⁻¹).val) (cof T _ fun v hv => by simp [f, hv])
  refine ⟨⟨x, y, B.ext _ _ (by simp [hx1, hy1]) fun v => by simp [hx2, hy2],
    B.ext _ _ (by simp [hx1, hy1]) fun v => by simp [hx2, hy2]⟩, ⟨hx1, fun v => ?_, fun v hv => ?_⟩, fun v hv => ?_⟩
  · show ‖pv v x‖ ≤ 1
    rw [hx2]; by_cases hv : v ∈ T
    · simpa [f, hv] using ht1 v
    · simp [f, hv]
  · show ‖pv v x‖ = 1
    have hv' : v ∉ T := hv
    rw [hx2]; simp [f, hv']
  · show ‖pv v x‖ ≤ ε
    rw [hx2]; simpa [f, hv] using ht2 v

theorem exists_adele_truncation (B : AdeleComponentProperties k) (T : Finset (Pl k)) (z : Ad k) :
    ∃ z' : Ad k, pinf z' = 0 ∧ ∀ v, pv v z' = if v ∈ T then pv v z else 0 :=
  B.ex 0 _ (cof T _ fun v hv => by simp [hv])

theorem exists_adelicGL_truncation (Cm : AdelicGLComponentProperties k m) (T : Finset (Pl k)) (g : G k m) :
    ∃ y : G k m, glInfiniteComponent y = 1 ∧ ∀ v, gv v y = if v ∈ T then gv v g else 1 :=
  Cm.ex 1 _ (cof T _ fun v hv => by simp [hv, one_mem])

theorem localComponent_rat_val (v : Pl k) (g : GL (Fin m) k) (a b : Fin m) :
    (gv v (rat g)).val a b = pv v (algebraMap k (Ad k) (g.val a b)) := rfl
theorem localComponent_rat_inv (v : Pl k) (g : GL (Fin m) k) (a b : Fin m) :
    (gv v (rat g)).inv a b = pv v (algebraMap k (Ad k) (g.inv a b)) := rfl

end GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance
