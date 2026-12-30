import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.MirabolicDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries
open GeneralLinearForms.Proofs₂.ColumnsBlocksConjugation

open GeneralLinearForms.Proofs₂.MirabolicTowerConvergence

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem lastRow_apply₃ {R : Type} [CommRing R] (g : GL (Fin m) R) (i : Fin m) :
    lastRow₄ g i = ∑ a : Fin m, if a.val + 1 = m then g.val a i else 0 := by
  unfold lastRow₄ lastEntry
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl

theorem bdd (Cm : AdelicGLComponentProperties k m) (T : Finset (Pl k)) (c : k) (C : Set (G k m)) (hC : IsCompact C) : ∃ Bd : ℝ, 0 < Bd ∧
    ∀ x ∈ C, ∀ v ∈ T, ∀ i, ‖pv v (algebraMap k (Ad k) c)‖ * ‖lastRow₄ (gv v x) i‖ ≤ Bd := by
  let f : G k m → ℝ := fun x => ∑ v ∈ T, ∑ i, ‖pv v (algebraMap k (Ad k) c)‖ * ‖lastRow₄ (gv v x) i‖
  have hf : Continuous f := by
    refine continuous_finsetSum _ fun v _ => continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_norm.comp ?_)
    simp_rw [lastRow_apply₃]
    refine continuous_finsetSum _ fun a _ => ?_
    split_ifs
    · exact (Units.continuous_val.comp (Cm.cont.2.2 v)).matrix_elem a i
    · exact continuous_const
  obtain ⟨Bd, hBd⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|Bd| + 1, by positivity, fun x hx v hv i => ?_⟩
  have h1 : ‖pv v (algebraMap k (Ad k) c)‖ * ‖lastRow₄ (gv v x) i‖ ≤ ∑ i, ‖pv v (algebraMap k (Ad k) c)‖ * ‖lastRow₄ (gv v x) i‖ :=
    Finset.single_le_sum (f := fun i => ‖pv v (algebraMap k (Ad k) c)‖ * ‖lastRow₄ (gv v x) i‖) (fun _ _ => by positivity) (Finset.mem_univ i)
  have h2 : (∑ i, ‖pv v (algebraMap k (Ad k) c)‖ * ‖lastRow₄ (gv v x) i‖) ≤ f x :=
    Finset.single_le_sum (f := fun v : Pl k => ∑ i, ‖pv v (algebraMap k (Ad k) c)‖ * ‖lastRow₄ (gv v x) i‖)
      (fun _ _ => by positivity) hv
  have h3 := hBd x hx
  have h4 := le_abs_self Bd
  have h5 := le_abs_self (f x)
  rw [Real.norm_eq_abs] at h3
  linarith

theorem W_col (hA : MatApi (Ad k) (m + 1)) {T : Finset (Pl k)} {c : k} {W : G k (m + 1) → ℂ} (hW : Fam T c W) (X Z : Fin m → Ad k)
    (hZ1 : ∀ i, pinf (Z i) = 0) (hZ2 : ∀ i v, pv v (Z i) = if v ∈ T then pv v (X i) else 0) (g : G k (m + 1)) :
    W (col m X * g) = psi (algebraMap k _ c * lastEntry (X - Z)) * W g := by
  have e1 : W (col m X * g) = W (col m (X - Z) * g) := by
    refine hW.1 _ _ ?_ fun v hv => ?_
    · rw [map_mul, map_mul]; congr 1
      show GeneralLinearGroup.map pinf _ = GeneralLinearGroup.map pinf _
      rw [(hA.map _ pinf).1, (hA.map _ pinf).1]; congr 1; funext i; simp [hZ1]
    · rw [map_mul, map_mul]; congr 1
      show GeneralLinearGroup.map (pv v) _ = GeneralLinearGroup.map (pv v) _
      rw [(hA.map _ (pv v)).1, (hA.map _ (pv v)).1]; congr 1; funext i; simp [hZ2, hv]
  have e2 : ∀ v ∈ T, gv v (col m (X - Z) : G k (m + 1)) = 1 := by
    intro v hv
    show GeneralLinearGroup.map (pv v) _ = 1
    rw [(hA.map _ (pv v)).1, ← col_zero m]; congr 1; funext i; simp [hZ2, hv]
  rw [e1, hW.2 _ g (hA.col m _ 0).1.1 e2, (hA.col m (X - Z) 0).2.2 0]
  rcases m.eq_zero_or_pos with h | h
  · subst h; simp [lastEntry]
  · rw [if_pos ⟨h, m.lt_succ_self⟩]

theorem psi_one (hψ : St_psi) (ξ : k) (w : Ad k) (hw : IsIntegralAdele₂ w) (hw0 : pinf w = 0) : psi (algebraMap k _ ξ - w) = 1 := by
  have h := (hψ k).1 (algebraMap k _ ξ - w) w
  rw [sub_add_cancel, (hψ k).2.2.2.1, (hψ k).2.2.2.2 w hw, hw0] at h
  have e : ee (0 : EE k) = 1 := by simp [ee]
  rw [e, mul_one] at h
  exact h.symm

theorem unipotent_localComponent₂ (v : Pl k) (y : G k m) (hy : Uni y) : Uni (gv v y) := by
  intro a b hab
  show pv v (y.val a b) = _
  rw [hy a b hab]; split_ifs <;> simp

theorem apart (Cm : AdelicGLComponentProperties k m) (Cm1 : AdelicGLComponentProperties k (m + 1)) {T : Finset (Pl k)} {c : k} {a : G k m → ℂ} (ha : IsWhittakerTypeWeight T c a) {Ma M : (Ad k)ˣ}
    (hMa : Lev (↑T) Ma a) (hM1 : ∀ v ∈ T, ‖pv v M.val‖ ≤ ‖pv v Ma.val‖) (p : GL (Fin (m + 1)) k) (h0 : GL (Fin m) k)
    (e1 : ∀ i j : Fin m, h0.val i j = p.val i.castSucc j.castSucc) (e2 : ∀ i j : Fin m, h0.inv i j = p.inv i.castSucc j.castSucc)
    (hc : Cong T M (rat p)) (γ : GL (Fin m) k) : a (rat (γ * h0)) = a (rat γ) := by
  obtain ⟨y, hy1, hy2⟩ := exists_adelicGL_truncation Cm T (rat h0)
  have e : a (rat γ * rat h0) = a (rat γ * y) := ha.dep _ _ fun v hv => by rw [map_mul, map_mul, hy2, if_pos hv]
  rw [map_mul, e]
  refine hMa y _ ⟨by rw [hy1]; simp, fun v hv => by rw [hy2, if_neg (by simpa using hv)], fun v => ?_⟩
  by_cases hv : v ∈ T
  · rw [hy2, if_pos hv]
    have hk := (Cm1.ko v _).1 (hc v hv).1
    refine ⟨(Cm.ko v _).2 fun i j => ⟨?_, ?_⟩, fun i j => ?_⟩
    · rw [localComponent_rat_val, e1, ← localComponent_rat_val]; exact (hk _ _).1
    · rw [localComponent_rat_inv, e2, ← localComponent_rat_inv]; exact (hk _ _).2
    · refine le_trans ?_ (hM1 v hv)
      have := (hc v hv).2 i.castSucc j.castSucc
      rw [Matrix.sub_apply, localComponent_rat_val, ← e1, ← localComponent_rat_val] at this
      rw [Matrix.sub_apply]
      simpa [one_apply] using this
  · rw [hy2, if_neg hv]
    exact ⟨one_mem _, fun i j => by simp⟩

end GeneralLinearForms.Proofs₂.MirabolicCongruenceInvariance
