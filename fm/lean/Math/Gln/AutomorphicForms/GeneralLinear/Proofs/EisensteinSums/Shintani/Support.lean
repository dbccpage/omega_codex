import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.Shintani.AllPlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinShintaniFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_pi (hq : NumberFieldPlaces.St_q1) (hb : AdeleComponentProperties k) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (h : Unif v ϖ) {e : ℤ} (he : 0 ≤ e) : ‖(ϖ ^ e).val‖ ≤ 1 := by
  have h1 : ‖ϖ.val‖ ≤ 1 := by
    rw [((hb.nrm v ϖ.val).2.1 1).1 h, _root_.zpow_neg_one]
    exact inv_le_one_of_one_le₀ (by have := (hq k).1 v; linarith)
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le he
  rw [zpow_natCast, Units.val_pow_eq_pow_val, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h1

theorem dom (hq : NumberFieldPlaces.St_q1) (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (hm : St_mat) {X : LocalChoiceData₂ k n} (hX : X.Ok) {x : G k n} (hx : glInfiniteComponent x = 1)
    (an : ∀ v, gv v x ∉ KO v n → Antitone (X.lf v (gv v x))) : Dom x := by
  have f0 : ∀ v, ∃ (yv : GL (Fin n) (v.adicCompletion k)) (lv : Fin n → ℤ) (κv : GL (Fin n) (v.adicCompletion k)), Uni yv ∧ κv ∈ KO v n ∧
      gv v x = yv * dg (fun j => X.ϖ v ^ lv j) * κv ∧ Antitone lv ∧ (gv v x ∈ KO v n → yv = 1 ∧ lv = 0) := by
    intro v
    by_cases h : gv v x ∈ KO v n
    · exact ⟨1, 0, gv v x, fun a b _ => by simp [Matrix.one_apply], h, by simp [diagonal_const_one], fun _ _ _ => le_rfl, fun _ => ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, _, (hX.dec v _).1, (hX.dec v _).2.1, (hX.dec v _).2.2, an v h, fun h' => absurd h' h⟩
  choose yv lv κv f1 f2 f3 f4 f5 using f0
  have ev : ∀ᶠ v in cofinite, gv v x ∈ KO v n := hc.ae x
  obtain ⟨y, y0, y1⟩ := hc.ex 1 yv (ev.mono fun v h => by rw [(f5 v h).1]; exact one_mem _)
  obtain ⟨κ, κ0, κ1⟩ := hc.ex 1 κv (Eventually.of_forall f2)
  have tx : ∀ i : Fin n, ∃ t : (Ad k)ˣ, pinf t.val = 1 ∧ ∀ v, pv v t.val = (X.ϖ v ^ lv v i).val := by
    intro i
    obtain ⟨τ, τ0, τ1⟩ := hb.ex 1 (fun v => (X.ϖ v ^ lv v i).val) (ev.mono fun v h => by simp [(f5 v h).2])
    obtain ⟨σ, σ0, σ1⟩ := hb.ex 1 (fun v => ((X.ϖ v ^ lv v i)⁻¹).val) (ev.mono fun v h => by simp [(f5 v h).2])
    exact ⟨⟨τ, σ, hb.ext _ _ (by simp [τ0, σ0]) fun v => by rw [map_mul, τ1, σ1, map_one, Units.mul_inv],
      hb.ext _ _ (by simp [τ0, σ0]) fun v => by rw [map_mul, τ1, σ1, map_one, Units.inv_mul]⟩, τ0, τ1⟩
  choose t t0 t1 using tx
  have u1 : ∀ v i, Units.map (pv v).toMonoidHom (t i) = X.ϖ v ^ lv v i := fun v i => Units.ext (t1 i v)
  refine ⟨y, t, κ, fun a b hab => ?_, κ0, fun v => by rw [κ1]; exact f2 v, t0, ?_, fun i hi v => ?_⟩
  · refine hb.ext _ _ ?_ fun w => ?_
    · have : pinf (y.val a b) = (glInfiniteComponent y).val a b := rfl
      rw [this, y0]
      by_cases e : a = b <;> simp [e]
    · have : pv w (y.val a b) = (gv w y).val a b := rfl
      rw [this, y1, f1 w a b hab]
      by_cases e : a = b <;> simp [e]
  · refine hc.ext _ _ ?_ fun v => ?_
    · have : glInfiniteComponent (dg t : G k n) = dg fun i => Units.map pinf.toMonoidHom (t i) := ((hm (Ad k) n).map _ pinf).2.2.1 t
      rw [map_mul, map_mul, y0, κ0, this, hx]
      have : (fun i => Units.map pinf.toMonoidHom (t i)) = fun _ : Fin n => (1 : (EE k)ˣ) := by
        funext i; exact Units.ext (t0 i)
      rw [this, diagonal_const_one]; simp
    · have : gv v (dg t : G k n) = dg fun i => Units.map (pv v).toMonoidHom (t i) := ((hm (Ad k) n).map _ (pv v)).2.2.1 t
      rw [map_mul, map_mul, y1, κ1, this, f3 v]
      simp only [u1]
  · have e : pv v (rt t i).val = (Units.map (pv v).toMonoidHom (rt t i)).val := rfl
    rw [e, rt, dif_pos hi, map_mul, map_inv, u1, u1, ← _root_.zpow_sub]
    exact norm_pi hq hb (hX.ϖ v) (sub_nonneg.2 (f4 v (by rw [Fin.le_def]; simp)))

end GeneralLinearForms.Proofs₂.EisensteinShintaniFormula
