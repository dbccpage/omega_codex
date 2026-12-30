import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.SeriesRelation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffVectorConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.SupportCuttingStep GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem up_val (hm : St_mat) {R : Type} [CommRing R] {m : ℕ} (a : GL (Fin m) R) (i j : Fin (m + 1)) :
    (up m.le_succ a).val i j = if e : i.val < m ∧ j.val < m then a.val ⟨i, e.1⟩ ⟨j, e.2⟩ else if i = j then 1 else 0 :=
  ((hm R (m + 1)).up m m.le_succ a).2.2.2.2 i j

theorem mirabolic_upperLeftEmbedding (hm : St_mat) {R : Type} [CommRing R] {m : ℕ} (a : GL (Fin m) R) : IsUnipotentFromRow m (up m.le_succ a) := by
  intro i j hi _
  rw [up_val hm, dif_neg (by omega)]

theorem dec_alg (hm : St_mat) {R : Type} [CommRing R] {m : ℕ} (m0 : 0 < m) {b η : GL (Fin (m + 1)) R} {h : GL (Fin m) R} (hU : Uni b) (e : up m.le_succ h = b * η) :
    ∃ b' η' : GL (Fin m) R, Uni b' ∧ h = b' * η' ∧ (∀ i j : Fin m, η'.val i j = η.val i.castSucc j.castSucc) ∧ (∀ i j : Fin m, η'⁻¹.val i j = η⁻¹.val i.castSucc j.castSucc) ∧
      sup 0 b = sup 0 b' - η.val ⟨m - 1, by omega⟩ (Fin.last m) := by
  have A := hm R (m + 1)
  obtain ⟨y, a, hy, hb⟩ := (A.qz m m.le_succ b).1 (fun i j _ hij => hU i j hij)
  have hUy : Uni y := hy.1
  have e1 : up m.le_succ a = y⁻¹ * b := by rw [hb]; group
  have hUa' : Uni (up m.le_succ a) := by
    rw [e1]; exact (A.z0 _).2.1.2 ((A.zs 0).2.1 _ _ ((A.zs 0).2.2 _ ((A.z0 _).2.1.1 hUy)) ((A.z0 _).2.1.1 hU))
  have hUa : Uni a := ((hm R m).z0 a).1.2 (((A.up m _ a).2.1 0 (Nat.zero_le _)).1 ((A.z0 _).1.1 hUa'))
  have hz : IsUnipotentTrivialColumns₂ m ((up m.le_succ h)⁻¹ * y⁻¹ * up m.le_succ h) := (A.nor m m (up m.le_succ h) y⁻¹ le_rfl (mirabolic_upperLeftEmbedding hm h) ((A.zs m).2.2 y hy)).1
  have hz' := (A.zs m).2.2 _ hz
  obtain ⟨w, hw⟩ : ∃ w, w = a⁻¹ * h := ⟨_, rfl⟩
  have hη : η = up m.le_succ w * ((up m.le_succ h)⁻¹ * y⁻¹ * up m.le_succ h) := by
    have : η = b⁻¹ * up m.le_succ h := by rw [e]; group
    rw [this, hb, hw, map_mul, map_inv]; group
  have hη' : η⁻¹ = ((up m.le_succ h)⁻¹ * y⁻¹ * up m.le_succ h)⁻¹ * up m.le_succ w⁻¹ := by
    rw [hη, _root_.mul_inv_rev, map_inv]
  set z := (up m.le_succ h)⁻¹ * y⁻¹ * up m.le_succ h with hzdef
  set P : Fin (m + 1) := ⟨m - 1, by omega⟩ with hP
  have hPL : P ≠ Fin.last m := by intro h1; have := Fin.ext_iff.1 h1; simp [hP] at this; omega
  refine ⟨a, w, hUa, by rw [hw]; group, fun i j => ?_, fun i j => ?_, ?_⟩
  · rw [hη, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single j.castSucc]
    · rw [hz.1 _ _ le_rfl, if_pos rfl, mul_one, up_val hm, dif_pos ⟨i.2, j.2⟩]; rfl
    · intro c _ hc; rw [hz.2 c _ j.2 hc, mul_zero]
    · intro h1; exact absurd (Finset.mem_univ _) h1
  · rw [hη', Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i.castSucc]
    · rw [hz'.1 _ _ le_rfl, if_pos rfl, one_mul, up_val hm, dif_pos ⟨i.2, j.2⟩]; rfl
    · intro c _ hc
      by_cases hcm : c.val < m
      · rw [hz'.2 _ c hcm hc.symm, zero_mul]
      · rw [up_val hm, dif_neg (by omega), if_neg (by intro h1; apply hcm; rw [h1]; exact j.2), mul_zero]
    · intro h1; exact absurd (Finset.mem_univ _) h1
  · have s1 : sup 0 b = sup 0 y + sup 0 a := by rw [hb, A.sup 0 y _ hUy hUa', (A.up m _ a).2.2.2.1 0]
    have s2 : sup 0 y = y.val P (Fin.last m) := by
      unfold sup
      rw [Finset.sum_eq_single P]
      · rw [Finset.sum_eq_single (Fin.last m)]
        · rw [if_pos ⟨Nat.zero_le _, by simp [hP]; omega⟩]
        · intro c _ hc
          have : ¬ (P.val + 1 = c.val) := by intro h1; apply hc; apply Fin.ext; simp [hP] at h1 ⊢; omega
          rw [if_neg (fun h => this h.2)]
        · intro h1; exact absurd (Finset.mem_univ _) h1
      · intro c _ hc
        refine Finset.sum_eq_zero fun d _ => ?_
        split_ifs with h1
        · have hd : d.val < m := by
            by_contra h2; apply hc; apply Fin.ext; simp [hP]; have := d.2; omega
          exact hy.2 c d hd (by intro h3; rw [h3] at h1; omega)
        · rfl
      · intro h1; exact absurd (Finset.mem_univ _) h1
    have s3 : b.val P (Fin.last m) = y.val P (Fin.last m) := by
      rw [hb, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
      · rw [up_val hm, dif_neg (by simp), if_pos rfl, mul_one]
      · intro c _ hc; rw [up_val hm, dif_neg (by simp), if_neg hc, mul_zero]
      · intro h1; exact absurd (Finset.mem_univ _) h1
    have s4 : η.val (Fin.last m) (Fin.last m) = 1 := by
      have := congrArg (fun g : GL (Fin (m + 1)) R => g.val (Fin.last m) (Fin.last m)) e
      simp only [Units.val_mul, Matrix.mul_apply] at this
      rw [up_val hm, dif_neg (by simp), if_pos rfl, Finset.sum_eq_single (Fin.last m)] at this
      · rw [hU _ _ le_rfl, if_pos rfl, one_mul] at this; exact this.symm
      · intro c _ hc; rw [hU _ c (Fin.le_last c), if_neg hc.symm, zero_mul]
      · intro h1; exact absurd (Finset.mem_univ _) h1
    have s5 : 0 = η.val P (Fin.last m) + b.val P (Fin.last m) := by
      have := congrArg (fun g : GL (Fin (m + 1)) R => g.val P (Fin.last m)) e
      simp only [Units.val_mul, Matrix.mul_apply] at this
      rw [up_val hm, dif_neg (by simp), if_neg hPL, Finset.sum_eq_add P (Fin.last m) hPL] at this
      · rw [hU _ _ le_rfl, if_pos rfl, one_mul, s4, mul_one] at this; exact this
      · intro c _ hc
        have : c ≤ P := by
          rw [Fin.le_def]; have h1 : c.val ≠ m := fun h => hc.2 (Fin.ext h)
          have := c.2; simp [hP]; omega
        rw [hU _ c this, if_neg hc.1.symm, zero_mul]
      · intro h1; exact absurd (Finset.mem_univ _) h1
      · intro h1; exact absurd (Finset.mem_univ _) h1
    rw [s1, s2, ← s3]; linear_combination -s5

end GeneralLinearForms.Proofs₂.CutoffVectorConstruction
