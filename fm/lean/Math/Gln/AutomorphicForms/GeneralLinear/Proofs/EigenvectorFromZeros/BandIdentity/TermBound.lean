import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.SeriesOnBand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.BandIdentityComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem trivialOnSet_subset_centreMirabolicSet {S : Finset (Pl k)} {g : G k (m + 1)} (hg : g ∈ Y1 S) : g ∈ CentreMirabolicLocus S :=
  ⟨hg.1, fun u hu => by
    rw [hg.2 u hu]
    intro b hb
    rw [Units.val_one]
    exact Matrix.one_apply_ne (fun h => by rw [← h] at hb; simp at hb)⟩

theorem F_cont {X : Dat k m} (hB : X.Bas) (g : G k (m + 1)) : Continuous fun h => X.Φ (uh h * g) :=
  hB.mg.choose_spec.1.comp (adelicBlockEmbed_continuous.mul continuous_const)

theorem F_inv {X : Dat k m} (hB : X.Bas) (g : G k (m + 1)) : IsInvariantRationalUnipotentFromRow m fun h => X.Φ (uh h * g) := fun γ h _ => by
  show X.Φ (uh (rat γ * h) * g) = _
  rw [map_mul, adelicBlockEmbed_rational_eq, mul_assoc]
  exact hB.inv _ _ (fun a _ ha => absurd a.2 (by omega))

theorem F_bd {X : Dat k m} (hD : X.Dec) {g : G k (m + 1)} (hg : Ofs X.S g) (ν : ℕ) (b : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ h, lnd h ≤ b → ‖X.Φ (uh h * g)‖ ≤ C * Real.exp (ν * lnd h) := by
  obtain ⟨C, r, h⟩ := hD g hg ν b
  refine ⟨|C * nm (1 : GL (Fin (m + 1)) (EE k)) ^ r|, abs_nonneg _, fun x hx => ?_⟩
  have := h 1 x hx
  rw [map_one, one_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)

theorem F_tr (K : AdelicBasicFacts) {X : Dat k m} (hB : X.Bas) {g : G k (m + 1)} (hg : Ofs X.S g) (h : G k m) (x : GL (Fin m) (X.v.adicCompletion k)) :
    X.Φ (uh h * g * uh (finitePlaceEmbedding X.v x)) = X.Φ (uh (h * finitePlaceEmbedding X.v x) * g) := by
  rw [mul_assoc, mul_comm_adelicBlockEmbed_localEmbed K.cmp hg hB.mem, ← mul_assoc, map_mul]

theorem logDet_diagonal_uniformiser (K : AdelicBasicFacts) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) :
    lnd (finitePlaceEmbedding v (blockScalarDiagonal m ϖ) : G k m) = -(m * Real.log (q v)) := by
  rw [logDet_localEmbed_eq_log_norm_det K.cmp K.ln]
  have e : (blockScalarDiagonal m ϖ : GL (Fin m) (v.adicCompletion k)).val.det = (ϖ : v.adicCompletion k) ^ m := by
    show (diagonal _).det = _
    rw [det_diagonal]
    simp
  have n1 : ‖(ϖ : v.adicCompletion k)‖ = q v ^ (-1 : ℤ) := (((K.bas k).nrm v ϖ.val).2.1 1).mp hϖ
  rw [e, norm_pow, n1, Real.log_pow, Real.log_zpow]
  push_cast; ring

theorem hpF (K : AdelicBasicFacts) (hR : St_hpR) (X : Dat k m) (hB : X.Bas) (g : G k (m + 1)) (hg : Ofs X.S g) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ j : ℕ,
    (Continuous (fun h => hp (ep X.v X.ϖ) m j X.Φ (uh h * g)) ∧ IsInvariantRationalUnipotentFromRow m (fun h => hp (ep X.v X.ϖ) m j X.Φ (uh h * g)) ∧
      ∀ (ν b C : ℝ), 0 ≤ C → (∀ h, lnd h ≤ b → ‖X.Φ (uh h * g)‖ ≤ C * Real.exp (ν * lnd h)) →
        ∀ h, lnd h + j * Real.log (q X.v) ≤ b →
          ‖hp (ep X.v X.ϖ) m j X.Φ (uh h * g)‖ ≤ C0 ^ j * (C * Real.exp (ν * (lnd h + j * Real.log (q X.v))))) ∧
    (Continuous (fun h => hp (ep' X.v X.ϖ) m j X.Φ (uh h * g)) ∧ IsInvariantRationalUnipotentFromRow m (fun h => hp (ep' X.v X.ϖ) m j X.Φ (uh h * g)) ∧
      ∀ (ν b C : ℝ), 0 ≤ C → (∀ h, lnd h ≤ b → ‖X.Φ (uh h * g)‖ ≤ C * Real.exp (ν * lnd h)) →
        ∀ h, lnd h - j * Real.log (q X.v) ≤ b →
          ‖hp (ep' X.v X.ϖ) m j X.Φ (uh h * g)‖ ≤ C0 ^ j * (C * Real.exp (ν * (lnd h - j * Real.log (q X.v))))) := by
  obtain ⟨C0, hC⟩ := hR k m X.v X.ϖ hB.unif
  refine ⟨C0, ?_, fun j => ?_⟩
  · obtain ⟨μ, -, -, -, h3, -⟩ := hC 1
    rw [pow_one] at h3
    exact le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) h3
  obtain ⟨μ, μ', h1, h2, h3, h4, h5⟩ := hC j
  obtain ⟨-, -, h6⟩ := h5 X.Φ hB.kH
  have e1 : (fun h => hp (ep X.v X.ϖ) m j X.Φ (uh h * g)) = fun h => μ.sum fun x c => c * X.Φ (uh (h * finitePlaceEmbedding X.v x) * g) :=
    funext fun h => by rw [(h6 _).1]; simp only [F_tr K hB hg]
  have e2 : (fun h => hp (ep' X.v X.ϖ) m j X.Φ (uh h * g)) = fun h => μ'.sum fun x c => c * X.Φ (uh (h * finitePlaceEmbedding X.v x) * g) :=
    funext fun h => by rw [(h6 _).2]; simp only [F_tr K hB hg]
  refine ⟨⟨?_, ?_, fun ν b C hC0 hb h hh => ?_⟩, ?_, ?_, fun ν b C hC0 hb h hh => ?_⟩
  · rw [e1]; exact tr_cont X.v (fun h => X.Φ (uh h * g)) (F_cont hB g) μ
  · rw [e1]; exact tr_inv X.v (fun h => X.Φ (uh h * g)) (F_inv hB g) μ
  · have := tr_bd K X.v (fun h => X.Φ (uh h * g)) μ (q X.v ^ j) (fun x hx => (h1 x hx).2) ν b C hb h
      (by rw [Real.log_pow]; exact hh)
    rw [Real.log_pow] at this
    rw [congrFun e1 h]
    exact this.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  · rw [e2]; exact tr_cont X.v (fun h => X.Φ (uh h * g)) (F_cont hB g) μ'
  · rw [e2]; exact tr_inv X.v (fun h => X.Φ (uh h * g)) (F_inv hB g) μ'
  · have := tr_bd K X.v (fun h => X.Φ (uh h * g)) μ' (q X.v ^ j)⁻¹ (fun x hx => (h2 x hx).2) ν b C hb h
      (by rw [Real.log_inv, Real.log_pow]; linarith)
    rw [Real.log_inv, Real.log_pow, ← sub_eq_add_neg] at this
    rw [congrFun e2 h]
    exact this.trans (mul_le_mul_of_nonneg_right h4 (by positivity))

end GeneralLinearForms.Proofs₂.BandIdentityComparison
