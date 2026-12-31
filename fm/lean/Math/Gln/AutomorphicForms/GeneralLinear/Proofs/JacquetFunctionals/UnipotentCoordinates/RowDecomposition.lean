import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Transitivity.SuperdiagonalContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.IntegrationByParts

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentRowDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity GeneralLinearForms.Proofs₂.JacquetIntegralRowDerivative GeneralLinearForms.Proofs₂.LastRowIntegrationFormula

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev UpperIndexPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def sF : Fin n ⊕ UpperIndexPair n → UpperIndexPair (n + 1)
  | Sum.inl j => ⟨(0, j.succ), Fin.succ_pos j⟩
  | Sum.inr p => ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.2 p.2⟩

theorem bijective_sF : Function.Bijective (sF : Fin n ⊕ UpperIndexPair n → UpperIndexPair (n + 1)) := by
  constructor
  · rintro (j | ⟨⟨a, b⟩, h⟩) (j' | ⟨⟨a', b'⟩, h'⟩) e
    · simp only [sF, Subtype.mk.injEq, Prod.mk.injEq, Fin.succ_inj] at e
      rw [e.2]
    · simp only [sF, Subtype.mk.injEq, Prod.mk.injEq] at e
      exact absurd e.1.symm (Fin.succ_ne_zero _)
    · simp only [sF, Subtype.mk.injEq, Prod.mk.injEq] at e
      exact absurd e.1 (Fin.succ_ne_zero _)
    · simp only [sF, Subtype.mk.injEq, Prod.mk.injEq, Fin.succ_inj] at e
      obtain ⟨rfl, rfl⟩ := e; rfl
  · rintro ⟨⟨a, b⟩, h⟩
    have hb : b ≠ 0 := fun e => by
      subst e; exact absurd (Fin.zero_le a) (not_le.2 h)
    obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.2 hb
    by_cases ha : a = 0
    · subst ha; exact ⟨Sum.inl b', rfl⟩
    · obtain ⟨a', rfl⟩ := Fin.exists_succ_eq.2 ha
      exact ⟨Sum.inr ⟨(a', b'), Fin.succ_lt_succ_iff.1 h⟩, rfl⟩

def sE : Fin n ⊕ UpperIndexPair n ≃ UpperIndexPair (n + 1) := Equiv.ofBijective sF bijective_sF

def ee [MeasurableSpace 𝕜] : (UpperIndexPair (n + 1) → 𝕜) ≃ᵐ (Fin n → 𝕜) × (UpperIndexPair n → 𝕜) :=
  (MeasurableEquiv.piCongrLeft (fun _ : UpperIndexPair (n + 1) => 𝕜) sE).symm.trans (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ UpperIndexPair n => 𝕜))

theorem ee1 [MeasurableSpace 𝕜] (y : UpperIndexPair (n + 1) → 𝕜) (j : Fin n) : (ee y).1 j = y ⟨(0, j.succ), Fin.succ_pos j⟩ := rfl
theorem ee2 [MeasurableSpace 𝕜] (y : UpperIndexPair (n + 1) → 𝕜) (p : UpperIndexPair n) : (ee y).2 p = y ⟨(p.1.1.succ, p.1.2.succ), Fin.succ_lt_succ_iff.2 p.2⟩ := rfl

theorem measurePreserving_rowDecomposition [MeasurableSpace 𝕜] (μ : Measure 𝕜) [SigmaFinite μ] : MeasurePreserving (ee : (UpperIndexPair (n + 1) → 𝕜) ≃ᵐ _) (Measure.pi fun _ => μ)
    ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
  ((measurePreserving_piCongrLeft (fun _ : UpperIndexPair (n + 1) => μ) sE).symm _).trans (measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ UpperIndexPair n => μ))

theorem nv (x : UpperIndexPair n → 𝕜) (a b : Fin n) : (nN x : GL (Fin n) 𝕜).val a b = if a = b then 1 else if h : a < b then x ⟨(a, b), h⟩ else 0 :=
  GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_val x a b

theorem dlo_0s (h : GL (Fin n) 𝕜) (j : Fin n) : (dlo h).val 0 j.succ = 0 := by
  have := dlo_val h (Fin.last n) j.castSucc
  rwa [finRotate_apply, finRotate_apply, Fin.coeSucc_eq_succ, Fin.last_add_one, up_lc] at this

variable [MeasurableSpace 𝕜]

theorem upperUnipotent_succ_succ (y : UpperIndexPair (n + 1) → 𝕜) (i j : Fin n) : (nN y).val i.succ j.succ = (nN (ee y).2).val i j := by
  rw [nv, nv]
  by_cases h : i = j
  · simp [h]
  · by_cases h2 : i < j
    · simp [h, h2, ee2]
    · simp [h, h2]
theorem n_0s (y : UpperIndexPair (n + 1) → 𝕜) (j : Fin n) : (nN y).val 0 j.succ = (ee y).1 j := by
  rw [nv, if_neg (Fin.succ_ne_zero j).symm, dif_pos (Fin.succ_pos j), ee1]
theorem n_s0 (y : UpperIndexPair (n + 1) → 𝕜) (i : Fin n) : (nN y).val i.succ 0 = 0 := by
  rw [nv, if_neg (Fin.succ_ne_zero i), dif_neg (by simp)]
theorem n_00 (y : UpperIndexPair (n + 1) → 𝕜) : (nN y).val 0 0 = 1 := by rw [nv, if_pos rfl]

theorem e1 (y : UpperIndexPair (n + 1) → 𝕜) : nN y = dlo (nN (ee y).2) * ur (ee y).1 := by
  refine Units.ext ?_
  ext a b
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_succ, rowUnipotent_val_eq_of]
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · simp [n_00, dlo_00, dlo_0s]
  · simp [n_0s, dlo_00, dlo_0s, (Fin.succ_ne_zero _).symm]
  · simp [n_s0, dlo_s0, lowerBlock_apply_succ_succ, Fin.succ_ne_zero]
  · simp [upperUnipotent_succ_succ, dlo_s0, lowerBlock_apply_succ_succ, Fin.succ_ne_zero]

theorem longWeyl_succ_eq_blockEmbedding_mul_cycle : (wl (n + 1) : GL (Fin (n + 1)) 𝕜) = up (Nat.le_succ n) (wl n) * sg (n + 1) := by
  refine Units.ext ?_
  ext a b
  obtain ⟨b, rfl⟩ := (finRotate (n + 1)).surjective b
  have h : (up (Nat.le_succ n) (wl n : GL (Fin n) 𝕜) * sg (n + 1)).val a (finRotate (n + 1) b) = (up (Nat.le_succ n) (wl n : GL (Fin n) 𝕜)).val a b := by
    rw [Units.val_mul]; simp [sg, pm, Matrix.mul_apply, Matrix.one_apply]
  rw [h]
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
  · rw [upper_left_embedding_last_last]; simp [wl, Matrix.one_apply]
  · rw [up_lc]; simp [wl, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  · rw [up_cl]; simp [wl, Matrix.one_apply, Fin.rev_castSucc, Fin.succ_ne_zero]
  · rw [up_cc]; simp [wl, Matrix.one_apply, Fin.rev_castSucc]

theorem e2 (y : UpperIndexPair (n + 1) → 𝕜) : wl (n + 1) * nN y = up (Nat.le_succ n) (wl n * nN (ee y).2) * sg (n + 1) * ur (ee y).1 := by
  rw [e1 y, longWeyl_succ_eq_blockEmbedding_mul_cycle, map_mul]; unfold dlo; group

theorem e3 (y : UpperIndexPair (n + 1) → 𝕜) : sup 0 (nN y) = sup 0 (nN (ee y).2) + sup 0 (ur (ee y).1) := by
  rw [superdiagonal_rowUnipotent]
  unfold SymmetricFunctions.sup
  rw [Fin.sum_univ_succ, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_succ]
    simp [upperUnipotent_succ_succ]
  · rw [Fin.sum_univ_succ]
    simp [n_0s, eq_comm]

theorem main : UnipotentCoordinatesSplitting := by
  intro 𝕜 _ _ _ μ n hμ
  exact ⟨ee, measurePreserving_rowDecomposition μ, fun y => ⟨e1 y, e2 y, e3 y⟩⟩

end GeneralLinearForms.Proofs₂.UnipotentRowDecomposition
