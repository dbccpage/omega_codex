import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.ScalarMatrices

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeSeriesInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → HeckeSumsFiniteRepresentatives → St_hpR → St_inv := by
  intro kit _ _ hpR k _ _ m X hX
  obtain ⟨C, hC⟩ := hpR k m X.v X.ϖ hX.unif
  have C0 := kit.cmp k m
  have C1 := kit.cmp k (m + 1)
  have qs : ∀ γ : GL (Fin (m + 1)) k, IsUnipotentFromRow (m + 1) γ := fun γ a b h => absurd a.2 (by omega)
  refine ⟨fun γ g => ⟨?_, ?_⟩, fun g κ hκ => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · unfold Dat.A
    refine tsum_congr fun j => ?_
    obtain ⟨μ, μ', -, -, -, -, h⟩ := hC j
    rw [((h X.Φ hX.kH).2.2 _).1, ((h X.Φ hX.kH).2.2 _).1]
    simp only [mul_assoc (rat γ), hX.inv γ _ (qs γ)]
  · unfold Dat.B
    congr 1
    refine tsum_congr fun j => ?_
    obtain ⟨μ, μ', -, -, -, -, h⟩ := hC j
    rw [((h X.Φ hX.kH).2.2 _).2, ((h X.Φ hX.kH).2.2 _).2]
    simp only [mul_assoc (rat γ), hX.inv γ _ (qs γ)]
  · have hko := (C1.ko _ _).1 (hκ.2.2 X.v).1
    have hz' : ∀ j : Fin m, (gv X.v κ).val (Fin.last m) j.castSucc = 0 := fun j => hz j.castSucc j.2
    obtain ⟨z1, z2, z3⟩ := blk (gv X.v κ).val (gv X.v κ).inv (gv X.v κ).val_inv (gv X.v κ).inv_val hz'
    have haK : (⟨_, _, z2, z3⟩ : GL (Fin m) (X.v.adicCompletion k)) ∈ KO X.v m :=
      (C0.ko _ _).2 fun i j => ⟨(hko _ _).1, (hko _ _).2⟩
    unfold Dat.A
    refine tsum_congr fun j => ?_
    obtain ⟨μ, μ', h1, -, -, -, h⟩ := hC j
    have := step hX.lev X.v μ (fun g => ((h X.Φ hX.kH).2.2 g).1) (h X.Φ hX.kH).1 κ ⟨_, _, z2, z3⟩ 1 (by simp) haK
      (fun x hx => by
        rw [one_mul]
        exact glob kit hκ X.v _ x (core (gv X.v κ) _ rfl rfl _ (fun i j => (hko i j).1) (fun i j => (hko i j).2)
          (hκ.2.2 X.v).2 x (Or.inr (h1 x hx).1) (Or.inl ⟨hz', z1⟩))) g
    simp only [map_one, mul_one] at this
    rw [this]
  · have hko := (C1.ko _ _).1 (hκ.2.2 X.v).1
    obtain ⟨z1, z2, z3⟩ := blk' (gv X.v κ).val (gv X.v κ).inv (gv X.v κ).val_inv (gv X.v κ).inv_val hz
    have haK : (⟨_, _, z2, z3⟩ : GL (Fin m) (X.v.adicCompletion k)) ∈ KO X.v m :=
      (C0.ko _ _).2 fun i j => ⟨(hko _ _).1, (hko _ _).2⟩
    unfold Dat.B
    congr 1
    refine tsum_congr fun j => ?_
    obtain ⟨μ, μ', -, h2, -, -, h⟩ := hC j
    rw [step hX.lev X.v μ' (fun g => ((h X.Φ hX.kH).2.2 g).2) (h X.Φ hX.kH).2.1 κ ⟨_, _, z2, z3⟩ (blockScalarDiagonal m X.ϖ)
      (mul_scalarMatrix_comm₆ _ _) haK
      (fun x hx => glob kit hκ X.v _ _ (core (gv X.v κ) _ rfl rfl _ (fun i j => (hko i j).1) (fun i j => (hko i j).2)
          (hκ.2.2 X.v).2 _ (Or.inl ⟨hz, z1⟩) (Or.inr fun i l => by
            rw [scalar_mul_val_apply, norm_mul]
            exact mul_le_one₀ (TypeCharacterMultiplicative.pi_lt (kit.bas k) X.v hX.unif).le (norm_nonneg _) ((h2 x hx).1 i l)))) g]

end GeneralLinearForms.Proofs₂.HeckeSeriesInvariance
