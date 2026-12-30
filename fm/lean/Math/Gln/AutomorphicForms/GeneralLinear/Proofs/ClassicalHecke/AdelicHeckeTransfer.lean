import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalHecke.RationalMatrixComponents

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicHeckeTransfer
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ClassicalHecke.HermiteFormTriangularDet → ClassicalHecke.HermiteFormMatrixEntries → ClassicalHecke.RatFinitePlacesPrimes → ClassicalHecke.St_q3 → ClassicalHecke.RationalInfinityToFiniteTransfer → ClassicalHecke.St_up := by
  intro hb hcm h0 h1 hq3a hq3 hup n N χ τ e M Ψ p k v C x hL hp hv hN hC
  have hm : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
  obtain ⟨hA, hB⟩ := h0 _ _ C hC
  obtain ⟨hR, hpos⟩ := hB hm
  obtain ⟨hRA, hval⟩ := h1 _ _ C hC
  have hu : ∀ (K : Type) [Field K] [CharZero K], IsUnit ((p ^ k : ℕ) : K) := fun K _ _ =>
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hm)
  have hγ : (natMatrixToGL ℚ C).val = cst ℚ C := hval ℚ (hu ℚ)
  have hgv := fun w => localComponent_rat_val_of_natCast hb w (natMatrixToGL ℚ C) C hγ
  have e1 : GeneralLinearGroup.map (algebraMap ℚ ℝ) (natMatrixToGL ℚ C) = realGLOfMatrix C := by
    ext a b
    rw [hR]
    simp [GeneralLinearGroup.map_apply, hγ, cst]
  have key := hup n N χ τ e M Ψ (natMatrixToGL ℚ C) (C (Fin.last n) (Fin.last n) : ℕ) (finitePlaceEmbedding v (natMatrixToGL _ C)) x hL
    (cop p k N _ hp hN (hpos _).2) ((hcm ℚ _).jF v _).1 ?_
  · rw [e1] at key
    rw [key]; simp
  intro w
  by_cases hw : w = v
  · subst hw
    left
    refine ⟨?_, ?_⟩
    · rw [((hcm ℚ _).jF w _).2.1]
      apply Units.ext
      haveI : CharZero (w.adicCompletion ℚ) := charZero_of_injective_algebraMap (algebraMap ℚ (w.adicCompletion ℚ)).injective
      rw [hgv, hval _ (hu _)]
    · have := ((hq3 w p hp hv).2.2.1 (N : ℤ)).2.2 (by exact_mod_cast hN)
      simpa using this
  · right
    refine ⟨((hcm ℚ _).jF v _).2.2 w hw, ?_, ?_⟩
    · rw [(hcm ℚ _).ko]
      obtain ⟨p', hp', hq'⟩ := hq3a.2.1 w
      refine inv_bd _ C _ (hgv w) (fun t => ((hq3 w p' hp' hq').2.2.1 t).1) ?_
      rw [(hA _).2]
      have := (hq3 v p hp hv).2.1 w hw
      simp [this]
    · intro b
      rw [hgv]
      have : (cst (w.adicCompletion ℚ) C - (((C (Fin.last n) (Fin.last n) : ℕ) : ℤ) : w.adicCompletion ℚ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (w.adicCompletion ℚ))) (Fin.last n) b = 0 := by
        by_cases hbl : b = Fin.last n
        · subst hbl; simp [cst]
        · have hlt : b < Fin.last n := lt_of_le_of_ne (Fin.le_last b) hbl
          have := (hA (w.adicCompletion ℚ)).1.1 _ _ hlt
          simp [this, Matrix.one_apply, Ne.symm hbl]
      rw [this, norm_zero]
      exact norm_nonneg _

end GeneralLinearForms.Proofs₂.AdelicHeckeTransfer
