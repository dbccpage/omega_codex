import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.ActionDerivative.ExponentDerivative

namespace AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative

open MvPowerSeries Finsupp Filter Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
variable {R : ℕ} {α : Type} {l : Filter α}

def matrixCoeffwiseTendsto (l : Filter α) (M : α → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K))
    (L : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)) : Prop :=
  ∀ i j I, Tendsto (fun b => coeff I (M b i j)) l (𝓝 (coeff I (L i j)))

theorem matrixCoeffwiseTendsto_const (L : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)) :
    matrixCoeffwiseTendsto l (fun _ => L) L :=
  fun _ _ _ => tendsto_const_nhds

theorem matrixCoeffwiseTendsto_add {M N : α → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)}
    {L L' : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)}
    (hM : matrixCoeffwiseTendsto l M L) (hN : matrixCoeffwiseTendsto l N L') :
    matrixCoeffwiseTendsto l (fun b => M b + N b) (L + L') := by
  intro i j I
  simp only [Matrix.add_apply, map_add]
  exact (hM i j I).add (hN i j I)

theorem matrixCoeffwiseTendsto_mul {M N : α → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)}
    {L L' : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)}
    (hM : matrixCoeffwiseTendsto l M L) (hN : matrixCoeffwiseTendsto l N L') :
    matrixCoeffwiseTendsto l (fun b => M b * N b) (L * L') := by
  intro i j I
  simp only [Matrix.mul_apply, map_sum, coeff_mul]
  exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _
    fun (q : (Fin 1 →₀ ℕ) × (Fin 1 →₀ ℕ)) _ => (hM i k q.1).mul (hN k j q.2)

theorem matrixCoeffwiseTendsto_subst {g : MvPowerSeries (Fin 1) K} (hg : constantCoeff g = 0)
    {M : α → Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)}
    {L : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)} (hM : matrixCoeffwiseTendsto l M L) :
    matrixCoeffwiseTendsto l (fun b => (M b).map fun f => subst (fun _ : Fin 1 => g) f)
      (L.map fun f => subst (fun _ : Fin 1 => g) f) := by
  intro i j I
  obtain ⟨n, rfl⟩ : ∃ n, I = single 0 n := ⟨I 0, finOne_eq_single I⟩
  simp only [Matrix.map_apply, coeff_single_subst_eq_sum_range hg]
  exact tendsto_finsetSum _ fun k _ => (hM i j _).mul tendsto_const_nhds

theorem map_subst_smul_sub_one {g : MvPowerSeries (Fin 1) K} (hg : HasSubst fun _ : Fin 1 => g)
    (c : K) (M : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)) :
    (c • (M - 1)).map (fun f => subst (fun _ : Fin 1 => g) f) =
      c • (M.map (fun f => subst (fun _ : Fin 1 => g) f) - 1) := by
  have h : (fun f : MvPowerSeries (Fin 1) K => subst (fun _ : Fin 1 => g) f) =
      ⇑(substAlgHom (R := K) (S := K) hg) := by
    rw [coe_substAlgHom]
  rw [h, ← AlgHom.mapMatrix_apply, ← AlgHom.mapMatrix_apply, map_smul, map_sub, map_one]

end

end AbsoluteGrothendieck.SenOperatorRankOne.BinomialExponentDerivative
