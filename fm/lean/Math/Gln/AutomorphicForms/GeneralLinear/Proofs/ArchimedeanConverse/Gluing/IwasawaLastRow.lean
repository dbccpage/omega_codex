import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Gluing.RowFunction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Gluing.UniformiserIdele
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BumpInduction.MatrixNormalForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaLastRow
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (mk mk_mul mk_one ext2 col_val eta mk_cc mk_cl mk_lc blockMatrix_last_last low)
open GeneralLinearForms.Proofs₂.MirabolicBlockMatrices (up_val lastRow_eq₂)
open GeneralLinearForms.Proofs₂.GluingRowFunction (norm_vecMul_eq_of_mem_integralGL)

variable {m : ℕ}

theorem diagonalGL_eq_blockEmbed_mul_lower {R : Type} [CommRing R] (t : Fin (m + 1) → Rˣ) : dg t = up m.le_succ (dg fun a : Fin m => t a.castSucc) * low 0 (t (Fin.last m)) := by
  apply Units.ext
  rw [Units.val_mul, up_val]
  show (diagonal fun i => (t i : R)) = mk (diagonal fun a : Fin m => (t a.castSucc : R)) 0 0 1 * mk 1 0 0 ((t (Fin.last m) : Rˣ) : R)
  rw [mk_mul]
  refine ext2 (fun a b => ?_) (fun a => ?_) (fun b => ?_) ?_
  · simp [diagonal_apply]
  · have : a.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last a).ne
    simp [diagonal_apply, this]
  · have : Fin.last m ≠ b.castSucc := (Fin.castSucc_lt_last b).ne'
    simp [diagonal_apply, this]
  · simp

theorem lastRow_blockEmbed_mul {R : Type} [CommRing R] (h : GL (Fin m) R) (z : GL (Fin (m + 1)) R) : lastRow₄ (up m.le_succ h * z) = lastRow₄ z := by
  rw [lastRow_eq₂, lastRow_eq₂, Units.val_mul, up_val]
  conv_lhs => rw [eta z.val, mk_mul]
  funext j
  refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → SymmetricFunctions.LocalIwasawaDecomposition₃ → St_blk → PrimitiveLastRowDecomposition := by
  intro hbas hcmp hiwa hblk k _ _ u m x hx
  have hb := hbas k
  have C := hcmp k (m + 1)
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.GluingUniformiserIdele.exUnif u
  obtain ⟨l, ⟨y, κ, hy, hκ, hxe⟩, _⟩ := hiwa k u (m + 1) ϖ hϖ x
  obtain ⟨y0, u0, hy0, _⟩ := GeneralLinearForms.Proofs₂.BumpFunctionInduction.uni_nf y hy
  set c : (u.adicCompletion k)ˣ := ϖ ^ l (Fin.last m) with hc
  have e : x = RankinSelbergDefinitions.col m y0 * up m.le_succ (u0 * dg fun a : Fin m => ϖ ^ l a.castSucc) * (low 0 c * κ) := by
    rw [hxe, hy0, diagonalGL_eq_blockEmbed_mul_lower, map_mul, hc]; simp only [mul_assoc]
  have hrow : lastRow₄ (low (0 : Fin m → u.adicCompletion k) c) = fun j => Fin.lastCases (motive := fun _ => u.adicCompletion k) (c : u.adicCompletion k) (fun _ => 0) j := by
    rw [lastRow_eq₂]
    funext j
    show mk 1 0 0 (c : u.adicCompletion k) (Fin.last m) j = _
    refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp
  have hn : ‖lastRow₄ x‖ = ‖(c : u.adicCompletion k)‖ := by
    rw [e, mul_assoc, (hblk _ m 1 0 y0).2.2.2.2.2.1, lastRow_blockEmbed_mul, (hblk _ m 1 0 0).2.2.2.2.2.2, norm_vecMul_eq_of_mem_integralGL hb C u κ hκ, hrow]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_) ?_
    · refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp
    · have := norm_le_pi_norm (fun j => Fin.lastCases (motive := fun _ => u.adicCompletion k) (c : u.adicCompletion k) (fun _ => 0) j) (Fin.last m)
      simpa using this
  have hc1 : ‖(c : u.adicCompletion k)‖ = 1 := hn ▸ hx
  have hlow : low (0 : Fin m → u.adicCompletion k) c ∈ KO u (m + 1) := by
    refine (C.ko u _).2 fun i j => ⟨?_, ?_⟩
    · show ‖mk 1 0 0 (c : u.adicCompletion k) i j‖ ≤ 1
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [hc1]
      · simp
      · simp
      · simp only [mk_cc, Matrix.one_apply]; split_ifs <;> simp
    · show ‖mk 1 0 (-(c⁻¹ : (u.adicCompletion k)ˣ).val • (0 : Fin m → u.adicCompletion k)) ((c⁻¹ : (u.adicCompletion k)ˣ) : u.adicCompletion k) i j‖ ≤ 1
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [hc1]
      · simp
      · simp
      · simp only [mk_cc, Matrix.one_apply]; split_ifs <;> simp
  exact ⟨y0, _, low 0 c * κ, mul_mem hlow hκ, e⟩

end GeneralLinearForms.Proofs₂.IwasawaLastRow
