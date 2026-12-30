import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.ShellPartition
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.BlockConjugation
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ShellIntegrals
variable {x : LF} {n : ℕ}

local instance bK : BorelSpace x.K := ⟨rfl⟩

example : SecondCountableTopology x.K := inferInstance

def tD (D : Ms x) (a : Fin n → ℤ) : x.G n := SymplecticTransfer.dg fun i => D.ϖ ^ a i

theorem uniformizer_torus_val (D : Ms x) (a : Fin n → ℤ) : (tD D a).val = diagonal fun i => (D.ϖ ^ a i).val := rfl

theorem exists_uniformizer_torus_eq_mul_integral (D : Ms x) (a : Fin n → ℤ) : ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n), tD D a = SymplecticTransfer.tμ n x.v a * k := by
  refine ⟨SymplecticTransfer.dg fun i => (SymplecticTransfer.unif x.v ^ a i)⁻¹ * D.ϖ ^ a i, SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun i => ?_, ?_⟩
  · have hw : ‖(D.ϖ : x.K)‖ = (SymplecticTransfer.qv x.v)⁻¹ := by rw [SymplecticTransfer.norm_of_val x.v D.unif, _root_.zpow_neg_one]
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif_zpow, Units.val_zpow_eq_zpow_val,
      norm_zpow, hw, _root_.inv_zpow', inv_mul_cancel₀ (zpow_ne_zero _ (SymplecticTransfer.residueCard_ne_zero₄ x.v))]
  · rw [SymplecticTransfer.tμ, ← SymplecticTransfer.diagonalGL_mul₂, tD]
    congr 1
    funext i
    simp

theorem unitriangular_unipotentGL (v : UnipotentIndex n → x.K) : SymplecticTransfer.UniT (unipotentGL₂ v) := fun i j h => by
  rw [val_unipotentGL]
  unfold unip
  rcases eq_or_lt_of_le h with e | e
  · subst e; simp
  · simp [of_apply, ne_of_gt e, not_lt_of_gt e, one_apply_ne (ne_of_gt e)]

theorem val_eq_unipotent_of_unitriangular {u : x.G n} (h : SymplecticTransfer.UniT u) : u.val = unip fun p => u.val p.1.1 p.1.2 := by
  ext i j
  unfold unip
  rw [of_apply]
  by_cases e : i = j
  · subst e; rw [h i i le_rfl]; simp
  · rw [if_neg e]
    by_cases l : i < j
    · rw [dif_pos l]
    · rw [dif_neg l, h i j (not_lt.1 l), one_apply_ne e]

theorem mem_maximalCompact_iff_mem_integralGL₃ (k : x.G n) : k ∈ RamanujanSelberg.KO x.v n ↔ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := by
  rw [ArtinGaloisProofs.GodementJacquetCases.integralGL_eq]

theorem inSh_iff (D : Ms x) (a : Fin n → ℤ) (g : x.G n) :
    InSh D a g.val ↔ ∃ v, ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n), g = unipotentGL₂ v * tD D a * k := by
  constructor
  · rintro ⟨v, k, hk, e⟩
    exact ⟨v, k, (mem_maximalCompact_iff_mem_integralGL₃ k).1 hk, Units.ext (by rw [e, Units.val_mul, Units.val_mul, val_unipotentGL, uniformizer_torus_val])⟩
  · rintro ⟨v, k, hk, rfl⟩
    exact ⟨v, k, (mem_maximalCompact_iff_mem_integralGL₃ k).2 hk, by rw [Units.val_mul, Units.val_mul, val_unipotentGL, uniformizer_torus_val]⟩

theorem inSh_det {D : Ms x} {a : Fin n → ℤ} {M : Matrix (Fin n) (Fin n) x.K} (h : InSh D a M) : M.det ≠ 0 := by
  obtain ⟨v, k, -, rfl⟩ := h
  rw [det_mul, det_mul, det_unip, det_diagonal, one_mul]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _) ?_
  exact ((Matrix.isUnit_iff_isUnit_det _).1 k.isUnit).ne_zero

theorem inSh_unique (D : Ms x) (a b : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) x.K) (ha : InSh D a M)
    (hb : InSh D b M) : a = b := by
  let g : x.G n := GeneralLinearGroup.mkOfDetNeZero M (inSh_det ha)
  have hg : g.val = M := rfl
  rw [← hg, inSh_iff] at ha hb
  obtain ⟨v, k, hk, e1⟩ := ha
  obtain ⟨w, k', hk', e2⟩ := hb
  obtain ⟨ka, hka, ea⟩ := exists_uniformizer_torus_eq_mul_integral D a
  obtain ⟨kb, hkb, eb⟩ := exists_uniformizer_torus_eq_mul_integral D b
  rw [ea] at e1
  rw [eb] at e2
  refine SymplecticTransfer.iwasawa_unique (unitriangular_unipotentGL v) (unitriangular_unipotentGL w) (mul_mem hka hk) (mul_mem hkb hk') ?_
  simpa only [mul_assoc] using e1.symm.trans e2

theorem inSh_exists (D : Ms x) (g : x.G n) : ∃ a, InSh D a g.val := by
  obtain ⟨u, μ, k, hk, hu, e⟩ := SymplecticTransfer.iwasawa_GL g
  obtain ⟨k0, hk0, e0⟩ := exists_uniformizer_torus_eq_mul_integral D μ
  refine ⟨μ, (inSh_iff D μ g).2 ⟨fun p => u.val p.1.1 p.1.2, k0⁻¹ * k, mul_mem (inv_mem hk0) hk, ?_⟩⟩
  have hu' : unipotentGL₂ (fun p : UnipotentIndex n => u.val p.1.1 p.1.2) = u := Units.ext (by rw [val_unipotentGL, ← val_eq_unipotent_of_unitriangular hu])
  rw [hu', e0, e]
  group

end ArtinGaloisProofs.ShellIntegrals
