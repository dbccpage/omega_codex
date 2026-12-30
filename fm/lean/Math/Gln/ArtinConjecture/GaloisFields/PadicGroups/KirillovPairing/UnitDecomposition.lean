import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovNorm
import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovPairing.IwasawaIntegration
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.KirillovFormSum
variable {x : LocalCorrespondence.LF} {m : ℕ}

section d1
variable {K : Type} [Field K]
@[simp] theorem d1_cc (h : Matrix (Fin m) (Fin m) K) (i j : Fin m) :
    ArtinGalois.EllipticWhittakerLocal.QL.d1 h i.castSucc j.castSucc = h i j := by
  simp [ArtinGalois.EllipticWhittakerLocal.QL.d1]
@[simp] theorem d1_cl (h : Matrix (Fin m) (Fin m) K) (i : Fin m) :
    ArtinGalois.EllipticWhittakerLocal.QL.d1 h i.castSucc (Fin.last m) = 0 := by
  simp [ArtinGalois.EllipticWhittakerLocal.QL.d1]
@[simp] theorem d1_lc (h : Matrix (Fin m) (Fin m) K) (j : Fin m) :
    ArtinGalois.EllipticWhittakerLocal.QL.d1 h (Fin.last m) j.castSucc = 0 := by
  simp [ArtinGalois.EllipticWhittakerLocal.QL.d1, (Fin.castSucc_lt_last j).ne']
@[simp] theorem diagExtendOne_last_last (h : Matrix (Fin m) (Fin m) K) :
    ArtinGalois.EllipticWhittakerLocal.QL.d1 h (Fin.last m) (Fin.last m) = 1 := by
  simp [ArtinGalois.EllipticWhittakerLocal.QL.d1]
def d1H : Matrix (Fin m) (Fin m) K →* Matrix (Fin (m + 1)) (Fin (m + 1)) K where
  toFun := ArtinGalois.EllipticWhittakerLocal.QL.d1
  map_one' := by
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [one_apply, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
  map_mul' a b := by
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [mul_apply, Fin.sum_univ_castSucc]
end d1

def dG : x.G m →* x.G (m + 1) := Units.map d1H
theorem val_diagExtendOneGL (h : x.G m) : (dG h).val = ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val := rfl

theorem ev_val {N : ℕ} (W : x.G N → ℂ) (g : x.G N) : LocalCorrespondence.ev W g.val = W g := by
  have hg : g.val.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  simp only [LocalCorrespondence.ev, dif_pos hg]
  exact congrArg W (Units.ext rfl)

theorem rightInvariant_whittaker_mul_conj {W : x.G (m + 1) → ℂ} (hW : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.IsRightIntegralInvariant W) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces.IsRightIntegralInvariant (fun h : x.G m =>
      LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val) * conj (LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val))) := by
  intro a u h1 h2
  have key : LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 (a * u).val) = LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 a.val) := by
    rw [← val_diagExtendOneGL, ← val_diagExtendOneGL, ev_val, ev_val, map_mul]
    refine hW _ _ (fun i j => ?_) (fun i j => ?_)
    · rw [val_diagExtendOneGL]
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        first | (simp only [d1_cc]; exact h1 _ _) | simp
    · rw [← map_inv, val_diagExtendOneGL]
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        first | (simp only [d1_cc]; exact h2 _ _) | simp
  simp only [key]

theorem ev_f (W : x.G (m + 1) → ℂ) (M : Matrix (Fin m) (Fin m) x.K) (hM : M.det ≠ 0) :
    LocalCorrespondence.ev (fun h : x.G m => LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val) * conj (LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val))) M =
      LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 M) * conj (LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 M)) := by
  simp only [LocalCorrespondence.ev, dif_pos hM]
  rfl

theorem decomp {ϖ : x.Kˣ} (hu : RamanujanSelberg.Unif x.v ϖ) (z : x.Kˣ) :
    ∃ (e : ℤ) (u : x.Kˣ), z = ϖ ^ e * u ∧ ‖(u : x.K)‖ ≤ 1 ∧ ‖((u⁻¹ : x.Kˣ) : x.K)‖ ≤ 1 := by
  have hz : Valued.v (z : x.K) ≠ 0 := (Valuation.ne_zero_iff _).2 z.ne_zero
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Valued.v (z : x.K) = WithZero.exp n := ⟨_, (WithZero.exp_log hz).symm⟩
  have hv : Valued.v (((ϖ ^ n * z : x.Kˣ)) : x.K) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀,
      show Valued.v (ϖ : x.K) = WithZero.exp (-1 : ℤ) from hu, ← WithZero.exp_zsmul, hn, ← WithZero.exp_add]
    simp
  refine ⟨-n, ϖ ^ n * z, by group, ?_, ?_⟩
  · exact Valued.toNormedField.norm_le_one_iff.2 hv.le
  · have : Valued.v ((((ϖ ^ n * z)⁻¹ : x.Kˣ)) : x.K) = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
    exact Valued.toNormedField.norm_le_one_iff.2 this.le

end ArtinGaloisProofs.KirillovFormSum
