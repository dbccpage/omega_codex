import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.CharacterTransform
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N r : ℕ}

theorem bar_mul (x y : RamanujanSelberg.G k N) : g.bar (x * y) = g.bar x * g.bar y := by
  unfold GlobalChoices.bar; exact map_mul _ _ _

theorem bar_inv (x : RamanujanSelberg.G k N) : g.bar x⁻¹ = (g.bar x)⁻¹ := by
  unfold GlobalChoices.bar; exact map_inv _ _

theorem bar_bar (hcc : ∀ a, g.c (g.c a) = a) (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x := by
  apply Units.ext; ext i j
  simp [GlobalChoices.bar, hcc]

theorem act_mul (s x y : RamanujanSelberg.G k N) : g.act s (x * y) = g.act (g.act s x) y := by
  simp only [GlobalChoices.act, bar_mul, _root_.mul_inv_rev]; group

theorem act_mem_symmetricSpace_of_involutive (hcc : ∀ a, g.c (g.c a) = a) {s : RamanujanSelberg.G k N} (hs : g.InAdelicSymmetricSpace s) (x : RamanujanSelberg.G k N) : g.InAdelicSymmetricSpace (g.act s x) := by
  unfold GlobalChoices.InAdelicSymmetricSpace GlobalChoices.act at *
  rw [bar_mul, bar_mul, bar_inv, bar_bar hcc]
  calc x⁻¹ * s * g.bar x * ((g.bar x)⁻¹ * g.bar s * x) = x⁻¹ * (s * g.bar s) * x := by group
    _ = 1 := by rw [hs]; group

def tau (N r i : ℕ) : ℕ := if i < r then i + (N - r) else if N - r ≤ i then i - (N - r) else i

theorem blockSwapMatrix_apply_eq_ite (hr : 2 * r ≤ N) (i j : Fin N) :
    (blockSwapMatrix N r : Matrix (Fin N) (Fin N) k) i j = if j.val = tau N r i.val then 1 else 0 := by
  simp only [blockSwapMatrix, of_apply, tau]
  by_cases h1 : i.val < r
  · simp only [if_pos h1]
  · by_cases h2 : N - r ≤ i.val
    · simp only [if_neg h1, if_pos h2]
      by_cases e : i.val = j.val + (N - r)
      · rw [if_pos e, if_pos (by omega)]
      · rw [if_neg e, if_neg (by omega)]
    · simp only [if_neg h1, if_neg h2]
      by_cases e : i = j
      · subst e; simp
      · rw [if_neg e, if_neg (fun e' => e (Fin.ext e'.symm))]

theorem blockSwapMatrix_sq (hr : 2 * r ≤ N) : (blockSwapMatrix N r : Matrix (Fin N) (Fin N) k) * blockSwapMatrix N r = 1 := by
  ext i j
  rw [mul_apply]
  have ht : tau N r i.val < N := by unfold tau; split_ifs <;> omega
  rw [Finset.sum_eq_single ⟨tau N r i.val, ht⟩ (fun l _ hl => by
    rw [blockSwapMatrix_apply_eq_ite hr i l, if_neg (fun e => hl (Fin.ext e)), zero_mul]) (by simp)]
  rw [blockSwapMatrix_apply_eq_ite hr i, if_pos rfl, one_mul, blockSwapMatrix_apply_eq_ite hr, one_apply]
  have htt : tau N r (tau N r i.val) = i.val := by unfold tau; split_ifs <;> omega
  simp only [htt]
  by_cases e : i = j
  · subst e; simp
  · rw [if_neg (fun e' => e (Fin.ext e'.symm)), if_neg e]

theorem blockSwapMatrix_mem_symmetricSpace (hr : 2 * r ≤ N) : g.InAdelicSymmetricSpace (GlobalChoices.un (((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k)).map (algebraMap k (RamanujanSelberg.Ad k)))) := by
  set M := ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k)).map (algebraMap k (RamanujanSelberg.Ad k)) with hM
  have hMM : M * M = 1 := by
    rw [hM, ← Matrix.map_mul, blockSwapMatrix_sq hr, Matrix.map_one _ (map_zero _) (map_one _)]
  have hu : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse hMM)
  have hbar : ∀ i j, g.c (M i j) = M i j := by
    intro i j
    rw [hM, map_apply, g.hc.2, blockSwapMatrix_apply_eq_ite hr]
    split_ifs <;> simp
  unfold GlobalChoices.InAdelicSymmetricSpace
  apply Units.ext
  rw [Units.val_mul, Units.val_one]
  unfold GlobalChoices.bar
  change (GlobalChoices.un M).val * (GlobalChoices.un M).val.map g.c.toRingHom = 1
  rw [unitOfMatrix_val _ hu]
  have : M.map g.c.toRingHom = M := by ext i j; exact hbar i j
  rw [this, hMM]

end ArtinGaloisProofs.SliceLevelBound
