import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
set_option autoImplicit false
open scoped Classical
open IsDedekindDomain NumberField
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.DoubleCosetLeftReps CategoryTheory

theorem ArtinGalois.Fam.sphericalHeckeOperatorsCommute_holds : ArtinGalois.Fam.SphericalHeckeOperatorsCommute := by
  intro B D c W0 n 𝔞 cc ψ ψ' w _ hw
  obtain ⟨π, hπ⟩ := exists_unif (D := D) w
  have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have he : ∀ i : ℕ, ∀ j : Fin D.N, (if j.val < i then π else 1) ≠ 0 := fun i j => by
    split_ifs
    · exact hπ0
    · exact one_ne_zero
  have hTop : ∀ i (φ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)),
      IsTop D _ _ w i φ → ∃ Rb, IsDoubleCosetLeftReps (IntegralGeneralLinear₄ w D.N) (dg _ (he i)) Rb ∧
        ∀ f g, (Rep.fn D φ f).1 g = ∑ x ∈ Rb, f.1 (g * loc w D.N x) := by
    intro i φ hφ
    obtain ⟨Rb, hR, hRt⟩ := exists_reps (dg _ (he i))
    exact ⟨Rb, hR, op_eval hw c W0 𝔞 _ hR hRt (fun t ht => hφ π hπ t ht)⟩
  have descentField1 : ∀ (a : w.adicCompletion D.K) (ha : a ≠ 0) (g : GL (Fin D.N) (w.adicCompletion D.K)),
      dg (fun _ => a) (fun _ => ha) * g = g * dg (fun _ => a) (fun _ => ha) := by
    intro a ha g
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, diagonalUnit_val_eq_diagonal]
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  let t0 := dg (fun _ => π) (fun _ => hπ0)
  let t1 := dg (fun _ => π⁻¹) (fun _ => inv_ne_zero hπ0)
  have h10 : loc w D.N t1 * loc w D.N t0 = 1 := by
    rw [← map_mul, ← map_one (loc w D.N)]
    congr 1
    apply Units.ext
    rw [Units.val_mul, diagonalUnit_val_eq_diagonal, diagonalUnit_val_eq_diagonal, Matrix.diagonal_mul_diagonal, Units.val_one]
    convert Matrix.diagonal_one
    exact inv_mul_cancel₀ hπ0
  have h01 : loc w D.N t0 * loc w D.N t1 = 1 := by
    rw [← map_mul, ← map_one (loc w D.N)]
    congr 1
    apply Units.ext
    rw [Units.val_mul, diagonalUnit_val_eq_diagonal, diagonalUnit_val_eq_diagonal, Matrix.diagonal_mul_diagonal, Units.val_one]
    convert Matrix.diagonal_one
    exact mul_inv_cancel₀ hπ0
  have ET : IsInverseCentralHeckeOperator D _ _ w ψ' → ∀ f g, (Rep.fn D ψ' f).1 g = f.1 (g * loc w D.N t1) := by
    intro hinv f g
    have hs := single_reps t1 (descentField1 _ _)
    rw [op_eval hw c W0 𝔞 t1 hs.1 hs.2 (fun t ht => hinv π hπ t ht) f g, Finset.sum_singleton]
  refine ⟨?_, ?_, ?_⟩
  · intro i j _ _ _ _ hi hj
    obtain ⟨R1, hR1, E1⟩ := hTop i ψ hi
    obtain ⟨R2, hR2, E2⟩ := hTop j ψ' hj
    apply hom_eq
    intro f g
    rw [fn_comp, fn_comp]
    simp only [E1, E2]
    have H := hecke_comm gelfand_groupElement_integralGeneralLinear_transpose hR1 hR2 (fun h => f.1 (g * loc w D.N h)) (fun h k hk => by
      show f.1 (g * loc w D.N (h * k)) = f.1 (g * loc w D.N h)
      rw [map_mul, ← mul_assoc]
      exact f_inv hw c W0 𝔞 f _ hk)
    simp only [map_mul, ← mul_assoc] at H
    exact H.symm
  · intro hN hinv
    have hNe : (fun j : Fin D.N => if j.val < D.N then π else 1) = fun _ => π := funext fun j => if_pos j.isLt
    have E0 : ∀ f g, (Rep.fn D ψ f).1 g = f.1 (g * loc w D.N t0) := by
      intro f g
      have hs := single_reps t0 (descentField1 _ _)
      rw [op_eval hw c W0 𝔞 t0 hs.1 hs.2 (fun t ht => hN π hπ t (by rw [hNe]; exact ht)) f g, Finset.sum_singleton]
    refine ⟨hom_eq_id fun f g => ?_, hom_eq_id fun f g => ?_⟩
    · rw [fn_comp, ET hinv, E0, mul_assoc, h10, mul_one]
    · rw [fn_comp, E0, ET hinv, mul_assoc, h01, mul_one]
  · intro i _ _ hi hinv
    obtain ⟨R1, hR1, E1⟩ := hTop i ψ hi
    apply hom_eq
    intro f g
    rw [fn_comp, fn_comp]
    simp only [E1, ET hinv]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_assoc, mul_assoc, central_loc π⁻¹ t1 (diagonalUnit_val_eq_diagonal _ _) (loc w D.N x)]
