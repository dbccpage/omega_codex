module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SiegelReduction.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem siegelCoords_siegelMatrix (t : SiegelIndex g → ℂ) : siegelCoords (siegelMatrix t) = t := by
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rcases eq_or_ne i j with rfl | hne
  · simp only [siegelCoords, siegelMatrix_apply, le_refl, dite_true, ite_true]
    ring
  · have hji : ¬ j ≤ i := fun h => hne (le_antisymm hij h)
    simp [siegelCoords, siegelMatrix_apply, hij, hji, hne]

private theorem baseMatrix_add (x y : BaseIndex g → ℂ) : baseMatrix (x + y) = baseMatrix x + baseMatrix y := by
  simp only [baseMatrix, siegelMatrix, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem baseMatrix_smul (c : ℂ) (x : BaseIndex g → ℂ) : baseMatrix (c • x) = c • baseMatrix x := by
  simp only [baseMatrix, siegelMatrix, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem siegelCoords_add (A B : Matrix (Fin g) (Fin g) ℂ) :
    siegelCoords (A + B) = siegelCoords A + siegelCoords B := by
  funext p
  simp only [siegelCoords, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

private theorem siegelCoords_smul (c : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    siegelCoords (c • A) = c • siegelCoords A := by
  funext p
  simp only [siegelCoords, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem isSymm_congr (V : Matrix (Fin g) (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (Vᵀ * τ * V).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hτ.eq, Matrix.mul_assoc]

private def congrConeMap (V : Matrix (Fin g) (Fin g) ℂ) : (BaseIndex g → ℂ) →ₗ[ℂ] BaseIndex g → ℂ where
  toFun := coneMap (fun τ => Vᵀ * τ * V) (fun _ => 1)
  map_add' x y := by
    funext o
    cases o with
    | none => simp [coneMap]
    | some p =>
      simp only [coneMap, Option.elim_some, Pi.add_apply, baseMatrix_add, Matrix.mul_add, Matrix.add_mul,
        siegelCoords_add]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [coneMap, mul_assoc]
    | some p =>
      simp only [coneMap, Option.elim_some, Pi.smul_apply, baseMatrix_smul, Matrix.mul_smul, Matrix.smul_mul,
        siegelCoords_smul, RingHom.id_apply]

private theorem congrConeMap_comp {V W : Matrix (Fin g) (Fin g) ℂ} (h : W * V = 1) :
    (congrConeMap V).comp (congrConeMap W) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun o => ?_
  cases o with
  | none => simp [congrConeMap, coneMap]
  | some p =>
    change siegelCoords (Vᵀ * baseMatrix (coneMap (fun τ => Wᵀ * τ * W) (fun _ => 1) x) * V) p = x (some p)
    rw [baseMatrix_coneMap (fun τ hτ => isSymm_congr W hτ)]
    have hc : Vᵀ * (Wᵀ * baseMatrix x * W) * V = (W * V)ᵀ * baseMatrix x * (W * V) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hc, h, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, baseMatrix, siegelCoords_siegelMatrix]

private theorem congr_siegelDirection_apply (V : Matrix (Fin g) (Fin g) ℂ) {a b : Fin g} (hab : a ≤ b) (i j : Fin g) :
    (Vᵀ * siegelDirection ⟨(a, b), hab⟩ * V) i j = V a i * V b j + V b i * V a j := by
  simp only [siegelDirection, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

private theorem exists_int_toMatrix' (U : Matrix (Fin g) (Fin g) ℤ) (o q : BaseIndex g) :
    ∃ n : ℤ, LinearMap.toMatrix' (congrConeMap (U.map ((↑) : ℤ → ℂ))) o q = n := by
  rw [LinearMap.toMatrix'_apply]
  cases q with
  | none =>
    have hB : baseMatrix (Pi.single (none : BaseIndex g) (1 : ℂ)) = 0 := by
      simp [baseMatrix, siegelMatrix]
    cases o with
    | none => exact ⟨1, by simp [congrConeMap, coneMap]⟩
    | some p => exact ⟨0, by simp [congrConeMap, coneMap, hB, siegelCoords]⟩
  | some q =>
    have hB : baseMatrix (Pi.single (some q) (1 : ℂ)) = siegelDirection q := by
      simp [baseMatrix, siegelMatrix, Pi.single_apply]
    cases o with
    | none => exact ⟨0, by simp [congrConeMap, coneMap]⟩
    | some p =>
      obtain ⟨⟨i, j⟩, hij⟩ := p
      obtain ⟨⟨a, b⟩, hab⟩ := q
      have hv : congrConeMap (U.map ((↑) : ℤ → ℂ)) (Pi.single (some ⟨(a, b), hab⟩) 1) (some ⟨(i, j), hij⟩) =
          siegelCoords ((U.map ((↑) : ℤ → ℂ))ᵀ * siegelDirection ⟨(a, b), hab⟩ * U.map ((↑) : ℤ → ℂ))
            ⟨(i, j), hij⟩ := by
        change siegelCoords (_ * baseMatrix (Pi.single (some ⟨(a, b), hab⟩) (1 : ℂ)) * _) ⟨(i, j), hij⟩ = _
        rw [hB]
      rw [hv]
      simp only [siegelCoords]
      split_ifs with h
      · refine ⟨U a i * U b i, ?_⟩
        obtain rfl : i = j := h
        simp only [congr_siegelDirection_apply _ hab, Matrix.map_apply]
        push_cast
        ring
      · refine ⟨U a i * U b j + U b i * U a j, ?_⟩
        simp only [congr_siegelDirection_apply _ hab, Matrix.map_apply]
        push_cast
        ring

private theorem exists_int_det (U : Matrix (Fin g) (Fin g) ℤ) :
    ∃ n : ℤ, LinearMap.det (congrConeMap (U.map ((↑) : ℤ → ℂ))) = n := by
  choose M hM using exists_int_toMatrix' U
  refine ⟨(Matrix.of M).det, ?_⟩
  have hA : LinearMap.toMatrix' (congrConeMap (U.map ((↑) : ℤ → ℂ))) = (Int.castRingHom ℂ).mapMatrix (Matrix.of M) :=
    Matrix.ext fun o q => by simp [hM]
  rw [← LinearMap.det_toMatrix', hA, ← RingHom.map_det]
  rfl

private theorem coneMap_eq_congrConeMap (V : Matrix (Fin g) (Fin g) ℂ) :
    coneMap (fun τ => Vᵀ * τ * V) (fun _ => 1) = ⇑(LinearMap.toContinuousLinearMap (congrConeMap V)) :=
  rfl

theorem contDiff_coneMap_unimodular (U : Matrix (Fin g) (Fin g) ℤ) :
    ContDiff ℂ ∞ (coneMap (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) := by
  rw [coneMap_eq_congrConeMap]
  exact ContinuousLinearMap.contDiff _

theorem det_fderiv_coneMap_unimodular {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (x : BaseIndex g → ℂ) :
    LinearMap.det (fderiv ℂ (coneMap (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (BaseIndex g → ℂ) →ₗ[ℂ] BaseIndex g → ℂ) = 1 ∨
      LinearMap.det (fderiv ℂ (coneMap (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (BaseIndex g → ℂ) →ₗ[ℂ] BaseIndex g → ℂ) = -1 := by
  rw [coneMap_eq_congrConeMap, ContinuousLinearMap.fderiv, LinearMap.coe_toContinuousLinearMap]
  have hWV : (U⁻¹).map ((↑) : ℤ → ℂ) * U.map ((↑) : ℤ → ℂ) = 1 := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix (Matrix.nonsing_inv_mul U hU)
    rw [map_mul, map_one] at h
    exact h
  obtain ⟨n, hn⟩ := exists_int_det U
  obtain ⟨m, hm⟩ := exists_int_det U⁻¹
  have hnm : (n : ℂ) * m = 1 := by
    rw [← hn, ← hm, ← LinearMap.det_comp, congrConeMap_comp hWV, LinearMap.det_id]
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  rw [hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm' with h | h <;> simp [h]

end AbcNumberFields.ThetaHeights
