import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIdentity.RowMeasurePreserving
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.a5_x2
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

instance hy : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
instance hx : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar

def idx {n r : ℕ} (h : r < n) :
    Tri r ⊕ (Fin r ⊕ ((Fin (n - r - 1) × Fin r) ⊕ Tri (n - r))) ≃ Tri n where
  toFun
    | Sum.inl q => ⟨(⟨q.1.1.val + (n - r), by omega⟩, ⟨q.1.2.val + (n - r), by omega⟩),
        Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 q.2; omega)⟩
    | Sum.inr (Sum.inl c) => ⟨(⟨n - r - 1, by omega⟩, ⟨c.val + (n - r), by omega⟩), Fin.mk_lt_mk.2 (by omega)⟩
    | Sum.inr (Sum.inr (Sum.inl ic)) => ⟨(⟨ic.1.val, by omega⟩, ⟨ic.2.val + (n - r), by omega⟩),
        Fin.mk_lt_mk.2 (by omega)⟩
    | Sum.inr (Sum.inr (Sum.inr q)) => ⟨(⟨q.1.1.val, by omega⟩, ⟨q.1.2.val, by omega⟩),
        Fin.mk_lt_mk.2 (Fin.lt_def.1 q.2)⟩
  invFun p :=
    if h1 : n - r ≤ p.1.1.val then Sum.inl ⟨(⟨p.1.1.val - (n - r), by omega⟩, ⟨p.1.2.val - (n - r), by omega⟩),
      Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 p.2; omega)⟩
    else if h2 : p.1.2.val < n - r then Sum.inr (Sum.inr (Sum.inr ⟨(⟨p.1.1.val, by omega⟩, ⟨p.1.2.val, h2⟩),
      Fin.mk_lt_mk.2 (Fin.lt_def.1 p.2)⟩))
    else if h3 : p.1.1.val = n - r - 1 then Sum.inr (Sum.inl ⟨p.1.2.val - (n - r), by omega⟩)
    else Sum.inr (Sum.inr (Sum.inl (⟨p.1.1.val, by omega⟩, ⟨p.1.2.val - (n - r), by omega⟩)))
  left_inv q := by
    rcases q with q | c | ic | q
    · have := Fin.lt_def.1 q.2
      simp only [Fin.val_mk]
      rw [dif_pos (by omega)]
      congr 1; apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp
    · simp only [Fin.val_mk]
      rw [dif_neg (by omega), dif_neg (by omega)]
      simp [Fin.ext_iff]
    · simp only [Fin.val_mk]
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      simp only [Nat.add_sub_cancel, Fin.eta]
    · have := Fin.lt_def.1 q.2
      simp only [Fin.val_mk]
      rw [dif_neg (by omega), dif_pos (by omega)]
  right_inv p := by
    have hp := Fin.lt_def.1 p.2
    dsimp only
    split_ifs with h1 h2 h3 <;> apply Subtype.ext <;> apply Prod.ext <;> apply Fin.ext <;> simp <;> omega

def OneSubScaledSquare {r : ℕ} (b : Tri r → Q.y.K) : Matrix (Fin r) (Fin r) Q.y.K := 1 - dF Q • (StrictUpperOfCoordinates Q b * StrictUpperOfCoordinates Q b)

theorem strictUpper_mul_self_apply_eq_zero {r : ℕ} (b : Tri r → Q.y.K) (i j : Fin r) (hij : j ≤ i) : (StrictUpperOfCoordinates Q b * StrictUpperOfCoordinates Q b) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [StrictUpperOfCoordinates, of_apply]
  by_cases h1 : i < t
  · have h2 : ¬ t < j := fun h2 => absurd (h1.trans h2) (not_lt.2 hij)
    rw [dif_neg h2, mul_zero]
  · rw [dif_neg h1, zero_mul]

theorem Tb_apply_eq_zero_of_lt {r : ℕ} (b : Tri r → Q.y.K) (i j : Fin r) (hij : j < i) : OneSubScaledSquare Q b i j = 0 := by
  simp [OneSubScaledSquare, Matrix.sub_apply, strictUpper_mul_self_apply_eq_zero Q b i j hij.le, one_apply_ne (Ne.symm hij.ne)]

theorem Tb_apply_diag_eq_one {r : ℕ} (b : Tri r → Q.y.K) (i : Fin r) : OneSubScaledSquare Q b i i = 1 := by
  simp [OneSubScaledSquare, Matrix.sub_apply, strictUpper_mul_self_apply_eq_zero Q b i i le_rfl]

theorem continuous_NT {r : ℕ} : Continuous (fun b : Tri r → Q.y.K => StrictUpperOfCoordinates Q b) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [StrictUpperOfCoordinates, of_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

abbrev Par (n r : ℕ) (K : Type) : Type :=
  (Tri r → K) × ((Fin r → K) × ((Fin (n - r - 1) × Fin r → K) × (Tri (n - r) → K)))

def BlockShearMap {n r : ℕ} (w : Par n r Q.y.K) : Par n r Q.y.K :=
  (w.1, (-Matrix.vecMul w.2.1 (OneSubScaledSquare Q w.1),
    ((fun ic : Fin (n - r - 1) × Fin r => (-Matrix.vecMul (fun c => w.2.2.1 (ic.1, c)) (OneSubScaledSquare Q w.1)) ic.2), w.2.2.2)))

def ParameterProductMeasure (n r : ℕ) : Measure (Par n r Q.y.K) :=
  (Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod
    ((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dy.dx)))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem Sh_mp {n r : ℕ} : MeasurePreserving (BlockShearMap Q (n := n) (r := r)) (ParameterProductMeasure Q n r) (ParameterProductMeasure Q n r) := by
  have hg : ∀ b : Tri r → Q.y.K, MeasurePreserving
      (fun w : (Fin r → Q.y.K) × ((Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K)) =>
        (-Matrix.vecMul w.1 (OneSubScaledSquare Q b),
          ((fun ic : Fin (n - r - 1) × Fin r => (-Matrix.vecMul (fun c => w.2.1 (ic.1, c)) (OneSubScaledSquare Q b)) ic.2), w.2.2)))
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dy.dx)))
      ((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dy.dx))) :=
    fun b => (measurePreserving_neg_vecMul_unitriangular Q.Dy (OneSubScaledSquare Q b) (Tb_apply_eq_zero_of_lt Q b) (Tb_apply_diag_eq_one Q b)).prod
      ((rows_mp Q.Dy _ _ _ (measurePreserving_neg_vecMul_unitriangular Q.Dy (OneSubScaledSquare Q b) (Tb_apply_eq_zero_of_lt Q b) (Tb_apply_diag_eq_one Q b))).prod (MeasurePreserving.id _))
  have hT : Continuous (fun b : Tri r → Q.y.K => OneSubScaledSquare Q b) := by
    unfold OneSubScaledSquare; exact continuous_const.sub (((continuous_NT Q).matrix_mul (continuous_NT Q)).const_smul (dF Q))
  have hm : Measurable (Function.uncurry fun (b : Tri r → Q.y.K)
      (w : (Fin r → Q.y.K) × ((Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K))) =>
        (-Matrix.vecMul w.1 (OneSubScaledSquare Q b),
          ((fun ic : Fin (n - r - 1) × Fin r => (-Matrix.vecMul (fun c => w.2.1 (ic.1, c)) (OneSubScaledSquare Q b)) ic.2), w.2.2))) := by
    apply Continuous.measurable
    refine Continuous.prodMk ((continuous_snd.fst.matrix_vecMul (hT.comp continuous_fst)).neg)
      (Continuous.prodMk (continuous_pi fun ic => ?_) continuous_snd.snd.snd)
    exact (continuous_apply ic.2).comp (((continuous_pi fun c => (continuous_apply (ic.1, c)).comp
      continuous_snd.snd.fst).matrix_vecMul (hT.comp continuous_fst)).neg)
  exact (MeasurePreserving.id (Measure.pi fun _ : Tri r => Q.Dy.dx)).skew_product hm (Filter.Eventually.of_forall fun b => (hg b).map_eq)

end ArtinGaloisProofs.a5_x2
