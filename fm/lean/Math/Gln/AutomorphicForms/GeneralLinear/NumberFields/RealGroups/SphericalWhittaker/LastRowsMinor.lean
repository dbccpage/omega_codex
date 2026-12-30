import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.WeightSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂

variable {j k n : ℕ}

def minor (j k : ℕ) : AlternatingMap ℝ (Fin (j + k) → ℝ) ℝ (Fin k) := Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft ℝ ℝ (Fin.natAdd j))
theorem minor_apply (x : Fin k → Fin (j + k) → ℝ) : minor j k x = (Matrix.of fun a b => x a (Fin.natAdd j b)).det := rfl
def Del (x : Fin k → Fin (j + k) → ℝ) (g : GL (Fin (j + k)) ℝ) : ℂ := minor j k fun a => g.val *ᵥ x a

theorem minor_upper {T : Matrix (Fin (j + k)) (Fin (j + k)) ℝ} (hT : ∀ a b, b < a → T a b = 0) (x : Fin k → Fin (j + k) → ℝ) :
    minor j k (fun a => T *ᵥ x a) = (∏ b, T (Fin.natAdd j b) (Fin.natAdd j b)) * minor j k x := by
  have d := det_of_isUpperTriangular (M := T.submatrix (Fin.natAdd j) (Fin.natAdd j)) fun a b h => hT _ _ ((Fin.natAdd_lt_natAdd_iff j).2 h)
  simp only [submatrix_apply] at d
  rw [← d, mul_comm, ← det_transpose (T.submatrix _ _), minor_apply, minor_apply, ← det_mul]
  congr 1; ext a b
  have z : ∀ c : Fin j, T (Fin.natAdd j b) (Fin.castAdd k c) = 0 := fun c => hT _ _ (by simp [Fin.lt_def]; omega)
  simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_add, z, mul_comm]

theorem Del_mul (x : Fin k → Fin (j + k) → ℝ) (g h : GL (Fin (j + k)) ℝ) : Del x (g * h) = Del (fun a => h.val *ᵥ x a) g := by simp [Del]

theorem Del_left (x : Fin k → Fin (j + k) → ℝ) (y : GL (Fin (j + k)) ℝ) (t : Fin (j + k) → ℝˣ) (g) (hy : Uni y) :
    Del x (y * dg t * g) = (∏ b, ((t (Fin.natAdd j b)).val : ℂ)) * Del x g := by
  have e : ∀ a b, b ≤ a → (y * dg t).val a b = if a = b then (t b).val else 0 := fun a b h => by
    rw [Units.val_mul]; simp [dg, hy a b h]
  rw [Del_mul, Del, minor_upper fun a b h => by rw [e a b h.le, ite_eq_right h.ne']]
  simp only [e _ _ le_rfl]; simp [Del]

theorem lastRowsMinor_smooth (x : Fin k → Fin (j + k) → ℝ) : JacquetFunctionals.Sm (Del x) := fun g =>
  ⟨fun z => minor j k fun a => g.val *ᵥ (of z *ᵥ x a), (ofRealCLM.contDiff.comp (f := fun z => minor j k fun a => g.val *ᵥ (of z *ᵥ x a)) (by
    simp only [minor_apply, det_apply', of_apply, mulVec, dotProduct]; fun_prop)).contDiffOn, fun h => by simp [Del]; rfl⟩

def fst (j k : ℕ) (a : Fin k) : Fin (j + k) → ℝ := Pi.single (Fin.natAdd j a).rev 1

theorem lastRowsMinor_longWeyl : Del (fst j k) (wl _) = 1 := by
  have : (Matrix.of fun a b => ((wl (j + k) : GL _ ℝ).val *ᵥ fst j k a) (Fin.natAdd j b)) = 1 := by
    ext a b; simp [fst, wl, one_apply, eq_comm]
  rw [Del, minor_apply, this, det_one, ofReal_one]

theorem Del_right (g u : GL (Fin (j + k)) ℝ) (hu : Uni u) : Del (fst j k) (g * u) = Del (fst j k) g := by
  have := minor_upper (T := of fun c d => u.val d.rev c.rev) (fun a b h => by
    rw [of_apply, hu _ _ (Fin.rev_le_rev.2 h.le), ite_eq_right (by simpa using h.ne)]) fun b d => g.val (Fin.natAdd j b) d.rev
  simp only [of_apply, hu _ _ le_rfl, ite_true, Finset.prod_const_one, one_mul, minor_apply] at this
  rw [Del, Del, minor_apply, minor_apply, ← det_transpose, ← det_transpose (of fun a b => (g.val *ᵥ _) _)]
  congr 1
  convert this using 2 <;> ext a b
  · simp only [fst, transpose_apply, of_apply, mulVec_single_one, col_apply, Units.val_mul, Matrix.mul_apply]
    rw [← Equiv.sum_comp Fin.revPerm]; simp [mul_comm, mulVec, dotProduct]
  · simp [fst]

theorem fam_value {L : List CharacterEntry} {S : Fam (GL (Fin n) ℝ) n k} (hS : IsFam (MonoidHom.id _) S) (mem : ∀ x, S x ∈ NormalisedPrincipalSeries L) (h0 : S ≠ 0) :
    ∃ I : Fin k → Fin n, I.Injective ∧ (∀ a, a ∈ Set.range I ↔ Odd (L.getD a 0).1) ∧ S (fun b => Pi.single (I b) 1) 1 ≠ 0 := by
  have : ∃ I : Fin k → Fin n, I.Injective ∧ S (fun b => Pi.single (I b) 1) 1 ≠ 0 := by
    by_contra! h
    have z : (LinearMap.proj (R := ℝ) (φ := fun _ : GL (Fin n) ℝ => ℂ) 1).compAlternatingMap S = 0 :=
      (Pi.basisFun ℝ (Fin n)).ext_alternating fun I hI => by simpa using h I hI
    refine h0 (AlternatingMap.ext fun x => funext fun g => ?_)
    obtain ⟨y, t, o, hy, ho, rfl⟩ := IwasawaGramDeterminant.exists_iwasawa_unipotent_diagonal_unitary s_JacquetFunctionals_St_k2 g
    have := (hS o x 1 ho).trans (DFunLike.congr_fun z _)
    rw [one_mul, MonoidHom.id_apply] at this
    rw [(mem x).2 y t o hy, this]; simp
  obtain ⟨I, hI, ne⟩ := this
  refine ⟨I, hI, fun a => ?_, ne⟩
  let t : Fin n → ℝˣ := fun i => if i = a then -1 else 1
  have l := (mem fun b => Pi.single (I b) 1).2 1 t 1 fun a b _ => by simp [one_apply]
  have r := hS (dg t) (fun b => Pi.single (I b) 1) 1 (by
    simp only [IsUnitaryGL, dg, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; by_cases h : i = a <;> simp [t, h])
  have e : (fun b => (dg t).val *ᵥ Pi.single (I b) 1) = fun b => (t (I b)).val • (Pi.single (I b) 1 : Fin n → ℝ) := by
    funext b c; by_cases h : c = I b <;> simp [dg, h]
  rw [MonoidHom.id_apply, e, S.map_smul_univ, ← mul_one (1 * dg t), l, Pi.smul_apply, real_smul,
    Finset.prod_eq_single a (fun i _ h => by simp [t, h, ArchimedeanWhittaker.ch, mp, md, cc]) (by simp)] at r
  replace r : (-1 : ℂ) ^ (L.getD a 0).1 = (∏ b, (t (I b)).val : ℝ) := by
    simpa [t, ArchimedeanWhittaker.ch, mp, md, cc] using mul_right_cancel₀ ne r
  constructor
  · rintro ⟨b, rfl⟩
    rw [Finset.prod_eq_single b (fun c _ h => by simp [t, hI.ne h]) (by simp)] at r
    by_contra h
    rw [(Int.not_odd_iff_even.1 h).neg_one_zpow] at r
    norm_num [t] at r
  · intro h
    by_contra h'
    rw [h.neg_one_zpow, Finset.prod_eq_one fun c _ => by simp [t, show I c ≠ a from fun e => h' ⟨c, e⟩]] at r
    norm_num at r

end GeneralLinearForms.Least
