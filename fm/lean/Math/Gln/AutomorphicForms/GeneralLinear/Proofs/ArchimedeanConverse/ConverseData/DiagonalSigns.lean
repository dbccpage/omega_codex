import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.DiagonalSigns
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.FiniteParts
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.CompactModuloUnipotent
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.LongestWeylElement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseTheoremData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.Proofs₂.ConverseTestMeasure (cS_spec)
open GeneralLinearForms.Proofs₂.TestMeasureCompactSupport (cS_eq cS_l cS_r)
open GeneralLinearForms.Proofs₂.ZetaIntegralFiniteParts (localComponent_longWeyl_mul_transposeInv infComponent_longWeyl_mul_transposeInv localComponent_transposeInv infComponent_transposeInv localComponent_longWeyl infComponent_longWeyl t1)
open GeneralLinearForms.Proofs₂.TestFunctionConstruction (localComponent_upperBlock archComponent_upperBlock_eq cont_up)
open GeneralLinearForms.Proofs₂.BigCellVector (longestWeyl_mul_diagonal_mul_longestWeyl)
open GeneralLinearForms.Proofs₂.LongWeylElement (longWeylElement_mul_self)

section pure
variable {R : Type} [CommRing R] {m : ℕ}

def tv (s : Fin m → Rˣ) : Fin (m + 1) → Rˣ := fun i => if h : i.val < m then s ⟨i, h⟩ else 1

theorem blockEmbedding_diagonal₂ (hm : St_mat) (s : Fin m → Rˣ) : up m.le_succ (dg s) = dg (tv s) := by
  apply Units.ext
  ext i j
  rw [((hm R (m + 1)).up m m.le_succ (dg s)).2.2.2.2 i j]
  simp only [dg, diagonal_apply, tv]
  by_cases e : i.val < m ∧ j.val < m
  · rw [dif_pos e, dif_pos e.1]
    simp only [Fin.ext_iff]
  · rw [dif_neg e]
    by_cases ij : i = j
    · subst ij
      rw [if_pos rfl, if_pos rfl, dif_neg (fun h => e ⟨h, h⟩)]; rfl
    · rw [if_neg ij, if_neg ij]

theorem transposeInv_diagonalGL {n : ℕ} (t : Fin n → Rˣ) : transposeInverse₃ (dg t) = dg t⁻¹ := Units.ext (diagonal_transpose _)

def sv (R : Type) [CommRing R] (m : ℕ) : Fin m → Rˣ := fun j => (-1) ^ (m - j.val)

theorem sgn (hm : St_mat) : dg (fun i : Fin (m + 1) => (-1 : Rˣ) ^ i.val) * wl (m + 1) = wl (m + 1) * transposeInverse₃ (up m.le_succ (dg (sv R m))) := by
  rw [blockEmbedding_diagonal₂ hm, transposeInv_diagonalGL]
  have h := longestWeyl_mul_diagonal_mul_longestWeyl (tv (sv R m))⁻¹
  have e : (fun i : Fin (m + 1) => (tv (sv R m))⁻¹ (Fin.rev i)) = fun i : Fin (m + 1) => (-1 : Rˣ) ^ i.val := by
    funext i
    simp only [Pi.inv_apply, tv, sv, Fin.val_rev]
    have hi := i.2
    by_cases h0 : i.val = 0
    · rw [dif_neg (by omega), h0]; simp
    · rw [dif_pos (by omega), show m - (m + 1 - (i.val + 1)) = i.val by omega, ← inv_pow, inv_neg_one]
  rw [← e, ← h, mul_assoc, longWeylElement_mul_self, mul_one]

end pure

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem cS_one (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) : EisensteinSums.cS S (1 : G k n) = 1 := by
  refine hc.ext _ _ (by rw [(cS_spec hc S _).1, map_one]) fun v => ?_
  rw [(cS_spec hc S _).2, map_one, ite_self]

theorem cS_on (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) {z : G k n} (hz : IsTrivialOffPlaces S z) : EisensteinSums.cS S z = z := by
  have := cS_l hc S hz 1
  rwa [mul_one, cS_one hc, mul_one] at this

theorem cS_up (hb : St_base) (S : Finset (Pl k)) (h : G k m) : EisensteinSums.cS S (uh h) = uh (EisensteinSums.cS S h) := by
  refine (hb.cmp k (m + 1)).ext _ _ ?_ fun v => ?_
  · rw [(cS_spec (hb.cmp k _) S _).1, archComponent_upperBlock_eq hb.mat, (cS_spec (hb.cmp k _) S _).1, map_one]
  · rw [(cS_spec (hb.cmp k _) S _).2, localComponent_upperBlock hb.mat, localComponent_upperBlock hb.mat, (cS_spec (hb.cmp k _) S _).2]
    split_ifs
    · rfl
    · rw [map_one]

theorem cS_tinv_eq_tinv_cS (hb : St_base) (hW : InverseTransposeLongWeylRules) (S : Finset (Pl k)) (h : G k n) : EisensteinSums.cS S (transposeInverse₃ h) = transposeInverse₃ (EisensteinSums.cS S h) := by
  refine (hb.cmp k n).ext _ _ ?_ fun v => ?_
  · rw [(cS_spec (hb.cmp k _) S _).1, infComponent_transposeInv hW, (cS_spec (hb.cmp k _) S _).1, t1]
  · rw [(cS_spec (hb.cmp k _) S _).2, localComponent_transposeInv hW, localComponent_transposeInv hW, (cS_spec (hb.cmp k _) S _).2]
    split_ifs
    · rfl
    · rw [t1]

theorem act_eq (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (μ : G k n →₀ ℂ) (κ : G k n → ℂ) {x x' : G k n} (e : ∀ v ∈ S, gv v x = gv v x') :
    act μ (fun g => κ (EisensteinSums.cS S g)) x = act μ (fun g => κ (EisensteinSums.cS S g)) x' := by
  unfold act
  refine Finsupp.sum_congr fun y _ => ?_
  show μ y * κ (EisensteinSums.cS S (x * y)) = μ y * κ (EisensteinSums.cS S (x' * y))
  rw [cS_eq hc S (g := x * y) (h := x' * y) fun v hv => by rw [map_mul, map_mul, e v hv]]

end GeneralLinearForms.Proofs₂.ConverseTheoremData
