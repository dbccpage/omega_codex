import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.PrincipalSeriesZeta.JointIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Eigenfunctionals.DominantDiagonal

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem sr_small {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (hχ : Chr χ ρ) {t : v.adicCompletion k} (t0 : t ≠ 0) (t1 : ‖t‖ < 1) : ∃ R1 : ℝ, ∀ R, R1 ≤ R →
    ∀ κ ∈ SR χ R n, ∀ a b : Fin n, b < a → ‖κ.val a b‖ ≤ ‖t‖ := by
  have tp : 0 < ‖t‖ := norm_pos_iff.2 t0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos tp hχ.pos) t1
  refine ⟨‖(t ^ m)⁻¹‖, fun R hR κ hκ a b hab => ?_⟩
  by_contra hc
  have hc : ‖t‖ < ‖κ.val a b‖ := not_le.1 hc
  have tm : 0 < ‖t‖ ^ m := pow_pos tp m
  have big : ρ < ‖(t ^ m)⁻¹ * κ.val a b‖ := by
    rw [norm_mul, norm_inv, norm_pow]
    have h2 : ρ * ‖t‖ ^ m < ‖t‖ := by
      have := (lt_div_iff₀ hχ.pos).1 hm
      linarith
    rw [inv_mul_eq_div, lt_div_iff₀ tm]
    linarith
  obtain ⟨y, y1, y2⟩ := hχ.non _ big
  refine y2 ?_
  have := hκ ⟨(b, a), hab.le⟩ hab.ne ((t ^ m)⁻¹ * y) (by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) y1).trans hR)
  rw [← this]; congr 1; ring

theorem sr_fix (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) (hg1 : St_g1) {α : List ℂ} {f : GL (Fin n) (v.adicCompletion k) → ℂ} (hf : Ind (chU v α) f)
    {t : v.adicCompletion k} (t1 : ‖t‖ < 1) (hl : HasLevelAlong v (MonoidHom.id _) t f) {κ : GL (Fin n) (v.adicCompletion k)} (hκ : κ ∈ KO v n) (hs : ∀ a b : Fin n, b < a → ‖κ.val a b‖ ≤ ‖t‖) :
    (∀ i, ‖κ.val i i‖ = 1) ∧ f κ = f 1 := by
  obtain ⟨y, d, l, y1, y2, d1, l1, l2, l3, rfl⟩ := hg1 k v n t κ t1 hκ hs
  have lv := GeneralLinearForms.Proofs₂.EigenfunctionalExtension.low_val hm l2
  have yk := (C.ko v y).1 y1
  constructor
  · intro i
    refine le_antisymm ((C.ko v _).1 hκ i i).1 ?_
    have e : (y * dg d * l).val i i = (d i).val + ∑ j ∈ Finset.univ.erase i, y.val i j * (d j).val * l.val j i := by
      have e1 : ∀ j, (y * dg d).val i j = y.val i j * (d j).val := fun j => by
        rw [Units.val_mul]; simp [dg, mul_diagonal]
      rw [Units.val_mul, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · rw [e1, y2 i i le_rfl, lv i i le_rfl]; simp
      · exact Finset.sum_congr rfl fun j _ => by rw [e1]
    have hE : ‖∑ j ∈ Finset.univ.erase i, y.val i j * (d j).val * l.val j i‖ ≤ ‖t‖ := by
      refine norm_sum_le_adicCompletion Bs _ _ (norm_nonneg _) fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      rcases lt_or_gt_of_ne hji with h | h
      · rw [y2 i j h.le, if_neg hji.symm]; simp
      · rw [norm_mul, norm_mul, d1, mul_one]
        exact (mul_le_mul (yk i j).1 (l3 j i h) (norm_nonneg _) zero_le_one).trans (one_mul _).le
    by_contra hc
    have hc : ‖(y * dg d * l).val i i‖ < 1 := not_le.1 hc
    have : (d i).val = (y * dg d * l).val i i + -(∑ j ∈ Finset.univ.erase i, y.val i j * (d j).val * l.val j i) := by rw [e]; ring
    have h2 := ((Bs.nrm v ((y * dg d * l).val i i)).2.2 (-(∑ j ∈ Finset.univ.erase i, y.val i j * (d j).val * l.val j i))).2
    rw [← this, d1, norm_neg] at h2
    exact absurd h2 (not_le.2 (max_lt hc (hE.trans_lt t1)))
  · rw [hf y d l y2]
    have hl' : l ∈ PrincipalCongruenceSubgroup₉ v n t := by
      refine ⟨l1, fun a b => ?_⟩
      rw [Matrix.sub_apply, Matrix.one_apply]
      rcases le_or_gt a b with h | h
      · rw [lv a b h, sub_self, norm_zero]; exact norm_nonneg _
      · rw [if_neg h.ne', sub_zero]; exact l3 a b h
    have := hl l hl' 1
    rw [MonoidHom.id_apply, one_mul] at this
    rw [this, Finset.prod_eq_one (fun i _ => by simp [chU, d1]), one_mul]

end GeneralLinearForms.Proofs₂.PrincipalSeriesZetaIntegral
