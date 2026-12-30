import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SplitCentre02
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E2
open AdelicSymplecticBasics HeckeIntegralRelation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
def zA (S0 : Finset (Pl F)) (n : ℕ) (t : ℝ) : AdelicGL F S0 (Fin n) := (GeneralLinearGroup.scalar _ (eR F S0 t), 1)
theorem splitCenter_add (s t : ℝ) : zA (F := F) S0 n (s + t) = zA S0 n s * zA S0 n t := by simp [zA, semilocalExp_add]
theorem splitCenter_zero : zA (F := F) S0 n 0 = 1 := by simp [zA, semilocalExp_zero]
theorem splitCenter_comm (t : ℝ) (a : AdelicGL F S0 (Fin n)) : zA S0 n t * a = a * zA S0 n t :=
  Prod.ext (GeneralLinearGroup.scalar_commute _ _) (by simp [zA])
theorem continuous_splitCenter : Continuous (zA (F := F) S0 n) := by
  have : zA (F := F) S0 n = fun t => (dg fun _ => eR F S0 t, 1) := funext fun t => Prod.ext (Units.ext rfl) rfl
  rw [this]
  exact (continuous_diagonalGL₂.comp (continuous_pi fun _ => continuous_semilocalExp)).prodMk continuous_const
theorem absDet_splitCenter (t : ℝ) : abDet (zA (F := F) S0 n t) =
    Real.exp (Fintype.card (InfinitePlace F) * Fintype.card (Fin n) * t) := by
  rw [zA, abDet_sc]; simp [finiteAdelicAbs_one]
def tA (a : AdelicGL F S0 (Fin n)) : ℝ :=
  Real.log (abDet a) / (Fintype.card (InfinitePlace F) * Fintype.card (Fin n))
theorem tA_mul_eq_add (a b : AdelicGL F S0 (Fin n)) : tA (a * b) = tA a + tA b := by
  simp only [tA, abDet_mul, Real.log_mul (abDet_pos _).ne' (abDet_pos _).ne', add_div]
theorem tA_splitCentre (t : ℝ) : tA (zA (F := F) S0 n t) = t := by
  rw [tA, absDet_splitCenter, Real.log_exp, mul_div_cancel_left₀ _ dn_pos.ne']
theorem tA_normOne_eq_zero (g : NormOneAdelicGL F S0 n) : tA g.1 = 0 := by simp [tA, mem_normOneAdelicGL_iff.1 g.2]
theorem continuous_tA : Continuous (tA : AdelicGL F S0 (Fin n) → ℝ) :=
  (abDet_cont.log fun a => (abDet_pos a).ne').div_const _
theorem splitCentre_neg_tA_mul_mem_normOne (a : AdelicGL F S0 (Fin n)) : zA S0 n (-tA a) * a ∈ G1 F S0 (Fin n) := by
  rw [mem_normOneAdelicGL_iff, abDet_mul, absDet_splitCenter, tA, mul_neg, mul_div_cancel₀ _ dn_pos.ne', Real.exp_neg,
    Real.exp_log (abDet_pos a), inv_mul_cancel₀ (abDet_pos a).ne']
theorem normOneProjection_val (a : AdelicGL F S0 (Fin n)) : (pj a).1 = zA S0 n (-tA a) * a := by
  have key : ∀ t : ℝ, ∀ g : AdelicGL F S0 (Fin n), ((zA S0 n t * g).1).val =
      (diagonal fun _ => ((fun _ => Real.exp t), 1)) * g.1.val := fun t g => rfl
  obtain ⟨h2, t, ht, h1⟩ := Classical.epsilon_spec (p := fun g : NormOneAdelicGL F S0 n => g.1.2 = a.2 ∧ ∃ t : ℝ, 0 < t ∧
    a.1.val = (diagonal fun _ => ((fun _ => t), 1)) * g.1.1.val) ⟨⟨_, splitCentre_neg_tA_mul_mem_normOne a⟩, by simp [zA],
      Real.exp (tA a), Real.exp_pos _, by rw [← key, ← mul_assoc, ← splitCenter_add, add_neg_cancel, splitCenter_zero, one_mul]⟩
  have e : a = zA S0 n (Real.log t) * (pj a).1 :=
    Prod.ext (Units.ext (by rw [key, Real.exp_log ht]; exact h1)) (h2.symm.trans (one_mul _).symm)
  have e2 : tA a = Real.log t := by rw [e, tA_mul_eq_add, tA_splitCentre, tA_normOne_eq_zero, add_zero]
  rw [e2]
  conv_rhs => rw [e, ← mul_assoc, ← splitCenter_add, neg_add_cancel, splitCenter_zero, one_mul]
theorem normOneProjection_snd (a : AdelicGL F S0 (Fin n)) : (pj a).1.2 = a.2 := by simp [normOneProjection_val, zA]
theorem normOneProjection_coe (g : NormOneAdelicGL F S0 n) : pj g.1 = g := Subtype.ext (by
  rw [normOneProjection_val, tA_normOne_eq_zero, neg_zero, splitCenter_zero, one_mul])
theorem normOneProjection_of_mem {a : AdelicGL F S0 (Fin n)} (h : a ∈ G1 F S0 (Fin n)) : pj a = ⟨a, h⟩ := normOneProjection_coe ⟨a, h⟩
theorem normOneProjection_mul (a b : AdelicGL F S0 (Fin n)) : pj (a * b) = pj a * pj b := Subtype.ext (by
  show _ = (pj a).1 * (pj b).1
  simp only [normOneProjection_val, tA_mul_eq_add, neg_add, splitCenter_add, mul_assoc]
  rw [← mul_assoc a, ← splitCenter_comm, mul_assoc])
theorem normOneProjection_one : pj (1 : AdelicGL F S0 (Fin n)) = 1 := normOneProjection_coe 1
def pjH : AdelicGL F S0 (Fin n) →* NormOneAdelicGL F S0 n := ⟨⟨pj, normOneProjection_one⟩, normOneProjection_mul⟩
theorem normOneProjection_inv (a : AdelicGL F S0 (Fin n)) : pj a⁻¹ = (pj a)⁻¹ := pjH.map_inv a
theorem continuous_normOneProjection₂ : Continuous (pj : AdelicGL F S0 (Fin n) → NormOneAdelicGL F S0 n) := by
  refine continuous_induced_rng.2 ?_
  have : Subtype.val ∘ (pj : AdelicGL F S0 (Fin n) → NormOneAdelicGL F S0 n) = fun a => zA S0 n (-tA a) * a := funext normOneProjection_val
  rw [this]
  exact (continuous_splitCenter.comp continuous_tA.neg).mul continuous_id
theorem normOneProjection_splitCentre (t : ℝ) : pj (zA (F := F) S0 n t) = 1 := Subtype.ext (by
  rw [normOneProjection_val, tA_splitCentre, ← splitCenter_add, neg_add_cancel, splitCenter_zero]; rfl)
theorem ex_coe (φ : NormOneAdelicGL F S0 n → ℂ) (g : NormOneAdelicGL F S0 n) : ex φ g.1 = φ g := by rw [ex, normOneProjection_coe]
theorem extend_rightTranslate_normOneProjection (φ : NormOneAdelicGL F S0 n → ℂ) (a : AdelicGL F S0 (Fin n)) : ex (rt (pj a) φ) = rt a (ex φ) :=
  funext fun b => by simp [ex, normOneProjection_mul]
theorem ex_cont {φ : NormOneAdelicGL F S0 n → ℂ} (h : Continuous φ) : Continuous (ex φ) := h.comp continuous_normOneProjection₂
theorem ψL_eq (ψ : GlobalAddCharacter F S0) (u : AdelicGL F S0 (Fin n)) : ψL ψ u = ψ.rr (supA u.1.val) * ψ.af (supA u.2.val) := rfl
theorem ψL_norm (ψ : GlobalAddCharacter F S0) (u : AdelicGL F S0 (Fin n)) : ‖ψL ψ u‖ = 1 := by
  rw [ψL_eq, norm_mul, ψ.norm_semilocalChar₂, ψ.norm_finiteAdelicChar, one_mul]
theorem ψL_cont (ψ : GlobalAddCharacter F S0) : Continuous (ψL ψ : AdelicGL F S0 (Fin n) → ℂ) :=
  (ψ.continuous_semilocalChar.comp (continuous_superdiagonalSum.comp (Units.continuous_val.comp continuous_fst))).mul
    (ψ.continuous_finiteAdelicChar.comp (continuous_superdiagonalSum.comp (Units.continuous_val.comp continuous_snd)))
end SymplecticTransfer.E2
