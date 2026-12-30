import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.LocalisedRelation.DualBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.LocalisedRelation.FixedVector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.LevelCardinality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.TrivialCharacterValue

namespace AbsoluteGrothendieck.WeightTowerSplitting.R1
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.MultivariableSenOperator.J MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (form)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : ChainFormData p} {act : OpenInertiaAction p A.h}
  {U : padicInertiaSubgroup p → Matrix (Fin A.R) (Fin A.R) (padicIntMvPowerSeries p A.h)} {N : Matrix (Fin A.h) (Fin A.h) ℂ_[p]}
  {T : Matrix (Fin A.R) (Fin A.R) (padicComplexPowerSeries p A.h)} {s : ℤ → ℕ}

theorem const_mem_sup_orderFiltration_one_of_mem_Jz {η : Fin A.R → ℂ_[p]} (hη : η ∈ A.SpanOfValuesAt 1) :
    (fun r => (C (η r) : padicComplexPowerSeries p A.h)) ∈ complexPadicSpan A.J ⊔ orderFiltration ℂ_[p] A.h A.R 1 := by
  induction hη using Submodule.span_induction with
  | zero => simp only [Pi.zero_apply, map_zero]; exact zero_mem _
  | add a b _ _ ha hb => simp only [Pi.add_apply, map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← smul_eq_C_mul]; exact Submodule.smul_mem _ c ha
  | mem a ha =>
    obtain ⟨z, hz, rfl⟩ := ha
    refine Submodule.mem_sup.mpr ⟨_, Submodule.subset_span ⟨z, hz, rfl⟩,
      (fun r => C (ev p 1 (z r))) - fun r => zA p (z r), fun r => orderAtLeast_one_iff.mpr ?_, add_sub_cancel _ _⟩
    simp [Ext.ev_one_eq_constantCoeff₂]

theorem X_smul_mem_sp_ideal_smul (l : Fin A.h) : ∀ v ∈ complexPadicSpan A.J, (X l : padicComplexPowerSeries p A.h) • v ∈ complexPadicSpan (variablesIdeal p A.h • A.J) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨z, hz, rfl⟩ := ha
    exact Submodule.subset_span ⟨_, Submodule.smul_mem_smul (X_mem_variablesIdeal l) hz, funext fun r => by simp⟩

theorem mem_weightJetSpan_sup_complexSpan_sup_order_one (hPt : Pt_Cut p) (hG : A.Gal act U N T s) (v : Fin A.R → padicComplexPowerSeries p A.h) :
    v ∈ weightJetSpan (senOperatorLinearMap N T) 0 ⊔ complexPadicSpan A.J ⊔ orderFiltration ℂ_[p] A.h A.R 1 := by
  obtain ⟨m, a, k, I, ha, hli, hsp, -, hI, -, hI0⟩ := hG.2.2.2.2.2 1 ChainComplexLemmas.ap_tor_one
  obtain ⟨y, hy0, hy, hz⟩ := exists_dual_eigenvector_basis a (fun i => (k i : ℂ_[p])) (T.map (evA p 1))
    (fun c hc => hli c 0 (by rw [hc, zero_smul]))
    (fun z hz => funext fun r => by
      obtain ⟨c, e, hc⟩ := hsp (Pi.single r 1) (by rw [Ext.rhoz_one_eq_zero hG.1, dotProduct_zero])
      have := congrArg (· ⬝ᵥ z) hc
      simpa [Ext.dz_trivialCharacter_eq_zero, sum_dotProduct, smul_dotProduct, hz] using this)
    (fun i z => (hPt A act U N T hG.1 hG.2.1).2.1 1 ChainComplexLemmas.ap_tor_one _ _ z (ha i)
      (by rw [Ext.dz_trivialCharacter_eq_zero, zero_dotProduct]))
  have h1 : ∀ j, (fun r => (C (y j r) : padicComplexPowerSeries p A.h)) ∈ weightJetSpan (senOperatorLinearMap N T) 0 ⊔ complexPadicSpan A.J ⊔ orderFiltration ℂ_[p] A.h A.R 1 := by
    intro j
    by_cases hj : j ∈ I
    · refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span
        ⟨fun r e he => absurd he (Nat.not_lt_zero _), k j, by simpa using hI0 j hj, fun r => orderAtLeast_one_iff.mpr ?_⟩))
      have := congrFun (hy j) r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, evA, GaussPointLeaf.shift_one_eq_id, id, Pi.smul_apply,
        smul_eq_mul] at this
      show constantCoeff (SenOperatorOnVectors p N T (fun r => C (y j r)) r - (k j : ℂ_[p]) • C (y j r)) = 0
      simp [SenOperatorOnVectors, eulerDerivation_C₂, Matrix.mulVec, dotProduct, this]
    · rw [sup_assoc]
      refine Submodule.mem_sup_right (const_mem_sup_orderFiltration_one_of_mem_Jz (mem_of_forall_annihilator_dotProduct_eq_zero _ fun x hx => ?_))
      obtain ⟨c, e, hc, rfl⟩ := (hI x).1 hx
      rw [Ext.dz_trivialCharacter_eq_zero, smul_zero, add_zero, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ I
      · rw [smul_dotProduct, hy0 i j (fun e => hj (e ▸ hi)), smul_zero]
      · rw [hc i hi, zero_smul, zero_dotProduct]
  have h2 : v = (∑ j, (a j ⬝ᵥ fun r => constantCoeff (v r)) • fun r => (C (y j r) : padicComplexPowerSeries p A.h)) +
      (v - ∑ j, (a j ⬝ᵥ fun r => constantCoeff (v r)) • fun r => (C (y j r) : padicComplexPowerSeries p A.h)) := by abel
  rw [h2]
  refine add_mem (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h1 j))
    (Submodule.mem_sup_right fun r => orderAtLeast_one_iff.mpr ?_)
  have := congrFun (hz fun r => constantCoeff (v r)) r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp [Finset.sum_apply, ← this]

end
end AbsoluteGrothendieck.WeightTowerSplitting.R1
