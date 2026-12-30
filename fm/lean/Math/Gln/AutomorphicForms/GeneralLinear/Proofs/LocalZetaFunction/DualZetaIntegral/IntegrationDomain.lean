import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.DualZetaIntegral.ProductMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.NormCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem isClosed_maximalCompact₂ (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (u : Pl k) : IsClosed (KO u n : Set (GL (Fin n) (u.adicCompletion k))) := by
  have e : KO u n = KlS Bs C u 1 := by
    ext x; exact ⟨fun h => mem_congruenceSubgroup_of_norm_eq_one₂ Bs u 1 norm_one x h, fun h => h.1⟩
  have : IsOpen (KO u n : Set (GL (Fin n) (u.adicCompletion k))) := by rw [e]; exact isOpen_congruenceSubgroup₄ Bs C u one_ne_zero
  exact (KO u n).isClosed_of_isOpen this

theorem measurableSet_integrationDomain (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (P : Finset (Pl k)) : MeasurableSet (IntegralAwayFrom P : Set (G k n)) := by
  have : (IntegralAwayFrom P : Set (G k n)) = ⋂ u : Pl k, ⋂ _ : u ∉ P, {y : G k n | gv u y ∈ KO u n} := by ext y; simp [IntegralAwayFrom]
  rw [this]
  exact (isClosed_iInter fun u => isClosed_iInter fun _ => (isClosed_maximalCompact₂ Bs C u).preimage (C.cont.2.2 u)).measurableSet

theorem measurableSet_Av (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (v : Pl k) (M : (Ad k)ˣ) : MeasurableSet (CongruenceSetAt v n (pv v M.val) : Set (G k n)) :=
  (isOpen_preimage_congruenceSubgroup Bs C v M).measurableSet

theorem logNormDet_mul₆ (hl : IdeleLogNormProperties k) (a b : G k n) : lnd (a * b) = lnd a + lnd b := by
  unfold lnd; rw [map_mul, hl.mul]

theorem set_eq (Bs : AdeleComponentProperties k) (v : Pl k) (S T : Finset (Pl k)) (hd : Disjoint S T) (M : (Ad k)ˣ) (hM : ∀ u ∉ S ∪ T, ‖pv u M.val‖ = 1) :
    CongruenceSetAtPlaces n T M ∩ (IntegralAwayFrom (S ∪ T) ∩ CongruenceSetAt v n (pv v M.val)) = CongruenceSetAwayFrom n (S.erase v) M := by
  ext y
  constructor
  · rintro ⟨h1, h2, h3⟩ u hu
    by_cases huv : u = v
    · subst huv; exact h3
    by_cases huT : u ∈ T
    · exact h1 u huT
    have huS : u ∉ S := fun h => hu (Finset.mem_erase.2 ⟨huv, h⟩)
    have huP : u ∉ S ∪ T := by simp [huS, huT]
    exact mem_congruenceSubgroup_of_norm_eq_one₂ Bs u _ (hM u huP) _ (h2 u huP)
  · intro h
    refine ⟨fun l hl => ?_, fun u hu => (h u fun h' => hu (Finset.mem_union_left _ (Finset.mem_of_mem_erase h'))).1, h v (by simp)⟩
    exact h l fun h' => Finset.disjoint_right.1 hd hl (Finset.mem_of_mem_erase h')

end GeneralLinearForms.Proofs₂.GodementJacquetDualZetaIntegral
