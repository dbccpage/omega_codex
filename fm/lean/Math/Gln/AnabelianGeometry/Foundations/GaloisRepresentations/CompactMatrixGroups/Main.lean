import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompactMatrixGroups.MaximalDeterminant
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE
theorem compactMatrixGroup_lemma_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.RepresentationOffPlacesProperty := by
  intro l p _ ka K _ _ _ hB H Z d f hH ⟨⟨f1, fm⟩, fc, _, _⟩
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have hK : IsCompact (H : Set (GK K)) := (H.isClosed_of_isOpen hH).isCompact
  have ce : ∀ i j, ContinuousOn (fun g => f g i j) H := fun i j => (continuous_id.matrix_elem i j).comp_continuousOn fc
  constructor
  · obtain ⟨Q, q0, q1, q2⟩ := MaximalDeterminant.lat (⋃ j, (fun g i => f g i j) '' H)
      (isCompact_iUnion fun j => hK.image_of_continuousOn (continuousOn_pi.2 fun i => ce i j))
      fun j => Set.mem_iUnion.2 ⟨j, 1, H.one_mem, by ext i; simp [f1, Matrix.one_apply, Pi.single_apply]⟩
    have key : ∀ g ∈ H, ∀ i j, ‖(Q⁻¹ * f g * Q) i j‖ ≤ 1 := fun g hg i j => by
      obtain ⟨k, h, hh, e⟩ := Set.mem_iUnion.1 (q1 j)
      have e2 : (fun a => f (g * h) a k) = fun a => (f g * Q) a j := by
        ext a; rw [fm g hg h hh, Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun b _ => congrArg _ (congrFun e b)
      have := q2 _ (Set.mem_iUnion.2 ⟨k, g * h, H.mul_mem hg hh, e2⟩) i
      rw [Matrix.mul_assoc]
      exact this
    refine ⟨(Matrix.GeneralLinearGroup.mkOfDetNeZero Q q0)⁻¹, fun g => Matrix.of fun i j => if hg : g ∈ H then ⟨_, MaximalDeterminant.int (key g hg i j)⟩ else 0, fun g hg => ?_⟩
    ext i j
    rw [inv_inv, Matrix.coe_units_inv, Matrix.map_apply]
    exact congrArg Subtype.val (dif_pos hg)
  have op : ∀ r : ℝ, 0 < r → ∃ N : OpenNormalSubgroup (GK K), ∀ g ∈ N, g ∈ H ∧ ∀ i j, ‖(f g - 1) i j‖ < r := fun r hr => by
    have o : IsOpen {M : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l) | ∀ i j, ‖(M - 1) i j‖ < r} := by
      simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_lt ((continuous_id.sub continuous_const).matrix_elem i j).norm continuous_const
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (fc.isOpen_inter_preimage hH o)
      ⟨H.one_mem, fun i j => by simpa [f1] using hr⟩
    exact ⟨N, fun g hg => hN hg⟩
  obtain ⟨N, hN⟩ := op 1 one_pos
  refine ⟨N, fun g hg => (hN g hg).1, fun g ⟨⟨_, w⟩, hg⟩ => MaximalDeterminant.one (hN g hg).2 fun r hr => ?_⟩
  obtain ⟨M, hM⟩ := op r hr
  obtain ⟨n, hn⟩ := w M
  have pw : ∀ m : ℕ, f (g ^ m) = f g ^ m := fun m => by
    induction m with
    | zero => simpa using f1
    | succ m ih => rw [pow_succ, fm _ (H.pow_mem (hN g hg).1 m) _ (hN g hg).1, ih, pow_succ]
  refine ⟨p ^ n, ?_, pw _ ▸ (hM _ hn).2⟩
  rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgClosure₃ l)), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact ((Nat.coprime_primes Fact.out hB.1).2 hB.2.1).pow_right n
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
