import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenbasisStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Abelianisation.OccurringWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Assembly.LocalData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.WeightDuality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.FormMultiplier

namespace AbsoluteGrothendieck.UniformWeights.LeafWeights
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_eigenvector_coords_eq_zero_of_weight_ne {h : ℕ} {N : Matrix (Fin h) (Fin h) ℂ_[p]} {c : Fin h → Fin h → ℂ_[p]} {w : Fin h → ℤ}
    (hc : LinearIndependent ℂ_[p] c) (hw : ∀ j, N.mulVec (c j) = (w j : ℂ_[p]) • c j) {k : ℤ}
    {x : Fin h → ℂ_[p]} (hx : N.mulVec x = (k : ℂ_[p]) • x) :
    ∃ a : Fin h → ℂ_[p], x = ∑ j, a j • c j ∧ ∀ j, w j ≠ k → a j = 0 := by
  have hsp : x ∈ Submodule.span ℂ_[p] (Set.range c) := by
    rw [hc.span_eq_top_of_card_eq_finrank' (by simp)]
    exact Submodule.mem_top
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hsp
  refine ⟨a, rfl, fun j hj => ?_⟩
  rw [← Matrix.toLin'_apply, map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hx
  have h2 : ∑ j, (a j * ((w j : ℂ_[p]) - k)) • c j = 0 := by
    rw [← hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Matrix.toLin'_apply, hw j, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  exact (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 hc _ h2 j)).resolve_right
    (sub_ne_zero.2 fun e => hj (Int.cast_injective e))

theorem exists_isMaximalLeafBasis_two_le (M : Dat p) {k l : ℤ} (hk0 : k ≠ 0) (hl0 : l ≠ 0) (hk1 : k ≠ 1) (hl1 : l ≠ 1) (hkl : k ≠ l)
    (h1 : ∃ c, c ≠ 0 ∧ WtF p M.act 1 c) (hk : ∃ c, c ≠ 0 ∧ WtF p M.act k c)
    (hl : ∃ c, c ≠ 0 ∧ WtF p M.act l c) :
    ∃ (m : ℕ) (b : Fin (m + 1) → Fin M.h → ℂ_[p]) (w : Fin (m + 1) → ℤ), 2 ≤ m ∧ IsMaximalLeafBasis p M b w := by
  classical
  obtain ⟨c, w, hc, hw⟩ := M.ht
  have hN : ∀ j, M.N.mulVec (c j) = (w j : ℂ_[p]) • c j := fun j => M.sen _ _ (hw j)
  have hocc : ∀ n : ℤ, (∃ x, x ≠ 0 ∧ WtF p M.act n x) → ∃ j, w j = n := by
    rintro n ⟨x, hx0, hx⟩
    obtain ⟨a, rfl, ha⟩ := exists_eigenvector_coords_eq_zero_of_weight_ne hc hN (M.sen _ _ hx)
    by_contra hn
    exact hx0 (Finset.sum_eq_zero fun j _ => by rw [ha j fun e => hn ⟨j, e⟩, zero_smul])
  obtain ⟨j1, e1⟩ := hocc 1 h1
  obtain ⟨jk, ek⟩ := hocc k hk
  obtain ⟨jl, el⟩ := hocc l hl
  let T := {j : Fin M.h // w j ≠ 0}
  let t1 : T := ⟨j1, by omega⟩
  have hcard : 2 < Fintype.card T := by
    refine Fintype.two_lt_card_iff.2 ⟨t1, ⟨jk, by omega⟩, ⟨jl, by omega⟩, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have h : j1 = jk := congrArg Subtype.val e
      subst h
      omega
    · have h : j1 = jl := congrArg Subtype.val e
      subst h
      omega
    · have h : jk = jl := congrArg Subtype.val e
      subst h
      omega
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card T = m + 1 := ⟨Fintype.card T - 1, by omega⟩
  let e0 : Fin (m + 1) ≃ T := (Fintype.equivFinOfCardEq hm).symm
  let e : Fin (m + 1) ≃ T := (Equiv.swap 0 (e0.symm t1)).trans e0
  have he : e 0 = t1 := by simp [e]
  refine ⟨m, fun i => c (e i).1, fun i => w (e i).1, by omega, ?_, ?_, fun i => ⟨(e i).2, hw _⟩, ?_⟩
  · show w (e 0).1 = 1
    rw [he]
    exact e1
  · exact hc.comp (fun i => (e i).1) (Subtype.val_injective.comp e.injective)
  · intro n x hn hx
    obtain ⟨a, rfl, ha⟩ := exists_eigenvector_coords_eq_zero_of_weight_ne hc hN (M.sen _ _ hx)
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : w j = n
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.symm ⟨j, by omega⟩, ?_⟩)
      simp
    · rw [ha j hj, zero_smul]
      exact Submodule.zero_mem _

theorem weightMultiplicity_eq_one_sub_of_neg (X : TM.SurfaceGroupLiftData p) {k : ℤ} (hk : k < 0) : X.s k = X.s (1 - k) := by
  obtain ⟨Th, hTh⟩ := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.exists_senOperator_of_isOpen p X.hyp ⊤ isOpen_univ
  have h := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_dualCut p (AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_h2_h2g p) X.H0 X.F X.ρ X.hyp X.Ph X.g X.gen X.pr X.ρt X.e
    X.lift ⊤ inferInstance isOpen_univ Th hTh k
  rw [AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.weight_multiplicity_of_open_subgroup p X.hyp X.unif ⊤ isOpen_univ Th hTh, AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.weight_multiplicity_of_open_subgroup p X.hyp X.unif ⊤ isOpen_univ Th hTh,
    Subgroup.index_top, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
  omega

variable (p)

theorem maximalLeafConclusion_holds : MaximalLeafDimOfNegativeWeight p := by
  rintro - X M ⟨k, hk, hs⟩
  have hL : Lat p M.act M.N := TM.OpenSubgroupModule.LocalDataAssembly₂.as_lat M.toDat
  have hm := TM.OpenSubgroupModule.Abelianisation.ab_mult X.hyp X.unif M.V_open M.pair M.full hL
  have hfin : Finite (X.F ⧸ M.V) := Subgroup.quotient_finite_of_isOpen M.V M.V_open
  have hi : M.V.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hpos : ∀ n : ℤ, X.s n ≠ 0 → ∃ c, c ≠ 0 ∧ WtF p M.act n c := fun n hn =>
    (TM.OpenSubgroupModule.Abelianisation.exists_weight_vector_iff_finrank_eigenspace_pos hL n).2 (by
      rw [hm]
      exact Nat.add_pos_left (Nat.pos_of_ne_zero (mul_ne_zero hi hn)) _)
  exact exists_isMaximalLeafBasis_two_le M.toDat (k := k) (l := 1 - k) (by omega) (by omega) (by omega) (by omega) (by omega)
    ((TM.OpenSubgroupModule.Abelianisation.exists_weight_vector_iff_finrank_eigenspace_pos hL 1).2 (by rw [hm]; simp)) (hpos k hs) (hpos (1 - k) (by rw [← weightMultiplicity_eq_one_sub_of_neg X hk]; exact hs))

theorem nonnegativeWeightsConclusion_holds : LE_Cut p := by
  intro X hs V U _ hU _ _ k φ hk hφ _
  obtain ⟨H, hH, hHH0, hE⟩ := hφ
  have hG := X.hyp
  obtain ⟨Th, hTh⟩ := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.exists_senOperator_of_isOpen p hG U hU
  have hfd : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p U) := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_fd X.ρ hG U hU
  obtain ⟨H1, hH1, -, hK, -⟩ := hG.2.2.2.2.2 U hU
  have h1 : Th ⟨φ, hE.1⟩ = (k : ℂ_[p]) • ⟨φ, hE.1⟩ :=
    hTh (H ⊓ H1) k ⟨φ, hE.1⟩ (by rw [Subgroup.coe_inf]; exact hH.inter hH1)
      (fun σ hσ => hHH0 hσ.1) (fun σ hσ => hK σ hσ.2) ⟨hE.1, fun σ hσ => hE.2 σ hσ.1⟩
  have h2 := AbsoluteGrothendieck.SenWeightsSurfaceGroups.Top.weight_multiplicity_of_open_subgroup p hG X.unif U hU Th hTh k
  rw [hs k hk, if_neg (by omega), if_neg (by omega), mul_zero, mult, Submodule.finrank_eq_zero] at h2
  have h3 : (⟨φ, hE.1⟩ : ContinuousPadicComplexHoms p U) ∈ Module.End.eigenspace Th (k : ℂ_[p]) :=
    Module.End.mem_eigenspace_iff.2 h1
  rw [h2, Submodule.mem_bot] at h3
  exact congrArg Subtype.val h3

end
end AbsoluteGrothendieck.UniformWeights.LeafWeights
