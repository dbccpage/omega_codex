import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.KernelValues

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable (X : SurfaceGroupLiftData p) {V : Subgroup X.F} {h R : ℕ} {ab : X.F → Fin h → ℤ_[p]} {D : X.Ph → Fin R → padicIntMvPowerSeries p h}
  (hF1 : ∀ v ∈ V.comap X.pr, ∀ y ∈ V.comap X.pr, D (v * y) = D v + th p (ab (X.pr v)) • D y)
  (hab1 : ab 1 = 0)
include hF1 hab1

theorem mem_comap_pr_of_pr_eq_one {z : X.Ph} (hz : X.pr z = 1) : z ∈ V.comap X.pr := by
  rw [Subgroup.mem_comap, hz]; exact V.one_mem

omit hF1 in
theorem groupLike_ab_eq_one_of_pr_eq_one {z : X.Ph} (hz : X.pr z = 1) : th p (ab (X.pr z)) = 1 := by
  rw [hz, hab1, OpenGroupFoxCalculus.binomialMonomial_zero]

theorem foxDerivation_one_eq_zero : D 1 = 0 := by
  have := hF1 1 (mem_comap_pr_of_pr_eq_one X hF1 hab1 (map_one _)) 1 (mem_comap_pr_of_pr_eq_one X hF1 hab1 (map_one _))
  rw [mul_one, groupLike_ab_eq_one_of_pr_eq_one X hab1 (map_one _), one_smul] at this
  exact left_eq_add.mp this

theorem foxDerivation_mul_of_pr_eq_one {w w' : X.Ph} (hw : X.pr w = 1) (hw' : X.pr w' = 1) : D (w * w') = D w + D w' := by
  rw [hF1 w (mem_comap_pr_of_pr_eq_one X hF1 hab1 hw) w' (mem_comap_pr_of_pr_eq_one X hF1 hab1 hw'), groupLike_ab_eq_one_of_pr_eq_one X hab1 hw, one_smul]

theorem foxDerivation_inv_of_pr_eq_one {w : X.Ph} (hw : X.pr w = 1) : D w⁻¹ = -D w := by
  have e := foxDerivation_mul_of_pr_eq_one X hF1 hab1 hw (show X.pr w⁻¹ = 1 by simp [hw])
  rw [mul_inv_cancel, foxDerivation_one_eq_zero X hF1 hab1] at e
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e.symm)

theorem foxDerivation_conj_of_pr_eq_one {v w : X.Ph} (hv : v ∈ V.comap X.pr) (hw : X.pr w = 1) :
    D (v * w * v⁻¹) = th p (ab (X.pr v)) • D w := by
  have hvi : v⁻¹ ∈ V.comap X.pr := inv_mem hv
  have hwW := mem_comap_pr_of_pr_eq_one X hF1 hab1 hw
  have e3 := hF1 v hv v⁻¹ hvi
  rw [mul_inv_cancel, foxDerivation_one_eq_zero X hF1 hab1] at e3
  rw [mul_assoc, hF1 v hv _ (mul_mem hwW hvi), hF1 w hwW v⁻¹ hvi, groupLike_ab_eq_one_of_pr_eq_one X hab1 hw, one_smul, smul_add]
  calc D v + (th p (ab (X.pr v)) • D w + th p (ab (X.pr v)) • D v⁻¹)
      = (D v + th p (ab (X.pr v)) • D v⁻¹) + th p (ab (X.pr v)) • D w := by abel
    _ = th p (ab (X.pr v)) • D w := by rw [← e3, zero_add]

theorem foxDerivation_commutator_of_pr_eq_one {a c : X.Ph} (ha : X.pr a = 1) (hc : X.pr c = 1) : D (a * c * a⁻¹ * c⁻¹) = 0 := by
  have hai : X.pr a⁻¹ = 1 := by simp [ha]
  have hci : X.pr c⁻¹ = 1 := by simp [hc]
  rw [foxDerivation_mul_of_pr_eq_one X hF1 hab1 (by simp [ha, hc]) hci, foxDerivation_mul_of_pr_eq_one X hF1 hab1 (by simp [ha, hc]) hai,
    foxDerivation_mul_of_pr_eq_one X hF1 hab1 ha hc, foxDerivation_inv_of_pr_eq_one X hF1 hab1 ha, foxDerivation_inv_of_pr_eq_one X hF1 hab1 hc]
  abel
end

theorem foxDerivation_mem_submodule_of_mem_closure {G : Type} [Group G] [TopologicalSpace G] {W : Subgroup G} (hWo : IsOpen (W : Set G))
    {h R : ℕ} {D : G → Fin R → padicIntMvPowerSeries p h}
    (hlc : ∀ (k : ℕ) (i : Fin R), IsLocallyConstant fun y : W => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D y i))
    (S : Submodule (padicIntMvPowerSeries p h) (Fin R → padicIntMvPowerSeries p h)) (A : Set G) (hA : ∀ a ∈ A, a ∈ W → D a ∈ S)
    {c : G} (hcW : c ∈ W) (hc : c ∈ closure A) : D c ∈ S := by
  refine mem_submodule_of_approx_maxIdeal_pow_via_krull S (D c) fun k => ?_
  have hl := OpenGroupFoxCalculus.isLocallyConstant_pi_fin (f := fun z : W => fun i => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D z i))
    (fun i => hlc k i)
  have hO := hl.isOpen_fiber (fun i => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D c i))
  obtain ⟨n, ⟨n', hn', rfl⟩, hnA⟩ :=
    mem_closure_iff.mp hc _ (hWo.isOpenMap_subtype_val _ hO) ⟨⟨c, hcW⟩, rfl, rfl⟩
  refine ⟨D n', hA _ hnA n'.2, fun i => ?_⟩
  have hn'' : (fun i => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D n' i)) =
      fun i => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D c i) := hn'
  exact Ideal.Quotient.eq.mp (congrFun hn'' i).symm

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
