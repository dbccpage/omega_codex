import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.KernelValues

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem foxDerivation_ker_pr_mem_span_relations (X : SurfaceGroupLiftData p) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) {h R f : ℕ} {act : OpenInertiaAction p h}
    {ab : X.F → Fin h → ℤ_[p]} {b : Fin R → V.comap X.pr} {D : X.Ph → Fin R → padicIntMvPowerSeries p h}
    {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {q : Fin f → X.Ph} (hP : Pair p X.ρ V act ab)
    (hF : IsFoxDerivationMatrix (R := R) (m := 0) p X.ρt (V.comap X.pr) (V.comap X.pr) act (fun y => ab (X.pr y)) b
      Fin.elim0 D U)
    (hq : ∀ y : X.Ph, ∃! k, y * (q k)⁻¹ ∈ V.comap X.pr) :
    ∀ y : X.Ph, X.pr y = 1 → D y ∈ Submodule.span (padicIntMvPowerSeries p h)
      (Set.range fun k => D (q k * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹)) := by
  classical
  set S := Submodule.span (padicIntMvPowerSeries p h) (Set.range fun k => D (q k * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹))
    with hS
  have hF1 : ∀ v ∈ V.comap X.pr, ∀ y ∈ V.comap X.pr, D (v * y) = D v + th p (ab (X.pr v)) • D y := hF.1
  have hab1 : ab 1 = 0 := OpenGroupFoxCalculus.abelianCoords_one hP.2.2.1
  have hW : ∀ z, X.pr z = 1 → z ∈ V.comap X.pr := fun z hz => by
    rw [Subgroup.mem_comap, hz]; exact V.one_mem
  have ha0 : ∀ z, X.pr z = 1 → th p (ab (X.pr z)) = 1 := fun z hz => by rw [hz, hab1, OpenGroupFoxCalculus.binomialMonomial_zero]
  have hD1 : D 1 = 0 := by
    have := hF1 1 (hW 1 (map_one _)) 1 (hW 1 (map_one _))
    rw [mul_one, ha0 1 (map_one _), one_smul] at this
    exact left_eq_add.mp this
  have L2 : ∀ w w', X.pr w = 1 → X.pr w' = 1 → D (w * w') = D w + D w' := fun w w' hw hw' => by
    rw [hF1 w (hW w hw) w' (hW w' hw'), ha0 w hw, one_smul]
  have L1 : ∀ v ∈ V.comap X.pr, ∀ w, X.pr w = 1 → D (v * w * v⁻¹) = th p (ab (X.pr v)) • D w := by
    intro v hv w hw
    have hvi : v⁻¹ ∈ V.comap X.pr := inv_mem hv
    have e3 := hF1 v hv v⁻¹ hvi
    rw [mul_inv_cancel, hD1] at e3
    rw [mul_assoc, hF1 v hv _ (mul_mem (hW w hw) hvi), hF1 w (hW w hw) v⁻¹ hvi, ha0 w hw, one_smul,
      smul_add]
    calc D v + (th p (ab (X.pr v)) • D w + th p (ab (X.pr v)) • D v⁻¹)
        = (D v + th p (ab (X.pr v)) • D v⁻¹) + th p (ab (X.pr v)) • D w := by abel
      _ = th p (ab (X.pr v)) • D w := by rw [← e3, zero_add]
  let T : Subgroup X.Ph :=
    { carrier := {z | X.pr z = 1 ∧ D z ∈ S}
      mul_mem' := fun {a c} ha hc => ⟨by simp [ha.1, hc.1], by
        rw [L2 a c ha.1 hc.1]; exact add_mem ha.2 hc.2⟩
      one_mem' := ⟨map_one _, by rw [hD1]; exact zero_mem _⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], by
        have e := L2 a a⁻¹ ha.1 (by simp [ha.1])
        rw [mul_inv_cancel, hD1] at e
        have e' : D a⁻¹ = -D a := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e.symm)
        rw [e']; exact neg_mem ha.2⟩ }
  have hxR : X.pr (AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen) = 1 := (X.lift.2.2.2.2.2.1 _).mpr
    (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _)))
  have hN : Subgroup.normalClosure ({AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen} : Set X.Ph) ≤ T := by
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro z hz
    obtain ⟨a, ha, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    rw [Set.mem_singleton_iff] at ha
    subst ha
    obtain ⟨c, rfl⟩ := isConj_iff.mp hc
    obtain ⟨k, hk, -⟩ := hq c
    have hw : X.pr (q k * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹) = 1 := by simp [hxR]
    have e : c * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * c⁻¹ = (c * (q k)⁻¹) * (q k * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * (q k)⁻¹) *
        (c * (q k)⁻¹)⁻¹ := by group
    show X.pr _ = 1 ∧ D _ ∈ S
    refine ⟨by simp [hxR], ?_⟩
    rw [e, L1 _ hk _ hw]
    exact S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  intro y hy
  have hyR : y ∈ ((Subgroup.normalClosure ({AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen} : Set X.Ph)).topologicalClosure :
      Set X.Ph) := (X.lift.2.2.2.2.2.1 y).mp hy
  rw [Subgroup.topologicalClosure_coe] at hyR
  have hWo : IsOpen ((V.comap X.pr : Subgroup X.Ph) : Set X.Ph) := hV.preimage X.lift.2.2.1
  refine mem_submodule_of_approx_maxIdeal_pow_via_krull S (D y) fun k => ?_
  have hlc := OpenGroupFoxCalculus.isLocallyConstant_pi_fin (f := fun z : V.comap X.pr => fun i => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D z i))
    (fun i => hF.2.2.2.1 k i)
  have hO := hlc.isOpen_fiber (fun i => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D y i))
  obtain ⟨n, ⟨n', hn', rfl⟩, hnN⟩ :=
    mem_closure_iff.mp hyR _ (hWo.isOpenMap_subtype_val _ hO) ⟨⟨y, hW y hy⟩, rfl, rfl⟩
  have hT : (n' : X.Ph) ∈ T := hN hnN
  refine ⟨D n', hT.2, fun i => ?_⟩
  have hn'' : (fun i => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D n' i)) =
      fun i => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D y i) := hn'
  exact Ideal.Quotient.eq.mp (congrFun hn'' i).symm

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
