import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.LocalisedRelation.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.ShearAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.JetsAtIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.RankAdditivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations

namespace AbsoluteGrothendieck.WeightTowerSplitting.R1
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.Sen AbsoluteGrothendieck.W71.Sn AbsoluteGrothendieck.MultivariableSenOperator.J MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (form)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

def senOperatorLinearMap (N : Matrix (Fin h) (Fin h) ℂ_[p]) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) :
    (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] (Fin R → padicComplexPowerSeries p h) where
  toFun v := SenOperatorOnVectors p N T v
  map_add' v w := funext fun i => by
    simp only [SenOperatorOnVectors, Pi.add_apply, eulerDerivation_add, Matrix.mulVec_add]
    ring
  map_smul' a v := funext fun i => by
    simp only [SenOperatorOnVectors, Matrix.mulVec_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_C_mul, eulerDerivation_C_mul, mul_add]

theorem senOperatorLinearMap_smul (f : padicComplexPowerSeries p h) (v : Fin R → padicComplexPowerSeries p h) :
    senOperatorLinearMap N T (f • v) = LogarithmicVectorField p N f • v + f • senOperatorLinearMap N T v := funext fun i => by
  show SenOperatorOnVectors p N T (f • v) i = LogarithmicVectorField p N f * v i + f * SenOperatorOnVectors p N T v i
  simp only [SenOperatorOnVectors, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, eulerDerivation_mul]
  ring

theorem F_Z {k : ℕ} {v : Fin R → padicComplexPowerSeries p h} : v ∈ orderFiltration ℂ_[p] h R (k + 1) ↔ ∀ r, mvSeriesVanishesToOrder k (v r) :=
  forall_congr' fun r => by rw [O_iff, mvSeriesVanishesToOrder_iff_le_order]

theorem vectorAction_eq_mulVec_galoisAction (σ : padicInertiaSubgroup p) (v : Fin R → padicComplexPowerSeries p h) :
    semilinearVectorAction₂ p act U σ v = cocycleOverPadicComplex p U σ *ᵥ fun i => W71.TorsionTranslateSplitting.galoisPowerSeriesActionHom act σ (v i) := by
  simp only [W71.TorsionTranslateSplitting.galoisPowerSeriesActionHom_apply]; rfl

theorem vectorAction_mem_complexSpan_sup_orderFiltration {J : Submodule (padicIntMvPowerSeries p h) (Fin R → padicIntMvPowerSeries p h)} {σ : padicInertiaSubgroup p}
    (hJ : ∀ z ∈ J, auxiliaryActionDatum p act U σ z ∈ J) (k : ℕ) {v : Fin R → padicComplexPowerSeries p h}
    (hv : v ∈ complexPadicSpan J ⊔ orderFiltration ℂ_[p] h R (k + 1)) : semilinearVectorAction₂ p act U σ v ∈ complexPadicSpan J ⊔ orderFiltration ℂ_[p] h R (k + 1) := by
  have hadd : ∀ x y : Fin R → padicComplexPowerSeries p h, semilinearVectorAction₂ p act U σ (x + y) = semilinearVectorAction₂ p act U σ x + semilinearVectorAction₂ p act U σ y :=
    fun x y => by
      rw [vectorAction_eq_mulVec_galoisAction, vectorAction_eq_mulVec_galoisAction, vectorAction_eq_mulVec_galoisAction, ← Matrix.mulVec_add]
      congr 1; funext i; simp
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  rw [hadd]
  refine Submodule.add_mem_sup ?_ (F_Z.mpr (Z_actV k act U σ _ (F_Z.mp hy)))
  clear hv
  induction hx using Submodule.span_induction with
  | zero =>
    rw [vectorAction_eq_mulVec_galoisAction, show (fun i => W71.TorsionTranslateSplitting.galoisPowerSeriesActionHom act σ ((0 : Fin R → padicComplexPowerSeries p h) i)) = 0 from
      funext fun i => map_zero _, Matrix.mulVec_zero]
    exact zero_mem _
  | add a b _ _ ha hb => rw [hadd]; exact add_mem ha hb
  | smul c a _ ha =>
    have : semilinearVectorAction₂ p act U σ (c • a) = (σ • c) • semilinearVectorAction₂ p act U σ a := by
      rw [vectorAction_eq_mulVec_galoisAction, vectorAction_eq_mulVec_galoisAction, ← Matrix.mulVec_smul]
      congr 1; funext i
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_C_mul, smul_eq_C_mul, map_mul, W71.TorsionTranslateSplitting.galoisPowerSeriesActionHom_apply,
        W71.TorsionTranslateSplitting.inertiaAction_C]
    rw [this]; exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨z, hz, rfl⟩ := ha
    refine Submodule.subset_span ⟨_, hJ z hz, funext fun r => ?_⟩
    rw [auxiliaryActionDatum, RingHom.map_mulVec]
    simp only [semilinearVectorAction₂, ← W71.Ch.map_substAction_eq_inertiaAction_map]
    rfl

theorem senOperatorLinearMap_stable_jets (hS : Sen p act N U T) {J : Submodule (padicIntMvPowerSeries p h) (Fin R → padicIntMvPowerSeries p h)}
    (hJ : ∀ σ ∈ act.G, ∀ z ∈ J, auxiliaryActionDatum p act U σ z ∈ J) (k : ℕ) :
    complexPadicSpan J ⊔ orderFiltration ℂ_[p] h R (k + 1) ≤ (complexPadicSpan J ⊔ orderFiltration ℂ_[p] h R (k + 1)).comap (senOperatorLinearMap N T) := by
  have hz0 : ∀ i, ‖(0 : Fin h → ℂ_[p]) i‖ ≤ SenDataFromTilt.Stmt.torsionPointRadius p 0 := fun i => by
    simpa using (radius_pos_and_lt_one (p := p) 0).1.le
  let L : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe h k → ℂ_[p]) :=
    { toFun := fun v rK => coeff rK.2.1 (v rK.1)
      map_add' := fun a b => funext fun rK => by simp
      map_smul' := fun a b => funext fun rK => by simp }
  have hπ : ∀ v, jetLinearMap R hz0 k v ∈ (complexPadicSpan J ⊔ orderFiltration ℂ_[p] h R (k + 1)).map L ↔
      v.1 ∈ complexPadicSpan J ⊔ orderFiltration ℂ_[p] h R (k + 1) := fun v => by
    have e : jetLinearMap R hz0 k v = L v.1 := funext fun rK => taylorCoeffAt_zero_eq_coeff _ _
    rw [e, ← Submodule.mem_comap, Submodule.comap_map_eq, sup_eq_left.mpr]
    refine le_sup_of_le_right fun x hx => F_Z.mpr fun r I hI => ?_
    exact congrFun (LinearMap.mem_ker.mp hx) (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 hI⟩)
  have hQ := (jet_eigenvector_mod_subspace hS 0 (jetLinearMap R hz0 k) (jetL_bd hz0 k) _ act.G_open fun σ hσ v hv =>
    (hπ _).mpr (vectorAction_mem_complexSpan_sup_orderFiltration (hJ σ hσ) k ((hπ v).mp hv))).1
  refine sup_le (Submodule.span_le.mpr ?_) fun v hv =>
    Submodule.mem_sup_right (F_Z.mpr (senOperator_preserves_vanishing_order k v (F_Z.mp hv)))
  rintro _ ⟨z, hz, rfl⟩
  exact (hπ _).mp (hQ ⟨_, fun i => (GaussPointLeaf.zA_mem_H (z i)) _ (rho_mem_admissibleNormRadii₂ 0)⟩
    ((hπ _).mpr (Submodule.mem_sup_left (Submodule.subset_span ⟨z, hz, rfl⟩))))

theorem omv_mem_ideal_smul_of_stable {J : Submodule (padicIntMvPowerSeries p h) (Fin R → padicIntMvPowerSeries p h)} {σ : padicInertiaSubgroup p}
    (hJ : ∀ z ∈ J, auxiliaryActionDatum p act U σ z ∈ J) : ∀ z ∈ variablesIdeal p h • J, auxiliaryActionDatum p act U σ z ∈ variablesIdeal p h • J := by
  let y : Matrix (Fin h) (Fin h) ℤ_[p] := Matrix.of fun i j => openActionMatrixEntry p act σ i j
  have e : ∀ z, auxiliaryActionDatum p act U σ z = U σ *ᵥ fun r => Fact.pushRingHom y (z r) := fun z => by
    simp only [Fact.pushRingHom_apply]; rfl
  intro z hz
  refine Submodule.smul_induction_on hz (fun a ha x hx => ?_) fun a b ha hb => ?_
  · have : auxiliaryActionDatum p act U σ (a • x) = Fact.pushRingHom y a • auxiliaryActionDatum p act U σ x := by
      rw [e, e, ← Matrix.mulVec_smul]
      congr 1; funext i; simp
    rw [this]
    refine Submodule.smul_mem_smul ?_ (hJ x hx)
    rw [variablesIdeal, RingHom.mem_ker, Fact.pushRingHom_apply, (((DeterminantFactorization.IntegralLogarithm₃.substitution_rules_holds (p := p)).2 h h y).2.2.2 a).1]
    exact ha
  · have : auxiliaryActionDatum p act U σ (a + b) = auxiliaryActionDatum p act U σ a + auxiliaryActionDatum p act U σ b := by
      rw [e, e, e, ← Matrix.mulVec_add]
      congr 1; funext i; simp
    rw [this]; exact add_mem ha hb

end
end AbsoluteGrothendieck.WeightTowerSplitting.R1
