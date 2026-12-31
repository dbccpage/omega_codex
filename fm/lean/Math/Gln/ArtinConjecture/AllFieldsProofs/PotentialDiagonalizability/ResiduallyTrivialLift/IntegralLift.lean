import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RestrictionLift

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem res_inj (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p) : Function.Injective (DworkFamily.St.res j) := LarsenPink.res_inj j

theorem mem_max_iff (x : AutomorphyLiftingStatement.Ol p) :
    x ∈ IsLocalRing.maximalIdeal (AutomorphyLiftingStatement.Ol p) ↔ ‖(x : AutomorphyLiftingStatement.Ql p)‖ < 1 := by
  rw [Valuation.mem_maximalIdeal_iff]; exact_mod_cast Iff.rfl

theorem lift_res (u : GL (Fin n) (PadicHodge.Qp p))
    (hu : ∀ a b : Fin n, ‖((u : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) a b‖ < 1) :
    ∃ v : GL (Fin n) (AutomorphyLiftingStatement.Ol p), Matrix.GeneralLinearGroup.map (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p)) v = 1 ∧
      Matrix.GeneralLinearGroup.map (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p)) v = u := by
  classical
  have hone : ∀ a b : Fin n, ‖(1 : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) a b‖ ≤ 1 := fun a b => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hb : ∀ a b : Fin n, ‖(u : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) a b‖ ≤ 1 := fun a b => by
    have e : (u : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) a b =
        ((u : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) a b + (1 : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) a b := by
      rw [Matrix.sub_apply, sub_add_cancel]
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hu a b).le (hone a b))
  let A : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ol p) := fun a b => ⟨_, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (hb a b)⟩
  have hm : ∀ a b : Fin n,
      A a b - (1 : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ol p)) a b ∈ IsLocalRing.maximalIdeal (AutomorphyLiftingStatement.Ol p) := by
    intro a b
    rw [mem_max_iff]
    have e : ((A a b - (1 : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ol p)) a b : AutomorphyLiftingStatement.Ol p) : AutomorphyLiftingStatement.Ql p) =
        ((u : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) a b := by
      simp only [Matrix.sub_apply, Matrix.one_apply]
      split_ifs <;> simp [A]
    rw [e]
    exact hu a b
  have hr : (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p)).mapMatrix A = 1 := by
    rw [← map_one ((IsLocalRing.residue (AutomorphyLiftingStatement.Ol p)).mapMatrix (m := Fin n))]
    ext a b
    exact Ideal.Quotient.eq.2 (hm a b)
  have hdet : IsUnit A.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, hr, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨w, hw⟩ := (Matrix.isUnit_iff_isUnit_det A).2 hdet
  refine ⟨w, Units.ext ?_, Units.ext ?_⟩
  · ext a b
    rw [Matrix.GeneralLinearGroup.map_apply, hw]
    have := congrFun (congrFun hr a) b
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this
  · ext a b
    rw [Matrix.GeneralLinearGroup.map_apply, hw]
    rfl

theorem lift_on (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p n)
    (hρ : ∀ g ∈ H, ∀ a b : Fin n, ‖((ρ g : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) - 1) a b‖ < 1) (s : PadicHodge.Γ p) :
    ∃ v : GL (Fin n) (AutomorphyLiftingStatement.Ol p), Matrix.GeneralLinearGroup.map (IsLocalRing.residue (AutomorphyLiftingStatement.Ol p)) v = 1 ∧
      (s ∈ H → Matrix.GeneralLinearGroup.map (algebraMap (AutomorphyLiftingStatement.Ol p) (AutomorphyLiftingStatement.Ql p)) v = ρ s) := by
  by_cases hs : s ∈ H
  · obtain ⟨v, h1, h2⟩ := lift_res (ρ s) (hρ s hs)
    exact ⟨v, h1, fun _ => h2⟩
  · exact ⟨1, map_one _, fun h => (hs h).elim⟩

end ArtinAllFieldsProofs.RestrictionLift
