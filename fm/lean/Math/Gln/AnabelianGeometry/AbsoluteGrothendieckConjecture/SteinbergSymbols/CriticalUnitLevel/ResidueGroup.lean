import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.CriticalUnitLevel.UnitClassMap
namespace AbsoluteGrothendieck.LocalSteinbergForms.FilB
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K]

variable (K) in
def closedUnitBallAddSubgroup : AddSubgroup K where
  carrier := {y | ‖y‖ ≤ 1}
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} h := by simpa using h

theorem mem_closedUnitBallAddSubgroup {y : K} : y ∈ closedUnitBallAddSubgroup K ↔ ‖y‖ ≤ 1 := Iff.rfl

variable (K) in
def openUnitBallAddSubgroup : AddSubgroup (closedUnitBallAddSubgroup K) where
  carrier := {y | ‖(y : K)‖ < 1}
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max (a : K) b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  neg_mem' {a} h := by simpa using h

theorem mem_openUnitBallAddSubgroup {y : closedUnitBallAddSubgroup K} : y ∈ openUnitBallAddSubgroup K ↔ ‖(y : K)‖ < 1 := Iff.rfl

variable (K) in
abbrev residueAddGroup := closedUnitBallAddSubgroup K ⧸ openUnitBallAddSubgroup K

theorem residueAddGroup_mk_eq_iff {a b : closedUnitBallAddSubgroup K} : (QuotientAddGroup.mk a : residueAddGroup K) = QuotientAddGroup.mk b ↔
    ‖(b : K) - a‖ < 1 := by
  rw [QuotientAddGroup.eq, mem_openUnitBallAddSubgroup, AddSubgroup.coe_add, AddSubgroup.coe_neg, neg_add_eq_sub]

theorem k_finite (hc : IsCompact (Metric.closedBall (0 : K) 1)) : Finite (residueAddGroup K) := by
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact hc one_pos
  have : Finite t := htf.to_subtype
  refine Finite.of_surjective (fun c : t => (QuotientAddGroup.mk ⟨c.1, by
    have := hts c.2; rw [Metric.mem_closedBall, dist_zero_right] at this; exact this⟩ : residueAddGroup K)) ?_
  intro z
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hy : (y : K) ∈ Metric.closedBall (0 : K) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]; exact y.2
  obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.1 (hcov hy)
  refine ⟨⟨c, hc⟩, residueAddGroup_mk_eq_iff.2 ?_⟩
  rw [← dist_eq_norm]; exact Metric.mem_ball.1 hyc

variable {ρ : ℝ} {e : ℕ} {ζ : K}

def artinSchreierLiftResidueHom (B : Base p K ρ e ζ) : closedUnitBallAddSubgroup K →+ residueAddGroup K where
  toFun t := QuotientAddGroup.mk ⟨artinSchreierLift p ζ t, norm_artinSchreierLift_le_one B t.2⟩
  map_zero' := by
    rw [QuotientAddGroup.eq_zero_iff, mem_openUnitBallAddSubgroup]; simp [artinSchreierLift_zero]
  map_add' t t' := by
    rw [← QuotientAddGroup.mk_add, residueAddGroup_mk_eq_iff]
    have h := norm_artinSchreierLift_add_sub_lt_one B t.2 t'.2
    simp only [AddSubgroup.coe_add]
    rw [show ∀ a b c : K, a + b - c = -(c - a - b) from fun a b c => by ring, norm_neg]
    exact h

theorem wp_apply (B : Base p K ρ e ζ) (t : closedUnitBallAddSubgroup K) :
    artinSchreierLiftResidueHom B t = QuotientAddGroup.mk ⟨artinSchreierLift p ζ t, norm_artinSchreierLift_le_one B t.2⟩ := rfl

def residueArtinSchreier (B : Base p K ρ e ζ) : residueAddGroup K →+ residueAddGroup K :=
  QuotientAddGroup.lift (openUnitBallAddSubgroup K) (artinSchreierLiftResidueHom B) (fun d hd => by
    rw [AddMonoidHom.mem_ker, wp_apply, QuotientAddGroup.eq_zero_iff, mem_openUnitBallAddSubgroup]
    exact norm_artinSchreierLift_lt_one B hd)

def criticalUnitClassHom (B : Base p K ρ e ζ) : closedUnitBallAddSubgroup K →+ UnitsModPowers K p where
  toFun y := criticalUnitClass p ζ y
  map_zero' := by simp [criticalUnitClass, SteinbergSymbolBasics.cl_one]
  map_add' y y' := criticalUnitClass_add B y.2 y'.2

def residueToPowerClasses (B : Base p K ρ e ζ) : residueAddGroup K →+ UnitsModPowers K p :=
  QuotientAddGroup.lift (openUnitBallAddSubgroup K) (criticalUnitClassHom B) (fun _ hd => phi_small B hd)

theorem residueToPowerClasses_mk (B : Base p K ρ e ζ) (y : closedUnitBallAddSubgroup K) :
    residueToPowerClasses B (QuotientAddGroup.mk y) = criticalUnitClass p ζ y := rfl

theorem residueArtinSchreier_mk (B : Base p K ρ e ζ) (t : closedUnitBallAddSubgroup K) :
    residueArtinSchreier B (QuotientAddGroup.mk t) = QuotientAddGroup.mk ⟨artinSchreierLift p ζ t, norm_artinSchreierLift_le_one B t.2⟩ := rfl

theorem range_residueArtinSchreier_le_ker (B : Base p K ρ e ζ) : (residueArtinSchreier B).range ≤ (residueToPowerClasses B).ker := by
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [AddMonoidHom.mem_ker, residueArtinSchreier_mk, residueToPowerClasses_mk]
  exact criticalUnitClass_artinSchreierLift B t

end
end AbsoluteGrothendieck.LocalSteinbergForms.FilB
