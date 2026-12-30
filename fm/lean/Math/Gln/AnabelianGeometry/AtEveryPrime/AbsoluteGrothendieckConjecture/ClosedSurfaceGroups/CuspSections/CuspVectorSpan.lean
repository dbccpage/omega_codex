import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.CuspVectorSpan
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.MarkedGroups

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
open scoped MvPowerSeries.WithPiTopology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X)

theorem foxDerivative_mul_atEveryPrime {v y : X.F} (hv : v ∈ M.V) (hy : y ∈ M.V) : M.D (v * y) = M.D v + th p (M.ab v) • M.D y := by
  obtain ⟨-, -, act, c, up, U, -, hD, -⟩ := M.ex
  exact hD.1 v hv y hy

theorem isHom_ab_coord_atEveryPrime : ∀ i, IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
  exact hP.2.2.1

theorem continuous_foxDerivative_atEveryPrime : Continuous fun v : M.V => M.D v := by
  obtain ⟨-, -, act, c, up, U, -, hD, -⟩ := M.ex
  exact continuous_pi fun r => AbsoluteGrothendieck.W71.Du.continuous_of_isLocallyConstant_mk_pow fun k => hD.2.2.2.1 k r

theorem foxDerivative_one₃_atEveryPrime : M.D 1 = 0 := by
  have h := foxDerivative_mul_atEveryPrime M M.V.one_mem M.V.one_mem
  rw [one_mul, abelianCoords_one (isHom_ab_coord_atEveryPrime M), binomialMonomial_zero, one_smul] at h
  exact left_eq_add.1 h

theorem D_rad_atEveryPrime {y z : X.F} (hy : y ∈ Rad X.x) (hz : z ∈ M.V) : M.D (y * z) = M.D y + M.D z := by
  rw [foxDerivative_mul_atEveryPrime M (M.cap.1 hy) hz, M.cap.2 y hy, binomialMonomial_zero, one_smul]

theorem foxDerivative_conj_of_mem_rad_atEveryPrime {v y : X.F} (hv : v ∈ M.V) (hy : y ∈ Rad X.x) :
    M.D (v * y * v⁻¹) = th p (M.ab v) • M.D y := by
  have h := foxDerivative_mul_atEveryPrime M hv (M.V.inv_mem hv)
  rw [mul_inv_cancel, foxDerivative_one₃_atEveryPrime] at h
  rw [mul_assoc, foxDerivative_mul_atEveryPrime M hv (M.V.mul_mem (M.cap.1 hy) (M.V.inv_mem hv)), D_rad_atEveryPrime M hy (M.V.inv_mem hv),
    smul_add, add_left_comm, ← h, add_zero]

theorem foxDerivative_rad_mem_span_cusps_atEveryPrime {n : ℕ} {y : Fin n → M.V} (hC : CuspsOf X.x M.V y) {z : X.F} (hz : z ∈ Rad X.x) :
    ∃ c : Fin n → padicIntMvPowerSeries p M.h, ∑ f, c f • M.D (y f) = M.D z := by
  let Sp := Submodule.span (padicIntMvPowerSeries p M.h) (Set.range fun f => M.D (y f))
  have : CompactSpace (padicIntMvPowerSeries p M.h) := inferInstanceAs (CompactSpace ((Fin M.h →₀ ℕ) → ℤ_[p]))
  have hSp : IsClosed (Sp : Set (Fin M.R → padicIntMvPowerSeries p M.h)) := by
    have : (Sp : Set (Fin M.R → padicIntMvPowerSeries p M.h)) =
        Set.range fun c : Fin n → padicIntMvPowerSeries p M.h => ∑ f, c f • M.D (y f) :=
      Set.ext fun v => Submodule.mem_span_range_iff_exists_fun _
    rw [this]
    exact (isCompact_range (continuous_finsetSum _ fun f _ => (continuous_apply f).smul continuous_const)).isClosed
  let S : Subgroup X.F :=
    { carrier := {v | v ∈ Rad X.x ∧ M.D v ∈ Sp}
      one_mem' := ⟨one_mem _, by rw [foxDerivative_one₃_atEveryPrime]; exact Sp.zero_mem⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
        rw [D_rad_atEveryPrime M ha.1 (M.cap.1 hb.1)]; exact Sp.add_mem ha.2 hb.2⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
        have h := D_rad_atEveryPrime M ha.1 (M.cap.1 (inv_mem ha.1))
        rw [mul_inv_cancel, foxDerivative_one₃_atEveryPrime] at h
        rw [eq_neg_of_add_eq_zero_right h.symm]; exact Sp.neg_mem ha.2⟩ }
  have hS : IsClosed (S : Set X.F) := by
    have h1 := (M.V.isClosed_of_isOpen M.ex.1).isClosedMap_subtype_val _ (hSp.preimage (continuous_foxDerivative_atEveryPrime M))
    convert (isClosed_rad₂ X.x).inter h1 using 1
    ext v
    exact ⟨fun h => ⟨h.1, ⟨v, M.cap.1 h.1⟩, h.2, rfl⟩, fun ⟨h1, w, h2, h3⟩ => ⟨h1, h3 ▸ h2⟩⟩
  refine (Submodule.mem_span_range_iff_exists_fun _).1 (rad_le_of_conj_cusps_mem hC M.cap.1 hS (fun v hv f => ?_) hz).2
  refine ⟨(rad_normal₂ X.x).conj_mem _ (y_rad hC f) v, ?_⟩
  rw [foxDerivative_conj_of_mem_rad_atEveryPrime M hv (y_rad hC f)]
  exact Sp.smul_mem _ (Submodule.subset_span ⟨f, rfl⟩)

theorem foxDerivative_padic_pow_of_mem_rad_atEveryPrime (e : Multiplicative ℤ_[p] →* M.V) (he : Continuous e)
    (h1 : (e (Multiplicative.ofAdd 1) : X.F) ∈ Rad X.x) (c : ℤ_[p]) :
    (e (Multiplicative.ofAdd c) : X.F) ∈ Rad X.x ∧
    M.D (e (Multiplicative.ofAdd c)) = (MvPowerSeries.C c : padicIntMvPowerSeries p M.h) • M.D (e (Multiplicative.ofAdd 1)) := by
  refine ⟨EquivariantQuotient.quo_e_mem (M.V.subtype.comp e) (continuous_subtype_val.comp he) _ (isClosed_rad₂ _) h1 c, ?_⟩
  refine PadicInt.denseRange_natCast.induction_on (p := fun c : ℤ_[p] => M.D (e (Multiplicative.ofAdd c)) =
    (MvPowerSeries.C c : padicIntMvPowerSeries p M.h) • M.D (e (Multiplicative.ofAdd 1))) c ?_ fun k => ?_
  · exact isClosed_eq ((continuous_foxDerivative_atEveryPrime M).comp (he.comp continuous_ofAdd))
      (by have := MvPowerSeries.WithPiTopology.continuous_C (σ := Fin M.h) (R := ℤ_[p]); fun_prop)
  · induction k with
    | zero => simp [foxDerivative_one₃_atEveryPrime]
    | succ k ih =>
      rw [Nat.cast_succ, add_comm (k : ℤ_[p]), ofAdd_add, map_mul, Subgroup.coe_mul, D_rad_atEveryPrime M h1 (e _).2, ih, map_add,
        add_smul, map_one MvPowerSeries.C, one_smul]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
