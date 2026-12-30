import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.LocalFields.Completions.Extensions
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (ind_cl class_eq_of_iso)
open AutomorphicRepresentationsGL.ZelevinskyClassification (iso_of)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso gm gm_det)
section
variable {x y : Pt}
theorem od_units_map_eq_of_TP {c : y.K ≃+* x.K} (h : IsNormPreservingLocalIso c) (u : y.Kˣ) : E.F.od (Units.map c.toRingHom.toMonoidHom u) = E.F.od u := by
  have e1 : ‖((Units.map c.toRingHom.toMonoidHom u : x.Kˣ) : x.K)‖ = SymplecticTransfer.qv x.v ^ (-E.F.od (Units.map c.toRingHom.toMonoidHom u)) :=
    SymplecticTransfer.norm_of_val x.v (E.F.valued_eq_exp_neg_ord₂ _)
  have e2 : ‖(u : y.K)‖ = SymplecticTransfer.qv y.v ^ (-E.F.od u) := SymplecticTransfer.norm_of_val y.v (E.F.valued_eq_exp_neg_ord₂ _)
  have e3 : ‖((Units.map c.toRingHom.toMonoidHom u : x.Kˣ) : x.K)‖ = ‖(u : y.K)‖ := h.nrm _
  rw [e1, e2, ← h.q] at e3
  have := (zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne').1 e3
  omega
theorem residueCard_eq_of_isometry {c : y.K ≃+* x.K} (h : IsNormPreservingLocalIso c) : x.q = y.q := by
  have := h.q
  rw [AutomorphicRepresentationsGL.Lc.q_eq, AutomorphicRepresentationsGL.Lc.q_eq] at this
  exact_mod_cast this.symm
theorem nu_map_of_isometry {c : y.K ≃+* x.K} (h : IsNormPreservingLocalIso c) (z : ℂ) (u : y.Kˣ) :
    nu x z (Units.map c.toRingHom.toMonoidHom u) = nu y z u := by
  ext
  simp only [nu, E.coe_normQuasicharacter]
  rw [od_units_map_eq_of_TP h, residueCard_eq_of_isometry h]
theorem pull_twist_nu {c : y.K ≃+* x.K} (h : IsNormPreservingLocalIso c) (z : ℂ) (a : Cl x) :
    pull c.toRingHom (tw (nu x z) a) = tw (nu y z) (pull c.toRingHom a) := by
  induction a using ind_cl with | h n ρ =>
  rw [tw_cl, pull_cl, pull_cl, tw_cl]
  refine class_eq_of_iso (iso_of fun g => ?_)
  show ((nu x z (GeneralLinearGroup.det (gm c g)) : ℂˣ) : ℂ) • ρ.π (gm c g) = ((nu y z (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • ρ.π (gm c g)
  rw [show GeneralLinearGroup.det (gm c g) = Units.map c.toRingHom.toMonoidHom (GeneralLinearGroup.det g) from
    Units.ext (gm_det g), nu_map_of_isometry h]
end
theorem exists_norm_map_eq_pow {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] (f : F →+* L) {u : Pl F} {x : Pl L}
    (ι : AdelicSymplecticBasics.Fv F u →+* AdelicSymplecticBasics.Fv L x) (h : WeilDeligneTheory.F.Ex f ι) : ∃ m : ℕ, ∀ y, ‖ι y‖ = ‖y‖ ^ m := by
  let _ := f.toAlgebra
  exact ⟨_, SimpleTraceFormula.CompletionExtension₄.norm_ext (ι := ι) h⟩
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem TP_of_split_place (P : Places) (C : CycExt k k' d s σ η) (hd : d.Prime) {v : Pl k} {w : Pl k'} (hw : und C.le w = v)
    (hv : SplitIn C.le v) {e : (ptV k v).K ≃+* (ptV k' w).K} (he : IsSplitCompletionIso (incl C.le) v w e) : IsNormPreservingLocalIso (c := e) := by
  have hq : SymplecticTransfer.qv w = SymplecticTransfer.qv v := by
    have := ((P k k' d s σ η C hd v).2.2.2.2.2.1 w hw).1
    rw [this, fd_split P C hd hw hv, pow_one]
  obtain ⟨m, hm⟩ := exists_norm_map_eq_pow (incl C.le) e.toRingHom he
  obtain ⟨y, hy⟩ := e.surjective (SymplecticTransfer.unif w).val
  have hy0 : y ≠ 0 := fun h0 => (SymplecticTransfer.unif w).ne_zero (by rw [← hy, h0, map_zero])
  obtain ⟨j, hj⟩ : ∃ j : ℤ, Valued.v y = WithZero.exp j :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hy0)).symm⟩
  have e1 : ‖y‖ = SymplecticTransfer.qv v ^ j := SymplecticTransfer.norm_of_val _ hj
  have e2 : ‖e y‖ = ‖y‖ ^ m := hm y
  rw [hy, SymplecticTransfer.norm_unif, e1, hq, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg_one] at e2
  have e3 := (zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne').1 e2
  have hm1 : m = 1 := by
    have : (m : ℤ) ∣ 1 := ⟨-j, by linarith⟩
    have := Int.natAbs_dvd_natAbs.2 this
    simpa using this
  exact ⟨fun a => (hm a).trans (by rw [hm1, pow_one]), hq.symm⟩
end
end AutomorphicTensorProduct
