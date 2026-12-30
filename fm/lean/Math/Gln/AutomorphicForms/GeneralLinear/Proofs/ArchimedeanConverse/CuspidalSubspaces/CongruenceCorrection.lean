import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteMean
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.CuspidalSubspaces.CharacterAveraging
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.Levels.CosetIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiIntegral.Units

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelAveraging
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem norm_sub_one_le_of_mem_maximalCompact₂ (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (v : Pl k) (y : GL (Fin m) (v.adicCompletion k)) (hy : y ∈ KO v m) (a b : Fin m) :
    ‖(y.val - 1) a b‖ ≤ 1 := by
  rw [Matrix.sub_apply, Matrix.one_apply, sub_eq_add_neg]
  refine norm_add_le_of_le_adicCompletion Bs _ _ (((C.ko v y).1 hy a b).1) ?_
  split_ifs <;> simp

theorem near_of (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (S : Finset (Pl k)) (N : (Ad k)ˣ) (hS : ∀ v ∉ S, ‖pv v N.val‖ = 1) (y : G k m)
    (h1 : glInfiniteComponent y = 1) (h2 : ∀ v, gv v y ∈ KO v m) (h3 : ∀ v ∈ S, ∀ a b, ‖((gv v y).val - 1) a b‖ ≤ ‖pv v N.val‖) :
    Near Set.univ 0 N y := by
  refine ⟨by rw [h1]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨h2 v, fun a b => ?_⟩⟩
  by_cases hv : v ∈ S
  · exact h3 v hv a b
  · rw [hS v hv]; exact norm_sub_one_le_of_mem_maximalCompact₂ Bs C v _ (h2 v) a b

theorem lvl (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (hKc : ∀ v : Pl k, IsCompact (KO v m : Set (GL (Fin m) (v.adicCompletion k))))
    (X : Subgroup (G k m)) (hfin : ∀ x ∈ X, glInfiniteComponent x = 1 ∧ ∀ v, gv v x ∈ KO v m) (M M₀ : (Ad k)ˣ) :
    ∃ (K : Subgroup (G k m)) (S : Finset (Pl k)), K ≤ X ∧ K.relIndex X ≠ 0 ∧
      (∀ y ∈ K, Near Set.univ 0 M y ∧ Near Set.univ 0 M₀ y) ∧ ∀ v ∉ S, ‖pv v M.val‖ = 1 ∧ ‖pv v M₀.val‖ = 1 := by
  have hae := (GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation.norm_unit_ae Bs M).and (GeneralLinearForms.Proofs₂.AsaiIntegralRepresentation.norm_unit_ae Bs M₀)
  have hf : {v : Pl k | ¬ (‖pv v M.val‖ = 1 ∧ ‖pv v M₀.val‖ = 1)}.Finite := hae
  set S := hf.toFinset with hSd
  have hS : ∀ v ∉ S, ‖pv v M.val‖ = 1 ∧ ‖pv v M₀.val‖ = 1 := by
    intro v hv
    by_contra h
    exact hv (hf.mem_toFinset.2 h)
  have hne : ∀ (N : (Ad k)ˣ) (v : Pl k), pv v N.val ≠ 0 := fun N v => (N.isUnit.map (pv v)).ne_zero
  let L : ∀ v : Pl k, Subgroup (GL (Fin m) (v.adicCompletion k)) := fun v =>
    KlS Bs C v (pv v M.val) ⊓ KlS Bs C v (pv v M₀.val)
  refine ⟨(⨅ v : S, (L v.1).comap (gv v.1)) ⊓ X, S, inf_le_right, ?_, fun y hy => ?_, hS⟩
  · rw [Subgroup.inf_relIndex_right]
    refine Subgroup.relIndex_iInf_ne_zero fun v => ?_
    rw [Subgroup.relIndex_comap]
    intro h
    have hle : X.map (gv v.1) ≤ KO v.1 m := by
      rintro _ ⟨x, hx, rfl⟩; exact (hfin x hx).2 v.1
    exact Subgroup.relIndex_inf_ne_zero (congruenceSubgroup_relIndex_ne_zero Bs C v.1 (hne M v.1) (hKc v.1)) (congruenceSubgroup_relIndex_ne_zero Bs C v.1 (hne M₀ v.1) (hKc v.1))
      (Subgroup.relIndex_eq_zero_of_le_right hle h)
  · obtain ⟨h1, h2⟩ := hfin y hy.2
    have h3 : ∀ v ∈ S, gv v y ∈ L v := fun v hv => (Subgroup.mem_iInf.1 hy.1) ⟨v, hv⟩
    exact ⟨near_of Bs C S M (fun v hv => (hS v hv).1) y h1 h2 fun v hv => (h3 v hv).1.2,
      near_of Bs C S M₀ (fun v hv => (hS v hv).2) y h1 h2 fun v hv => (h3 v hv).2.2⟩

theorem cut (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) (S : Finset (Pl k)) (M M₀ : (Ad k)ˣ)
    (hS : ∀ v ∉ S, ‖pv v M.val‖ = 1 ∧ ‖pv v M₀.val‖ = 1) (x : G k m) (h1 : glInfiniteComponent x = 1) (h2 : ∀ v, gv v x ∈ KO v m) :
    ∃ z : G k m, Near Set.univ 0 M z ∧ Near Set.univ 0 M₀ z ∧ IsTrivialOffPlaces S (x * z) := by
  have hko : ∀ v : Pl k, (if v ∈ S then 1 else (gv v x)⁻¹) ∈ KO v m := fun v => by
    split_ifs
    · exact one_mem _
    · exact inv_mem (h2 v)
  obtain ⟨z, z1, z2⟩ := C.ex 1 (fun v => if v ∈ S then 1 else (gv v x)⁻¹) (Eventually.of_forall hko)
  have z3 : ∀ v, gv v z ∈ KO v m := fun v => by rw [z2]; exact hko v
  have z4 : ∀ (N : (Ad k)ˣ), ∀ v ∈ S, ∀ a b, ‖((gv v z).val - 1) a b‖ ≤ ‖pv v N.val‖ := fun N v hv a b => by
    rw [z2, if_pos hv]; simp
  refine ⟨z, near_of Bs C S M (fun v hv => (hS v hv).1) z z1 z3 (z4 M),
    near_of Bs C S M₀ (fun v hv => (hS v hv).2) z z1 z3 (z4 M₀), by rw [map_mul, h1, z1, one_mul], fun v hv => ?_⟩
  have hv' : v ∉ S := fun h => hv (Finset.mem_coe.2 h)
  rw [map_mul, z2, if_neg hv', mul_inv_cancel]

end GeneralLinearForms.Proofs₂.LevelAveraging
