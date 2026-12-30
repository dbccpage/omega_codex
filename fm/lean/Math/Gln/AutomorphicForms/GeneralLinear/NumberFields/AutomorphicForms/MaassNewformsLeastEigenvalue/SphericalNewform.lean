import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.PrincipalSeriesModel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.OldformCount

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂ GeneralLinearForms.Newforms GeneralLinearForms.ClassicalForms
open GeneralLinearForms.GodementJacquet (ip)
open GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.SphericalVectors (FxL bK)
namespace SphericalNewform
variable [AdeleTopologyProperties ℚ] {m : ℕ} {F : CuspEigenformOfRank ℚ m} (X : Setup F)

theorem fixedCondition_of_spherical (h : X.Spherical) : FxL X.μ (m + 1) X.L := by
  obtain ⟨Φ, a, b, c⟩ := h
  obtain ⟨M, 𝒰, cs, md⟩ := X.mdl
  exact s_SphericalVectors_St_spA ℚ ℝ X.μ _ X.A F.f M 𝒰 (fun _ => X.L) X.τ Φ X.sd cs md (b.resolve_left a) (by rw [X.agree _ _ X.er]; exact fixedByCompact_iff_rotationInvariant.2 c)

def rot : Submodule ℂ (G ℚ (m + 1) → ℂ) where
  carrier := {φ | IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ X.er) φ}
  zero_mem' _ _ _ _ := rfl
  add_mem' a b o x y g := congrArg₂ (· + ·) (a o x y g) (b o x y g)
  smul_mem' c _ a o x y g := congrArg (c • ·) (a o x y g)

theorem rot_stable (v) : F.Stable v (Base.sp F ⊓ rot X) := fun φ h => ⟨h.1, fun x => ⟨V_tr h.1 _, fun o a b g => by
  rw [R, R, ← h.2 o a b (g * finitePlaceEmbedding v x), j_eq, mul_assoc, mul_assoc, AdmissibilityTransfer.mul_infGroupEmbedding_comm ((adelicAnalysis_aux_three_holds ℚ _).jF v x).1]⟩⟩

variable {X} {T e} (M : Model X X.L T) {s : GL (Fin (m + 1)) ℝ → ℂ} (h : Sph X.L e s) (u : ∀ s' : GL (Fin (m + 1)) ℝ → ℂ, Sph X.L e s' → s' = s)
include M h
theorem law {x} {c : ℂ} (a : ∀ y, s (y * x) = c * s y) {ψ} (b : ψ ∈ gen (T s)) (g) : ψ (g * infinitePlaceEmbedding _ X.er x) = c * ψ g := by
  obtain ⟨ν, n, rfl⟩ := gen_iff.1 b
  rw [j_eq, act_mul_infiniteEmbedding n, ← j_eq, funext (M.tr s h.1 x), show (fun y => s (y * x)) = c • s from funext a, map_smul]
  exact congrFun ((actLinearMap₄ ν).map_smul c _) g

include u
theorem gen_rot {ψ} (b : ψ ∈ gen (T s)) : IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ X.er) ψ := fun o x y g => by
  rw [law M h (sph_rot h u (by simpa [IsUnitaryGL] using x)) b g, show o.val.det = 1 by convert y]; simp

theorem one (h0 : T s ≠ 0) : ∀ ψ ∈ lev F X.𝔠 ⊓ rot X, ∃ c : ℂ, ψ = c • T s := by
  have a := (M.mem s h.1).1
  refine line_of ⟨a, gen_rot M h u GOne.self⟩ h0 (ip (T s)) (fun ψ b z => by_contra fun n => ?_) fun ψ b => formsInner_sub_smul_right a.1 b.1.1 a.1
  obtain ⟨f, hf, i⟩ := M.orth ψ b.1 n
  obtain ⟨ν, hν⟩ := s_ArchimedeanRankinSelberg_existsUnitaryProbabilityMeasure ℝ (m + 1)
  have v := (M.mem f hf).1.1
  have p := s_SphericalVectors_St_spI ℚ ℝ _ X.A F.f ν X.τ _ ψ 1 hν (v.resolve_left fun z => i (by simp [z, ip])) (b.1.1.resolve_left n) (X.agree _ _ X.er ▸ fixedByCompact_iff_rotationInvariant.2 b.2)
  obtain ⟨w, hw⟩ := Base.bc v
  obtain ⟨c, d, -, cu, e⟩ := s_SphericalVectors_St_mnA ℚ ℝ _ X.A _ ν X.τ m.succ_pos hν (T f) ‖w‖ (hw ▸ w.continuous) (hw ▸ w.norm_coe_le_norm)
  obtain ⟨a1, a2, a3⟩ := s_SphericalVectors_St_avI ℝ X.μ _ 1 X.L ν X.sd one_ne_zero hν f hf
  have := M.mean f hf _ a1 ν bK (.ofNormedAddCommGroup _ c _ d) (cu (cuspidal_of_mem₂ v)) (X.agree _ _ X.er ▸ e 1 0) a3
  rw [sph_line h u a1 a2, map_smul, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at this
  simp only [mul_one, this, formsInner_smul_left, z, mul_zero] at p
  exact mul_ne_zero (compact_weight_properties ℝ _ ν hν).2.2.2 i p.symm

theorem V_eq (h0 : T s ≠ 0) {d} (d0 : d ≠ 0) : X.V (X.f * d) = {ψ | ψ ∈ gen (T s) ∧ Level (X.𝔠 + idealOfNat d) ψ} := by
  simp only [Setup.V, natLevel_iff_level_idealOfNat, idealOfNat_mul X.names.1.ne' d0, X.idl_f_eq_ideal]
  refine Set.ext fun ψ => ⟨fun ⟨a, b, c⟩ => ⟨?_, c⟩, fun ⟨a, b⟩ => ⟨V_gen (M.mem s h.1).1.1 a, gen_rot M h u a, b⟩⟩
  obtain ⟨ν, n, o⟩ := X.full.choose_spec.old (idealOfNat d)
  obtain ⟨θ, t, rfl⟩ := (o _ (rot_stable X)).2.2 ⟨⟨a, b⟩, c⟩
  refine sum_mem fun i _ => GOne.le ?_ (gen_iff.2 ⟨_, fun y hy => (n i y hy).1, rfl⟩)
  obtain ⟨c, e⟩ := one M h u h0 _ ⟨mem_lev.2 ⟨(t i).1.1, (t i).2⟩, (t i).1.2⟩
  exact e ▸ Submodule.smul_mem _ c GOne.self

end SphericalNewform
open Least.SphericalNewform
theorem s_one (h2 : St_proj) (h5 : St_sph) : St_one := by
  refine ⟨fun _ => setup, fun m F X _ => ⟨fun h => ?_, fun e p => ?_⟩⟩
  · obtain ⟨f, a, b, c⟩ := fixedCondition_of_spherical X h
    obtain ⟨x, y⟩ := s_SphericalVectors_St_spS _ _ f a b
    refine ⟨((X.L.getD 0 0).1 % 2).toNat, fun i hi => (y (fun z => c (funext fun g => ?_)) ⟨i, hi⟩ 0).trans (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [x z]; exact map_zero _
  obtain ⟨s, h, u⟩ := h2.1 _ _ _ p
  obtain ⟨_, _, cs, md⟩ := X.mdl
  obtain ⟨T, M⟩ := model X cs md
  obtain ⟨⟨v, l⟩, sm⟩ := (M.mem s h.1).imp_left mem_lev.1
  refine ⟨fun z => ⟨_, M.ne s h.1 (h5 _ _ _ e s X.sd h fun A j hj i hi x => ?_), v, gen_rot M h u GOne.self⟩, fun sp N N0 => ?_⟩
  · have r : ∀ i < m + 1, (X.L.getD i 0).2.re = 0 := fun i hi => z _ (Multiset.mem_map_of_mem _ (by simp [X.length, hi]))
    have := congrArg Complex.re x
    rw [Complex.add_re, r j hj, r i (hi.trans hj), zero_add, Complex.natCast_re] at this
    exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.1 this)
  have h0 : T s ≠ 0 := M.ne s h.1 fun z => by
    obtain ⟨f, a, b, c⟩ := fixedCondition_of_spherical X sp
    refine c (funext fun g => ?_)
    rw [sph_line h u a b]
    exact (map_smul _ (f 1) fun x => s (x * g)).trans (smul_eq_zero_of_right _ (congrFun z g))
  refine ⟨?_, fun Φ a => ?_⟩
  · rintro ⟨d, rfl⟩
    rw [V_eq M h u h0 (right_ne_zero_of_mul N0), (X.full.choose_spec.dimension _ (v.resolve_left h0) l).2, newforms_count_idl_eq_dn _ (right_ne_zero_of_mul N0), Nat.mul_div_cancel_left _ X.names.1]
  by_cases z : Φ = 0
  · subst z; exact ⟨fun z => (z rfl).elim, PlaceInductionBorelFunctional.infinitesimalCharacter_zero _ _ X.card, by simp⟩
  obtain ⟨d, rfl⟩ := dvd_of_idl_le X.names.1.ne' N0 (X.idl_f_eq_ideal ▸ (X.full.choose_spec.least _ (Base.stable F) ((Submodule.ne_bot_iff _).2 ⟨Φ, a.1, z⟩) _).1 ⟨Φ, a.1, z, natLevel_iff_level_idealOfNat.1 a.2.2⟩)
  have b := (V_eq M h u h0 (right_ne_zero_of_mul N0) ▸ a).1
  refine ⟨fun _ => ⟨d, rfl⟩, ?_, fun t o g t0 ho => law M h (fun y => by rw [← mul_assoc, sph_rot h u ho, centre h.1 X.length t0, mul_left_comm, mul_assoc]; rfl) b g⟩
  obtain ⟨ν, n, rfl⟩ := gen_iff.1 b
  have := ((X.isL.2 _ (a.1.resolve_left z) X.τ).2 (ModelOfLevel.SmA_act_of_ginf_eq_one _ (adelicAnalysis_aux_three_holds ℚ _) sm ν n)).1
  rwa [X.agree _ _ X.er, show rA ℝ = Prod.snd from funext fun x => by simp [rA, dd]] at this

end GeneralLinearForms.Least
