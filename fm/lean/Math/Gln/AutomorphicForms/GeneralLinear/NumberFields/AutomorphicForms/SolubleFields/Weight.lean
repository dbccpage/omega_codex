import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.UnitScalars

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)

namespace Weight
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.LocalWhittakerTest
open GeneralLinearForms.EisensteinSums (cS)
open GeneralLinearForms.Proofs₂.ConverseTestMeasure (cS_spec)
open GeneralLinearForms.Proofs₂.TestMeasureCompactSupport (cS_eq cS_l cS_r)
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k} {X : Subgroup (G k r)} {ξ : G k r → ℂ}

theorem sup_le {v : Pl k} (C : AdelicGLComponentProperties k r) {y : GL (Fin r) (v.adicCompletion k)} (h : y ∈ KO v r) : ‖sup 0 y‖ ≤ 1 := by
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => ?_
  split_ifs
  · exact ((C.ko v y).1 h a b).1
  · simp

theorem agree (B : St_base) (hr : 2 ≤ r) (L : E.Level X ξ) {y : G k r} (hy : Uni y) (hx : y ∈ X) : psi (sup 0 y) = ξ y := by
  have b := B.bas k
  obtain ⟨J, χ, γ, T⟩ := Main.Top.converseParameterLists_ty_holds k r E.u E.δ E.ϖ hr E.level E.unif
  obtain ⟨h0, ⟨t, ht⟩, h1⟩ := (L.mem y).1 hx
  have e : ∀ v, pv v (sup 0 y) = sup 0 (gv v y) := fun v => (sup_map (B.mat _ r) (pv v) y).symm
  have e0 : pinf (sup 0 y) = 0 := by
    rw [← sup_map (B.mat _ r) pinf y]; exact (congrArg (sup 0) h0).trans (sup_one (B.mat _ r))
  rw [L.val y t ht, ← T.val t _ ht, T.uni _ ((T.mem _).2 ⟨t, ht⟩) (LogDeterminantNearIdentity.unipotent_local_component _ y hy),
    ← add_sub_cancel (ev E.u (sup 0 (gv E.u y))) (sup 0 y), (B.psi k).1, (B.psi k).2.2.2.2 (_ - _) fun v => ?_, map_sub, e0, (b.ev _ _).1]
  · simp [ee]
  · rw [map_sub, e]
    by_cases hv : v = E.u
    · subst hv; rw [(b.ev _ _).2.1]; simp
    · rw [(b.ev _ _).2.2 v hv, sub_zero]; exact sup_le (B.cmp k r) (h1 v hv)

theorem part (C : AdelicGLComponentProperties k r) (L : E.Level X ξ) {S : Finset (Pl k)} (hS : E.u ∈ S) {x : G k r} (hx : x ∈ X) : cS S x ∈ X ∧ ξ (cS S x) = ξ x := by
  obtain ⟨-, ⟨t, ht⟩, h1⟩ := (L.mem x).1 hx
  have e : gv E.u (cS S x) = gv E.u x := by rw [(cS_spec C S x).2, ite_eq_left hS]
  refine ⟨(L.mem _).2 ⟨(cS_spec C S x).1, ⟨t, by rwa [e]⟩, fun v hv => ?_⟩, by rw [L.val _ t (by rwa [e]), e, L.val x t ht]⟩
  rw [(cS_spec C S x).2]
  split_ifs
  exacts [h1 v hv, one_mem _]

theorem first (hr : 2 ≤ r) (L : E.Level X ξ) {S : Finset (Pl k)} (hS : E.u ∈ S) : ∃ a : G k r → ℂ, IsWhittakerTypeWeight S 1 a ∧ a 1 = 1 ∧ Ety X ξ a ∧
    ∀ h, a h ≠ 0 → ∃ y, ∃ x ∈ X, Uni y ∧ ∀ v ∈ S, gv v h = gv v (y * x) := by
  have B := Main.Top.s_converseTheoremPreliminaries_St_base
  have C := B.cmp k r
  have c : CompatibleCharacterPair (UpperUnipotentSubgroup₂ (B.mat _ r)) X (fun y => psi (sup 0 y)) ξ :=
    ⟨fun y hy y' hy' => by rw [(B.mat _ r).sup 0 y y' hy hy', (B.psi k).1], fun x hx => (L.mul x hx).2.2, fun y hy hx => agree B hr L hy hx⟩
  have ty : Ety X ξ fun h => loc (UpperUnipotentSubgroup₂ (B.mat _ r)) X (fun y => psi (sup 0 y)) ξ (cS S h) := fun x hx g => by
    obtain ⟨p, q⟩ := part C L hS hx
    simp only [FiniteWhittakerFunction.cS_mul C, loc_right c p, q]
  have su : ∀ h, loc (UpperUnipotentSubgroup₂ (B.mat _ r)) X (fun y => psi (sup 0 y)) ξ (cS S h) ≠ 0 → ∃ y, ∃ x ∈ X, Uni y ∧ ∀ v ∈ S, gv v h = gv v (y * x) := fun h hh => by
    obtain ⟨y, x, hy, hx, e⟩ := loc_ne hh
    exact ⟨y, x, hx, hy, fun v hv => by rw [← e, (cS_spec C S h).2, ite_eq_left hv]⟩
  refine ⟨_, ⟨fun g h e => by rw [cS_eq C S e], fun y g hy ho => by rw [cS_l C S ho, loc_left c hy, map_one, one_mul], ?_, X, L.cpt, su⟩, ?_, ty, su⟩
  · obtain ⟨M, hM, -, hN⟩ := L.near
    refine ⟨M, ⟨hM.1, hM.2.1, fun v hv => hM.2.2 v fun e => hv (by rw [Set.mem_singleton_iff.1 e]; exact hS)⟩, fun y g hy => ?_⟩
    obtain ⟨p, q⟩ := hN y ⟨hy.1, fun _ h => absurd trivial h, hy.2.2⟩
    rw [ty y p g, q, one_mul]
  · have := loc_val c (one_mem _) (one_mem _)
    rw [← c.ag 1 (one_mem _) (one_mem _), mul_one, sup_one (B.mat _ r), psi_zero B.psi, mul_one] at this
    rw [FiniteWhittakerFunction.cS_on C S ⟨map_one _, fun _ _ => map_one _⟩, this]
end Weight

theorem s_weight {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k} (D : Data E r) : St_weight D := by
  have B := Main.Top.s_converseTheoremPreliminaries_St_base
  have hW := Main.Top.converseParameterLists_wl_holds
  obtain ⟨X, ξ, L⟩ := s_type E r D.two
  obtain ⟨a, wa, a1, ty, su⟩ := Weight.first D.two L D.mem
  obtain ⟨z, z0, hz⟩ := Proofs₂.WhittakerBasePoint.mkU (B.bas k) (fun v => if v ∈ D.S then (D.c : v.adicCompletion k) else 1)
    (fun v => by
      split_ifs
      · rw [← map_natCast (algebraMap k _)]
        exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (by have := D.above.1; omega))
      · exact one_ne_zero)
    (by filter_upwards [D.S.eventually_cofinite_notMem] with v hv; rw [ite_eq_right hv, norm_one])
  have on : IsTrivialOffPlaces D.S (blockScalarDiagonal r z⁻¹ : G k r) := by
    rw [Proofs₂.WhittakerTwoPlaces.partialScalar_inv₃]
    refine ⟨by rw [map_inv, inv_eq_one]; exact (Proofs₂.RationalCentre₂.map_blockScalar pinf r r z 1 z0).trans Scalar.scalarGL_one₅, fun v hv => ?_⟩
    rw [map_inv, inv_eq_one]
    exact (Proofs₂.RationalCentre₂.map_blockScalar (pv v) r r z 1 (by rw [hz]; exact ite_eq_right hv)).trans Scalar.scalarGL_one₅
  refine ⟨a, du fun h => 1 * a (h * blockScalarDiagonal r z⁻¹), ⟨wa, Proofs₂.DualWhittakerFunction.dw B hW (Proofs₂.DualWhittakerFunction.tr B wa 1 _ on)⟩, a1,
    ⟨(L.typed _).2 ty, (L.typed _).2 fun x hx g => ?_⟩, fun h hh => ?_, z, fun v hv => by rw [hz, ite_eq_left hv], fun h => one_mul _⟩
  · simp only [Function.comp, du, Proofs₂.DualWhittakerFunction.invTranspose_involutive₂ hW, one_mul, ← Proofs₂.FourierCoefficientOneStep.scalarMatrix_mul_comm₁₁]
    rw [← ty x hx, mul_assoc, mul_assoc]
  · obtain ⟨y, x, hx, hy, e⟩ := su h hh
    obtain ⟨-, p, q⟩ := (L.mem x).1 hx
    have e' : ∀ v ∈ D.S, gv v (y⁻¹ * h) = gv v x := fun v hv => by rw [map_mul, e v hv, ← map_mul, inv_mul_cancel_left]
    exact ⟨y⁻¹, Proofs₂.LogDeterminantNearIdentity.uni_inv (B.mat _ r) y hy, by rwa [e' _ D.mem], fun v hv hu => by rw [e' v hv]; exact q v hu⟩

end GeneralLinearForms.OneLevel
