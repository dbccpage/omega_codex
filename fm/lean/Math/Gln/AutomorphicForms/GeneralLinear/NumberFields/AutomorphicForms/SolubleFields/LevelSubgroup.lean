import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)

namespace Level
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂
open scoped Matrix.Norms.Operator
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {u : Pl k}

def grp (J : Subgroup (GL (Fin r) (u.adicCompletion k))) : Subgroup (G k r) :=
  glInfiniteComponent.ker ⊓ (J.comap (gv u) ⊓ ⨅ v ≠ u, (KO v r).comap (gv v))

theorem mem_grp {J : Subgroup (GL (Fin r) (u.adicCompletion k))} {x : G k r} :
    x ∈ grp J ↔ glInfiniteComponent x = 1 ∧ gv u x ∈ J ∧ ∀ v ≠ u, gv v x ∈ KO v r := by
  simp only [grp, Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_comap, Subgroup.mem_iInf]

theorem rest (C : AdelicGLComponentProperties k r) {x : G k r} (h0 : glInfiniteComponent x = 1) (h : ∀ v ≠ u, gv v x ∈ KO v r) :
    glInfiniteComponent ((finitePlaceEmbedding u (gv u x))⁻¹ * x) = 1 ∧ gv u ((finitePlaceEmbedding u (gv u x))⁻¹ * x) = 1 ∧ ∀ v, gv v ((finitePlaceEmbedding u (gv u x))⁻¹ * x) ∈ KO v r := by
  have e : gv u ((finitePlaceEmbedding u (gv u x))⁻¹ * x) = 1 := by rw [map_mul, map_inv, (C.jF u _).2.1, inv_mul_cancel]
  refine ⟨by rw [map_mul, map_inv, (C.jF u _).1, h0, inv_one, one_mul], e, fun v => ?_⟩
  by_cases hv : v = u
  · subst hv; rw [e]; exact one_mem _
  · rw [map_mul, map_inv, (C.jF u _).2.2 v hv, inv_one, one_mul]; exact h v hv

theorem cpt (B : St_base) {J : Subgroup (GL (Fin r) (u.adicCompletion k))} (hJ : IsCompact (J : Set (GL (Fin r) (u.adicCompletion k)))) :
    IsCompact (grp J : Set (G k r)) := by
  have C := B.cmp k r
  have hK : IsCompact (BoundedEntriesSet₂ 1 ∩ ({x : G k r | glInfiniteComponent x = 1} ∩ {x | gv u x = 1})) :=
    ((B.om k r).cpt 1).inter_right ((isClosed_eq C.cont.1 continuous_const).inter (isClosed_eq (C.cont.2.2 u) continuous_const))
  have hc : Continuous fun p : GL (Fin r) (u.adicCompletion k) × G k r => finitePlaceEmbedding u p.1 * p.2 :=
    ((LocalWhittakerTest.jFin_cont B u).comp continuous_fst).mul continuous_snd
  convert (hJ.prod hK).image hc using 1
  ext x
  rw [SetLike.mem_coe, mem_grp]
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨a, b, c⟩ := rest C h0 h2
    refine ⟨(gv u x, (finitePlaceEmbedding u (gv u x))⁻¹ * x), ⟨h1, OpenFinitePart.mem_Om_one_of_near C _ ?_, a, b⟩, mul_inv_cancel_left _ _⟩
    simpa using EulerFactorisationIwasawaSplitting.near_K (B.bas k) C ∅ _ a c (by simp)
  · rintro ⟨⟨j, y⟩, ⟨hj, hy, (a : glInfiniteComponent y = 1), (b : gv u y = 1)⟩, rfl⟩
    refine ⟨by rw [map_mul, (C.jF u _).1, a, one_mul], by rw [map_mul, (C.jF u _).2.1, b, mul_one]; exact hj, fun v hv => ?_⟩
    rw [map_mul, (C.jF u _).2.2 v hv, one_mul]
    exact (B.om k r).ko 1 y hy v

theorem near (B : St_base) {ϖ : (u.adicCompletion k)ˣ} (hϖ : Unif u ϖ) {U : Set (GL (Fin r) (u.adicCompletion k))} (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ M, IsModulus₂ {u} M ∧ ‖pv u M.val‖ < 1 ∧ ∀ y : G k r, Near Set.univ 0 M y → gv u y ∈ U := by
  have C := B.cmp k r
  obtain ⟨ε, M, hε, hM, hN⟩ := C.nhd (gv u ⁻¹' U) ((hU.preimage (C.cont.2.2 u)).mem_nhds (by simpa using h1)) {u}
  have hϖ1 : ‖ϖ.val‖ < 1 := by
    rw [LocalAdditiveCharacterLevel.lt_one_iff (B.bas k), hϖ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  obtain ⟨P, P0, hP⟩ := WhittakerBasePoint.mkU (B.bas k) (Function.update (fun _ => 1) u ϖ.val)
    (fun v => by
      by_cases hv : v = u
      · subst hv; simp
      · simp [Function.update_of_ne hv])
    (by filter_upwards [eventually_cofinite_ne u] with v hv; simp [Function.update_of_ne hv])
  have Pu : pv u P.val = ϖ.val := by rw [hP]; simp
  have Pv : ∀ v ≠ u, pv v P.val = 1 := fun v hv => by rw [hP, Function.update_of_ne hv]
  have le : ‖pv u (M * P).val‖ ≤ ‖pv u M.val‖ := by
    rw [Units.val_mul, map_mul, norm_mul, Pu]; exact mul_le_of_le_one_right (norm_nonneg _) hϖ1.le
  have eq : ∀ v ≠ u, ‖pv v (M * P).val‖ = 1 := fun v hv => by
    rw [Units.val_mul, map_mul, Pv v hv, mul_one]; exact hM.2.2 v (by simpa using hv)
  refine ⟨M * P, ⟨by rw [Units.val_mul, map_mul, hM.1, P0, one_mul], fun v => ?_, eq⟩, ?_, fun y hy => ?_⟩
  · by_cases hv : v = u
    · subst hv; exact le.trans (hM.2.1 _)
    · exact (eq v hv).le
  · rw [Units.val_mul, map_mul, norm_mul, Pu]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hM.2.1 u)).trans_lt hϖ1
  · have := hN (finitePlaceEmbedding u (gv u y)) ⟨by rw [(C.jF u _).1]; simpa using hε.le, fun v hv => (C.jF u _).2.2 v (by simpa using hv), fun v => by
      by_cases hv : v = u
      · subst hv; rw [(C.jF v _).2.1]; exact ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans le⟩
      · rw [(C.jF u _).2.2 v hv]; exact ⟨one_mem _, fun a b => by simp⟩⟩
    rwa [Set.mem_preimage, (C.jF u _).2.1] at this
end Level

theorem s_type {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] (E : Setting k) (r : ℕ) : St_type E r := by
  intro hr
  have B := Main.Top.s_converseTheoremPreliminaries_St_base
  have C := B.cmp k r
  obtain ⟨J, χ, γ, T⟩ := Main.Top.converseParameterLists_ty_holds k r E.u E.δ E.ϖ hr E.level E.unif
  have χ1 := Proofs₂.LocalWhittakerTest.chi_one T
  refine ⟨Level.grp J, fun x => χ (gv E.u x), fun x => by rw [Level.mem_grp, T.mem], Level.cpt B T.top.1, ?_, fun x t h => T.val t _ h, fun x hx => ?_, fun F => ⟨fun h x hx g => ?_, fun h => ⟨fun t x g hx => ?_, fun x g a b c => ?_⟩⟩⟩
  · obtain ⟨M, a, b, c⟩ := Level.near B E.unif T.top.2 ⟨J.one_mem, χ1⟩
    exact ⟨M, a, b, fun y hy => ⟨Level.mem_grp.2 ⟨Proofs₂.ZetaIntegralClassDecomposition.nr0 hy, (c y hy).1, fun v _ => (hy.2.2 v).1⟩, (c y hy).2⟩⟩
  · obtain ⟨a, b, c⟩ := Level.mem_grp.1 hx
    refine ⟨(T.mul _ b).1, ?_, fun y hy => by rw [map_mul]; exact (T.mul _ b).2.2 _ (Level.mem_grp.1 hy).2.1⟩
    rw [lnd, (B.ln k).fin _ ∅ (by rw [Proofs₂.EulerFactorisationIwasawaSplitting.infinitePart_det₃, a]; simp) fun v _ => ?_, Finset.sum_empty]
    rw [Proofs₂.EulerFactorisationIwasawaSplitting.localPart_det]
    by_cases hv : v = E.u
    · subst hv; exact (T.mul _ b).2.1
    · exact Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ (B.bas k) v _ (c v hv)
  · obtain ⟨a, b, c⟩ := Level.mem_grp.1 hx
    obtain ⟨a', b', c'⟩ := Level.rest C a c
    obtain ⟨t, ht⟩ := (T.mem _).1 b
    show _ = χ _ * _
    rw [T.val t _ ht, ← h.1 t _ g ht, ← h.2 _ (g * finitePlaceEmbedding E.u (gv E.u x)) a' b' c', mul_assoc, mul_inv_cancel_left]
  · have := h (finitePlaceEmbedding E.u x) (Level.mem_grp.2 ⟨(C.jF _ _).1, by rw [(C.jF _ _).2.1]; exact (T.mem _).2 ⟨t, hx⟩,
      fun v hv => by rw [(C.jF _ _).2.2 v hv]; exact one_mem _⟩) g
    rw [this]; show χ _ * _ = _; rw [(C.jF _ _).2.1, T.val t x hx]
  · have := h x (Level.mem_grp.2 ⟨a, by rw [b]; exact J.one_mem, fun v _ => c v⟩) g
    rw [this]; show χ _ * _ = _; rw [b, χ1, one_mul]

end GeneralLinearForms.OneLevel
