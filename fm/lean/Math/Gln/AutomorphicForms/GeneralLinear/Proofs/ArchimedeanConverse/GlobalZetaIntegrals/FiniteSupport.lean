import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.WhittakerTestVector.Equivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.OneClass
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.ClassIndicators
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Gauges.Bounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.BasePointTorusElement

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeightSupportFiniteClasses
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity (uni_inv uni_mul unipotent_local_component norm_sub_one_le_one_of_mem_integral)
open GeneralLinearForms.Proofs₂.WhittakerTestVectorFinitePart (uni_of_comp)
open GeneralLinearForms.Proofs₂.WhittakerRestrictionGauge (localComponent_diagonal)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem uni_one {R : Type} [CommRing R] : Uni (1 : GL (Fin m) R) := fun a b _ => by rw [Units.val_one, Matrix.one_apply]

theorem diagonalGL_const_one {R : Type} [CommRing R] : dg (fun _ : Fin m => (1 : Rˣ)) = 1 := Units.ext (by show (diagonal fun _ : Fin m => ((1 : Rˣ) : R)) = 1; simp)

theorem loc_o (B : ConverseTheoremPreliminaries.St_base) (hiw : SymmetricFunctions.LocalIwasawaDecomposition₃) (ϖ : ∀ v : Pl k, (v.adicCompletion k)ˣ) (hϖ : ∀ v, Unif v (ϖ v)) (S : Finset (Pl k)) (o : G k m) :
    ∃ (t : Fin m → (Ad k)ˣ) (κ : G k m), (∀ i, pinf (t i).val = 1) ∧ Near Set.univ 0 1 κ ∧
      (∀ v ∈ S, ∃ Y, Uni Y ∧ gv v o = Y * gv v (dg t * κ)) ∧ ∀ v ∉ S, gv v (dg t * κ) = 1 := by
  have hb := B.bas k
  have hc := B.cmp k m
  have h : ∀ v : Pl k, ∃ (l : Fin m → ℤ) (y x : GL (Fin m) (v.adicCompletion k)), Uni y ∧ x ∈ KO v m ∧ gv v o = y * dg (fun j => ϖ v ^ l j) * x :=
    fun v => (hiw k v m (ϖ v) (hϖ v) (gv v o)).exists
  choose l y x h1 h2 h3 using h
  have ht : ∀ i : Fin m, ∃ u : (Ad k)ˣ, pinf u.val = 1 ∧ ∀ v, pv v u.val = if v ∈ S then (ϖ v ^ l v i : (v.adicCompletion k)ˣ).val else 1 := fun i =>
    GeneralLinearForms.Proofs₂.WhittakerBasePoint.mkU hb _ (fun v => by split_ifs; exacts [Units.ne_zero _, one_ne_zero]) (by
      filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
      rw [if_neg (by simpa using hv), norm_one])
  choose t ht0 ht using ht
  obtain ⟨κ, hκ0, hκ⟩ := hc.ex 1 (fun v => if v ∈ S then x v else 1) (Eventually.of_forall fun v => by
    show (if v ∈ S then x v else 1) ∈ KO v m
    split_ifs; exacts [h2 v, one_mem _])
  have gd : ∀ v, gv v (dg t : G k m) = dg fun i => if v ∈ S then ϖ v ^ l v i else 1 := fun v => by
    rw [localComponent_diagonal]
    congr 1
    funext i
    apply Units.ext
    show pv v (t i).val = _
    rw [ht]
    split_ifs <;> rfl
  have mem : ∀ v, gv v κ ∈ KO v m := fun v => by rw [hκ]; split_ifs; exacts [h2 v, one_mem _]
  refine ⟨t, κ, ht0, ⟨by rw [hκ0]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨mem v, fun a b =>
    (norm_sub_one_le_one_of_mem_integral hb hc v _ (mem v) a b).trans (by rw [Units.val_one, map_one, norm_one])⟩⟩, fun v hv => ⟨y v, h1 v, ?_⟩, fun v hv => ?_⟩
  · rw [map_mul, gd, hκ, if_pos hv, h3 v, mul_assoc]
    simp only [if_pos hv]
  · rw [map_mul, gd, hκ, if_neg hv, mul_one]
    simp only [if_neg hv]
    exact diagonalGL_const_one

theorem core (B : ConverseTheoremPreliminaries.St_base) (S : Finset (Pl k)) (M : (Ad k)ˣ) (hM : IsModulus₂ (S : Set (Pl k)) M) {o x y₀ z κ : G k m} {t : Fin m → (Ad k)ˣ} (ht0 : ∀ i, pinf (t i).val = 1)
    (hκ : Near Set.univ 0 1 κ) (h1 : ∀ v ∈ S, ∃ Y, Uni Y ∧ gv v o = Y * gv v (dg t * κ)) (h2 : ∀ v ∉ S, gv v (dg t * κ) = 1)
    (hx : Near Set.univ (1 / 2) M (o⁻¹ * x)) (hy₀ : Uni y₀) (hz : ∀ v ∈ S, gv v z = gv v (y₀ * x)) (hz0 : glInfiniteComponent z = 1) (hNK : ∀ u ∉ S, NK u z) :
    ∃ y σ : G k m, Uni y ∧ glInfiniteComponent y = 1 ∧ Near Set.univ 0 M σ ∧ z = y * (dg t * κ) * σ := by
  have hb := B.bas k
  have hc := B.cmp k m
  have hm := fun v : Pl k => B.mat (v.adicCompletion k) m
  have H : ∀ v : Pl k, ∃ Y : GL (Fin m) (v.adicCompletion k), Uni Y ∧ (gv v z ∈ KO v m → v ∉ S → Y = 1) ∧ (Y * gv v (dg t * κ))⁻¹ * gv v z ∈ KO v m ∧
      ∀ a b, ‖(((Y * gv v (dg t * κ))⁻¹ * gv v z).val - 1) a b‖ ≤ ‖pv v M.val‖ := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨Y, hY, e⟩ := h1 v hv
      have e2 : (gv v y₀ * Y * gv v (dg t * κ))⁻¹ * gv v z = gv v (o⁻¹ * x) := by
        rw [hz v hv, mul_assoc, ← e, map_mul, map_mul, map_inv]; group
      exact ⟨gv v y₀ * Y, uni_mul (hm v) _ _ (unipotent_local_component v y₀ hy₀) hY, fun _ h => absurd hv h, by rw [e2]; exact (hx.2.2 v).1, by rw [e2]; exact (hx.2.2 v).2⟩
    · have n1 : ‖pv v M.val‖ = 1 := hM.2.2 v (by simpa using hv)
      by_cases hk : gv v z ∈ KO v m
      · refine ⟨1, uni_one, fun _ _ => rfl, ?_, ?_⟩ <;> rw [h2 v hv, one_mul, inv_one, one_mul]
        · exact hk
        · rw [n1]; exact norm_sub_one_le_one_of_mem_integral hb hc v _ hk
      · obtain ⟨Y, hY, e⟩ := hNK v hv
        refine ⟨Y⁻¹, uni_inv (hm v) _ hY, fun h _ => absurd h hk, ?_, ?_⟩ <;> rw [h2 v hv, mul_one, inv_inv]
        · exact e
        · rw [n1]; exact norm_sub_one_le_one_of_mem_integral hb hc v _ e
  choose Y H1 H2 H3 H4 using H
  obtain ⟨y, hy0, hy⟩ := hc.ex 1 Y (by
    filter_upwards [hc.ae z, S.finite_toSet.eventually_cofinite_notMem] with v a1 a2
    rw [H2 v a1 (by simpa using a2)]; exact one_mem _)
  have g0 : glInfiniteComponent ((y * (dg t * κ))⁻¹ * z) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, hy0, hz0, GeneralLinearForms.Proofs₂.QuotientMeasureTorusModulus.infComponent_diagonalGL_of_infPart_eq_one t ht0, GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition.nr0 hκ]; simp
  have gvs : ∀ v, gv v ((y * (dg t * κ))⁻¹ * z) = (Y v * gv v (dg t * κ))⁻¹ * gv v z := fun v => by
    rw [map_mul, map_inv, map_mul, hy]
  refine ⟨y, (y * (dg t * κ))⁻¹ * z, uni_of_comp hb y (by rw [hy0]; exact uni_one) (fun v => by rw [hy]; exact H1 v), hy0,
    ⟨by rw [g0]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => by rw [gvs]; exact ⟨H3 v, H4 v⟩⟩, by rw [mul_inv_cancel_left]⟩

theorem main : ConverseTheoremPreliminaries.St_base → SymmetricFunctions.LocalIwasawaDecomposition₃ → ConverseTheoremPreliminaries.ExistsLocalLevelsAndUniformisers → ArchimedeanConverse.SupportInFinitelyManyUnipotentClasses := by
  intro B hiw hlv k _ _ m S c a₁ M ha hM
  obtain ⟨δ, ϖ, hL⟩ := hlv k
  obtain ⟨C, hC, hs⟩ := ha.cpt
  obtain ⟨s, -, hcov⟩ := hC.elim_nhds_subcover (fun o => {g : G k m | Near Set.univ (1 / 2) M (o⁻¹ * g)}) fun o _ => GeneralLinearForms.Proofs₂.OpenFinitePart.nb (B.cmp k m) M o
  choose T K p1 p2 p3 p4 using loc_o (m := m) B hiw ϖ (fun v => (hL v).2) S
  refine ⟨s.card, fun j => T (s.equivFin.symm j).val, fun j => K (s.equivFin.symm j).val, fun j i => p1 _ i, fun j => p2 _, fun z hz0 hz hNK => ?_⟩
  obtain ⟨y₀, x, hxC, hy₀, e⟩ := hs z hz
  obtain ⟨o, ho, hx⟩ := Set.mem_iUnion₂.1 (hcov hxC)
  obtain ⟨y, σ, q1, q2, q3, q4⟩ := core B S M hM (p1 o) (p2 o) (p3 o) (p4 o) hx hy₀ e hz0 hNK
  refine ⟨s.equivFin ⟨o, ho⟩, y, σ, q1, q2, q3, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact q4

end GeneralLinearForms.Proofs₂.WeightSupportFiniteClasses
