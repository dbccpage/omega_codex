import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.NearIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSectionLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.SectionParabolicEquivariance (shiftD blockDiag_one₃)
open GeneralLinearForms.Proofs₂.SectionWhittakerFactorisation (decomposition_element_eq_of_components archComponent_blockUnipotent localComponent_blockUnipotent)

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem core (hb : St_bas) (hc : St_cmp) (hl : AllIdeleLogNormProperties) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (hS : SecD S M b Φ Φ') (D : BigCellDecomposition₂ k i l) (oD : D.IsAdaptedToPlaces S)
    (hx : ∀ v ∈ S, ∀ p, ‖pv v (D.x p)‖ ≤ ‖pv v M.val‖) (y : G k (i + l)) (hy : Near Set.univ 0 (M ^ 2) y) :
    ∃ D' : BigCellDecomposition₂ k i l, D'.IsAdaptedToPlaces S ∧ D'.el = D.el * y ∧ D'.vl S M b Φ Φ' z = D.vl S M b Φ Φ' z ∧ ∀ v ∈ S, ∀ p, ‖pv v (D'.x p)‖ ≤ ‖pv v M.val‖ := by
  have B := hb k
  have y0 : glInfiniteComponent y = 1 := GeneralLinearForms.Proofs₂.NearIdentityTestVectors.infinite_component_eq_one_of_near_zero hy
  have L : ∀ v : Pl k, ∃ (u₁ : Blk (i + l) i → v.adicCompletion k) (α : GL (Fin i) (v.adicCompletion k)) (δ : GL (Fin l) (v.adicCompletion k)) (x' : Blk (i + l) l → v.adicCompletion k) (κ' : GL (Fin (i + l)) (v.adicCompletion k)),
      wb i l * uni (pv v ∘ D.x) * gv v D.κ * gv v y = uni u₁ * bl α δ * wb i l * uni x' * κ' ∧ α ∈ KO v i ∧ eb (α.val - 1) ‖pv v M.val‖ ∧ δ ∈ KO v l ∧ eb (δ.val - 1) ‖pv v M.val‖ ∧ κ' ∈ KO v (i + l) ∧
      (v ∈ S → κ' = 1 ∧ ∀ p, ‖x' p‖ ≤ ‖pv v M.val‖) ∧ (v ∉ S → x' = 0 ∧ u₁ = 0) := by
    intro v
    by_cases hv : v ∈ S
    · have ht : eb ((gv v y).val - 1) (‖pv v M.val‖ ^ 2) := fun a b => by
        have := (hy.2.2 v).2 a b
        rwa [Units.val_pow_eq_pow_val, map_pow, norm_pow] at this
      obtain ⟨u₁, α, δ, x', e, h1, h2, h3, h4, h5⟩ := loc B hc ‖pv v M.val‖ (norm_nonneg _) (hS.lt v hv) (pv v ∘ D.x) (fun p => hx v hv p) (gv v y) ht
      exact ⟨u₁, α, δ, x', 1, by rw [oD.2.2.1 v hv, mul_one, mul_one]; exact e, h1, h2, h3, h4, one_mem _, fun _ => ⟨rfl, h5⟩, fun h => absurd hv h⟩
    · have q : pv v ∘ D.x = 0 := funext fun p => oD.1 v hv p
      refine ⟨0, 1, 1, 0, gv v D.κ * gv v y, by rw [q, unipotentBlock_zero, unipotentBlock_zero, blockDiag_one₃]; simp [mul_assoc], one_mem _, fun a b => by simp, one_mem _, fun a b => by simp, mul_mem (oD.2.2.2 v) (hy.2.2 v).1,
        fun h => absurd h hv, fun _ => ⟨rfl, rfl⟩⟩
  choose u₁ α δ x' κ' he hα1 hα2 hδ1 hδ2 hκ hin hout using L
  have cof : ∀ᶠ v : Pl k in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  have exu : ∀ p, ∃ w : Ad k, pinf w = 0 ∧ ∀ v, pv v w = u₁ v p := fun p => B.ex 0 _ (by
    filter_upwards [cof] with v hv
    rw [(hout v hv).2]; simp)
  have exx : ∀ p, ∃ w : Ad k, pinf w = pinf (D.x p) ∧ ∀ v, pv v w = x' v p := fun p => B.ex _ _ (by
    filter_upwards [cof] with v hv
    rw [(hout v hv).1]; simp)
  choose uA uA0 uAv using exu
  choose xA xA0 xAv using exx
  obtain ⟨αA, αA0, αAv⟩ := (hc k i).ex 1 α (Eventually.of_forall hα1)
  obtain ⟨δA, δA0, δAv⟩ := (hc k l).ex 1 δ (Eventually.of_forall hδ1)
  obtain ⟨κA, κA0, κAv⟩ := (hc k (i + l)).ex 1 κ' (Eventually.of_forall hκ)
  have e1 : (⟨uA, αA, δA, xA, κA⟩ : BigCellDecomposition₂ k i l).el = wb i l * uni D.x * D.κ * y := by
    refine decomposition_element_eq_of_components hc _ _ ?_ fun v => ?_
    · have x1 : pinf ∘ uA = 0 := funext uA0
      have x2 : pinf ∘ xA = pinf ∘ D.x := funext xA0
      have x6 : glInfiniteComponent (wb i l : G k (i + l)) = wb i l := map_blockWeyl pinf
      show _ = uni (pinf ∘ uA) * bl (glInfiniteComponent αA) (glInfiniteComponent δA) * wb i l * uni (pinf ∘ xA) * glInfiniteComponent κA
      rw [x1, x2, αA0, δA0, κA0, unipotentBlock_zero, blockDiag_one₃, map_mul, map_mul, map_mul, archComponent_blockUnipotent, oD.2.1, y0, x6]; simp
    · have x1 : pv v ∘ uA = u₁ v := funext fun p => uAv p v
      have x2 : pv v ∘ xA = x' v := funext fun p => xAv p v
      have x6 : gv v (wb i l : G k (i + l)) = wb i l := map_blockWeyl (pv v)
      show _ = uni (pv v ∘ uA) * bl (gv v αA) (gv v δA) * wb i l * uni (pv v ∘ xA) * gv v κA
      rw [x1, x2, αAv, δAv, κAv, ← he v, map_mul, map_mul, map_mul, localComponent_blockUnipotent, x6]
  obtain ⟨u₂, e2⟩ := shiftD (⟨uA, αA, δA, xA, κA⟩ : BigCellDecomposition₂ k i l) D.u D.a D.d
  have nα : Near Set.univ 0 M αA := ⟨by rw [αA0]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => by rw [αAv]; exact ⟨hα1 v, hα2 v⟩⟩
  have nδ : Near Set.univ 0 M δA := ⟨by rw [δA0]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => by rw [δAv]; exact ⟨hδ1 v, hδ2 v⟩⟩
  have hx' : ∀ v ∈ S, ∀ p, ‖pv v (xA p)‖ ≤ ‖pv v M.val‖ := fun v hv p => by rw [xAv]; exact (hin v hv).2 p
  refine ⟨⟨u₂, D.a * αA, D.d * δA, xA, κA⟩, ⟨fun v hv p => by show pv v (xA p) = 0; rw [xAv, (hout v hv).1]; rfl, κA0, fun v hv => by show gv v κA = 1; rw [κAv]; exact (hin v hv).1, fun v => by show gv v κA ∈ _; rw [κAv]; exact hκ v⟩, ?_, ?_, hx'⟩
  · rw [← e2, e1]; unfold BigCellDecomposition₂.el; simp only [mul_assoc]
  · unfold BigCellDecomposition₂.vl rho
    simp only
    rw [logNormDet_mul₄ hl, logNormDet_mul₄ hl, logDet_eq_zero_of_integral_everywhere hb hl αA αA0 (fun v => by rw [αAv]; exact hα1 v), logDet_eq_zero_of_integral_everywhere hb hl δA δA0 (fun v => by rw [δAv]; exact hδ1 v), hS.lev.1 _ _ nα, hS.lev.2 _ _ nδ, if_pos hx', if_pos hx,
      show (fun p => pinf (xA p)) = fun p => pinf (D.x p) from funext xA0, add_zero, add_zero]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → BigCellFactorsUnique → BigCellSectionWellDefined → BigCellSectionLevel := by
  intro hb hc hl _ _ hF k _ _ i l S M b Φ Φ' z hS y g hy
  have good : ∀ g : G k (i + l), sec S M b Φ Φ' z g ≠ 0 → ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g ∧ ∀ v ∈ S, ∀ p, ‖pv v (D.x p)‖ ≤ ‖pv v M.val‖ := by
    intro g hne
    have hD : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g := by
      by_contra hcn
      exact hne (by unfold sec; rw [dif_neg hcn])
    obtain ⟨D, oD, rfl⟩ := hD
    refine ⟨D, oD, rfl, ?_⟩
    by_contra hcn
    apply hne
    rw [hF k i l S M b Φ Φ' z hS D oD]
    unfold BigCellDecomposition₂.vl rho
    rw [if_neg hcn]; simp
  have step : ∀ (g y : G k (i + l)), Near Set.univ 0 (M ^ 2) y → (∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g ∧ ∀ v ∈ S, ∀ p, ‖pv v (D.x p)‖ ≤ ‖pv v M.val‖) →
      sec S M b Φ Φ' z (g * y) = sec S M b Φ Φ' z g ∧ ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g * y ∧ ∀ v ∈ S, ∀ p, ‖pv v (D.x p)‖ ≤ ‖pv v M.val‖ := by
    rintro g y hy ⟨D, oD, rfl, hx⟩
    obtain ⟨D', o', e', v', x'⟩ := core hb hc hl S M b Φ Φ' z hS D oD hx y hy
    exact ⟨by rw [← e', hF k i l S M b Φ Φ' z hS D' o', hF k i l S M b Φ Φ' z hS D oD, v'], D', o', e', x'⟩
  by_cases hg : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g ∧ ∀ v ∈ S, ∀ p, ‖pv v (D.x p)‖ ≤ ‖pv v M.val‖
  · exact (step g y hy hg).1
  · have z1 : sec S M b Φ Φ' z g = 0 := by
      by_contra hne; exact hg (good g hne)
    have z2 : sec S M b Φ Φ' z (g * y) = 0 := by
      by_contra hne
      have := (step (g * y) y⁻¹ (GeneralLinearForms.Proofs₂.NearIdentityTestVectors.near_inv (hc k _) hy) (good _ hne)).2
      rw [mul_inv_cancel_right] at this
      exact hg this
    rw [z1, z2]

end GeneralLinearForms.Proofs₂.EisensteinSectionLevel
