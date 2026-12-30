import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {g : ℕ} (G : GaussField₂ p g)
end

section
variable {X : Ctx p} {M : Mod X} (z : Pt M)
theorem et_add (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp [Pt.β, et_form_add, mul_add, Finset.sum_add_distrib]
theorem et_sub (a b : M.B) : z.β (a - b) = z.β a - z.β b := by
  simp [Pt.β, et_form_sub, mul_sub, Finset.sum_sub_distrib]
theorem et_zero : z.β 0 = 0 := by simpa using et_sub z 0 0
theorem et_neg (a : M.B) : z.β (-a) = -z.β a := by simpa [et_zero] using et_sub z 0 a
theorem et_β_fix (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a :=
  σ.2.2 _ (Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (et_θ_mem z.G j) (gaussField_constant_mem_subfield z.G _))
theorem et_refl (x : z.G.CC) : Eqv z.β x x := ⟨0, by simp [et_zero]⟩
theorem et_symm {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by simp [et_neg]⟩
theorem et_trans {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) : Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [et_add, add_assoc]⟩
theorem et_map (σ : z.G.De) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β (σ.1 x) (σ.1 y) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [map_add, et_β_fix]⟩
def et_St (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  one_mem' := et_refl z x
  mul_mem' := fun {σ τ} hσ hτ => et_trans z hσ (et_map z σ hτ)
  inv_mem' := fun {σ} hσ => by
    have h := et_symm z (et_map z σ⁻¹ hσ)
    have e : (σ⁻¹ : z.G.De).1 (σ.1 x) = x := σ.1.symm_apply_apply x
    rwa [e] at h
theorem et_P {x : z.G.CC} {σ : z.G.De} (h : σ ∈ et_St z x) : z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩
theorem et_P_mul (hi : Function.Injective z.β) {x : z.G.CC} {σ τ : z.G.De} (h : σ ∈ et_St z x)
    (h' : τ ∈ et_St z x) : z.P x (σ * τ) = z.P x σ + z.P x τ := by
  apply hi
  rw [et_add, et_P z (mul_mem h h'), et_P z h, ← et_β_fix z σ (z.P x τ), et_P z h', map_sub]
  show σ.1 (τ.1 x) - x = _
  ring
theorem et_inj {c : ℝ} (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖z.β a‖) : Function.Injective z.β := by
  intro a b hab
  have := h (a - b)
  rw [et_sub, hab, sub_self, norm_zero] at this
  have h2 : ‖a - b‖ ≤ 0 := by
    by_contra hh
    exact absurd this (not_le.mpr (mul_pos hc (not_le.mp hh)))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
end
end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'}

theorem et_diff (s : Step z z') {μ : ℝ} (hμ : 0 ≤ μ) (hc : ∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ)
    (a : M'.B) : ‖z'.β a - s.φ (z.β (s.π a))‖ ≤ μ := by
  classical
  have h1 : s.φ (z.β (s.π a)) = ∑ l ∈ Finset.univ.map s.ι, z'.G.θ l * z'.G.io (form (z'.c l) a) := by
    rw [Finset.sum_map, Pt.β, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, s.φ_θ, s.mapCompEmbedding, s.hc]
  rw [h1, Pt.β, ← Finset.sum_add_sum_compl (Finset.univ.map s.ι), add_sub_cancel_left]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hμ fun l hl => ?_
  rw [norm_mul, et_θ_norm, one_mul, z'.G.io_norm]
  exact et_form_le _ _ hμ (hc l (by simpa using hl))

theorem et_ev (hC : ClassesOfPoint p) {x : z.G.CC} (hx : z.Cl x) :
    ∃ x0, isAlgebraicOverSubfield z.G.FF x0 ∧ ∀ σ : z.G.De, σ.1 x0 = x0 → σ ∈ et_St z x := by
  obtain ⟨-, -, -, -, L, x0, F, hL, -, h, -⟩ := (hC X M z).2.2.2.2.2.2.2.2 x hx
  exact ⟨x0, ⟨F, hL.1.ne_zero, fun n => (hL.2.1 n).1, hL.2.2.1⟩, fun σ hσ => (h σ).mp (et_fix z.G hL σ hσ)⟩

theorem et_ev' (hC : ClassesOfPoint p) {x : z.G.CC} (hx : z.Cl x) : z.G.HoldsOnOpenGaussSubgroup (· ∈ et_St z x) := by
  obtain ⟨x0, h1, h2⟩ := et_ev hC hx
  exact ⟨{x0}, fun s hs => Finset.mem_singleton.mp hs ▸ h1, fun σ hσ => h2 σ (hσ _ (Finset.mem_singleton_self _))⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Eta
end
