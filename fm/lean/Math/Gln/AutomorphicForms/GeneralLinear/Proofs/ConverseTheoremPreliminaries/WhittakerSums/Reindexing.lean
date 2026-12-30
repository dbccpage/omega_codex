import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

section pure
theorem cont_of {H ι : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (a : ι → H → ℂ)
    (ha : ∀ i, Continuous (a i)) (Ω : Set H) (hΩ : Ω ∈ 𝓝 (1 : H)) (S : Set H) (hS : Dense S)
    (hsum : ∀ g ∈ S, ∑' i, (⨆ o ∈ Ω, ‖a i (g * o)‖ₑ) ≠ ⊤) : Continuous fun h => ∑' i, a i h := by
  rw [continuous_iff_continuousAt]
  intro h₀
  have hV : IsOpen (interior Ω) := isOpen_interior
  have h1 : (1 : H) ∈ interior Ω := mem_interior_iff_mem_nhds.2 hΩ
  have hU : IsOpen {g : H | g⁻¹ * h₀ ∈ interior Ω} := hV.preimage (by fun_prop)
  obtain ⟨g, hgU, hgS⟩ := hS.inter_open_nonempty _ hU ⟨h₀, by simpa using h1⟩
  have hW : IsOpen {h : H | g⁻¹ * h ∈ interior Ω} := hV.preimage (by fun_prop)
  have hs := hsum g hgS
  have hc : ContinuousOn (fun h => ∑' i, a i h) {h : H | g⁻¹ * h ∈ interior Ω} := by
    refine continuousOn_tsum (u := fun i => (⨆ o ∈ Ω, ‖a i (g * o)‖ₑ).toReal) (fun i => (ha i).continuousOn)
      (ENNReal.summable_toReal hs) ?_
    intro i h hh
    have hle : ‖a i h‖ₑ ≤ ⨆ o ∈ Ω, ‖a i (g * o)‖ₑ := by
      refine le_trans ?_ (le_iSup₂ (f := fun o (_ : o ∈ Ω) => ‖a i (g * o)‖ₑ) (g⁻¹ * h) (interior_subset hh))
      simp
    have := ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hs i) hle
    simpa using this
  exact hc.continuousAt (hW.mem_nhds hgU)
end pure

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def IsRationalUnipotentInvariant {α : Type} (F : G k m → α) : Prop :=
  ∀ ν ∈ Subgroup.closure {y : GL (Fin m) k | Uni y}, ∀ g, F (rat ν * g) = F g

theorem rationalUnipotentInvariant_of_forall {α : Type} (F : G k m → α) (h : ∀ y : GL (Fin m) k, Uni y → ∀ g, F (rat y * g) = F g) : IsRationalUnipotentInvariant F := by
  intro ν hν
  induction hν using Subgroup.closure_induction with
  | mem y hy => exact h y hy
  | one => intro g; simp
  | mul a b _ _ ha hb => intro g; rw [map_mul, mul_assoc, ha, hb]
  | inv a _ ha =>
    intro g
    have := ha (rat a⁻¹ * g)
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at this
    exact this.symm

def sh (δ : GL (Fin m) k) : RationalUnipotentCosets k m ≃ RationalUnipotentCosets k m where
  toFun := Quotient.map' (· * δ) (by
    intro a b h; rw [QuotientGroup.rightRel_apply] at *; simpa [mul_assoc] using h)
  invFun := Quotient.map' (· * δ⁻¹) (by
    intro a b h; rw [QuotientGroup.rightRel_apply] at *; simpa [mul_assoc] using h)
  left_inv := by intro x; induction x using Quotient.inductionOn'; simp [Quotient.map'_mk'']
  right_inv := by intro x; induction x using Quotient.inductionOn'; simp [Quotient.map'_mk'']

theorem reidx {α : Type} [AddCommMonoid α] [TopologicalSpace α] (F : G k m → α) (hF : IsRationalUnipotentInvariant F)
    (δ : GL (Fin m) k) (g : G k m) :
    ∑' γ : RationalUnipotentCosets k m, F (rat γ.out * (rat δ * g)) = ∑' γ : RationalUnipotentCosets k m, F (rat γ.out * g) := by
  rw [← (sh δ).tsum_eq (fun γ => F (rat γ.out * g))]
  refine tsum_congr fun γ => ?_
  have h1 : (Quotient.mk'' (γ.out * δ) : RationalUnipotentCosets k m) = Quotient.mk'' (sh δ γ).out := by
    rw [Quotient.out_eq']
    conv_rhs => rw [← Quotient.out_eq' γ]
    rfl
  have h2 := Quotient.eq''.1 h1
  rw [QuotientGroup.rightRel_apply] at h2
  have := hF _ h2 (rat (γ.out * δ) * g)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel_right] at this
  rw [← mul_assoc, ← map_mul]
  exact this.symm

end GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing
