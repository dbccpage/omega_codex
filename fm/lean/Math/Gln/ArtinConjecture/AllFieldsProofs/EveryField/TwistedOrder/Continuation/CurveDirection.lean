import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.TaylorUniformLimit
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist.ContAux
open ArtinSoluble ArtinSoluble.L Filter Topology ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinAllFields.EF.An (HolOn)

section Ball
variable {p : ℕ} [Fact p.Prime] {G C Y : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedField C]
  [IsUltrametricDist C] [TopologicalSpace Y]

theorem norm_eq_one_of_near {a : C} (h : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a - 1) (y := 1) (by rw [norm_one]; exact h.ne)
  rw [sub_add_cancel, norm_one, max_eq_right h.le] at e
  exact e

include p in
theorem eventually_ball {ψ : Y → Chars G C} {y₀ : Y} (hψ : ∀ g, ContinuousAt (fun y => (ψ y g : C)) y₀) (h1 : ψ y₀ = 1)
    {ε : ℝ} (e0 : 0 < ε) (e1 : ε < 1) : ∀ᶠ y in 𝓝 y₀, ψ y ∈ Chars.ball C Set.univ ε := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (p := p) (G := G)
  have ev : ∀ᶠ y in 𝓝 y₀, ∀ g ∈ s, ‖(ψ y g : C) - 1‖ ≤ ε := by
    refine (Filter.eventually_all_finset s).2 fun g _ => ?_
    have tt : Tendsto (fun y => ‖(ψ y g : C) - 1‖) (𝓝 y₀) (𝓝 0) := by
      have ca : Tendsto (fun y => ‖(ψ y g : C) - 1‖) (𝓝 y₀) (𝓝 ‖(ψ y₀ g : C) - 1‖) := ((hψ g).sub continuousAt_const).norm
      rw [h1] at ca
      simpa using ca
    exact (tt.eventually_lt_const e0).mono fun y h => h.le
  filter_upwards [ev] with y hy
  let H : Subgroup G :=
    { carrier := {g | ‖(ψ y g : C) - 1‖ ≤ ε}
      one_mem' := by simp [e0.le]
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul] at ha hb ⊢
        have na : ‖(ψ y a : C)‖ = 1 := norm_eq_one_of_near (ha.trans_lt e1)
        calc ‖(ψ y a : C) * ψ y b - 1‖ = ‖(ψ y a : C) * (ψ y b - 1) + ((ψ y a : C) - 1)‖ := by ring_nf
          _ ≤ max ‖(ψ y a : C) * (ψ y b - 1)‖ ‖(ψ y a : C) - 1‖ := IsUltrametricDist.norm_add_le_max _ _
          _ ≤ ε := max_le (by rw [norm_mul, na, one_mul]; exact hb) ha
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_inv, Units.val_inv_eq_inv_val] at ha ⊢
        have na : ‖(ψ y a : C)‖ = 1 := norm_eq_one_of_near (ha.trans_lt e1)
        have ne : (ψ y a : C) ≠ 0 := (ψ y a).ne_zero
        rw [show (ψ y a : C)⁻¹ - 1 = -((ψ y a : C) - 1) / ψ y a by field_simp; ring, norm_div, norm_neg, na, div_one]
        exact ha }
  have hc : IsClosed (H : Set G) :=
    isClosed_le ((Units.continuous_val.comp (map_continuous (ψ y))).sub continuous_const).norm continuous_const
  have le : Subgroup.closure (s : Set G) ≤ H := (Subgroup.closure_le H).2 fun g hg => hy g hg
  have sub : closure (Subgroup.closure (s : Set G) : Set G) ⊆ H := hc.closure_subset_iff.2 le
  exact fun g _ => sub (hs.closure_eq ▸ Set.mem_univ g)
end Ball

section Torus
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ}

def dlog (γ : Path 𝒯 t C m) : 𝒯.G → C := fun g => algebraMap ℂ_[p] C (P.padicLogarithm (γ.κ g).1)

theorem pt_eq (γ : Path 𝒯 t C m) (x : C) : γ.pt x = γ.χ * An.expChar (x • dlog γ) := rfl

theorem dlog_cont (γ : Path 𝒯 t C m) : Continuous (dlog γ) := by
  have h (g : 𝒯.G) : ContinuousAt (fun g => P.padicLogarithm ((γ.κ g : ℂ_[p]))) g := by
    have e := HasLog.continuousAt_algebraLog (HasLog.of_compact p γ.κ g)
    rw [algebraLog_eq_padicLog] at e
    exact ContinuousAt.comp (g := P.padicLogarithm) (f := fun g => (γ.κ g : ℂ_[p])) e (Units.continuous_val.comp (map_continuous γ.κ)).continuousAt
  exact (continuous_algebraMap ℂ_[p] C).comp (continuous_iff_continuousAt.2 h)

theorem dlog_mul (γ : Path 𝒯 t C m) (a b : 𝒯.G) : dlog γ (a * b) = dlog γ a + dlog γ b := by
  have e := HasLog.algebraLog_mul (HasLog.of_compact p γ.κ a) (HasLog.of_compact p γ.κ b)
  rw [algebraLog_eq_padicLog] at e
  show algebraMap ℂ_[p] C (P.padicLogarithm ((γ.κ (a * b) : ℂ_[p]))) =
    algebraMap ℂ_[p] C (P.padicLogarithm (γ.κ a : ℂ_[p])) + algebraMap ℂ_[p] C (P.padicLogarithm (γ.κ b : ℂ_[p]))
  rw [map_mul γ.κ, Units.val_mul, e, RingHom.map_add]

theorem pt_comp {G₂ : Type} [CommGroup G₂] [TopologicalSpace G₂] [IsFiniteZpModule p G₂] (γ : Path 𝒯 t C m) (φ : G₂ →ₜ* 𝒯.G) {x : C}
    (hx : ∀ g, ‖x * dlog γ g‖ < (p : ℝ)⁻¹) :
    (γ.pt x).comp φ = γ.χ.comp φ * An.expChar (x • (dlog γ ∘ φ)) := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  refine ContinuousMonoidHom.ext fun g => Units.ext ?_
  have h1 := (An.Runge.exp_spec (dlog_cont γ) (dlog_mul γ) hx (φ g)).2.2
  have h2 := (An.Runge.exp_spec ((dlog_cont γ).comp (map_continuous φ)) (fun a b => by simp [dlog_mul]) (x := x)
    (fun g => hx (φ g)) g).2.2
  rw [pt_eq]
  change ((γ.χ (φ g) * An.expChar (x • dlog γ) (φ g) : Cˣ) : C) = ((γ.χ (φ g) * An.expChar (x • (dlog γ ∘ φ)) g : Cˣ) : C)
  rw [Units.val_mul, Units.val_mul, h1, h2, Function.comp_apply]

theorem comp_mem_hyp {𝒯₂ : An.Torus K} {φ : 𝒯₂.G →ₜ* 𝒯.G} (site : ∀ z, φ (𝒯₂.S.π z) = 𝒯.an.S.π z) {χ : Chars 𝒯.G C}
    (h : χ ∈ 𝒯.hyp t C m) : χ.comp φ ∈ An.hyp C 𝒯₂.S.π (cmType K t) m := by
  have e : (χ.comp φ).comp 𝒯₂.S.π = χ.comp 𝒯.S.π := by
    refine ContinuousMonoidHom.ext fun z => ?_
    change χ (φ (𝒯₂.S.π z)) = χ (𝒯.S.π z)
    rw [site, show 𝒯.an.S.π = 𝒯.S.π from 𝒯.π₀]
  intro σ hσ
  rw [e]
  exact h σ hσ
end Torus

end ArtinAllFieldsProofs.RetractionTameTwist.ContAux
