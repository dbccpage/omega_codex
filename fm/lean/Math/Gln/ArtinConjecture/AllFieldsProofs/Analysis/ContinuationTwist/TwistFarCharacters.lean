import Gln.ArtinConjecture.AllFieldsProofs.Analysis.ContinuationTwist.TwistContinuation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ContinuationTwist.RulesTwistFar
open _root_.ArtinAllFields _root_.ArtinAllFields.EF _root_.ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L Filter Topology
open ArtinSoluble.L.Loc (Curve Model Z2)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem isFar_mul {j : ℕ} {x : Vec.Pt K} (h : Vec.IsFar 𝔈 j x) (k : ℤ)
    (hc : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(Loc.algHom (K := K) (fun _ => k) u : ℂ_[p]) - 1‖ < 1) :
    Vec.IsFar 𝔈 j ⟨x.n, x.η, Loc.algHom (fun _ => k) * x.χ⟩ := by
  have ha := (Loc.isAlg_algHom (K := K) (fun _ => k)).1
  refine ⟨h.even, (ha.mul h.isAlg).1, fun u hu => ?_, fun u hu => ?_⟩
  · rw [ArtinSoluble.L.Multivectors.BalancedPairs.auxCharacterMap_mul_of_isAlg ha h.isAlg, ArtinSoluble.L.Multivectors.BalancedPairs.sm_algHom_eq_one, one_mul]; exact h.sm_eq u hu
  · have hu' := h.pro u hu
    have i : IsUltrametricDist ℂ_[p] := inferInstance
    simp only [ContinuousMonoidHom.mul_apply, Units.val_mul]
    have e : (Loc.algHom (K := K) (fun _ => k) u : ℂ_[p]) * (x.χ u : ℂ_[p]) - 1 =
        ((Loc.algHom (K := K) (fun _ => k) u : ℂ_[p]) - 1) * (x.χ u : ℂ_[p]) + ((x.χ u : ℂ_[p]) - 1) := by ring
    have n1 : ‖(x.χ u : ℂ_[p])‖ = 1 := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (x.χ u : ℂ_[p]) - 1) (y := 1) (by rw [norm_one]; exact hu'.ne)
      rw [sub_add_cancel, norm_one, max_eq_right hu'.le] at this; exact this
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hu')
    rw [norm_mul, n1, mul_one]; exact hc u hu

theorem tendsto_far (k : ℤ) (hc : ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(Loc.algHom (K := K) (fun _ => k) u : ℂ_[p]) - 1‖ < 1) :
    Tendsto (fun x : Vec.Pt K => (⟨x.n, x.η, Loc.algHom (fun _ => k) * x.χ⟩ : Vec.Pt K)) (Vec.far 𝔈 K) (Vec.far 𝔈 K) := by
  refine tendsto_iSup.2 fun j => Tendsto.mono_right ?_ (le_iSup _ j)
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (mem_inf_of_right fun x hx => isFar_mul hx k hc)⟩
  exact tendsto_comap_iff.2 (tendsto_comap.mono_left inf_le_left)

section
variable {G C : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] [IsUltrametricDist C] {E : Edge p G}

theorem tendsto_near {χ₀ : Chars G C} {ρ : ℝ} (hρ : ρ < 1) (h1 : ∀ g, ‖(χ₀ g : C) - 1‖ ≤ ρ)
    (hD : ∀ d ∈ E.D, E.ℓ d = 1 → χ₀ d = 1) : Tendsto (· * χ₀) (E.near C) (E.near C) := by
  refine tendsto_iInf.2 fun c => tendsto_principal.2 ?_
  have pp : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ, max ρ 0 ^ c' < (p : ℝ)⁻¹ := exists_pow_lt_of_lt_one pp (max_lt hρ one_pos)
  filter_upwards [mem_iInf_of_mem c (mem_principal_self _), mem_iInf_of_mem c' (mem_principal_self _)] with χ a b
  have big : ρ < ‖E.t χ‖ := by
    by_contra hle; rw [not_lt] at hle
    have := b.1
    have : ‖E.t χ‖ ^ c' ≤ max ρ 0 ^ c' := pow_le_pow_left₀ (norm_nonneg _) (hle.trans (le_max_left _ _)) c'
    linarith
  have n0 : ‖(χ₀ E.γ : C)‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (χ₀ E.γ : C) - 1) (y := 1)
      (by rw [norm_one]; exact ((h1 _).trans_lt hρ).ne)
    rw [sub_add_cancel, norm_one, max_eq_right ((h1 _).trans hρ.le)] at this; exact this
  have ht : ‖E.t (χ * χ₀)‖ = ‖E.t χ‖ := by
    have e : E.t (χ * χ₀) = E.t χ * (χ₀ E.γ : C) + ((χ₀ E.γ : C) - 1) := by
      simp only [Edge.t, ContinuousMonoidHom.mul_apply, Units.val_mul]; ring
    have m : ‖E.t χ * (χ₀ E.γ : C)‖ = ‖E.t χ‖ := by rw [norm_mul, n0, mul_one]
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [m]; exact ((h1 _).trans_lt big).ne'), m,
      max_eq_left ((h1 _).trans big.le)]
  refine ⟨by rw [ht]; exact a.1, fun d hd hl => ?_⟩
  rw [ht, ContinuousMonoidHom.mul_apply, hD d hd hl, mul_one]
  exact a.2 d hd hl
end

end ArtinAllFieldsProofs.ContinuationTwist.RulesTwistFar
