import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.Continuation.CurveDirection
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical PowerSeries
namespace ArtinAllFieldsProofs.RetractionTameTwist.ContAux
open ArtinSoluble ArtinSoluble.L Filter Topology ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinAllFields.EF.An (HolOn)

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Companions₂.Torus K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ}

theorem jet_coeff_cont {Y : Type} [TopologicalSpace Y] {𝒯₂ : An.Torus K} {q : Y → (𝒯₂.G →ₜ* 𝒯.G)}
    (hq : ∀ g, Continuous fun y => q y g) (site : ∀ y z, q y (𝒯₂.S.π z) = 𝒯.an.S.π z) (γ : Path 𝒯 t C m)
    {f : Chars 𝒯₂.G C → C} (hol : HolOn (An.hyp C 𝒯₂.S.π (cmType K t) m) f) (n : ℕ) :
    Continuous fun y => (γ.jet fun χ => f (χ.comp (q y))).coeff n := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  have dc := dlog_cont γ
  have dm := dlog_mul γ
  set χ₀ := γ.χ.comp (q y₀) with hχ₀
  set U : Set (Chars 𝒯₂.G C) := {ψ | χ₀ * ψ.comp (ContinuousMonoidHom.id _) ∈ An.hyp C 𝒯₂.S.π (cmType K t) m} ∩
    Chars.ball C Set.univ (1 / 2) with hU
  have af : Chars.Affinoid U := (Chars.affinoid_ball (p := p) one_half_lt_one).mono Set.inter_subset_right
  obtain ⟨F, M, u, bd⟩ := An.Runge.exists_seq ((hol.affine χ₀ (.id _)) U Set.inter_subset_left af) af
  obtain ⟨j, H⟩ := An.Runge.exists_disc p (γ.pt_mem.and (An.Runge.ev_small (p := p) dc (Pow.inv_p_pos p)))
  have t0 := pow_ne_zero j (An.Runge.p_ne p C)
  generalize (p : C) ^ j = τ at H t0
  have p2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ two_pos (by exact_mod_cast (Fact.out : p.Prime).two_le)
  have cρ (g : 𝒯₂.G) : Continuous fun y => ((γ.χ.comp (q y) / χ₀) g : C) := by
    change Continuous fun y => ((γ.χ (q y g) / χ₀ g : Cˣ) : C)
    simp only [Units.val_div_eq_div_val]
    exact ((Units.continuous_val.comp (map_continuous γ.χ)).comp (hq g)).div_const _
  have hN : {y | γ.χ.comp (q y) / χ₀ ∈ Chars.ball C Set.univ (1 / 2)} ∈ 𝓝 y₀ :=
    eventually_ball (p := p) (fun g => (cρ g).continuousAt) (div_self' _) one_half_pos one_half_lt_one
  set N := {y | γ.χ.comp (q y) / χ₀ ∈ Chars.ball C Set.univ (1 / 2)} with hNdef
  have dcy (y : Y) : Continuous (dlog γ ∘ q y) := dc.comp (map_continuous (q y))
  have dmy (y : Y) (a b : 𝒯₂.G) : (dlog γ ∘ q y) (a * b) = (dlog γ ∘ q y) a + (dlog γ ∘ q y) b := by
    simp only [Function.comp_apply, map_mul, dm]
  have sm (y : Y) (s : C) (hs : ‖s‖ ≤ 1) (g : 𝒯₂.G) : ‖(s * τ) * (dlog γ ∘ q y) g‖ < (p : ℝ)⁻¹ := (H s hs).2 (q y g)
  have key (y : Y) (s : C) (hs : ‖s‖ ≤ 1) :
      χ₀ * (γ.χ.comp (q y) / χ₀ * An.expChar ((s * τ) • (dlog γ ∘ q y))).comp (ContinuousMonoidHom.id _) =
        (γ.pt (s * τ)).comp (q y) := by
    rw [pt_comp γ (q y) (H s hs).2]
    refine ContinuousMonoidHom.ext fun g => ?_
    change χ₀ g * ((γ.χ (q y g) / χ₀ g) * An.expChar ((s * τ) • (dlog γ ∘ q y)) g) =
      γ.χ (q y g) * An.expChar ((s * τ) • (dlog γ ∘ q y)) g
    rw [← mul_assoc, mul_div_cancel]
  have mem : ∀ y ∈ N, ∀ s : C, ‖s‖ ≤ 1 → γ.χ.comp (q y) / χ₀ * An.expChar ((s * τ) • (dlog γ ∘ q y)) ∈ U :=
    fun y hy s hs => ⟨by
      change _ ∈ An.hyp C 𝒯₂.S.π (cmType K t) m
      rw [key y s hs]
      exact comp_mem_hyp (site y) (H s hs).1,
      Chars.mul_mem_ball one_half_lt_one hy fun g _ =>
        ((An.Runge.exp_spec (dcy y) (dmy y) (sm y s hs) g).1 ▸ (sm y s hs g).le.trans p2)⟩
  have hs : ∀ y ∈ N, ∀ s : C, ‖s‖ ≤ 1 → HasSum (fun n => s ^ n •
      (An.Runge.fn (γ.χ.comp (q y) / χ₀) * ((n.factorial : C)⁻¹ • (τ • (dlog γ ∘ q y)) ^ n)))
      (An.Runge.fn (γ.χ.comp (q y) / χ₀ * An.expChar ((s * τ) • (dlog γ ∘ q y)))) := fun y _ s hs => by
    have e := An.Runge.hasSum_exp (x := s) (t := τ) (d := dlog γ ∘ q y)
      (φ := An.Runge.fn (An.expChar ((s * τ) • (dlog γ ∘ q y)))) fun g =>
        ⟨(An.Runge.exp_spec (dcy y) (dmy y) (sm y s hs) g).1 ▸ sm y s hs g, (An.Runge.exp_spec (dcy y) (dmy y) (sm y s hs) g).2.1⟩
    rw [map_mul]
    simpa only [mul_smul_comm] using e.mul_left (An.Runge.fn (γ.χ.comp (q y) / χ₀))
  obtain ⟨A, hA, hA'⟩ := series_unif p u bd mem hs
  have eq : ∀ y ∈ N, (γ.jet fun χ => f (χ.comp (q y))).coeff n = (τ ^ n)⁻¹ • A y n := fun y hy => by
    rw [Path.jet_eq γ (a := PowerSeries.mk fun n => (τ ^ n)⁻¹ • A y n) ?_, PowerSeries.coeff_mk]
    filter_upwards [((continuous_id.div_const τ).norm.tendsto 0).eventually_lt_const (u := 1) (by simp)] with x
      (lt : ‖x / τ‖ < 1)
    have h := hA' y hy (x / τ) lt
    rw [key y (x / τ) lt.le, div_mul_cancel₀ _ t0] at h
    simpa only [PowerSeries.coeff_mk, smul_smul, div_eq_mul_inv, mul_pow, inv_pow] using h
  have cont : ContinuousOn (A · n) N := by
    refine (hA n).continuousOn (Frequently.of_forall fun i => Continuous.continuousOn ?_)
    refine (F i).continuous.comp (continuous_pi fun g => ?_)
    simp only [Pi.mul_apply, Pi.smul_apply, Pi.pow_apply, An.Runge.fn_apply, Function.comp_apply, smul_eq_mul]
    exact (cρ g).mul (continuous_const.mul ((continuous_const.mul ((dc.comp (hq g)))).pow n))
  exact ((cont.continuousAt hN).const_smul ((τ ^ n)⁻¹)).congr (eventually_of_mem hN fun y hy => (eq y hy).symm)

end ArtinAllFieldsProofs.RetractionTameTwist.ContAux
