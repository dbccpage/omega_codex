import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.TorsionPointFibre
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.FlatConnection.MaximalIndependentFamily

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.TransportRankOne
  AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.SenEquivariantTransport AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem torsionPoint_fibre_mod_weight_one_atEveryPrime (hp : 2 ≤ p) {h R n : ℕ} {act : OpenInertiaAction p h} {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)}
    {ζ : Fin h → ℂ_[p]} {Tz : Matrix (Fin R) (Fin R) ℂ_[p]} {dd y0 : Fin R → ℂ_[p]} {H0 : Subgroup (padicInertiaSubgroup p)}
    {π : (Fin R → ℂ_[p]) →ₗ[ℂ_[p]] (Fin n → ℂ_[p])} {w : Fin n → ℕ} {dl : Fin n → ℂ_[p]}
    {m q : ℕ} (E : Matrix (Fin R) (Fin m) ℂ_[p]) (W : Matrix (Fin R) (Fin q) ℂ_[p])
    (hc : TorsionPointFibre.IsFibreCoordinates p act U ζ Tz dd (LinearMap.range W.mulVecLin) H0 π w dl y0)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hle : H ≤ H0)
    (La : Matrix (Fin m) (Fin R) ℂ_[p]) (g : ℂ_[p]) (hg : g ≠ 0) (cc : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) ℂ_[p])
    (h1 : La * E = g • (1 : Matrix (Fin m) (Fin m) ℂ_[p])) (h2 : La * W = 0) (hTW : Tz * W = W)
    (hd : ∀ y, E.mulVec y ⬝ᵥ dd = 0) (hTE : ∀ y, ∃ z, Tz.mulVec (E.mulVec y) = W.mulVec z)
    (hE : ∀ σ ∈ H, ∀ y, ∃ z, fib p U ζ σ (E.mulVec y) = E.mulVec ((cc σ).mulVec fun j => σ • y j) + W.mulVec z) :
    (∀ b : Matrix (Fin R) (Fin m) ℂ_[p], (∀ σ ∈ H, ∀ y, ∃ z z', chi p (σ : padicAbsGaloisGroup p) • fib p U ζ σ (b.mulVec y) -
      b.mulVec ((cc σ).mulVec fun j => σ • y j) = E.mulVec z + W.mulVec z') →
      ∀ y, ∃ z z', b.mulVec y = E.mulVec z + W.mulVec z') ∧
    ∀ Ω : Matrix (Fin m) (Fin m) ℂ_[p],
      (∀ σ ∈ H, chi p (σ : padicAbsGaloisGroup p) ^ 2 • (cc σ * Ω.map fun a => σ • a) = Ω * cc σ) → Ω = 0 := by
  obtain ⟨-, -, -, -, hk, hw, hdl, -, -, -, hfd, hf, hT⟩ := hc
  have hW0 : ∀ z, π (W.mulVec z) = 0 := fun z => (hk _).2 ⟨z, rfl⟩
  have hWd : ∀ z, W.mulVec z ⬝ᵥ dd = 0 := fun z => by rw [hdl, hW0, zero_dotProduct]
  replace hT := hT (by
    rintro _ ⟨z, rfl⟩
    exact ⟨z, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hTW]⟩)
  have hf0 : ∀ σ ∈ H, ∀ x, x ⬝ᵥ dd = 0 → π (fib p U ζ σ x) = fun l => chi p (σ : padicAbsGaloisGroup p) ^ w l * σ • π x l :=
    fun σ hσ x hx => by rw [hf σ (hle hσ), hx, inertia_smul_zero₄, mul_zero, zero_smul, add_zero]
  let G := π ∘ₗ E.mulVecLin
  have hG' : ∀ y, G y = π (E.mulVec y) := fun _ => rfl
  have hG : Function.Injective G := (injective_iff_map_eq_zero _).2 fun y hy => by
    obtain ⟨z, hz⟩ := (hk _).1 hy
    have h3 := congrArg La.mulVec (show W.mulVec z = E.mulVec y from hz)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, h2, Matrix.zero_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h3
    exact (smul_eq_zero.1 h3.symm).resolve_left hg
  have hG0 : ∀ y l, w l ≠ 0 → G y l = 0 := fun y l hl => by
    obtain ⟨z, hz⟩ := hTE y
    have h3 := hT (E.mulVec y)
    rw [hz, hW0, hd, zero_smul, add_zero] at h3
    exact (mul_eq_zero.1 (congrFun h3 l).symm).resolve_left (Nat.cast_ne_zero.2 hl)
  have hGs : ∀ σ ∈ H, ∀ y, G ((cc σ).mulVec fun j => σ • y j) = fun l => σ • G y l := fun σ hσ y => by
    obtain ⟨z, hz⟩ := hE σ hσ y
    have h3 := hf0 σ hσ _ (hd y)
    rw [hz, map_add, hW0, add_zero] at h3
    rw [hG', h3]
    funext l
    by_cases hl : w l = 0
    · rw [hl, pow_zero, one_mul, hG']
    · rw [← hG', hG0 y l hl, inertia_smul_zero₄, mul_zero]
  have hst : ∀ σ ∈ H, ∀ f ∈ LinearMap.range G, (fun y => σ • f y) ∈ LinearMap.range G := by
    rintro σ hσ _ ⟨y, rfl⟩
    exact ⟨_, hGs σ hσ y⟩
  have hsp : ∀ S : Submodule ℂ_[p] (Fin m → ℂ_[p]),
      (∀ x, (∀ σ ∈ H, (cc σ).mulVec (fun j => σ • x j) = x) → x ∈ S) → ∀ y, y ∈ S := fun S hS y => by
    have h3 : Submodule.span ℂ_[p] {f | f ∈ LinearMap.range G ∧ ∀ σ ∈ H, ∀ y, σ • f y = f y} ≤ S.map G := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨x, rfl⟩, hfix⟩
      exact ⟨x, hS x fun σ hσ => hG ((hGs σ hσ x).trans (funext (hfix σ hσ))), rfl⟩
    obtain ⟨x, hx, e⟩ := h3 (le_span_fixed_vectors_of_stable₂ p H _ hst ⟨y, rfl⟩)
    exact hG e ▸ hx
  refine ⟨fun b hb y => ?_, fun Ω hΩ => Matrix.mulVec_injective (funext fun y => ?_)⟩
  · refine (fun ⟨⟨z, z'⟩, hz⟩ => ⟨z, z', hz.symm⟩) (hsp
      ((LinearMap.range (E.mulVecLin.coprod W.mulVecLin)).comap b.mulVecLin) (fun x hx => ?_) y)
    have h3 : ∀ σ ∈ H, ∃ z z', chi p (σ : padicAbsGaloisGroup p) • fib p U ζ σ (b.mulVec x) - b.mulVec x =
        E.mulVec z + W.mulVec z' := fun σ hσ => by
      have := hb σ hσ x
      rwa [hx σ hσ] at this
    show b.mulVec x ∈ LinearMap.range (E.mulVecLin.coprod W.mulVecLin)
    generalize b.mulVec x = v at h3
    have h4 : v ⬝ᵥ dd = 0 := tate_eq_zero_of_weight_ne_zero_atEveryPrime p hp hH (k := (1 : ℕ)) (by simp) fun σ hσ => by
      obtain ⟨z, z', hz⟩ := h3 σ hσ
      have := congrArg (· ⬝ᵥ dd) hz
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, hd, hWd, add_zero, hfd σ (hle hσ),
        sub_eq_zero] at this
      rw [← chi_pow_eq_cyclotomicCharPow, pow_one]
      exact this
    have h5 : ∀ σ ∈ H, ∃ z, ∀ l, chi p (σ : padicAbsGaloisGroup p) * (chi p (σ : padicAbsGaloisGroup p) ^ w l * σ • π v l) - π v l =
        G z l := fun σ hσ => by
      obtain ⟨z, z', hz⟩ := h3 σ hσ
      have := congrArg π hz
      rw [map_sub, map_smul, hf0 σ hσ v h4, map_add, hW0, add_zero] at this
      exact ⟨z, congrFun this⟩
    have h6 : ∀ l, w l ≠ 0 → π v l = 0 := fun l hl =>
      tate_eq_zero_of_weight_ne_zero_atEveryPrime p hp hH (k := (w l + 1 : ℕ)) (by omega) fun σ hσ => by
        obtain ⟨z, hz⟩ := h5 σ hσ
        have := hz l
        rw [hG0 z l hl, sub_eq_zero] at this
        rw [← chi_pow_eq_cyclotomicCharPow, pow_succ', mul_assoc, this]
    obtain ⟨z, hz⟩ := mem_of_chi_pow_smul_sub_mem₂_atEveryPrime hp hH _ hst one_ne_zero (π v) fun σ hσ => by
      obtain ⟨z, hz⟩ := h5 σ hσ
      refine ⟨z, funext fun l => (hz l).symm.trans ?_⟩
      by_cases hl : w l = 0
      · simp [hl]
      · simp [h6 l hl, inertia_smul_zero₄]
    obtain ⟨z', hz'⟩ := (hk (v - E.mulVec z)).1 (by rw [map_sub, ← hG', hz, sub_self])
    exact ⟨(z, z'), (congrArg (E.mulVec z + ·) hz').trans (add_sub_cancel _ _)⟩
  · rw [Matrix.zero_mulVec]
    refine hsp (LinearMap.ker Ω.mulVecLin) (fun x hx => hG ?_) y
    rw [map_zero]
    funext l
    refine tate_eq_zero_of_weight_ne_zero_atEveryPrime p hp hH (k := (2 : ℕ)) (by simp) fun σ hσ => ?_
    have h3 := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ_[p] => G (M.mulVec fun j => σ • x j) l) (hΩ σ hσ)
    simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hx σ hσ, ← inertia_smul_mulVec₃, map_smul, hGs σ hσ] at h3
    rw [← chi_pow_eq_cyclotomicCharPow]
    exact h3

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.Fl
