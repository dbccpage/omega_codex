import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.TraceGluing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.ClassicalVectors
noncomputable section
open Filter Topology PowerSeries NumberField IsDedekindDomain
open scoped Real ComplexConjugate
namespace ArtinSoluble.L.Op.EllipticFunctions
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] (𝔈 : Curve p) (s : Bool) {C : ℝ}

theorem exists_trace {μ : Pole p Unit → ℂ_[p]} (hμ : ∀ a, ‖μ a‖ ≤ C) :
    ∃ h, SeriesBoundedBy h (C / ‖𝔈.per s s‖) ∧ ∀ a r, M.pair μ (univariateClassicalVector 𝔈 s (ball 0 a) r 0) = jet 𝔈 s h r a := by
  obtain ⟨L, hL, rfl⟩ := Tr.exists_form hμ
  obtain ⟨h, hh, R⟩ := Tr.exists_res 𝔈 s hL 0
  exact ⟨h, hh, fun a r => by simp [Tr.pair_eq, R.jet hh.conv]⟩

theorem eq_zero_of_pair_univariateClassicalVector {μ : Pole p Unit → ℂ_[p]} (hμ : ∀ a, ‖μ a‖ ≤ C) (a : Q2 p) (n₀ r₀ : ℕ)
    (h : ∀ n ≥ n₀, ∀ r ≥ r₀, M.pair μ (univariateClassicalVector 𝔈 s (ball n a) r 0) = 0) : μ = 0 := by
  obtain ⟨L, -, rfl⟩ := Tr.exists_form hμ
  simp only [Tr.pair_eq] at h
  exact funext fun _ => Tr.total a n₀ r₀ h _

theorem eq_zero_of_cls {J : Type} [Fintype J] [DecidableEq J] {μ : Pole p J → ℂ_[p]} (hμ : ∀ a, ‖μ a‖ ≤ C) (a : J → Q2 p) (n₀ r₀ : ℕ)
    (h : ∀ n r : J → ℕ, (∀ i, n₀ ≤ n i) → (∀ i, r₀ ≤ r i) →
      M.pair μ (𝔈.cls s (fun x => ∏ i, ball (n i) (a i) (x i)) 1 (∏ i, .X i ^ r i)) = 0) : μ = 0 := by
  refine Tr.total_pi (S := fun i => {α | ∃ n ≥ n₀, ∃ r ≥ r₀, α = univariateClassicalVector 𝔈 s (ball n (a i)) r 0})
    (fun i L k => Tr.total (𝔈 := 𝔈) (s := s) (a i) n₀ r₀ fun n hn r hr => k _ ⟨n, hn, r, hr, rfl⟩) hμ fun α k => ?_
  choose n hn r hr e using k
  refine (tsum_congr fun b => congrArg (μ b * ·) ?_).trans (h n r hn hr)
  simpa [e, univariateClassicalVector, Pi.one_def] using
    (Curve.cls_pi (fun i => Tr.ok 𝔈 s (Tr.isCc_ball (n i) (a i)) (one_mem _)) (fun i => .X () ^ r i) b).symm

theorem exists_glue (e : ℕ → ℕ → (Q2 p → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (h : ℕ → ℂ_[p]⟦X⟧) (hh : ∀ n, SeriesBoundedBy (h n) C)
    (he : ∀ j, ∃ B, ∀ n : ℕ, ∃ g : ℕ → ℂ_[p]⟦X⟧, (∀ i, SeriesBoundedBy (g i) B) ∧ ∀ (a : Q2 p) r,
      (p : ℂ_[p]) ^ (n * (r + 1)) * e r j (ball n (p ^ n * a)) =
        (p : ℂ_[p]) ^ (n * j) * jet 𝔈 s (Lam 𝔈 s ^ j * h n + ∑ i ∈ .range j, Lam 𝔈 s ^ i * g i) r a) :
    ∃ μ : Pole p Unit → ℂ_[p], (∀ Ψ, IsCc Ψ → ∀ r j, M.pair μ (univariateClassicalVector 𝔈 s Ψ r j) = e r j Ψ) ∧
      ∀ a, Tendsto (fun n : ℕ => 𝔈.per s s * coeff ⌊(a.e () : ℚ) * p ^ (2 * n) / p ^ rot s⌋₊ (X * h n * CompatibilityTheory.PowerSeries.derivative ℂ_[p] (HondaQuasiLog₂ p 0)))
        atTop (𝓝 (μ a)) := Tr.glue e h hh he

end ArtinSoluble.L.Op.EllipticFunctions
