import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.Nonvanishing.SelfPair

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergNonvanishing₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.ResidueCardinalityPowerLemmas

variable {k : Type} [Field k] [NumberField k]

theorem nice_of (h1 : NumberFieldPlaces.St_q1) (api : satakeSystemTheory.CuspClosureRules k) (S : Finset (Pl k)) (a : Sys k) (h : satakeSystemTheory.Cusp S a) : ∃ n, 0 < n ∧ Nice S a n := by
  obtain ⟨n, hn, hc⟩ := api.card S a h
  refine ⟨n, hn, fun v hv => ⟨hc v hv, (api.nrm S a h v hv).1, fun z hz => ?_⟩⟩
  have := (api.uni S a h v hv).2 z hz
  have h2 := (h1 k).1 v
  nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]

theorem euler_of (hlog : St_log) (api : satakeSystemTheory.CuspClosureRules k) (S : Finset (Pl k)) (a b : Sys k) (hb : satakeSystemTheory.Cusp S b) (cv : Cv S (TT a b))
    (L : ℂ → ℂ) (hL : ∀ s : ℂ, 1 < s.re → L s = exp (Lam S (TT a b) s)) :
    IsEuler S (fun v => eulerFactorPolynomial (ten (a v) ((b v).map (·⁻¹)))) L := fun s hs => by
  have h := Lam_prod hlog S _ cv s (by linarith)
  rw [← hL s (by linarith)] at h
  convert h using 1
  funext v
  simp only [TT, cj]
  rw [(api.uni S b hb v.1 v.2).1]

theorem on_line (s : ℂ) (h : s.re = 1) : s = 1 + (s.im : ℝ) * I := by
  apply Complex.ext <;> simp [h]

theorem caseI (h1 : NumberFieldPlaces.St_q1) (hp : EulerProductPoles.PowerSumTensorRules) (hlog : St_log) (hlp : St_lp) (hpos : St_pos1) (S : Finset (Pl k)) (a b : Sys k)
    (n m : ℕ) (hn : 0 < n) (na : Nice S a n) (nb : Nice S b m) (hA : Cv S (TT a a)) (hB : Cv S (TT b b)) (Ha Hb : ℂ → ℂ)
    (sa : Self S a Ha) (sb : Self S b Hb) (u : ℝ) (hu : ∀ v ∉ S, b v = (a v).map (· * qs v (u * I))) :
    DifferentiableOn ℂ (fun s => Ha (s - u * I)) {s | 0 < s.re} ∧ (∀ s : ℂ, 1 ≤ s.re → Ha (s - u * I) ≠ 0) ∧
      ∀ s : ℂ, 1 < s.re → Ha (s - u * I) / (s - 1 - u * I) = exp (Lam S (TT a b) s) := by
  have d1 : DifferentiableOn ℂ (fun s => Ha (s - u * I)) {s | 0 < s.re} :=
    sa.1.comp (differentiable_id.sub_const _).differentiableOn (fun s hs => by simpa using hs)
  have key : ∀ s : ℂ, 1 < s.re → Ha (s - u * I) / (s - 1 - u * I) = exp (Lam S (TT a b) s) := fun s hs => by
    have hs' : 1 < (s - u * I).re := by simpa using hs
    have e : Lam S (TT a b) s = Lam S (TT a a) (s - u * I) := tsum_congr fun p => logSeriesTerm_tensor_shift h1 hp S a b u hu s p
    rw [e, (Lam_prod hlog S _ hA _ hs').unique (sa.2.2 _ hs')]
    congr 1
    ring
  refine ⟨d1, fun s hs => ?_, key⟩
  rcases hs.lt_or_eq with hs | hs
  · intro h0
    have := key s hs
    rw [h0, zero_div] at this
    exact exp_ne_zero _ this.symm
  · by_cases ht : s.im = u
    · have : s - u * I = 1 := by rw [on_line s hs.symm, ht]; ring
      rw [this]; exact sa.2.1
    · have hne : ∀ z : ℂ, z ∈ {s : ℂ | 0 < s.re} \ {1 + u * I} → z - 1 - u * I ≠ 0 := fun z hz h0 =>
        hz.2 (by rw [Set.mem_singleton_iff]; linear_combination h0)
      have := ne_zero_on_line_one h1 hp hlog hlp hpos S a b n m hn na nb hA hB Ha Hb sa sb (fun s => Ha (s - u * I) / (s - 1 - u * I))
        ({s | 0 < s.re} \ {1 + u * I}) s.im (half_open.sdiff isClosed_singleton)
        ((d1.mono Set.sdiff_subset).div ((differentiable_id.sub_const _).sub_const _).differentiableOn hne)
        (fun x hx => ⟨by simpa using hx, fun h => ht (by simpa using congrArg Complex.im h)⟩)
        (fun x hx => key _ (by simpa using hx))
      rw [← on_line s hs.symm] at this
      exact fun h0 => this (by simp only [h0, zero_div])

end GeneralLinearForms.Proofs₂.RankinSelbergNonvanishing₂
