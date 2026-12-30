import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.PairingRankStatement
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}

theorem bundledCover_eq_zero_of_co_eq_zero (S : Sv P r) {x : S.K} (hx : S.C.co x = 0) : x = 0 := by
  have := (S.C.nr x 0 le_rfl).2 (fun j i => by simp [hx])
  exact norm_le_zero_iff.mp this

theorem coeff_const_mul_eq_smul (S : Sv P r) (s : ℂ_[l]) (x : S.K) : S.C.co (S.C.c s * x) = s • S.C.co x := by
  funext j n
  have h := S.C.mu (S.C.c s) x j n
  have h2 : HasSum (fun i : ℤ => S.C.co (S.C.c s) j i * S.C.co x j (n - i)) (s * S.C.co x j n) := by
    have : (fun i : ℤ => S.C.co (S.C.c s) j i * S.C.co x j (n - i)) = fun i => if i = 0 then s * S.C.co x j n else 0 := by
      funext i; rw [S.C.cs]; split_ifs with hi <;> simp [hi]
    rw [this]; exact hasSum_ite_eq 0 _
  have := h.unique h2
  simp [this]

theorem re_const_mul (S : Sv P r) (s : ℂ_[l]) (x : S.K) : S.C.re (S.C.c s * x) = s * S.C.re x := by
  simp [Lr.re, coeff_const_mul_eq_smul, Finset.mul_sum]

theorem filtration_G_zero_eq_bot {K : Type} [NormedCommRing K] (C : Ce K) : C.G 0 = ⊥ := by
  rw [eq_bot_iff, Ce.G, AddSubgroup.closure_le]
  rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
  have : u = 1 := by rw [← sub_eq_zero]; exact norm_le_zero_iff.mp hu
  subst this
  simp only [Ce.cl, isUnit_one, dite_true, AddSubgroup.mem_bot]
  have : (isUnit_one : IsUnit (1 : K)).unit = 1 := Units.ext rfl
  rw [this]; rfl

end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}

theorem bundledCover_at_nsmul_zero (S : Sv P r) (N : ℕ) (x : S.Z) : S.at (N • x) 0 = N • S.at x 0 := rfl

theorem exists_pow_smul_at_eq_zero_of_mem_span (S : Sv P r) (V : Submodule ℚ_[l] S.Z) (G : Set S.Z) (hV : V = Submodule.span ℚ_[l] G)
    (hG : ∀ z ∈ G, S.at z 0 = 0) : ∀ z ∈ V, ∃ N : ℕ, l ^ N • S.at z 0 = 0 := by
  intro z hz
  rw [hV] at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact ⟨0, by simp [hG x hx]⟩
  | zero => exact ⟨0, by simp; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, hN⟩ := hx; obtain ⟨N', hN'⟩ := hy
    refine ⟨N + N', ?_⟩
    have e : S.at (x + y) 0 = S.at x 0 + S.at y 0 := rfl
    have h1 : l ^ (N + N') • S.at x 0 = 0 := by rw [add_comm, pow_add, mul_smul, hN, smul_zero]
    have h2 : l ^ (N + N') • S.at y 0 = 0 := by rw [pow_add, mul_smul, hN', smul_zero]
    rw [e, smul_add, h1, h2, add_zero]
  | smul c x _ hx =>
    obtain ⟨N, hN⟩ := hx
    have hl : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (x := 1 / (‖c‖ + 1)) (by positivity) hl
    set c' : ℚ_[l] := (l : ℚ_[l]) ^ M * c with hc'
    have hc1 : ‖c'‖ ≤ 1 := by
      rw [hc', norm_mul, norm_pow]
      have h0 : 0 ≤ ‖c‖ := norm_nonneg _
      have : ‖(l : ℚ_[l])‖ ^ M * (‖c‖ + 1) < 1 := by
        rw [lt_div_iff₀ (by positivity)] at hM; linarith
      nlinarith [pow_nonneg (norm_nonneg (l : ℚ_[l])) M]
    have hmd := S.V.md.2.1 c' ((l ^ N : ℕ) • x) 0 0 hc1 (by show S.at ((l ^ N : ℕ) • x) 0 ∈ _; rw [bundledCover_at_nsmul_zero, hN]; exact zero_mem _)
    rw [filtration_G_zero_eq_bot, AddSubgroup.mem_bot, smul_comm] at hmd
    change S.at ((l ^ N : ℕ) • (c' • x)) 0 = 0 at hmd
    rw [bundledCover_at_nsmul_zero] at hmd
    refine ⟨N + M, ?_⟩
    have e2 : (l ^ M : ℕ) • (c • x) = c' • x := by
      rw [← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, hc']; push_cast; rfl
    rw [pow_add, mul_smul, ← bundledCover_at_nsmul_zero, e2, hmd]

theorem finrank_span_le_of_not_linearIndependent {K M : Type} [Field K] [AddCommGroup M] [Module K M] (s : Set M) (hs : s.Finite) (g : ℕ)
    (h : ∀ v : Fin (g + 1) → M, (∀ i, v i ∈ s) → ¬ LinearIndependent K v) : Module.finrank K (Submodule.span K s) ≤ g := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent K s
  have hb : b.Finite := hs.subset hbs
  let _ := hb.fintype
  rw [← hspan, finrank_span_set_eq_card hli]
  by_contra hc
  push Not at hc
  have hcard : g + 1 ≤ Fintype.card b := by rw [← Set.toFinset_card]; omega
  let e : Fin (g + 1) ↪ b := (Fin.castLEEmb hcard).trans (Fintype.equivFin b).symm.toEmbedding
  exact h (fun i => (e i : M)) (fun i => hbs (e i).2) (hli.comp e e.injective)

end PadicSections.G.LocalCurveModels
