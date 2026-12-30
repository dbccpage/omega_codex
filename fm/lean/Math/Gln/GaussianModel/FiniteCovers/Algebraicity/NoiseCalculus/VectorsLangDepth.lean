import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Pieces

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Index Model

variable {I : Index} {X : Primes} {A B : Carrier I} {ι : Type} [Fintype ι]

structure Pretheory.IsVector (T : Pretheory I X) (M : Marking X ι A) (p : I.P) (γ : Option X.G) (t u : I.K) (α : Point A) :
    Prop where
  free : M.Free p γ
  lack : ∀ τ ≥ 0, T.lack M p γ (t + τ) u τ α = 0

variable {M : Marking X ι A} {p : I.P} {γ : Option X.G} {t t' u u' : I.K}

namespace Theory
variable (T : Theory I X) {g : B.Hom A} {Y : T.gen.Noise B} {w : B.Widths}

theorem exists_vector_notMem (free : M.Free p γ) (lt : u < u') (le : Y ≤ T.gen.box w 0) (ξ₀)
    (h : ∀ ξ ∈ Set.Icc ξ₀ (ξ₀ + p.log), ∀ σ, γ = none ∨ σ = 1 → Y.map g ≤ T.piece (M.turn σ) t ξ u)
    (bad : ∀ i, Finset (B i)) {n} (card : ∀ᶠ i in I.𝒰, (bad i).card ≤ Real.exp (n.out i * I.U i)) (few : n < T.rk.dim Y)
    (pos : 0 ≤ n := by positivity) :
    ∃ α, (∀ᶠ i in I.𝒰, α.out i ∉ bad i) ∧ w.Holds α ∧ T.IsVector M p γ t u' (g α) := by
  have bound : ∀ᶠ i in I.𝒰, |Real.log (bad i).card / I.U i| ≤ n.out i := by
    filter_upwards [card, K.out_nonneg pos] with i le pos
    rw [abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) (I.U_pos i).le), div_le_iff₀ (I.U_pos i)]
    obtain z | z := (bad i).card.eq_zero_or_pos
    · simpa [z] using mul_nonneg pos (I.U_pos i).le
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast z)).2 le
  have is := (n.is_out.tame.of_le bound).is
  obtain ⟨α, a, b⟩ := T.vectors.lang bad free lt le h is ((is.le n.is_out (bound.mono fun _ => le_of_abs_le)).trans_lt few)
  exact ⟨α, a.mono fun _ => And.left, a.mono fun _ => And.right, free, b⟩

theorem exists_vector (free : M.Free p γ) (lt : u < u') (le : Y ≤ T.gen.box w 0) (ξ₀)
    (h : ∀ ξ ∈ Set.Icc ξ₀ (ξ₀ + p.log), ∀ σ, γ = none ∨ σ = 1 → Y.map g ≤ T.piece (M.turn σ) t ξ u) (pos : 0 < T.rk.dim Y) :
    ∃ α, α ≠ 0 ∧ w.Holds α ∧ T.IsVector M p γ t u' (g α) := by
  refine (T.exists_vector_notMem free lt le ξ₀ h (fun _ => {0}) ((K.out_zero I).mono fun _ h => by simp [h]) pos le_rfl).imp
    fun α => .imp_left ?_
  rintro h rfl
  obtain ⟨i, a, b⟩ := (h.and (Point.out_zero B)).exists
  simp [b] at a

end Theory

namespace Pretheory.IsVector
variable {T : Theory I X} {α α' : Point A}

theorem of_le (free : M.Free p γ) (h : ∀ τ ≥ 0, T.lack M p γ (t + τ) u τ α ≤ 0) : T.IsVector M p γ t u α :=
  ⟨free, fun τ k => (h τ k).antisymm (T.vectors.lack_nonneg _ _ _ _ free)⟩

theorem lack_smul (h : T.IsVector M p γ t u α) {N : I.Z} {τ} (hτ : 0 ≤ τ) (le : t + τ + N.size ≤ t') :
    T.lack M p γ t' u τ (N • α) = 0 := 
  T.vectors.lack_smul (τ := t' - t) t' u α h.free (by linarith) (by simpa using h.lack (t' - t) (by linarith [N.size_nonneg]))

protected theorem zero (free : M.Free p γ) : T.IsVector M p γ t u 0 := ⟨free, fun _ _ => T.vectors.lack_zero _ _ _ free⟩
protected theorem add (h : T.IsVector M p γ t u α) (k : T.IsVector M p γ t u α') : T.IsVector M p γ t u (α + α') :=
  of_le h.free fun τ hτ => (T.vectors.lack_add _ _ _ α α' h.free).trans_eq (by rw [h.lack τ hτ, k.lack τ hτ, add_zero])
protected theorem smul (h : T.IsVector M p γ t u α) {N : I.Z} (le : t + N.size ≤ t') : T.IsVector M p γ t' u (N • α) :=
  ⟨h.free, fun _ hτ => h.lack_smul hτ (by linarith)⟩
protected theorem mono (h : T.IsVector M p γ t u α) (le : t ≤ t') (le' : u ≤ u') : T.IsVector M p γ t' u' α := by
  have h : T.IsVector M p γ t' u α := by simpa using h.smul (N := 1) (t' := t') (by simpa)
  obtain rfl | lt := le'.eq_or_lt
  · exact h
  · refine ⟨h.free, fun τ hτ => ?_⟩
    simpa using T.vectors.lack_widen (N := 1) (t' := t' + τ) τ α h.free (by simp) lt (h.lack τ hτ)

protected theorem neg (h : T.IsVector M p γ t u α) : T.IsVector M p γ t u (-α) := by simpa using h.smul (N := -1) (t' := t) (by simp)

protected theorem sub (h : T.IsVector M p γ t u α) (k : T.IsVector M p γ t u α') : T.IsVector M p γ t u (α - α') :=
  sub_eq_add_neg α α' ▸ h.add k.neg

theorem of_chain (n : I.N) (α : I.N → Point A) (h : T.IsVector M p γ t u (α 0))
    (k : ∀ j < n, T.IsVector M p γ t u (α (j + 1) - α j)) (hα : Internal α := by fun_prop) : T.IsVector M p γ t u (α n) :=
  of_le h.free fun τ hτ => by
    simpa [h.lack τ hτ] using n.le_add_mul (fun j => T.lack M p γ (t + τ) u τ (α j)) (c := 0)
      (fun j lt => by simpa [(k j lt).lack τ hτ] using T.vectors.lack_add (t + τ) u τ (α j) (α (j + 1) - α j) h.free)
      ((T.vectors.internal_lack _ _ _ h.free).comp hα)

theorem depth (h : T.IsVector M p γ t u α) {σ ξ τ δ} {g ε : I.K} (hτ : 0 ≤ τ) (le : t + τ ≤ t') (hg : 0 < g) (hε : 0 < ε)
    (k : (T.gen.β τ).map α.hom ≤ T.piece (M.turn σ) t' ξ (u + g / ε))
    (hδ : δ ≤ ξ + (ε ^ 2 * g * p.log).log - M.logConductor p) :
    (T.marking₂ p (γ.map (· * σ)) δ).gap ((T.loc.β τ).map α.hom) (T.hat (T.piece (M.turn σ) t' ξ (u + g))) ≤ T.const * ε * τ :=
  (T.image_mono _ _ _ _ hδ).trans <| T.vectors.depth h.free (by simpa using h.lack_smul (N := 1) (t' := t') hτ (by simpa)) hτ hg hε k

end Pretheory.IsVector
end FiniteCoverTheory.DivisibilityMarkings
