import Gln.GaussianModel.FiniteCovers.Algebraicity.Shtukas.Readings.ReadingSpaces
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.Shtuka₂.Count
open FiniteCoverTheory.Flags Filter

abbrev Rule (N S : System) (α : Type) := ∀ Ω : Type, (α → N.Flag Ω) → S.Flag Ω

variable {N S : System} {α : Type} [Fintype α]

structure IsMean (μ : α → ℝ) (Ψ : Rule N S α) : Prop where
  nonneg (a) : 0 ≤ μ a
  total : ∑ a, μ a = 1
  mono {Ω} [Finite Ω] [Nonempty Ω] {C C' : α → N.Flag Ω} : (∀ a, C a ≤ C' a) → Ψ Ω C ≤ Ψ Ω C'
  move {Ω Ω'} [Finite Ω] [Nonempty Ω] (e : Ω ≃ Ω') (C : α → N.Flag Ω) :
    Ψ Ω' (fun a => N.move e (C a)) = S.move e (Ψ Ω C)
  zero (Ω) [Finite Ω] [Nonempty Ω] : Ψ Ω (fun _ => 0) = 0
  len_eq {Ω} [Finite Ω] [Nonempty Ω] (C : α → N.Flag Ω) : GaussianFoundations.Flag.mean (Ψ Ω C) = ∑ a, μ a * GaussianFoundations.Flag.mean (C a)
  shift_eq {Ω} [Finite Ω] [Nonempty Ω] (C : α → N.Flag Ω) (c : α → ℝ) :
    Ψ Ω (fun a => GaussianFoundations.Flag.shift (C a) (c a)) = GaussianFoundations.Flag.shift (Ψ Ω C) (∑ a, μ a * c a)
  oplus {Ω Ω'} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] (C : α → N.Flag Ω) (C' : α → N.Flag Ω') :
    Ψ (Ω × Ω') (fun a => N.oplus (C a) (C' a)) = S.oplus (Ψ Ω C) (Ψ Ω' C')
  le_pair {Ω ι} [Finite Ω] [Nonempty Ω] [Finite ι] {q : ι → Setoid Ω} (C : α → N.Flag Ω) (c) : IsChart q →
    ∑ a, μ a * GaussianFoundations.Flag.pair (C a) (N.chart q c) ≤ GaussianFoundations.Flag.pair (Ψ Ω C) (S.chart q c)

structure IsFlow (μ : α → ℝ) (Λ : ℝ → Rule N S α) : Prop where
  mean {s} : 0 < s → IsMean μ (Λ s)
  dil_eq {Ω} [Finite Ω] [Nonempty Ω] {s w : ℝ} (C : α → N.Flag Ω) : 0 < s → 0 < w →
    Λ s Ω (fun a => ((w : ℝ) • C a)) = ((w : ℝ) • Λ (w * s) Ω C)

end FiniteCoverTheory.Shtuka₂.Count
