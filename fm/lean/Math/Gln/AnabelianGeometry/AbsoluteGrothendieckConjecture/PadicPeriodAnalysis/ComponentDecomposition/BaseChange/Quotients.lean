import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SpectralNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolydiscGaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem OP_le_top (S : W4Base p Cp G) (F : Subfield Cp) : S.PolydiscTateAlgebra F ≤ S.PolydiscTateAlgebra ⊤ := by
  intro f hf
  exact ⟨(Subring.mem_inf.1 hf).1, fun I => Subfield.mem_top _⟩

theorem mono_mem_levelAlgebra (S : W4Base p Cp G) {n : ℕ} {F : Subfield Cp} {a : padicRationalSpace p S.h}
    {f : S.PS} (ha : a ∈ S.lat n) (hf : f ∈ S.PolydiscTateAlgebra F) : S.mono a f ∈ S.A n F :=
  Subring.subset_closure ⟨a, ha, f, hf, rfl⟩

theorem sum_mem_A (S : W4Base p Cp G) {n : ℕ} {F : Subfield Cp}
    (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS)
    (hf : ∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F) : (∑ b ∈ s, S.mono b (f b)) ∈ S.A n F :=
  Subring.sum_mem _ fun b hb => mono_mem_levelAlgebra S (hf b hb).1 (hf b hb).2

theorem mono_zero_mul_sum (S : W4Base p Cp G) (q : S.PS)
    (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS) :
    S.mono 0 q * ∑ b ∈ s, S.mono b (f b) = ∑ b ∈ s, S.mono b (q * f b) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mono_mul_mono_eq, zero_add]

theorem gauss_le_mul_snorm_of_mul (S : W4Base p Cp G) (hW : W4Norm S) (apply_eq_root_pow_mul : KummerSupNormMultiplicative S)
    (F : Subfield Cp) (hFc : IsClosed (F : Set Cp)) (hF'F : S.F' ≤ F) (n : ℕ)
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) (s : Finset (padicRationalSpace p S.h))
    (f : padicRationalSpace p S.h → S.PS) (hf : ∀ a ∈ s, a ∈ S.lat n ∧ f a ∈ S.PolydiscTateAlgebra F)
    (q : S.PS) (hq : q ∈ S.PolydiscTateAlgebra F) (hq0 : 0 < S.gauss q) (K : ℝ)
    (hK : ∀ a ∈ s, S.gauss (q * f a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (q * f b))) :
    ∀ a ∈ s, S.gauss (f a) ≤ K * S.snorm (∑ b ∈ s, S.mono b (f b)) := by
  intro a ha
  obtain ⟨hmul, hgauss, -⟩ := apply_eq_root_pow_mul hW F hFc hF'F n hT
  have hx := sum_mem_A S s f hf
  have hq' : S.mono 0 q ∈ S.A n F := mono_mem_levelAlgebra S (zero_mem _) hq
  have h1 := hK a ha
  rw [← mono_zero_mul_sum, hmul _ hq' _ hx, hgauss q hq,
    w_gauss_mul_eq S (OP_le_top S F hq) (OP_le_top S F (hf a ha).2)] at h1
  have h2 : S.gauss q * S.gauss (f a) ≤
      S.gauss q * (K * S.snorm (∑ b ∈ s, S.mono b (f b))) := by
    calc S.gauss q * S.gauss (f a) ≤ K * (S.gauss q * S.snorm (∑ b ∈ s, S.mono b (f b))) := h1
      _ = S.gauss q * (K * S.snorm (∑ b ∈ s, S.mono b (f b))) := by ring
  exact le_of_mul_le_mul_left h2 hq0

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.Lift
