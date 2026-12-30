import Gln.AbelianVarieties.UniformBounds.Part01
import Gln.AbelianVarieties.UniformBounds.AndrePinkZannier.DomainDimension

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P
open SiegelZilberPink Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem SmallMatrixSpan.nb {z : ℤ} {X Y : ℕ} (a : |(z : ℝ)| ≤ X) (b : X ≤ Y) : z.natAbs ≤ Y := by
  have c : |z| ≤ (X : ℤ) := by exact_mod_cast a
  rw [Int.abs_eq_natAbs] at c
  exact (Int.ofNat_le.1 c).trans b

theorem small_matrix_span_of_pair (slc : AndrePinkZannierTheory.BlockSumLieSlices) (l1 : SiegelZilberPink.L1) (l4 : SiegelZilberPink.L4) : AndrePinkZannierTheory.SMP := by
  intro g h X Y τ hτ s hs core xy
  have hb : blk τ s ∈ siegel (g + h) := AbelianUniformBounds.P.MarkedBlockSum.sg finSumFinEquiv hτ hs
  have dom : ∀ 𝔪 : Lie (g + h), blk τ s ∈ domain 𝔪 ↔ cx (blk τ s) ∈ rs 𝔪 := fun 𝔪 =>
    ⟨fun ⟨_, J, a, b⟩ => (((l1 _).1 _ hb).2.2.2.2 J).1 b ▸ a, fun a => ⟨hb, _, a, (((l1 _).1 _ hb).2.2.2.2 _).2 rfl⟩⟩
  obtain ⟨ad, le⟩ := (l4 (g + h)).2.2.2.2 _ hb
  obtain ⟨𝔥, lie, mem, fib⟩ := (slc g h).1 (SiegelZilberPink.mt (blk τ s))
  have m₀ : τ ∈ fibre 𝔥 s := (fib s hs).ge ⟨hτ, (dom _).2 ad.2.2⟩
  have low : ∀ 𝔥' : Pair g h, IsLie 𝔥' → τ ∈ fibre 𝔥' s → ∀ x ∈ SiegelZilberPink.mt (blk τ s), ∃ A ∈ 𝔥', x = up A.1 A.2 := fun 𝔥' a b x c => by
    obtain ⟨𝔪, hm, f⟩ := (slc g h).2 𝔥' a
    exact (hm x).1 (le 𝔪 ((dom _).1 ((f s hs).le b).2) c)
  obtain ⟨P, hP⟩ : ∃ P : Mat (g + h) ℚ →ₗ[ℚ] Mat g ℚ × Mat h ℚ, ∀ x, P x = PairDomainDimension.pr finSumFinEquiv x :=
    ⟨{ toFun := PairDomainDimension.pr finSumFinEquiv, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, fun _ => rfl⟩
  have pu : ∀ A : Mat g ℚ × Mat h ℚ, P (up A.1 A.2) = A := fun A => (hP _).trans (PairDomainDimension.proj_blockSum_pair finSumFinEquiv A)
  refine ⟨𝔥, ⟨⟨lie, m₀⟩, fun 𝔥' a A b => ?_⟩, fun A a => ?_⟩
  · obtain ⟨A', c, e⟩ := low 𝔥' a.1 a.2 _ ((mem A).1 b)
    rw [← pu A, e, pu]
    exact c
  · rw [← pu A]
    refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap P _)).2 ?_ (core.2 ((mem A).1 a)))
    rintro x ⟨b, z, e, c⟩
    obtain ⟨A', d, e'⟩ := low 𝔥 lie m₀ x b
    refine Submodule.mem_comap.2 (Submodule.subset_span ⟨?_, (PairDomainDimension.pr finSumFinEquiv z).1, (PairDomainDimension.pr finSumFinEquiv z).2, ?_,
      fun i j => SmallMatrixSpan.nb (c _ _) xy, fun i j => SmallMatrixSpan.nb (c _ _) xy⟩)
    · rw [e', pu]
      exact d
    · rw [e, hP]
      rfl
end AndrePinkZannierTheory.P
