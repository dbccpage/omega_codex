import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.ReductionOfPlaces

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem combination_unit_of_coeff_eq_one {k A F L : Type} [Field k] [Field A] [Algebra k A] [Field F] [Algebra A F]
    [Field L] [Algebra k L] [Algebra L F] {O : ValuationSubring A}
    [Algebra (IsLocalRing.ResidueField O) L] (G : GoodRed A O F L)
    (hL : ∀ a : L, ∃ h : algebraMap L F a ∈ G.A, G.res ⟨_, h⟩ = a)
    (hres : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k A c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b)
    (hc : ∀ (c : k) (h : algebraMap k A c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) L (IsLocalRing.residue O ⟨_, h⟩) = algebraMap k L c)
    {ι : Type} (b : ι → L) (hb : LinearIndependent k b) (s : Finset ι) (d : ι → O)
    (i0 : ι) (hi0 : i0 ∈ s) (h1 : d i0 = 1) :
    ∃ hp : (∑ i ∈ s, algebraMap A F (d i : A) * algebraMap L F (b i)) ∈ G.A,
      G.res ⟨_, hp⟩ ≠ 0 := by
  classical
  have hmem : ∀ i, algebraMap A F (d i : A) * algebraMap L F (b i) ∈ G.A := fun i =>
    G.A.mul_mem _ _ ((G.int_iff _).2 (d i).2) (hL (b i)).1
  have hp : (∑ i ∈ s, algebraMap A F (d i : A) * algebraMap L F (b i)) ∈ G.A :=
    G.A.toSubring.sum_mem fun i _ => hmem i
  refine ⟨hp, ?_⟩
  choose c hcO hcr using fun i => hres (IsLocalRing.residue O (d i))
  have hx : ∀ i, G.res ⟨_, hmem i⟩ = c i • b i := by
    intro i
    have e1 : (⟨_, hmem i⟩ : G.A) = ⟨algebraMap A F (d i : A), (G.int_iff _).2 (d i).2⟩ *
        ⟨algebraMap L F (b i), (hL (b i)).1⟩ := rfl
    rw [e1, map_mul, G.res_const _ (d i).2, (hL (b i)).2, Algebra.smul_def]
    congr 1
    have : (⟨(d i : A), (d i).2⟩ : O) = d i := rfl
    rw [this, ← hcr i, hc]
  have hsum : (⟨_, hp⟩ : G.A) = ∑ i ∈ s, (⟨_, hmem i⟩ : G.A) := by
    apply Subtype.ext
    simp
  rw [hsum, map_sum]
  simp_rw [hx]
  intro h0
  have := linearIndependent_iff'.1 hb s c h0 i0 hi0
  have h3 := congrArg (algebraMap (IsLocalRing.ResidueField O) L) (hcr i0)
  rw [hc, this, h1] at h3
  simp at h3

end G
end PadicSections
