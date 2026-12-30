import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NormPolynomial.PolynomialReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

section V
variable (G : GoodRed E O F Fb) {t : F}

theorem valuation_sum_mul_eq_max_coeff (ht : t ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red t)) {n : ℕ}
    (bb : Module.Basis (Fin n) (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb)
    (w : Fin n → G.A) (hw : ∀ j, G.res (w j) = bb j)
    (a : Fin n → IntermediateField.adjoin E ({t} : Set F)) (j0 : Fin n)
    (hmax : ∀ j, G.A.valuation (a j : F) ≤ G.A.valuation (a j0 : F)) :
    G.A.valuation (∑ j, (a j : F) * (w j : F)) = G.A.valuation (a j0 : F) := by
  by_cases h0 : (a j0 : F) = 0
  · have hz : ∀ j, (a j : F) = 0 := fun j => by
      have := hmax j
      rw [h0, map_zero] at this
      exact (Valuation.zero_iff _).1 (le_antisymm this zero_le)
    simp [hz]
  have hv0 : G.A.valuation (a j0 : F) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact h0
  have hb : ∀ j, (a j : F) / (a j0 : F) ∈ G.A := fun j => by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hmax j) zero_le
  have hbK : ∀ j, (a j : F) / (a j0 : F) ∈ IntermediateField.adjoin E ({t} : Set F) := fun j =>
    div_mem (a j).2 (a j0).2
  set sA : G.A := ∑ j, ⟨_, hb j⟩ * w j with hsA
  have hsF : (sA : F) = ∑ j, (a j : F) / (a j0 : F) * (w j : F) := by
    rw [hsA]; push_cast; rfl
  have hres : ∀ j, ∃ z : IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb),
      (z : Fb) = G.res ⟨_, hb j⟩ := fun j => by
    have := red_mem_adjoin_red G ht htr _ (hbK j) (hb j)
    rw [Defs_red_mem G (hb j)] at this
    exact ⟨⟨_, this⟩, rfl⟩
  choose z hz using hres
  have hsres : G.res sA = ∑ j, z j • bb j := by
    rw [hsA, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hw, ← hz, Algebra.smul_def]
    rfl
  have hz0 : z j0 = 1 := by
    apply Subtype.ext
    rw [hz]
    have : (⟨_, hb j0⟩ : G.A) = 1 := Subtype.ext (div_self h0)
    rw [this, map_one]
    rfl
  have hsne : G.res sA ≠ 0 := by
    intro h
    rw [hsres] at h
    have := (Fintype.linearIndependent_iff.1 bb.linearIndependent) z h j0
    rw [hz0] at this
    exact one_ne_zero this
  have hv1 : G.A.valuation (sA : F) = 1 := by
    apply le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 sA.2)
    rw [← not_lt]
    intro hl
    exact hsne ((G.res_eq_zero sA).2 hl)
  have hsum : ∑ j, (a j : F) * (w j : F) = (a j0 : F) * (sA : F) := by
    rw [hsF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [hsum, map_mul, hv1, mul_one]

end V


section M
variable (G : GoodRed E O F Fb) {t : F}

theorem exists_lifted_basis_of_reduction (ht : t ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red t))
    (hfin : FiniteDimensional (IntermediateField.adjoin E ({t} : Set F)) F)
    (hfinb : FiniteDimensional
      (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb)
    (hrk : Module.finrank (IntermediateField.adjoin E ({t} : Set F)) F =
      Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb) :
    ∃ (n : ℕ) (bw : Module.Basis (Fin n) (IntermediateField.adjoin E ({t} : Set F)) F)
      (bb : Module.Basis (Fin n)
        (IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb)) Fb),
      ∀ f ∈ G.A, ∀ i j, ((Algebra.leftMulMatrix bw f i j : _) : F) ∈ G.A ∧
        G.red ((Algebra.leftMulMatrix bw f i j : _) : F) =
          ((Algebra.leftMulMatrix bb (G.red f) i j : _) : Fb) := by
  set K := IntermediateField.adjoin E ({t} : Set F) with hK
  set Kb := IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb) with hKb
  set n := Module.finrank Kb Fb with hn
  let bb : Module.Basis (Fin n) Kb Fb := Module.finBasis Kb Fb
  choose w hw using fun j => G.res_surj (bb j)
  have hmaxE : ∀ (a : Fin n → K) (j : Fin n), ∃ j0, ∀ i, G.A.valuation (a i : F) ≤
      G.A.valuation (a j0 : F) := fun a j => by
    obtain ⟨j0, -, h⟩ := Finset.exists_max_image Finset.univ (fun i => G.A.valuation (a i : F))
      ⟨j, Finset.mem_univ j⟩
    exact ⟨j0, fun i => h i (Finset.mem_univ i)⟩
  have hB1 : ∀ a : Fin n → K, (∑ j, (a j : F) * (w j : F)) ∈ G.A → ∀ j, (a j : F) ∈ G.A := by
    intro a hs j
    obtain ⟨j0, hj0⟩ := hmaxE a j
    have hv := valuation_sum_mul_eq_max_coeff G ht htr bb w hw a j0 hj0
    rw [← ValuationSubring.valuation_le_one_iff] at hs ⊢
    exact (hj0 j).trans (hv ▸ hs)
  have hli : LinearIndependent K (fun j => (w j : F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    obtain ⟨j0, hj0⟩ := hmaxE g j
    have hv := valuation_sum_mul_eq_max_coeff G ht htr bb w hw g j0 hj0
    have hg' : ∑ i, (g i : F) * (w i : F) = 0 := by
      rw [← hg]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Algebra.smul_def]; rfl
    rw [hg', map_zero] at hv
    have h0 := hj0 j
    rw [← hv] at h0
    have : (g j : F) = 0 := (Valuation.zero_iff _).1 (le_antisymm h0 zero_le)
    exact_mod_cast this
  let bw : Module.Basis (Fin n) K F :=
    basisOfLinearIndependentOfCardEqFinrank' (fun j => (w j : F)) hli (by simp [hrk, hn])
  have hbw : ∀ j, bw j = (w j : F) := fun j => by
    simp [bw, basisOfLinearIndependentOfCardEqFinrank']
  refine ⟨n, bw, bb, fun f hf i j => ?_⟩
  set c := fun i => bw.repr (f * bw j) i with hc
  have hsum : f * (w j : F) = ∑ i, (c i : F) * (w i : F) := by
    rw [← hbw j, ← bw.sum_repr (f * bw j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, hbw i]; rfl
  have hcA : ∀ i, (c i : F) ∈ G.A := hB1 c (hsum ▸ G.A.mul_mem _ _ hf (w j).2)
  have hentry : ∀ i, Algebra.leftMulMatrix bw f i j = c i := fun i =>
    Algebra.leftMulMatrix_eq_repr_mul _ _ _ _
  refine ⟨by rw [hentry]; exact hcA i, ?_⟩
  have hres : ∀ i, ∃ z : Kb, (z : Fb) = G.res ⟨_, hcA i⟩ := fun i => by
    have := red_mem_adjoin_red G ht htr _ (c i).2 (hcA i)
    rw [Defs_red_mem G (hcA i)] at this
    exact ⟨⟨_, this⟩, rfl⟩
  choose z hz using hres
  have hA : (⟨f, hf⟩ : G.A) * w j = ∑ i, ⟨_, hcA i⟩ * w i := by
    apply Subtype.ext; push_cast; rw [hsum]
  have hred : G.red f * bb j = ∑ i, z i • bb i := by
    have := congrArg G.res hA
    rw [map_mul, map_sum, hw] at this
    rw [Defs_red_mem G hf, this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hw, ← hz, Algebra.smul_def]; rfl
  have hrep : Algebra.leftMulMatrix bb (G.red f) i j = z i := by
    rw [Algebra.leftMulMatrix_eq_repr_mul, hred, ← Module.Basis.equivFun_symm_apply,
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rw [hrep, hz, hentry, ← Defs_red_mem G (hcA i)]

end M

end G
end PadicSections
