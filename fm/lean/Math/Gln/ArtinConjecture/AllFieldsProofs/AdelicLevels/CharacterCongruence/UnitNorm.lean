import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.CharacterCongruence.RootsOfUnity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharCongruenceEmbeddings
open NumberField IsDedekindDomain
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArtinAllFieldsProofs.ResidualEigenfunction
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {p : ℕ} [hp : Fact p.Prime]

theorem nr_Nw_of_valued_eq_one {w : Pl k} (hz : ∃ ζ : Fv k w, IsPrimitiveRoot ζ p) {d : Fv k w} (hd : Valued.v d = 1) :
    IsNearOne₂ (EmbeddingProductAbove p w d) := by
  obtain ⟨ζ, hζ⟩ := hz
  have hr : ∀ σ : Emb p w, IsPrimitiveRoot (ext σ ζ) p := fun σ => hζ.map_of_injective (ext σ).injective
  rcases isEmpty_or_nonempty (Emb p w) with hE | hne
  · have : EmbeddingProductAbove p w d = 1 := by
      unfold EmbeddingProductAbove
      rw [Finset.univ_eq_empty, Finset.prod_empty]
    rw [this]; exact IsNearOne₂.one
  obtain ⟨σ₀⟩ := hne
  set ζ₀ := ext σ₀ ζ with hζ₀
  let Pη : AutomorphyLiftingStatement.Ql p → AutomorphyLiftingStatement.Ql p := fun η => ∏ σ ∈ Finset.univ.filter (fun σ : Emb p w => ext σ ζ = η), ext σ d
  have hN : EmbeddingProductAbove p w d = ∏ η ∈ primitiveRoots p (AutomorphyLiftingStatement.Ql p), Pη η :=
    (Finset.prod_fiberwise_of_maps_to (g := fun σ : Emb p w => ext σ ζ)
      (fun σ _ => (mem_primitiveRoots hp.out.pos).2 (hr σ)) _).symm
  have hg : ∀ (g : G p) (η : AutomorphyLiftingStatement.Ql p), g (Pη η) = Pη (g η) := by
    intro g η
    simp only [Pη, map_prod]
    refine Finset.prod_nbij' (embeddingPermutation g w) (embeddingPermutation g w).symm ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_univ, true_and, Finset.mem_filter] at hσ ⊢
      rw [ext_embeddingPermutation, hσ]
    · intro σ hσ
      simp only [Finset.mem_univ, true_and, Finset.mem_filter] at hσ ⊢
      apply g.injective
      rw [← ext_embeddingPermutation, Equiv.apply_symm_apply, hσ]
    · intro σ _; simp
    · intro σ _; simp
    · intro σ _; rw [ext_embeddingPermutation]
  set u := Pη ζ₀ with hu
  have hu1 : ‖u‖ = 1 := by
    simp only [hu, Pη, norm_prod]
    exact Finset.prod_eq_one fun σ _ => ext_norm_one σ hd
  have hfix : ∀ g : G p, g ζ₀ = ζ₀ → g u = u := fun g hg0 => by rw [hu, hg, hg0]
  obtain ⟨a, ha⟩ := cyc_res (hr σ₀) (mem_adjoin_of_fixed ζ₀ u hfix) hu1
  have ha1 : ‖(a : AutomorphyLiftingStatement.Ql p)‖ = 1 := by
    have e : (a : AutomorphyLiftingStatement.Ql p) = u + -(u - a) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hu1, norm_neg]; exact (ne_of_lt ha).symm), hu1,
      norm_neg]
    exact max_eq_left (le_of_lt ha)
  have ha0 : (a : AutomorphyLiftingStatement.Ql p) ≠ 0 := fun h => by rw [h, norm_zero] at ha1; exact zero_ne_one ha1
  have hnear : ∀ η ∈ primitiveRoots p (AutomorphyLiftingStatement.Ql p), IsNearOne₂ (Pη η / (a : AutomorphyLiftingStatement.Ql p)) := by
    intro η hη
    obtain ⟨g, hg0⟩ := cyc_conj (hr σ₀) ((mem_primitiveRoots hp.out.pos).1 hη)
    have e1 : Pη η = g u := by rw [hu, hg, hg0]
    have e2 : Pη η / (a : AutomorphyLiftingStatement.Ql p) - 1 = g (u - a) / (a : AutomorphyLiftingStatement.Ql p) := by
      rw [e1, map_sub, map_intCast]; field_simp
    unfold IsNearOne₂
    rw [e2, norm_div, norm_aut, ha1, div_one]
    exact ha
  have hcard : (primitiveRoots p (AutomorphyLiftingStatement.Ql p)).card = p - 1 := by
    rw [(hr σ₀).card_primitiveRoots, Nat.totient_prime hp.out]
  have e3 : ∏ η ∈ primitiveRoots p (AutomorphyLiftingStatement.Ql p), Pη η =
      (a : AutomorphyLiftingStatement.Ql p) ^ (p - 1) * ∏ η ∈ primitiveRoots p (AutomorphyLiftingStatement.Ql p), (Pη η / (a : AutomorphyLiftingStatement.Ql p)) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun η _ => ?_
    field_simp
  rw [hN, e3]
  exact (int_pow_near a ha1).mul (IsNearOne₂.prod _ _ hnear)

end ArtinAllFieldsProofs.CharCongruenceEmbeddings
