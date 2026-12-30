import Gln.AnabelianGeometry.PadicSection.IntermediateStatements
import Gln.AnabelianGeometry.PadicSection.Basic.Cover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Curve
open SectionsAndComplements.FunctionField₂
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {S Y Z K : X.Cover} {n : ℕ}

theorem HasResolution.cover (h : X.HasResolution) [FiniteDimensional X.F Z]
    (hZ : Z ≤ X.universalCover) : (X.cover Z).HasResolution := by
  have hsup (W : (X.cover Z).Cover) :
      X.ofCover Z (W ⊔ (X.cover Z).geometric) = X.ofCover Z W ⊔ X.geometric := by
    rw [ofCover_sup, ofCover_geometric, ← sup_assoc, sup_eq_left.2 (le_ofCover W)]
  have hinf (W : (X.cover Z).Cover) :
      X.ofCover Z (W ⊓ (X.cover Z).geometric) = Z ⊔ X.ofCover Z W ⊓ X.geometric := by
    rw [ofCover_inf, ofCover_geometric, inf_comm, sup_normal_inf (le_ofCover W)]
  intro Z₀ z T h₀ hz hT
  obtain ⟨Y, v, hle, hY, hc, hYz, hv, hTv, hfix, hg⟩ := h (X.ofCover Z Z₀) z T
    ((isEtale_cover hZ).1 h₀) (isRational_cover.1 hz)
    fun t ht => ⟨hsup Z₀ ▸ mem_ofCover.2 (hT t ht).1, (hT t ht).2⟩
  obtain ⟨W, rfl⟩ := exists_ofCover_eq ((le_ofCover Z₀).trans hle)
  refine ⟨W, v, ofCover_le_iff.1 hle, (isEtale_cover hZ).2 hY, ofCover_inj.1 ?_,
    isRational_cover.2 hYz, isTypeTwo_cover.2 hv, hTv, isGaloisFixed_cover.2 hfix, ?_⟩
  · rw [hinf, hinf, hc]
  · rwa [genusAt_cover, hsup]

namespace SectionFixedPlaces

theorem indexPrimeTo_of_cover [FiniteDimensional X.F Y] (hY : Y ⊓ X.geometric = ⊥)
    (h : (X.cover Y).IndexPrimeTo n ⊥) : X.IndexPrimeTo n Y := by
  obtain ⟨W, hW, hn, z, hz⟩ := h
  rw [bot_sup_eq, isRational_cover] at hz
  rw [← ofCover_le_iff, ofCover_geometric] at hW
  have : FiniteDimensional X.F (X.ofCover Y W) := finiteDimensional_ofCover.2
    (.of_finrank_pos (Nat.pos_of_ne_zero fun e => hn (e ▸ dvd_zero n)))
  obtain ⟨K, hK, e⟩ : ∃ K ≤ X.geometric, X.ofCover Y W = Y ⊔ K :=
    ⟨_, inf_le_right, (inf_eq_right.2 hW).symm.trans (sup_normal_inf (le_ofCover W))⟩
  have : FiniteDimensional X.F K := .of_injective
    (IntermediateField.inclusion (le_sup_right.trans e.ge)).toLinearMap
    (IntermediateField.inclusion_injective (le_sup_right.trans e.ge))
  have hd : (IntermediateField.normalClosure X.F K X.Ω).LinearDisjoint Y := .of_inf_eq_bot <| by
    rw [eq_bot_iff, ← hY, inf_comm]
    exact inf_le_inf_left _ (IntermediateField.normalClosure_le_iff_of_normal.2 hK)
  have hr := finrank_ofCover W
  rw [e, (hd.of_le_left K.le_normalClosure).symm.finrank_sup] at hr
  exact ⟨K, hK, by rwa [Nat.eq_of_mul_eq_mul_left Module.finrank_pos hr], z, e ▸ hz⟩

theorem indexPrimeTo_of_constants [FiniteDimensional X.F K] (hn : n.Prime) (hK : K ≤ X.geometric)
    (hd : ¬ n ∣ Module.finrank X.F K) (h : (X.cover K).IndexPrimeTo n ⊥) : X.IndexPrimeTo n ⊥ := by
  obtain ⟨W, hW, hd', z, hz⟩ := h
  rw [bot_sup_eq, isRational_cover] at hz
  rw [← ofCover_le_iff, ofCover_geometric, sup_eq_right.2 hK] at hW
  exact ⟨_, hW, by rw [finrank_ofCover]; exact hn.not_dvd_mul hd hd', z, by rwa [bot_sup_eq]⟩

variable (X) in
theorem exists_cyclotomic (hn : n.Prime) : ∃ K ≤ X.geometric, FiniteDimensional X.F K ∧
    ¬ n ∣ Module.finrank X.F K ∧ ∃ ζ ∈ K, IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω n
  have hi : IsIntegral X.F ζ := Algebra.IsIntegral.isIntegral ζ
  have := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨X.F⟮ζ⟯, IntermediateField.adjoin_simple_le_iff.2 (mem_geometric_of_isAlgebraic
    (isAlgebraic_of_pow_eq_one hn.ne_zero hζ.pow_eq_one)), this,
    Nat.not_dvd_of_pos_of_lt Module.finrank_pos ?_, ζ,
    IntermediateField.mem_adjoin_simple_self X.F ζ, hζ⟩
  rw [IntermediateField.adjoin.finrank hi]
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd X.F ζ ?_)
    (Polynomial.cyclotomic_ne_zero n X.F)).trans_lt ?_
  · rw [← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic hn.pos
  · rw [Polynomial.natDegree_cyclotomic]
    exact Nat.totient_lt n hn.one_lt

theorem neighbourhoodsPrimeTo_of_covers (hS : X.IsSection S)
    (h : ∀ (Y : X.Cover) [FiniteDimensional X.F Y] (S' : (X.cover Y).Cover), Y ≤ X.universalCover →
      (X.cover Y).IsSection S' → (X.cover Y).IndexPrimeTo n ⊥) : X.NeighbourhoodsPrimeTo n S := by
  intro Y hY _
  obtain ⟨S', -, hS'⟩ := hS.cover hY bot_le (sup_bot_eq Y).symm
  exact indexPrimeTo_of_cover (hS.inf_eq_bot hY) (h Y S' (hY.trans hS.le) hS')

end SectionFixedPlaces

end MainClauses.AnabelianReciprocity.PadicSection.Curve
