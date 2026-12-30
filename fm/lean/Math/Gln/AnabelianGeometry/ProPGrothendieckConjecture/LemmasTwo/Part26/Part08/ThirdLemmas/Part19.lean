import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} {u : F} {L : IntermediateField (Qb p) F}
  {E : IntermediateField (Qb p)⟮u⟯ F} [FiniteDimensional (Qb p)⟮u⟯ E]
theorem abs_algebraNorm_le_abs (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) (h1 : ∀ w, NormalizedValueCondition p w → w u ≤ 1 → ∀ a ∈ Bd u L, w a ≤ 1) (x : E) (hx : (x : F) ∈ Bd u L)
    (h : NormalizedValueCondition p w) (l : w u ≤ 1) : w (algebraMap (Qb p)⟮u⟯ F (Algebra.norm (Qb p)⟮u⟯ x)) ≤ w x := by
  obtain ⟨k, d, k0, e⟩ := algebraNorm_eq_minpoly_coeff_zero_pow E x
  obtain ⟨g, hg, c⟩ := exists_minpoly_coeff_zero_eq_neg_mul (K := (Qb p)⟮u⟯) (x : F) (abvValuationSubring w h.1).toSubring (h1 w h l _ hx) fun i => abs_minpoly_coeff_le_one t al h l hx.2.1 hx.2.2 i
  have c1 : w (algebraMap (Qb p)⟮u⟯ F ((minpoly (Qb p)⟮u⟯ (x : F)).coeff 0)) ≤ 1 := abs_minpoly_coeff_le_one t al h l hx.2.1 hx.2.2 0
  simp only [e, map_pow, map_mul, map_neg, map_one, AbsoluteValue.map_neg, one_pow, one_mul]
  refine (pow_le_of_le_one (w.nonneg _) c1 k0).trans ?_
  rw [c, w.map_neg, map_mul]
  exact mul_le_of_le_one_left (w.nonneg _) hg
theorem algebraNorm_mem_and_valuation_lt_one (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) (x : E) (r : HasNoPoleOverDisc p u (x : F)) {V : ValuationSubring F} {b : Qb p} (pl : IsPlaceTrivialOnConstants (Qb p) V) (b1 : ‖b‖ ≤ 1)
    (lb : V.valuation (u - algebraMap _ F b) < 1) : algebraMap (Qb p)⟮u⟯ F (Algebra.norm (Qb p)⟮u⟯ x) ∈ V ∧
      (V.valuation (x : F) < 1 → V.valuation (algebraMap (Qb p)⟮u⟯ F (Algebra.norm (Qb p)⟮u⟯ x)) < 1) := by
  obtain ⟨k, d, k0, e⟩ := algebraNorm_eq_minpoly_coeff_zero_pow E x
  obtain ⟨g, hg, c⟩ := exists_minpoly_coeff_zero_eq_neg_mul (K := (Qb p)⟮u⟯) (x : F) V.toSubring (r V b pl b1 lb) fun i => hasNoPoleOverDisc_minpoly_coeff₂ t al r i V b pl b1 lb
  have e' : algebraMap (Qb p)⟮u⟯ F (Algebra.norm (Qb p)⟮u⟯ x) = ((-1) ^ d * -(g * x)) ^ k := by
    rw [e]
    simp only [map_pow, map_mul, map_neg, map_one, c]
  rw [e']
  refine ⟨pow_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (neg_mem (mul_mem hg (r V b pl b1 lb)))) _, fun lx => ?_⟩
  rw [map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, Valuation.map_neg, map_mul]
  exact pow_lt_one' (lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hg)) lx) k0
theorem abs_algebraNorm_sub_lt_of_gs (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) {G : AbsoluteValue (AlgebraicClosure F) ℝ} (na : IsNonarchimedean G)
    (gs : ∀ ψ : F →ₐ[(Qb p)⟮u⟯] AlgebraicClosure F, LiesOverDiscBoundary p (G.comp (f := (ψ : F →+* AlgebraicClosure F)) ψ.injective) u) (x x₀ : E)
    (h : ∀ w, LiesOverDiscBoundary p w u → w ((x : F) - x₀) < w x₀) :
    G (algebraMap F _ (algebraMap (Qb p)⟮u⟯ F (Algebra.norm (Qb p)⟮u⟯ x) - algebraMap (Qb p)⟮u⟯ F (Algebra.norm (Qb p)⟮u⟯ x₀))) <
      G (algebraMap F _ (algebraMap (Qb p)⟮u⟯ F (Algebra.norm (Qb p)⟮u⟯ x₀))) := by
  have : CharZero (Qb p)⟮u⟯ := charZero_of_injective_algebraMap (algebraMap (Qb p) (Qb p)⟮u⟯).injective
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := (Qb p)⟮u⟯) E
  rw [map_sub, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, Algebra.norm_eq_prod_embeddings _ (AlgebraicClosure F) x,
    Algebra.norm_eq_prod_embeddings _ (AlgebraicClosure F) x₀]
  refine abs_prod_sub_prod_lt_of_nonarchimedean na _ _ _ fun σ _ => ?_
  obtain ⟨ψ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := (Qb p)⟮u⟯) (L := E) (M := AlgebraicClosure F) (E := F) σ
  have := h _ (gs ψ)
  change G (ψ ((x : F) - x₀)) < G (ψ x₀) at this
  rwa [map_sub] at this
theorem measureValuedCocycles_of (h1 : H1) : ZeroCountStableAndBoundedBelow := by
  intro p _ F _ _ u L t al uL fg a₀ ha₀
  obtain ⟨⟨G, na, gs, cf⟩, -⟩ := exists_liesOverDiscBoundary_comp_embeddings t al
  have gv := gs (IsScalarTower.toAlgHom _ _ _)
  by_cases a0 : a₀ = 0
  · refine ⟨0, 1, one_pos, fun a _ h => absurd (h _ gv) ?_⟩
    rw [a0, map_zero]
    exact not_lt.2 (AbsoluteValue.nonneg _ _)
  have hm := (h1 p F u L t al uL fg).1
  obtain ⟨S, rfl⟩ := fg
  let E := adjoin (Qb p)⟮u⟯ (S : Set F)
  have hE : ∀ z, z ∈ adjoin (Qb p) (S : Set F) ↔ z ∈ E := fun z => by
    simp only [E]; rw [← extendScalars_adjoin (adjoin_simple_le_iff.2 uL)]; rfl
  have : FiniteDimensional (Qb p)⟮u⟯ E := finiteDimensional_adjoin fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have reg : ∀ x : E, HasNoPoleOverDisc p u (x : F) → ∀ z : Qb p, ‖z‖ ≤ 1 → ∃ V : ValuationSubring F, IsPlaceTrivialOnConstants (Qb p) V ∧ V.valuation (u - algebraMap _ F z) < 1 ∧
      algebraMap (Qb p)⟮u⟯ F (Algebra.norm (Qb p)⟮u⟯ x) ∈ V := fun x r z hz => by
    obtain ⟨V, pl, l⟩ := exists_place_valuation_sub_lt_one t z
    exact ⟨V, pl, l, (algebraNorm_mem_and_valuation_lt_one t al x r pl hz l).1⟩
  have n0 : algebraMap (Qb p)⟮u⟯ F (Algebra.norm (Qb p)⟮u⟯ (⟨a₀, (hE _).1 ha₀.1⟩ : E)) ≠ 0 := by
    rw [Ne, map_eq_zero, Algebra.norm_eq_zero_iff]
    exact fun o => a0 (congrArg Subtype.val o)
  obtain ⟨e₀, s₀, y₀, f₀⟩ := exists_isDiscFactorization t (Algebra.norm (Qb p)⟮u⟯ (⟨a₀, (hE _).1 ha₀.1⟩ : E)).2 (reg _ ha₀.2.1) n0
  refine ⟨s₀.card, ‖e₀‖, norm_pos_iff.2 f₀.1, fun a ha h => ?_⟩
  have rim := abs_algebraNorm_sub_lt_of_gs al na gs (⟨a, (hE _).1 ha.1⟩ : E) ⟨a₀, (hE _).1 ha₀.1⟩ h
  have n1 : algebraMap (Qb p)⟮u⟯ F (Algebra.norm (Qb p)⟮u⟯ (⟨a, (hE _).1 ha.1⟩ : E)) ≠ 0 := fun o => by
    rw [o, zero_sub, map_neg, G.map_neg] at rim
    exact rim.false
  obtain ⟨e, s, y, f⟩ := exists_isDiscFactorization t (Algebra.norm (Qb p)⟮u⟯ (⟨a, (hE _).1 ha.1⟩ : E)).2 (reg _ ha.2.1) n1
  obtain ⟨ee, cs⟩ := norm_eq_and_card_le_of_abs_sub_lt gv (fun P l => cf P l) f f₀ rim
  refine ⟨fun w r iv => ?_, fun j => s.toList.getD j 0, fun V b pl b1 lb la => ?_⟩
  · have r1 : r ≤ 1 := by
      have := iv.2.2.2 0
      rw [map_zero, sub_zero] at this
      exact this.trans iv.2.1
    calc ‖e₀‖ * r ^ s₀.card ≤ ‖e‖ * r ^ s.card := by
          rw [ee]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one iv.2.2.1.le r1 cs) (norm_nonneg _)
      _ ≤ w (algebraMap (Qb p)⟮u⟯ F (Algebra.norm (Qb p)⟮u⟯ (⟨a, (hE _).1 ha.1⟩ : E))) := norm_mul_pow_card_le_of_isDiscFactorization f iv
      _ ≤ w a := abs_algebraNorm_le_abs t al hm (⟨a, (hE _).1 ha.1⟩ : E) ha iv.1 iv.2.1
  · have bs := mem_of_valuation_lt_one_of_isDiscFactorization f pl b1 lb ((algebraNorm_mem_and_valuation_lt_one t al (⟨a, (hE _).1 ha.1⟩ : E) ha.2.1 pl b1 lb).2 la)
    obtain ⟨i, hi, q⟩ := List.getElem_of_mem (Multiset.mem_toList.2 bs)
    refine ⟨⟨i, (by simpa using hi : i < s.card).trans_le cs⟩, ?_⟩
    show b = s.toList.getD i 0
    rw [List.getD_eq_getElem _ _ hi, q]
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
