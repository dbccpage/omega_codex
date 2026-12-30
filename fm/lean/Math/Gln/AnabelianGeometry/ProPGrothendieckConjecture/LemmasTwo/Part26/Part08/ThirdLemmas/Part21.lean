import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.ThirdLemmas.Part20
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem exists_minpoly_coeff_zero_eq_neg_mul (a : F) (S : Subring F) (ha : a ∈ S) (hc : ∀ i, algebraMap K F ((minpoly K a).coeff i) ∈ S) :
    ∃ h ∈ S, algebraMap K F ((minpoly K a).coeff 0) = -(h * a) := by
  refine ⟨aeval a (minpoly K a).divX, ?_, ?_⟩
  · rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by
      rw [coeff_divX, Algebra.smul_def]
      exact mul_mem (hc _) (pow_mem ha _)
  · have := congrArg (aeval a) (divX_mul_X_add (minpoly K a))
    rw [minpoly.aeval, map_add, map_mul, aeval_X, aeval_C] at this
    exact eq_neg_of_add_eq_zero_right this
theorem algebraNorm_eq_minpoly_coeff_zero_pow (L : IntermediateField K F) [FiniteDimensional K L] (x : L) : ∃ k d : ℕ, k ≠ 0 ∧ Algebra.norm K x = ((-1) ^ d * (minpoly K (x : F)).coeff 0) ^ k := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional K⟮x⟯ L := FiniteDimensional.right K _ _
  refine ⟨Module.finrank K⟮x⟯ L, (adjoin.powerBasis hx).dim, Module.finrank_pos.ne', ?_⟩
  rw [Algebra.norm_eq_norm_adjoin K x, ← adjoin.powerBasis_gen hx, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hx, minpoly_gen, IntermediateField.minpoly_eq]
theorem abs_prod_sub_prod_lt_of_nonarchimedean {Ω ι : Type} [Field Ω] {G : AbsoluteValue Ω ℝ} (na : IsNonarchimedean G) (S : Finset ι) (f f₀ : ι → Ω) (h : ∀ i ∈ S, G (f i - f₀ i) < G (f₀ i)) :
    G (∏ i ∈ S, f i - ∏ i ∈ S, f₀ i) < G (∏ i ∈ S, f₀ i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have h1 := h i (by simp)
    have h2 := ih fun j hj => h j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e : f i * ∏ j ∈ S, f j - f₀ i * ∏ j ∈ S, f₀ j = (f i - f₀ i) * ∏ j ∈ S, f j + f₀ i * (∏ j ∈ S, f j - ∏ j ∈ S, f₀ j) := by ring
    have e2 : G (∏ j ∈ S, f j) = G (∏ j ∈ S, f₀ j) := by
      have := (CompatibilityTheory.IsNonarchimedean.add_eq_right_of_lt na) h2
      rwa [sub_add_cancel] at this
    have p1 : 0 < G (f₀ i) := (G.nonneg _).trans_lt h1
    have p2 : 0 < G (∏ j ∈ S, f₀ j) := (G.nonneg _).trans_lt h2
    rw [e, map_mul G (f₀ i)]
    refine (na _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, e2]
      exact mul_lt_mul_of_pos_right h1 p2
    · rw [map_mul]
      exact mul_lt_mul_of_pos_left h2 p1
end
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} {u : F}
theorem exists_gs_norm_coeff_lt_one (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) : ∃ G, LiesOverDiscBoundary p G u ∧ ∀ P : (Qb p)[X], G (aeval u P) < 1 → ∀ i, ‖P.coeff i‖ < 1 := by
  obtain ⟨v, a, b, c, d⟩ := M.cm_abs t al
  refine ⟨v, ⟨⟨a, b⟩, fun z => ?_⟩, d⟩
  rcases lt_or_ge 1 ‖z‖ with l | l
  · rw [abs_sub_eq_norm_of_lt ⟨a, b⟩ (c ▸ l), max_eq_right l.le]
  · refine le_antisymm (c ▸ abs_sub_le_max_norm ⟨a, b⟩ z) (not_lt.1 fun o => ?_)
    rw [max_eq_left l] at o
    have := d (X - C z) (by simpa using o) 1
    rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero, sub_zero, norm_one] at this
    exact this.false
theorem exists_liesOverDiscBoundary_comp_embeddings (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) :
    (∃ G : AbsoluteValue (AlgebraicClosure F) ℝ, IsNonarchimedean G ∧ (∀ ψ : F →ₐ[(Qb p)⟮u⟯] AlgebraicClosure F, LiesOverDiscBoundary p (G.comp (f := (ψ : F →+* AlgebraicClosure F)) ψ.injective) u) ∧
      ∀ P : (Qb p)[X], G (algebraMap F _ (aeval u P)) < 1 → ∀ i, ‖P.coeff i‖ < 1) ∧
    ∀ z : Qb p, ∃ V : ValuationSubring (AlgebraicClosure F), ∀ ψ : F →ₐ[(Qb p)⟮u⟯] AlgebraicClosure F,
      IsPlaceTrivialOnConstants (Qb p) (V.comap (ψ : F →+* AlgebraicClosure F)) ∧ (V.comap (ψ : F →+* AlgebraicClosure F)).valuation (u - algebraMap _ F z) < 1 := by
  let Ω := AlgebraicClosure F
  let j : F →ₐ[(Qb p)⟮u⟯] Ω := IsScalarTower.toAlgHom _ _ _
  have k : ∀ (ψ : F →ₐ[(Qb p)⟮u⟯] Ω) (c : Qb p), ψ (algebraMap _ F c) = algebraMap _ Ω c := fun ψ c => (ψ.restrictScalars (Qb p)).commutes c
  have k' : ∀ (ψ : F →ₐ[(Qb p)⟮u⟯] Ω) (c : Qb p), ψ (u - algebraMap _ F c) = j u - algebraMap _ Ω c := fun ψ c => by
    rw [map_sub, k]
    exact congrArg (· - _) (ψ.commutes (AdjoinSimple.gen _ u))
  have t' : Transcendental (Qb p) (j u) := (transcendental_algebraMap_iff (algebraMap F Ω).injective).2 t
  have : Algebra.IsAlgebraic (Qb p)⟮u⟯ Ω := Algebra.IsAlgebraic.trans _ F _
  refine ⟨?_, fun z => ?_⟩
  · obtain ⟨G, g, cf⟩ := exists_gs_norm_coeff_lt_one t' ⟨fun z => by
      have mm : ∀ x : (Qb p)⟮u⟯, algebraMap _ Ω x ∈ (Qb p)⟮j u⟯ := fun x =>
        (adjoin_simple_le_iff (K := (Qb p)⟮j u⟯.comap (j.restrictScalars (Qb p)))).2 (mem_adjoin_simple_self _ _) x.2
      exact ((Algebra.IsIntegral.isIntegral (R := (Qb p)⟮u⟯) z).map_of_comp_eq ((algebraMap _ Ω).codRestrict _ mm) (RingHom.id Ω) rfl).isAlgebraic⟩
    exact ⟨G, g.1.1, fun ψ => ⟨⟨fun x y => (congrArg G (map_add ψ x y)).trans_le (g.1.1 _ _), fun c => (congrArg G (k ψ c)).trans (g.1.2 c)⟩, fun c => (congrArg G (k' ψ c)).trans (g.2 c)⟩,
      fun P l => cf P (by rwa [show j u = algebraMap F Ω u from rfl, aeval_algebraMap_apply])⟩
  · obtain ⟨V, v, lv⟩ := exists_place_valuation_sub_lt_one t' z
    refine ⟨V, fun ψ => ?_⟩
    have : (V.comap (ψ : F →+* Ω)).valuation (u - algebraMap _ F z) < 1 := (valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).2 (.inr fun o => ((valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).1 lv).elim (sub_algebraMap_ne_zero_of_transcendental t' z) fun q => q (by
      rw [← k' ψ, ← map_inv₀]; exact o))
    exact ⟨pl_of_valuation_lt_one (fun c => show ψ _ ∈ V from k ψ c ▸ v.2 _ (isAlgebraic_algebraMap c)) (sub_algebraMap_ne_zero_of_transcendental t z) this, this⟩
theorem hasNoPoleOverDisc_minpoly_coeff₂ (t : Transcendental (Qb p) u) (al : Algebra.IsAlgebraic (Qb p)⟮u⟯ F) {a : F} (r : HasNoPoleOverDisc p u a) (i : ℕ) : HasNoPoleOverDisc p u (algebraMap (Qb p)⟮u⟯ F ((minpoly (Qb p)⟮u⟯ a).coeff i)) := by
  by_cases o : algebraMap (Qb p)⟮u⟯ F ((minpoly (Qb p)⟮u⟯ a).coeff i) = 0
  · rw [o]
    exact fun V _ _ _ _ => zero_mem V
  obtain ⟨e, s, y, f⟩ := exists_isDiscFactorization t ((minpoly (Qb p)⟮u⟯ a).coeff i).2 (fun z hz => by
    obtain ⟨V, pl⟩ := (exists_liesOverDiscBoundary_comp_embeddings t al).2 z
    exact ⟨_, (pl (IsScalarTower.toAlgHom _ _ _)).1, (pl (IsScalarTower.toAlgHom _ _ _)).2, minpoly_coeff_mem_of_forall_algHom_mem a V.toSubring (fun ψ => r _ z (pl ψ).1 hz (pl ψ).2) i⟩) o
  exact hasNoPoleOverDisc_of_isDiscFactorization f
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
