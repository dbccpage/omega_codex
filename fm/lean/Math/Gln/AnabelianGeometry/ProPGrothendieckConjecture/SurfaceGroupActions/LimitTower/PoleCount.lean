import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.UnbranchedTower

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField Polynomial
def powerProductsIndependent (k : Type) {F ι : Type} [Field k] [Field F] [Algebra k F] (x : F) (w : ι → F) (m : ℕ) : Prop :=
  LinearIndependent k fun p : Fin m × ι => x ^ p.1.1 * w p.2
section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem transcendental_of_not_exists_algebraMap_eq [IsAlgClosed k] {x : F} (h : ¬ ∃ c, algebraMap k F c = x) : Transcendental k x := fun ha => h <|
  minpoly.mem_range_of_degree_eq_one k _ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral))

theorem powerProductsIndependent_iff_val {ι : Type} (E : IntermediateField k F) (x : E) (w : ι → E) (m : ℕ) : powerProductsIndependent k x w m ↔ powerProductsIndependent k x.1 (fun i => (w i).1) m :=
  (E.val.toLinearMap.linearIndependent_iff (v := fun p : Fin m × ι => x ^ p.1.1 * w p.2) (LinearMap.ker_eq_bot.2 Subtype.val_injective)).symm

theorem relfinrank_adjoin_eq_finrank (E : IntermediateField k F) (x : E) : relfinrank k⟮x.1⟯ E = Module.finrank k⟮x⟯ E := by
  have h : k⟮x.1⟯.comap E.val = k⟮x⟯ := by
    have : k⟮x.1⟯ = k⟮x⟯.map E.val := by rw [adjoin_map]; simp
    rw [this, comap_map]
  have h2 := finrank_comap k⟮x.1⟯ E.val
  rw [fieldRange_val, h] at h2
  exact h2.symm

theorem powerProductsIndependent_of_linearIndependent {ι : Type} {x : F} (hx : Transcendental k x) {w : ι → F} (h : LinearIndependent k⟮x⟯ w) (m : ℕ) : powerProductsIndependent k x w m := by
  have h1 : LinearIndependent k fun j : Fin m => AdjoinSimple.gen k x ^ j.1 := by
    refine LinearIndependent.of_comp k⟮x⟯.val.toLinearMap ?_
    have h0 := ((Polynomial.basisMonomials k).linearIndependent.map' (aeval x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hx))).comp (Fin.val : Fin m → ℕ) Fin.val_injective
    have e : (aeval x).toLinearMap ∘ (Polynomial.basisMonomials k) = fun j => x ^ j := funext fun j => by simp
    rw [e] at h0
    exact h0
  exact linearIndependent_smul h1 h

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem linearIndependent_of_powerProductsIndependent {ι : Type} [Fintype ι] {x : F} {w : ι → F} (h : ∀ m, powerProductsIndependent k x w m) : LinearIndependent k⟮x⟯ w := by
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin k {x}) k⟮x⟯, Fintype.linearIndependent_iff]
  intro c hc
  have h1 : ∀ i, ∃ P : k[X], aeval x P = (c i).1 := fun i => (Algebra.adjoin_singleton_eq_range_aeval k x).le (c i).2
  choose P hP using h1
  let m := Finset.univ.sup (fun i => (P i).natDegree) + 1
  have hm : ∀ i, (c i).1 = ∑ j : Fin m, (P i).coeff j • x ^ j.1 := fun i => by
    rw [← hP, aeval_eq_sum_range' (n := m) (Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i))),
      Finset.sum_range]
  have h2 := Fintype.linearIndependent_iff.1 (h m) (fun p => (P p.2).coeff p.1) (by
    rw [Fintype.sum_prod_type_right, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (c i).1 * w i
    rw [hm, Finset.sum_mul]
    simp)
  intro i
  refine Subtype.ext ?_
  rw [hm]
  exact Finset.sum_eq_zero fun j _ => by rw [h2 (j, i), zero_smul]

theorem finrank_eq_of_powerProductsIndependent {x : F} (hx : Transcendental k x) {D : ℕ} (h1 : ∀ y : Fin (D + 1) → F, ∃ m, ¬ powerProductsIndependent k x y m)
    (w : Fin D → F) (h2 : ∀ m, powerProductsIndependent k x w m) : Module.finrank k⟮x⟯ F = D := by
  have hw := linearIndependent_of_powerProductsIndependent h2
  refine Module.finrank_eq_of_rank_eq (le_antisymm (not_lt.1 fun hl => ?_) (by simpa using hw.cardinal_le_rank))
  obtain ⟨y, hy⟩ := exists_linearIndependent_cons_of_lt_rank hw hl
  obtain ⟨m, hm⟩ := h1 (Fin.cons y w)
  exact hm (powerProductsIndependent_of_linearIndependent hx hy m)

theorem exists_monomial_powerProductsIndependent {x u v : F} (hx : Transcendental k x) {D : ℕ} (hD : Module.finrank k⟮x⟯ F = D) (h0 : D ≠ 0) (h : k⟮u, v⟯ = ⊤) :
    ∃ w : Fin D → F, (∀ i, ∃ a ≤ D, ∃ b ≤ D, w i = u ^ a * v ^ b) ∧ ∀ m, powerProductsIndependent k x w m := by
  classical
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  have h1 : k⟮x⟯⟮u, v⟯ = ⊤ := adjoin_eq_top_of_adjoin_eq_top k h
  have h2 : Algebra.adjoin k⟮x⟯ ({u} ∪ {v}) = ⊤ := by
    rw [Set.singleton_union, ← adjoin_toSubalgebra_of_isAlgebraic fun z _ => Algebra.IsAlgebraic.isAlgebraic z, h1, top_toSubalgebra]
  have h3 := congr(Subalgebra.toSubmodule $h2)
  have hi : ∀ z : F, IsIntegral k⟮x⟯ z := fun z => .of_finite _ z
  rw [Algebra.adjoin_union_coe_submodule, ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic (hi u)) (minpoly.aeval _ u),
    ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic (hi v)) (minpoly.aeval _ v), Submodule.span_mul_span, Algebra.top_toSubmodule] at h3
  obtain ⟨s, hs, hs1, hs2⟩ := (fun t (ht : Submodule.span k⟮x⟯ t = ⊤) => ht ▸ exists_linearIndependent k⟮x⟯ t) _ h3
  let β : Module.Basis s k⟮x⟯ F := .mk hs2 (by simp [hs1])
  have : Finite s := Module.Finite.finite_basis β
  let e : s ≃ Fin D := Finite.equivFinOfCardEq (by rw [← hD, Module.finrank_eq_nat_card_basis β])
  refine ⟨fun i => e.symm i, fun i => ?_, powerProductsIndependent_of_linearIndependent hx (hs2.comp _ e.symm.injective)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hs (e.symm i).2
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at ha hb
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  exact ⟨a, ha.le.trans (hD ▸ minpoly.natDegree_le u), b, hb.le.trans (hD ▸ minpoly.natDegree_le v), hab.symm⟩
end
section
variable {k F : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_gn_of_finrank_ne_zero {x : F} (hx : Transcendental k x) (h : Module.finrank k⟮x⟯ F ≠ 0) : ∃ n, IsFunctionFieldOfGenus k F n := by
  have : FiniteDimensional k⟮x⟯ F := Module.finite_of_finrank_pos (by omega)
  have h1 : IsFunctionFieldOfGenus k (RatFunc k) (gen k (RatFunc k)) := ⟨_, inferInstance, inferInstance, rfl⟩
  let φ := RatFunc.algEquivOfTranscendental x hx
  exact exists_genus_of_finite_extension (M := k⟮x⟯) (genus_transport_of_ringEquiv (k := k) (k' := k) Function.surjective_id φ.toRingEquiv (fun c => φ.commutes c) h1)

theorem exists_pole_divisor_deg_le_finrank [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] (f : F) :
    ∃ P : Dv k F, (∀ V, 0 ≤ P V ∧ -P V ≤ ord V f) ∧ deg P ≤ Module.finrank k⟮f⟯ F := by
  by_cases h : ∃ c, algebraMap k F c = f
  · obtain ⟨c, rfl⟩ := h
    exact ⟨0, fun V => by simp [ord_const], by simp [deg_zero]⟩
  refine ⟨Finsupp.ofSupportFinite (fun V => max 0 (-ord V f)) ((ord_finite f).subset fun V hV h0 => hV (by simp [h0])),
    fun V => ⟨le_max_left _ _, neg_le.1 (le_max_right _ _)⟩, ?_⟩
  rw [deg_eq_finsum, (poleDivisorDegree_holds₂ f (transcendental_of_not_exists_algebraMap_eq h)).2]
  rfl

theorem not_powerProductsIndependent_of_finrank_le {n : ℕ} (hF : IsFunctionFieldOfGenus k F n) {x : F} {D D' : ℕ} (hx : Module.finrank k⟮x⟯ F ≤ D) (y : Fin (D + 1) → F)
    (hy : ∀ i, Module.finrank k⟮y i⟯ F ≤ D') : ¬ powerProductsIndependent k x y ((D + 1) * D' + 2) := by
  obtain ⟨_, _, _, -⟩ := hF
  intro h
  obtain ⟨P, hP, hP'⟩ := exists_pole_divisor_deg_le_finrank (k := k) x
  choose R hR hR' using fun i => exists_pole_divisor_deg_le_finrank (k := k) (y i)
  set m := (D + 1) * D' + 2 with hm
  let A : Dv k F := (m : ℤ) • P + ∑ i, R i
  have hA : deg A ≤ m * D + (D + 1) * D' := by
    have h1 : deg (∑ i, R i) = ∑ i, deg (R i) := by simp only [deg_eq_liftAddHom, map_sum]
    have h2 : ∑ i, deg (R i) ≤ ∑ _i : Fin (D + 1), (D' : ℤ) := Finset.sum_le_sum fun i _ => (hR' i).trans (by exact_mod_cast hy i)
    have h3 : deg P ≤ D := hP'.trans (by exact_mod_cast hx)
    rw [deg_add, deg_smul, h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h2
    have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℤ) m)
    linarith
  have hV : ∀ V, A V = m * P V + ∑ i, R i V := fun V => by simp [A]
  have h0 : 0 ≤ deg A := divisor_deg_nonneg₃ fun V => by
    rw [hV]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hP V).1) (Finset.sum_nonneg fun i _ => (hR i V).1)
  have hmem : ∀ p : Fin m × Fin (D + 1), x ^ p.1.1 * y p.2 ∈ RiemannRochSubspace₄ A := fun p => by
    have hne := h.ne_zero p
    refine (mem_riemannRochSpace_iff₆ A _).2 (Or.inr fun V => ?_)
    rw [ord_mul V (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), ord_pow, hV]
    have h1 : R p.2 V ≤ ∑ i, R i V := Finset.single_le_sum (f := fun i => R i V) (fun i _ => (hR i V).1) (Finset.mem_univ _)
    have h2 := mul_le_mul_of_nonneg_left (hP V).2 (Nat.cast_nonneg (α := ℤ) p.1.1)
    have h3 := mul_le_mul_of_nonneg_right (show (p.1.1 : ℤ) ≤ m by exact_mod_cast p.1.2.le) (hP V).1
    have := (hR p.2 V).2
    linarith
  have := riemannRochSpace_finiteDimensional A
  have h1 := (LinearIndependent.of_comp (RiemannRochSubspace₄ A).subtype (v := fun p : Fin m × Fin (D + 1) => (⟨_, hmem p⟩ : RiemannRochSubspace₄ A)) h).fintype_card_le_finrank
  have h2 := dim_riemannRoch_le_deg_add_one (D := A) (by linarith)
  rw [dim_eq_finrank_riemannRochSpace] at h2
  simp only [Fintype.card_prod, Fintype.card_fin] at h1
  have h3 : (m : ℤ) * (D + 1) ≤ Module.finrank k (RiemannRochSubspace₄ A) := by exact_mod_cast h1
  have h4 : (m : ℤ) = (D + 1) * D' + 2 := by exact_mod_cast hm
  linarith
end
end ProPGrothendieck.SurfaceActionLimitTower.C
