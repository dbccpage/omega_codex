import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Families
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Quotient

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Series Covers Polynomial Module

variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [Nodal.IsFunctionRing k E]
  {G : Type} [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n g : ℕ}
  {A : Type} [CommRing A] [Algebra ℚ A]

namespace Nodal

section generator
variable {W : Cover G n A} {Δ : A[X]} {η q : Series G n A} (H : IsGenerator W Δ η)
include H

theorem mem_dualizing_sq (hq : q ∈ invariants G n A) : q ∈ W.dualizing ^ 2 ↔ ∃ p, q - poly p * η * η ∈ W.dualizing := by
  rw [sq]
  refine ⟨fun h => ?_, fun ⟨p, hp⟩ => ?_⟩
  · rw [← average_eq hq]
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ⟨p, hp⟩ ⟨q, hq⟩ =>
      ⟨p + q, by simpa only [map_add, add_mul, add_sub_add_comm] using add_mem hp hq⟩
    obtain ⟨w, hw, e⟩ := H.generates b hb
    refine (H.cyclic _ (dualizing_mul ha hw)).imp fun p hp => ?_
    simpa only [mul_sub, map_sub, ← mul_assoc, average_mul _ H.invariant, sub_mul, sub_add_sub_cancel] using
      add_mem (average_dualizing (dualizing_mul ha e)) (mul_dualizing hp H.mem)
  · simpa using add_mem (Submodule.mul_mem_mul hp (W.ring_le_dualizing W.ring.one_mem))
      (Submodule.mul_mem_mul (mul_dualizing (W.poly_mem p) H.mem) H.mem)

theorem poly_mul_sheetTrace {p : A[X]} (hp : q - poly p * η * η ∈ W.dualizing) :
    ∃ r, poly Δ * sheetTrace q = poly (p * tracePoly (poly Δ * η * η) + Δ * r) := by
  refine ⟨tracePoly (q - poly p * η * η), ?_⟩
  rw [map_add, map_mul poly, map_mul poly, ← sheetTrace_dualizing hp, ← sheetTrace_dualizing (W.ring_le_dualizing H.sq_mem)]
  simp only [map_sub, mul_assoc, sheetTrace_poly_mul]; ring

end generator

theorem quadratic_eq_map {G' : Type} [Group G'] [Fintype G'] {W : Cover G n A} {W' : Cover G' n A} {π : G' →* G} {Δ : A[X]}
    (hπ : W.IsQuotient π W') (h : W'.IsAdmissible Δ) : W'.quadratic = W.quadratic.map (Series.comap π).toLinearMap := by
  obtain ⟨η, H, H'⟩ := exists_isGenerator_comap hπ h
  rw [Cover.quadratic, inf_comm, invariants_eq_map hπ.1, Submodule.map_inf_eq_map_inf_comap, inf_comm]
  congr 1
  ext q
  refine and_congr_left fun hq => and_congr ?_ (comap_mem_degreeLE_iff hπ.1)
  refine (mem_dualizing_sq H' ((invariants_eq_map hπ.1).ge ⟨q, hq, rfl⟩)).trans (.trans ?_ (mem_dualizing_sq H hq).symm)
  simp [← comap_mem_dualizing_iff hπ, comap_poly]

namespace Gluing
open Point Rigidity
variable {X : Gluing k E} {j : Coordinate k G n E} {W : Cover G n k}

theorem exists_iteratedResidue {x : E} (hx : IsNonconstant k x) (hX : ∀ c, 0 < X.degree c) (a : Point k E → k) :
    ∃ q, (∀ P : Point k E, q ∈ P.stalk (2 * X.canonical x P)) ∧ ∀ P ∈ X.branches, P.iteratedResidue x 2 q = a P := by
  obtain ⟨q, h₁, h₂⟩ := exists_of_degree_lt (fun c => X.divisor x c + canonicalDivisor k (c.restrict x))
    (fun c => by simpa [degree_divisor hx, degree_canonicalDivisor (hx c)] using hX c) X.branches
    fun P => (a P / P.iteratedResidue x 2 (P.power (2 * X.canonical x P))) • P.power (2 * X.canonical x P)
  have (P : Point k E) : (X.divisor x P.1 + canonicalDivisor k (P.1.restrict x)) P.2 = X.canonical x P + P.ordDiff x := by
    simp [ordDiff]
  simp only [this] at h₁ h₂
  refine ⟨q, fun P => ?_, fun P e => ?_⟩
  · have := X.canonical_bounds P x
    by_cases e : P ∈ X.branches
    · exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (P.power_mem _))).1 (mem_of_le (h₁ P e))
    · exact mem_of_le (h₂ P e)
  have hK := canonical_of_mem (x := x) e
  have := (iteratedResidue_eq_zero_iff (n := 2) hx).2 (coeff_eq_zero (h₁ P e))
  rwa [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (by simp [iteratedResidue_eq_zero_iff hx, hK]), sub_eq_zero] at this

variable (X) in
theorem exists_orientation : ∃ N ⊆ X.branches, 2 * N.card = X.branches.card ∧ ∀ P ∈ X.branches, (X.partner P ∈ N ↔ P ∉ N) := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT (Point k E)
  have := X.partner_partner
  have := X.mem_branches
  refine ⟨{P ∈ X.branches | P < X.partner P}, Finset.filter_subset .., ?_, by grind⟩
  rw [two_mul, ← X.branches.card_filter_add_card_filter_not fun P => P < X.partner P]
  congr 1
  apply Finset.card_bij' (fun P _ => X.partner P) (fun P _ => X.partner P) <;> grind

theorem Presents.finrank_differentials (H : X.Presents j W) (hX : ∀ c, 0 < X.degree c) :
    2 * (finrank k (W.differentials 2) : ℤ) = 3 * ∑ c, X.degree c := by
  classical
  have hx := j.isNonconstant
  obtain ⟨V, hV⟩ : ∃ V : Submodule k E, ∀ q, q ∈ V ↔ ∀ P : Point k E, q ∈ P.stalk (2 * X.canonical j.x P) :=
    ⟨_, fun _ => Submodule.mem_iInf _⟩
  have e : V ≃ₗ[k] ∀ c, sections (2 • X.divisor j.x c) := by
    have (q : E) : q ∈ V ↔ ∀ c : Component k E, c.restrict q ∈ sections (2 • X.divisor j.x c) :=
      (hV q).trans ⟨fun h c v => by simpa [mem_stalk, valuation_apply] using h ⟨c, v⟩,
        fun h P => by simpa [mem_stalk, valuation_apply] using h P.1 P.2⟩
    let r (c : Component k E) : V →ₗ[k] sections (2 • X.divisor j.x c) :=
      c.restrict.toLinearMap.restrict fun q hq => (this q).1 hq c
    refine .ofBijective (.pi r)
      ⟨fun _ _ h => Subtype.ext (ext_restrict k fun c => congrArg Subtype.val (congrFun h c)), fun a => ?_⟩
    obtain ⟨q, hq⟩ := exists_restrict_eq fun c => (a c).1
    exact ⟨⟨q, by simp [this, hq]⟩, funext fun c => Subtype.ext (hq c)⟩
  have := Module.Finite.equiv e.symm
  have dim : 2 * (finrank k V : ℤ) = 3 * ∑ c, X.degree c + X.branches.card := by
    rw [e.finrank_eq, finrank_pi_fintype, Finset.card_eq_sum_ones, ← sum_part]
    simp only [← Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := finrank_sections_of_lt (D := 2 • X.divisor j.x c)
    rw [map_nsmul, degree_divisor hx, two_nsmul] at this
    have : X.degree c = 2 * genus k c.F - 2 + (c.part X.branches).card := rfl
    have := hX c
    omega
  obtain ⟨N, sub, card, hN⟩ := X.exists_orientation
  let F : E →ₗ[k] N → k := .pi fun P => P.1.iteratedResidue j.x 2 - (X.partner P).iteratedResidue j.x 2
  have onto : Function.Surjective (F ∘ₗ V.subtype) := fun a => by
    obtain ⟨q, h₁, h₂⟩ := exists_iteratedResidue hx hX fun P => if h : P ∈ N then a ⟨P, h⟩ else 0
    exact ⟨⟨q, (hV q).2 h₁⟩, funext fun P => by simp [F, h₂, sub P.2, hN]⟩
  have ker : W.differentials 2 = ((LinearMap.ker (F ∘ₗ V.subtype)).map V.subtype).map j.expand.toLinearMap := by
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype, ← Submodule.map_comap_eq_self (q := W.differentials 2)
      (inf_le_left.trans ((H.dualizing_pow one_le_two).trans_le LinearMap.map_le_range))]
    congr 1
    ext q
    refine (H.mem_differentials one_le_two).trans (forall_and.trans (and_congr (hV q).symm ?_))
    have := X.partner_partner
    simp [F, funext_iff, sub_eq_zero]
    grind
  have := (F ∘ₗ V.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 onto, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_coe] at this
  rw [ker, ← (Submodule.equivMapOfInjective j.expand.toLinearMap j.injective _).finrank_eq, Submodule.finrank_map_subtype_eq]
  omega

end Gluing
end Nodal

namespace Cover.IsStable
open Nodal Nodal.Point Nodal.Gluing

private theorem finrank_quadratic_closed {W : Cover G n k} {Δ : k[X]} (h : W.IsStable g Δ) :
    finrank k W.quadratic = 3 * g - 3 := by
  obtain ⟨V, hπ⟩ := W.exists_isQuotient (π := (1 : G →* Unit)) fun _ => ⟨1, rfl⟩
  obtain ⟨E, _, _, _, _, _, j, hj⟩ := exists_functionRing V
  obtain ⟨X, H, hX⟩ := (hπ.isStable h).exists_models j hj
  have := H.finrank_differentials hX.degree_pos
  rw [hX.sum_degree, Nat.card_unique] at this
  rw [quadratic_eq_map hπ h.toIsAdmissible, ← (Submodule.equivMapOfInjective _ (Nodal.comap_injective hπ.1) _).finrank_eq,
    show V.quadratic = V.differentials 2 from inf_eq_left.2 fun _ _ _ => rfl]
  omega

theorem finrank_quadratic {K : Type} [Field K] [CharZero K] {W : Cover G n K} {Δ : K[X]}
    (h : W.IsStable g Δ) : Module.finrank K W.quadratic = 3 * g - 3 := by
  rw [← finrank_baseChange (R := AlgebraicClosure K), finrank_of_isBaseChangeOf (h.quadratic_map _).2.2,
    finrank_quadratic_closed (h.map _)]

theorem rankAtStalk_quadratic {W : Cover G n A} {Δ : A[X]} (h : W.IsStable g Δ) (p : PrimeSpectrum A) :
    Module.rankAtStalk W.quadratic p = 3 * g - 3 := by
  obtain ⟨_, _, H⟩ := h.quadratic_map (algebraMap A p.asIdeal.ResidueField)
  have := charZero_of_injective_ringHom (algebraMap ℚ p.asIdeal.ResidueField).injective
  exact (rankAtStalk_eq p).trans ((finrank_of_isBaseChangeOf H).trans (h.map _).finrank_quadratic)

theorem eq_zero_of_trace {K : Type} [Field K] [CharZero K] {W : Cover G n K} {Δ : K[X]}
    (h : W.IsStable g Δ) {q : Series G n K} (hq : q ∈ W.quadratic) (h₀ : ∑ i, sheet i q = 0) : q = 0 := by
  obtain ⟨η, H⟩ := exists_isGenerator h.toIsAdmissible
  obtain ⟨p, hp⟩ := (mem_dualizing_sq H hq.2).1 hq.1.1
  obtain ⟨r, hr⟩ := poly_mul_sheetTrace H hp
  rw [show sheetTrace q = 0 from ext_sheet fun _ => h₀, mul_zero] at hr
  have := H.isCoprime.dvd_of_dvd_mul_right <| (dvd_add_left (dvd_mul_right Δ r)).1 <|
    (H.dvd_iff _).1 (hr ▸ (zero_mul η).symm ▸ W.ring.zero_mem)
  refine (h.nonspecial K (.id K)).le ⟨⟨?_, hq.2⟩, Series.degreeLE_mono (by omega) hq.1.2⟩
  simpa using add_mem hp (mul_dualizing ((H.dvd_iff p).2 this) H.mem)

theorem exists_quadratic {W : Cover G n k} {Δ : k[X]} (h : W.IsStable g Δ) (c : k → k) : ∃ q ∈ W.quadratic, ∃ Q : k[X],
    poly Δ * (Series.mk fun _ => ∑ i, sheet i q) = (poly Q : Series G n k) ∧
      ∀ a, Δ.IsRoot a → Δ.derivative.IsRoot a → Q.eval a = c a := by
  classical
  obtain ⟨E, _, _, _, _, _, j, hj⟩ := exists_functionRing W
  obtain ⟨X, H, hX⟩ := h.exists_models j hj
  obtain ⟨η, hη⟩ := exists_isGenerator h.toIsAdmissible
  obtain ⟨η, rfl⟩ := H.exists_of_mem_dualizing hη.mem
  have gen := Generates.of_isGenerator hη h.monic h.nodal hj
  obtain ⟨u, v, huv⟩ := hη.isCoprime
  obtain ⟨p₀, hp₀⟩ := exists_eval_derivative Δ.roots.toFinset (fun a => c a * v.eval a) 0
  have mem := (H.mem_dualizing_pow (f := aeval j.x p₀ * η * η) one_le_two).1 <| by
    simpa [sq, j.expand_aeval] using Submodule.mul_mem_mul (mul_dualizing (W.poly_mem p₀) hη.mem) hη.mem
  obtain ⟨q, h₁, h₂⟩ := exists_iteratedResidue j.isNonconstant hX.degree_pos (·.iteratedResidue j.x 2 (aeval j.x p₀ * η * η))
  have hq : j.expand q ∈ W.differentials 2 := (H.mem_differentials one_le_two).2 fun P =>
    ⟨h₁ P, fun e => by rw [h₂ P e, h₂ _ (partner_mem e), (mem P (H.finite P e)).2 e]⟩
  replace hq : j.expand (mean k G q) ∈ W.quadratic := ⟨mean_mem (N := (W.differentials 2).comap j.expand.toLinearMap)
    fun γ => by simpa [j.expand_smul] using smul_mem_differentials γ hq, j.expand_mem_invariants.2 (by simp)⟩
  have near (P : Nodal.Point k E) (e : P ∈ X.branches) : aeval j.x p₀ * η * η - q ∈ P.stalk (2 * X.canonical j.x P - 1) :=
    mem_of_coeff (sub_mem (mem P (H.finite P e)).1 (h₁ P)) <| by
      rw [canonical_of_mem e, ← iteratedResidue_eq_zero_iff j.isNonconstant, map_sub, h₂ P e, sub_self]
  obtain ⟨p, hp⟩ := (mem_dualizing_sq hη hq.2).1 hq.1.1
  obtain ⟨r, hr⟩ := poly_mul_sheetTrace hη hp
  refine ⟨_, hq, _, hr, fun a ha ha' => ?_⟩
  suffices p₀.eval a = p.eval a by
    replace huv := congrArg (Polynomial.eval a) huv
    simp only [eval_add, Polynomial.eval_mul, ha.eq_zero, eval_one] at huv ⊢
    rw [← this, (hp₀ a (by simpa [h.monic.ne_zero] using ha)).1]
    linear_combination c a * huv
  obtain ⟨P, e, rfl⟩ := H.one_lt_rootMultiplicity_iff.1 ((one_lt_rootMultiplicity_iff_isRoot h.monic.ne_zero).2 ⟨ha, ha'⟩)
  have fin := H.finite P e
  have pos := H.canonical_pos e
  simp only [← j.expand_aeval, ← map_mul, ← map_sub] at hp
  have : aeval j.x p₀ * η * η - mean k G q ∈ P.stalk (2 * X.canonical j.x P - 1) := sub_map_mean_mem .id fun γ => by
    simpa [smul_sub, gen.smul_eq, smul_canonical H.partner_smul] using near _ ((smul_mem_branches H.partner_smul γ⁻¹).2 e)
  have := add_mem this (mem_of_le (H.mem_dualizing.1 hp P fin).1)
  simp only [sub_add_sub_cancel, ← sub_mul, mul_mem_iff (gen.valuation_eq H.toPresents pos)] at this
  rw [← eval_aeval fin, ← eval_aeval fin]
  exact coeff_congr this

end Cover.IsStable
end MainClauses.AnabelianReciprocity.Forms.Moduli
