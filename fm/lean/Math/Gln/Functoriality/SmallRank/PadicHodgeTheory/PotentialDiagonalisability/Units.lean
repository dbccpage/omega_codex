import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument

open Polynomial Classical Ideal

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem unit_of_idem {T ι : Type} [CommRing T] [Fintype ι] {e : ι → T}
    (he : CompleteOrthogonalIdempotents e) {ξ : T} (hξ : ∀ v, IsUnit (1 + ξ * v)) {G : T}
    (h : ∀ i, IsUnit (Ideal.Quotient.mk (span {1 - e i, ξ}) G)) : IsUnit G := by
  have : ∀ i, ∃ t, G * (e i * t) = e i := fun i => by
    obtain ⟨t, ht⟩ := (h i).exists_right_inv
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_span_pair] at ht
    obtain ⟨u, v, ht⟩ := ht
    obtain ⟨w, hw⟩ := (hξ v).exists_right_inv
    exact ⟨t * w, by linear_combination (-e i * w) * ht + e i * hw - u * w * (he.idem i).eq⟩
  choose t ht using this
  exact IsUnit.of_mul_eq_one (∑ i, e i * t i) (by rw [Finset.mul_sum]; simp only [ht, he.complete])

theorem norm_emb_u {E : PadicCoeffField p} (σ : Sg E) (z : E) : ‖σ z‖ = ‖(z : Qp p)‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq, spectralNorm, spectralNorm,
    minpoly.algHom_eq σ σ.toRingHom.injective z, ← minpoly.algHom_eq E.val E.val.toRingHom.injective z]
  rfl

theorem norm_near_u {a b : ℂ_[p]} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  rw [← norm_sub_big h, norm_sub_rev, sub_sub_cancel]

theorem unit_holds_of_period_rings (hA : T.Ai p) (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (hD : T.DRs p) : T.Unit p := by
  intro E F hE h0 h1
  let φ : Sg E → BdRPlusWithCoefficients p (OE E) →+* ℂ_[p] := fun σ =>
    (thD p).comp ((Pi.evalRingHom _ σ).comp (cmp E hC).symm.toRingHom)
  have hφ : ∀ σ b, φ σ (cmp E hC b) = thD p (b σ) := fun σ b => by simp [φ]
  let R : Finset ℂ_[p] := Finset.univ.biUnion fun σ => (F.map (φ σ)).roots.toFinset
  have hR : ∀ a ∈ R, a ≠ 0 ∧ 1 - a ≠ 0 := fun a ha => by
    obtain ⟨σ, -, ha⟩ := Finset.mem_biUnion.1 ha
    have := (isRoot_of_mem_roots (Multiset.mem_toFinset.1 ha)).eq_zero
    constructor
    · rintro rfl
      rw [← map_zero (φ σ), eval_map_apply, map_zero] at this
      exact (h0.map (φ σ)).ne_zero this
    · intro h
      rw [← sub_eq_zero.1 h, ← map_one (φ σ), eval_map_apply] at this
      exact (h1.map (φ σ)).ne_zero this
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt (p := p))
  obtain ⟨N, hN⟩ := ((Filter.eventually_all_finset R).2 fun a ha =>
    (lim.eventually_le_const (norm_pos_iff.2 (hR a ha).1)).and
    ((lim.eventually_le_const (norm_pos_iff.2 (hR a ha).2)).and
    (lim.eventually_le_const (inv_pos.2 (norm_pos_iff.2 (hR a ha).1))))).exists
  choose b hb using fun a : ℂ_[p] => exists_padicAlgClosure_norm_sub_lt a (pow_pos (norm_p_padicComplex_pos (p := p)) (N + 1))
  have hb' : ∀ a, ‖a - b a‖ < ‖(p : ℂ_[p])‖ ^ N := fun a => (hb a).trans_le (norm_p_pow_le_norm_p_pow N.le_succ)
  let E₀ : PadicCoeffField p := E ⊔ IntermediateField.adjoin _ (R.image b : Set (Qp p))
  have : FiniteDimensional ℚ_[p] E₀ := by
    have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := (R.image b : Set (Qp p)))
      fun x _ => Algebra.IsIntegral.isIntegral x
    exact IntermediateField.finiteDimensional_sup _ _
  let E' : PadicCoeffField p := IntermediateField.normalClosure ℚ_[p] E₀ (Qp p)
  have l0 : E₀ ≤ E' := IntermediateField.le_normalClosure _
  have l : E ≤ E' := le_sup_left.trans l0
  have : ∀ (σ : Sg E') a, ∃ z : E', a ∈ R → σ z = b a := fun σ a => by
    by_cases ha : a ∈ R
    · obtain ⟨z, hz⟩ : b a ∈ σ.fieldRange := by
        rw [σ.fieldRange_of_normal]
        exact l0 ((le_sup_right : _ ≤ E₀) (IntermediateField.subset_adjoin _ _ (by simpa using ⟨a, ha, rfl⟩)))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose z hz using this
  have nz : ∀ σ, ∀ a ∈ R, ‖(z σ a : Qp p)‖ = ‖a‖ := fun σ a ha => by
    rw [← norm_emb_u σ, hz σ a ha, ← PadicComplex.norm_extends]
    exact norm_near_u ((hb' a).trans_le (hN a ha).1)
  obtain ⟨A, _, _, S, hS⟩ := exists_swissCheese_domain E' ((Finset.univ ×ˢ R).image fun x => (z x.1 x.2 : Qp p)) N (by
    intro w hw
    obtain ⟨⟨σ, a⟩, ha, rfl⟩ := Finset.mem_image.1 hw
    have ha := (Finset.mem_product.1 ha).2
    refine ⟨(z σ a).2, by rw [nz σ a ha, npQ]; exact (hN a ha).1, ?_⟩
    have := norm_emb_u σ (1 - z σ a)
    rw [map_sub, map_one, hz σ a ha] at this
    rw [npQ, show 1 - (z σ a : Qp p) = (1 - z σ a : E') from rfl, ← this, ← PadicComplex.norm_extends,
      PadicComplex.coe_eq, map_sub, map_one, norm_near_u (a := 1 - a) (b := 1 - _)]
    · exact (hN a ha).2.1
    · rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact (hb' a).trans_le (hN a ha).2.1)
  have hD := hD A S.coef
  refine ⟨A, inferInstance, inferInstance, S.res l, ?_⟩
  have he := (hC.idem E').1.map (xD S.o)
  have inv : ∀ y, IsSmallInDeRham p A 1 1 y → IsUnit (1 + y) := fun y h => by
    obtain ⟨y', -, e⟩ := hD.inv 1 y one_pos h
    exact IsUnit.of_mul_eq_one _ e
  refine unit_of_idem he (ξ := xiD p A) (fun v => inv _ ⟨0, v, by simp⟩) fun σ => ?_
  generalize hπ : Ideal.Quotient.mk (span {1 - (xD S.o ∘ eS E') σ, xiD p A}) = π
  have π1 : π (xD S.o (eS E' σ)) = 1 := by
    rw [← hπ, ← map_one (Ideal.Quotient.mk _), eq_comm, Ideal.Quotient.eq]
    exact subset_span (.inl rfl)
  have π0 : ∀ τ, π (xD S.o (eS E' τ)) = if τ = σ then 1 else 0 := fun τ => by
    split_ifs with h
    · rw [h, π1]
    · rw [← mul_one (π _), ← π1, ← map_mul, ← map_mul, (hC.idem E').1.ortho h, map_zero, map_zero]
  have πξ : π (xiD p A) = 0 := by
    rw [← hπ, Ideal.Quotient.eq_zero_iff_mem]; exact subset_span (.inr rfl)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ_[p] →+* _, ∀ b, ψ (thD p b) = π (jD p A b) :=
    ⟨_, (thD p).liftOfSurjective_comp_apply hB.surj ⟨π.comp (jD p A), by
      rw [hB.ker, span_le, Set.singleton_subset_iff]
      change π (jD p A _) = 0
      rw [jD_aD_eq_rD_iR]; exact πξ⟩⟩
  let σ₀ : Sg E := σ.comp (IntermediateField.inclusion l)
  have k1 : π.comp (xD (S.res l).o) = ψ.comp (φ σ₀) := RingHom.ext fun d => by
    obtain ⟨d, rfl⟩ := (cmp E hC).surjective d
    rw [RingHom.comp_apply, RingHom.comp_apply, hφ, hψ, cmp_apply]
    have : ∀ τ, π (xD (S.res l).o (eS E τ)) = if τ = σ₀ then 1 else 0 := fun τ => by
      rw [show (S.res l).o = S.o.comp (inc l) from rfl, ← xD_xD_eq_comp, hC.ext E E' l, map_sum, map_sum,
        Finset.sum_eq_single σ (fun τ' _ h => by split_ifs <;> simp [π0, h]) (by simp)]
      by_cases h : τ = σ₀
      · rw [if_pos h, if_pos h.symm, π1]
      · rw [if_neg h, if_neg (Ne.symm h), map_zero, map_zero]
    simp [this, xD_jD_eq_jD]
  rw [hom_eval₂, k1, ← eval₂_map, (IsAlgClosed.splits (F.map (φ σ₀))).eq_prod_roots, ← coe_eval₂RingHom,
    map_mul, map_multiset_prod]
  refine IsUnit.mul ?_ (Multiset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one ?_)
  · rw [coe_eval₂RingHom, eval₂_C]
    refine (IsUnit.mk0 _ (leadingCoeff_ne_zero.2 fun h => ?_)).map ψ
    have := eval_map_apply (p := F) (φ σ₀) 1
    rw [h, eval_zero] at this
    exact (h1.map _).ne_zero this.symm
  intro u hu
  simp only [Multiset.map_map, Multiset.mem_map, Function.comp_apply, coe_eval₂RingHom, eval₂_sub,
    eval₂_X, eval₂_C] at hu
  obtain ⟨a, ha, rfl⟩ := hu
  have ha : a ∈ R := Finset.mem_biUnion.2 ⟨σ₀, Finset.mem_univ _, Multiset.mem_toFinset.2 ha⟩
  let z' : OE E' := ⟨p ^ N * z σ a, mul_mem (pow_mem (natCast_mem _ _) _) (z σ a).2, by
    rw [norm_mul, norm_pow, npQ, nz σ a ha, ← le_div_iff₀ (norm_pos_iff.2 (hR a ha).1), one_div]
    exact (hN a ha).2.2⟩
  obtain ⟨w, hw⟩ := hS _ (Finset.mem_image.2 ⟨(σ, a), by simp [ha], rfl⟩) N z' rfl
  obtain ⟨r, hr⟩ := hA.surj ⟨(b a - a) / p ^ (N + 1), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by
    rw [norm_div, norm_pow, div_le_one (pow_pos norm_p_padicComplex_pos _), norm_sub_rev]; exact (hb a).le)⟩
  have e1 : ψ (b a) - ψ a = p ^ (N + 1) * π (coeffAinfToBdRPlus p A (iR p A r)) := by
    rw [← jD_aD_eq_rD_iR, ← hψ, hB.th_a, hr, ← map_natCast ψ, ← map_pow, ← map_mul, ← map_sub,
      mul_div_cancel₀ _ (pow_ne_zero _ p_ne_zero)]
  have e2 : π (coeffAinfToBdRPlus p A (aR p A (S.o z'))) = p ^ N * ψ (b a) := by
    obtain ⟨f, f1, f2⟩ := hB.alg
    have := congrArg (fun y => π (xD S.o y)) ((hC.idem E').2 σ z')
    simp only [map_mul, π1, mul_one, xD_rD_eq_rD_mx, xD_jD_eq_jD, Mor.morphism_map_coeff, ← hψ, ← f2, f1.1] at this
    refine this.trans ?_
    rw [show (⟨z', z'.2.1⟩ : E') = p ^ N * z σ a from rfl, map_mul, hz σ a ha, PadicComplex.coe_eq]
    simp [PadicComplex.coe_eq]
  have e3 := congrArg (fun y => π (coeffAinfToBdRPlus p A (aR p A y))) hw
  simp only [map_mul, map_sub, map_pow, map_natCast, e2] at e3
  have u1 := ((hD.p_unit.pow (N + N)).mul (inv _ ⟨aR p A w * iR p A r, 0, rfl⟩)).map π
  refine isUnit_of_mul_isUnit_right (x := π (coeffAinfToBdRPlus p A (aR p A w)) * p ^ N) ?_
  convert u1 using 1
  simp only [map_mul, map_add, map_pow, map_natCast, map_one, mul_zero, add_zero]
  change _ * (π (coeffAinfToBdRPlus p A (aR p A S.s)) - _) = _
  linear_combination e3 + π (coeffAinfToBdRPlus p A (aR p A w)) * p ^ N * e1

end
end PadicHodge
