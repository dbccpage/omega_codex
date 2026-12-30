import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.PolynomialGrowth

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence Polynomial
open scoped Pointwise Topology
theorem exists_invariant_combination_cofinite {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {J : Subgroup X.Au} {φ : X.ValuationRings → ℂ_[p]} {κ : Type} [Fintype κ] (u : κ → ℂ_[p]) (G : κ → X.Ω) (h : ∀ k, ∀ s ∈ J, s (G k) = G k)
    (e : ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, φ V = ∑ k, u k * X.ev V (G k)) : ∃ (m : ℕ) (u : Fin m → ℂ_[p]) (G : Fin m → X.Ω), (∀ k, ∀ s ∈ J, s (G k) = G k) ∧
    ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, φ V = ∑ k, u k * X.ev V (G k) :=
  ⟨_, u ∘ (Fintype.equivFin κ).symm, G ∘ (Fintype.equivFin κ).symm, fun _ => h _, e.mono fun _ e V v =>
    (e V v).trans ((Fintype.equivFin κ).symm.sum_comp fun k => u k * X.ev V (G k)).symm⟩
theorem simplePoleFormAlgebraic_of_normOffFiniteFibres : W0 → NormOffFiniteFibres → KummerCocyclesFixedFields → FX → SimplePoleFormAlgebraic := by
  classical
  intro W yi km fx p _ X p2 t B J φ n c M a θ rc hJ co ne iv hθ
  have ht := rc.1
  obtain ⟨ι, _, s, o, γ, hs, so, gi, gj, gf, gp⟩ := polynomialGrowth_galois_of_rc km p2 rc hJ
  have sub : ∀ i, (c i).Y0 ⊆ X.PP t Bᶜ := fun i => co.2.2.2.1 ▸ Set.subset_iUnion (fun i => (c i).Y0) i
  have q := fun i => fixer_insert_eq_of_affine_or_inverse_parameter ht (c i) (co.2.1 i)
  have le := re_le rc hJ
  have et : ∀ σ ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ∀ V ∈ X.PP t Bᶜ, X.ev (σ • V) t = X.ev V t := fun σ h V v => ev_smul_eq_of_fixed h v.1 (mem_Fx_insert_Cs_iff.1 h).1 v.2.1
  obtain ⟨B, rfl⟩ := rc.2.1.exists_finset_coe
  have nd : ∀ (S : Finset (Qb p)), S ⊆ B → ∀ V ∈ X.PP t (B : Set _)ᶜ, X.ev V (aeval t (Lagrange.nodal S id)) = ∏ b ∈ S, (X.ev V t - b) ∧ ∏ b ∈ S, (X.ev V t - b) ≠ 0 := fun S h V v =>
    ⟨by rw [(aeval_mem_and_ev_aeval v.1 v.2.1 _).2, Lagrange.eval_nodal]; rfl, Finset.prod_ne_zero_iff.2 fun b m => sub_ne_zero.2 fun e => v.2.2 (e ▸ h m)⟩
  have tr : ∀ g, IsIntegral (Algebra.adjoin (Qb p) {t}) g → (∀ j ∈ J, j g = g) → ∃ r : ℂ_[p][X], ∀ V ∈ X.PP t (B : Set _)ᶜ,
      (∏ b ∈ B, (X.ev V t - b) : Qb p) * ∑ i, X.ev ((s i)⁻¹ • V) g * φ ((s i)⁻¹ • V) = r.eval (X.ev V t : ℂ_[p]) := fun g gi gf => by
    obtain ⟨m, hm⟩ := exists_growthWeight_bound_of_isIntegral gi
    refine exists_polynomial_of_polynomial_growth W yi fx p2 co M _ (fun σ h V v => ?_) fun i => ?_
    · obtain ⟨e, he⟩ := gp σ h
      rw [et σ h V v]
      refine congrArg _ (Fintype.sum_equiv e _ _ fun i => ?_).symm
      have v' := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (hs i)) v
      rw [← iv _ (he i) _ v', ← ev_smul_eq_of_fixed (le (he i)) v'.1 (gf _ (he i)) (hm _ v'.1 v'.2.1).1]
      simp [mul_smul]
    · obtain ⟨u, um, C, hu⟩ := exists_adjoin_weight_le_norm ht (c i) (co.2.1 i)
      obtain ⟨_, hu'⟩ := exists_growthWeight_bound_of_mem_adjoin um
      have u0 : ∀ V ∈ (c i).Y0, X.ev V (u ^ m) ≠ 0 ∧ u ^ m ∈ V := fun V v => by
        have k := (hu' V v.1 (sub i v).2.1).1
        refine ⟨place_ev_pow v.1 k m ▸ pow_ne_zero _ fun e => ?_, pow_mem k m⟩
        have := (two_le_growthWeight t V).trans (hu V v)
        rw [e] at this; norm_num at this
      have rb : g / u ^ m ∈ (c i).Rb := by
        refine ⟨fun V v σ h e => ?_, _, ((W.gm p X p2 (c i)).1 _ (C ^ m)).2.1 ((eventually_cofinite_ne 0).mono fun z z0 hz V v => ?_)⟩
        · rw [← q i] at h
          rw [map_div₀, gf σ (rc.2.2.2.2.2.2 V (sub i v) σ h e).1, apply_eq_self_of_mem_adjoin h (mem_adjoin_simple_of_mem_algebra_adjoin (pow_mem um m))]
        · have v : V ∈ (c i).Y0 := PP_mono (Set.singleton_subset_iff.2 (Set.mem_diff_singleton.2 ⟨hz, z0⟩)) v
          have k := hm V v.1 (sub i v).2.1
          rw [(div_mem_and_ev_div v.1 k.1 (u0 V v).2 (u0 V v).1).2, norm_div, div_le_iff₀ (norm_pos_iff.2 (u0 V v).1), place_ev_pow v.1 (hu' V v.1 (sub i v).2.1).1, norm_pow, NNReal.coe_pow, ← mul_pow]
          exact k.2.trans (pow_le_pow_left₀ (two_pos.le.trans (two_le_growthWeight t V)) (hu V v) m)
      have sg := fun l => mem_fx_insert_tau_iff.1 (q i ▸ hs l)
      refine ⟨aeval t (Lagrange.nodal (B.erase (a i)) id) * u ^ m, mul_mem (aeval_mem_adjoin_singleton _ _) (pow_mem um m),
        ∑ l, (⟨s l, (sg l).1⟩ : (c i).G) • ((M i).j (g / u ^ m) * θ i), fun V v => ?_⟩
      obtain ⟨n1, n2⟩ := nd _ (B.erase_subset (a i)) V (sub i v)
      rw [place_ev_mul v.1 (aeval_mem_and_ev_aeval v.1 (sub i v).2.1 _).1 (u0 V v).2, n1]
      refine ⟨mul_ne_zero n2 (u0 V v).1, ?_⟩
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have v' := smul_mem_Y0_of_mem_G (inv_mem (sg l).1) v
      rw [e_smul_eq_of_mem_fx_Cs (M i) (sg l).2 ⟨_, Y0_subset_Y v'⟩ V (by simp), map_mul, (M i).ej _ rb, hθ i _ v', (div_mem_and_ev_div v'.1 (hm _ v'.1 (sub i v').2.1).1 (u0 _ v').2 (u0 _ v').1).2,
        ev_smul_eq_of_fixed (inv_mem (hs l)) v.1 (apply_eq_self_of_mem_adjoin (inv_mem (hs l)) (mem_adjoin_simple_of_mem_algebra_adjoin (pow_mem um m))) (u0 V v).2, et _ (inv_mem (hs l)) V (sub i v), ← Finset.mul_prod_erase _ _ (ne i).1]
      simp only [← mul_assoc, ← coe_Qb_mul]
      congr 2
      have := (u0 V v).1
      field_simp
  choose r hr using fun k : ℕ => tr (γ ^ k) (gi.pow k) fun j h => by rw [map_pow, gf j h]
  obtain ⟨_, hm⟩ := exists_growthWeight_bound_of_isIntegral gi
  let Q : X.Ω[X] := ∏ i ∈ Finset.univ.erase o, (Polynomial.X - C (s i γ))
  let D : X.Ω := (∏ i ∈ Finset.univ.erase o, (γ - s i γ)) * aeval t (Lagrange.nodal B id)
  have D0 : D ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i m => sub_ne_zero.2 fun e => Finset.ne_of_mem_erase m (gj (by simp [so, ← e]))) (aeval_ne_zero_of_transcendental ht Lagrange.nodal_ne_zero)
  have pm : ∀ j ∈ J, ∃ e : ι ≃ ι, (∀ i, i ∈ Finset.univ.erase o ↔ e i ∈ Finset.univ.erase o) ∧ ∀ i, j (s i γ) = s (e i) γ := fun j h => by
    obtain ⟨e, he⟩ := gp j (le h)
    have k : ∀ i, j (s i γ) = s (e i) γ := fun i => by
      conv_rhs => rw [← gf _ (he i)]
      simp
    have : e o = o := gj (by simp only [← k, so]; exact gf j h)
    exact ⟨e, fun i => by nth_rw 2 [← this]; simp, k⟩
  refine exists_invariant_combination_cofinite (κ := Σ k : Fin (Fintype.card ι), Fin ((r k).natDegree + 1)) (fun x => (r x.1).coeff x.2) (fun x => Q.coeff x.1 * t ^ (x.2 : ℕ) / D) (fun x j h => ?_) ?_
  · obtain ⟨e, e1, e2⟩ := pm j h
    have : Q.map (j : X.Ω →+* X.Ω) = Q := by
      rw [Polynomial.map_prod]
      exact Finset.prod_equiv e e1 fun i _ => by simp [e2]
    rw [map_div₀, map_mul, map_pow, (mem_Fx_insert_Cs_iff.1 (le h)).1, map_mul, apply_eq_self_of_mem_adjoin (le h) (mem_adjoin_simple_of_mem_algebra_adjoin (aeval_mem_adjoin_singleton _ _)), map_prod,
      Finset.prod_equiv e e1 (g := fun i => γ - s i γ) fun i _ => by rw [map_sub, e2, gf j h]]
    congr 2
    conv_rhs => rw [← this, coeff_map]
    rfl
  filter_upwards [((W.ev p X p2).2 t ht).2.2 D D0, B.finite_toSet.compl_mem_cofinite] with z h hz V v
  have v' : V ∈ X.PP t (B : Set _)ᶜ := PP_mono (Set.singleton_subset_iff.2 hz) v
  obtain ⟨d1, d2⟩ := (valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (h V v)
  have y : ∀ i, s i γ ∈ V ∧ ∀ k, X.ev ((s i)⁻¹ • V) (γ ^ k) = X.ev V (s i γ) ^ k := fun i => by
    have k := smul_mem_PP_of_mem_Fx_insert_Cs (inv_mem (hs i)) v
    have m := (hm _ k.1 k.2.1).1
    have e := ev_smul_apply_of_fixes_c k.1 (mem_Fx_insert_Cs_iff.1 (hs i)).2 m
    have m' := (apply_mem_smul_valuationSubring_iff (s := s i)).2 m
    rw [smul_inv_smul] at e m'
    exact ⟨m', fun l => by rw [place_ev_pow k.1 m, e]⟩
  have cf := value_coeff_prod_X_sub_C v.1 (Finset.univ.erase o) (s · γ) fun i _ => (y i).1
  set Q' := ∏ i ∈ Finset.univ.erase o, (Polynomial.X - C (X.ev V (s i γ))) with hQ
  have dg : Q'.natDegree < Fintype.card ι := by
    rw [hQ, natDegree_finsetProd_X_sub_C_eq_card]; exact Finset.card_erase_lt_of_mem (Finset.mem_univ o)
  have γm := (hm V v.1 v.2.1).1
  have eD : X.ev V D = Q'.eval (X.ev V (s o γ)) * ∏ b ∈ B, (X.ev V t - b) := by
    rw [place_ev_mul v.1 (prod_mem fun i _ => sub_mem γm (y i).1) (aeval_mem_and_ev_aeval v.1 v.2.1 _).1, (nd B le_rfl V v').1, place_ev_prod v.1 _ _ fun i _ => sub_mem γm (y i).1, eval_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [place_ev_sub v.1 γm (y i).1, so]; simp
  have s1 : ∀ k : Fin (Fintype.card ι), ∑ l : Fin ((r k).natDegree + 1), (r k).coeff l * (X.ev V (Q.coeff k * t ^ (l : ℕ) / D) : ℂ_[p]) =
      ∑ i, ((Q'.coeff k * X.ev V (s i γ) ^ (k : ℕ)) * ((∏ b ∈ B, (X.ev V t - b)) / X.ev V D) : Qb p) * φ ((s i)⁻¹ • V) := fun k => by
    have := congrArg (((Q'.coeff k / X.ev V D : Qb p) : ℂ_[p]) * ·) (hr k V v')
    simp only [eval_eq_sum_range, Finset.sum_range, Finset.mul_sum] at this
    refine (Finset.sum_congr rfl fun l _ => ?_).trans (this.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
    · rw [(div_mem_and_ev_div v.1 (mul_mem (cf k).1 (pow_mem v.2.1 _)) d1 d2).2, place_ev_mul v.1 (cf k).1 (pow_mem v.2.1 _), (cf k).2, place_ev_pow v.1 v.2.1]
      simp only [coe_Qb_eq_algebraMap, map_mul, map_div₀, map_pow]; ring
    · rw [(y i).2]
      simp only [coe_Qb_eq_algebraMap, map_mul, map_div₀]; ring
  rw [Fintype.sum_sigma, Finset.sum_congr rfl fun k _ => s1 k, Finset.sum_comm]
  have sr : ∀ x, ∑ k : Fin (Fintype.card ι), Q'.coeff k * x ^ (k : ℕ) = Q'.eval x := fun x => by rw [eval_eq_sum_range' dg, Finset.sum_range]
  simp only [← Finset.sum_mul, coe_Qb_eq_algebraMap, ← map_sum, sr]
  rw [Finset.sum_eq_single o (fun i _ n => by
    rw [hQ, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨n, Finset.mem_univ i⟩) (by simp)]; simp) (by simp), ← mul_div_assoc, ← eD, div_self d2, so]
  simp
end ProPGrothendieck.PadicSimpsonCocycles
