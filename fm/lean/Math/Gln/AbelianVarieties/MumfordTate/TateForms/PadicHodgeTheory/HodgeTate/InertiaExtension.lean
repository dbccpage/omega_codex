import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n} {p : ℕ} [Fact p.Prime]

theorem pow_card_le_norm_multiset_prod {F : Type*} [NormedField F] (s : Multiset F) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x ∈ s, ε ≤ ‖x‖) : ε ^ Multiset.card s ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h a (by simp)) (ih fun x hx => h x (by simp [hx])) (pow_nonneg hε _)
      (norm_nonneg _)

theorem denseRange_place (e : Qb →+* PadicAlgCl p) : DenseRange e := by
  haveI : IsAlgClosed Qb := IsAlgClosure.isAlgClosed ℚ
  rw [Metric.denseRange_iff]
  intro a ε hε
  have hfm : (minpoly ℚ_[p] a).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral a)
  obtain ⟨d, hd⟩ : ∃ d, (minpoly ℚ_[p] a).natDegree = d := ⟨_, rfl⟩
  have hMpos : (0 : ℝ) < (1 + ‖a‖) ^ d := pow_pos (by linarith [norm_nonneg a]) _
  have hδ : 0 < ε ^ d / (2 * (d + 1) * (1 + ‖a‖) ^ d) := by positivity
  choose q hq using fun i : ℕ => Padic.rat_dense (p := p) ((minpoly ℚ_[p] a).coeff i) hδ
  have hdeg : (∑ i ∈ Finset.range d, Polynomial.C (q i) * Polynomial.X ^ i).degree < (d : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_)
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 hi)
  set g : Polynomial ℚ := Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (q i) * Polynomial.X ^ i
    with hg
  have hgm : g.Monic := Polynomial.monic_X_pow_add hdeg
  have hgd : g.natDegree = d := by
    rw [hg, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  set gQ := g.map (algebraMap ℚ Qb) with hgQ
  have hgQm : gQ.Monic := hgm.map _
  have hgQd : gQ.natDegree = d := by rw [hgQ, Polynomial.natDegree_map, hgd]
  have hprod : (gQ.roots.map fun r => Polynomial.X - Polynomial.C r).prod = gQ :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hgQm
      IsAlgClosed.card_roots_eq_natDegree
  have hmap : gQ.map e = g.map (algebraMap ℚ (PadicAlgCl p)) := by
    rw [hgQ, Polynomial.map_map]
    congr 1
    exact RingHom.ext_rat _ _
  have heval1 : (g.map (algebraMap ℚ (PadicAlgCl p))).eval a =
      (gQ.roots.map fun r => a - e r).prod := by
    conv_lhs => rw [← hmap, ← hprod]
    simp [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
      Function.comp_def]
  have heval2 : (g.map (algebraMap ℚ (PadicAlgCl p))).eval a =
      ∑ i ∈ Finset.range d, algebraMap ℚ_[p] (PadicAlgCl p)
        ((q i : ℚ_[p]) - (minpoly ℚ_[p] a).coeff i) * a ^ i := by
    have h0 := minpoly.aeval ℚ_[p] a
    rw [hfm.as_sum, hd] at h0
    rw [hg]
    simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      map_sub, map_ratCast, eq_ratCast, sub_mul, Finset.sum_sub_distrib] at h0 ⊢
    linear_combination h0
  have hbound : ‖(g.map (algebraMap ℚ (PadicAlgCl p))).eval a‖ < ε ^ d := by
    rw [heval2]
    calc _ ≤ ∑ i ∈ Finset.range d, ‖algebraMap ℚ_[p] (PadicAlgCl p)
            ((q i : ℚ_[p]) - (minpoly ℚ_[p] a).coeff i) * a ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range d, ε ^ d / (2 * (d + 1) * (1 + ‖a‖) ^ d) * (1 + ‖a‖) ^ d := by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_mul, norm_pow, PadicAlgCl.norm_extends, norm_sub_rev]
          apply mul_le_mul (hq i).le _ (by positivity) hδ.le
          calc ‖a‖ ^ i ≤ (1 + ‖a‖) ^ i := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
            _ ≤ (1 + ‖a‖) ^ d :=
              pow_le_pow_right₀ (by linarith [norm_nonneg a]) (Finset.mem_range.1 hi).le
      _ < ε ^ d := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hεd : 0 < ε ^ d := by positivity
          have h2 : ε ^ d / (2 * (d + 1) * (1 + ‖a‖) ^ d) * (1 + ‖a‖) ^ d =
              ε ^ d / (2 * (d + 1)) := by
            rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hMpos.ne']
          rw [h2, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
          nlinarith [mul_nonneg hεd.le (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  by_contra hcon
  push_neg at hcon
  have hge : ε ^ d ≤ ‖(g.map (algebraMap ℚ (PadicAlgCl p))).eval a‖ := by
    rw [heval1]
    have := pow_card_le_norm_multiset_prod (gQ.roots.map fun r => a - e r) hε.le (by
      intro x hx
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
      rw [← dist_eq_norm]
      exact hcon r)
    rwa [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hgQd] at this
  linarith

theorem ringEquiv_apply_mem_algebraicNumbers (σ : ℂ ≃+* ℂ) {x : ℂ} (hx : x ∈ Qb) : σ x ∈ Qb := by
  rw [mem_algebraicClosure_iff] at hx ⊢
  exact hx.algHom (σ.toRingHom.toRatAlgHom)

noncomputable def restrictToAlgebraicNumbers (σ : ℂ ≃+* ℂ) : Qb ≃+* Qb where
  toFun x := ⟨σ x, ringEquiv_apply_mem_algebraicNumbers σ x.2⟩
  invFun x := ⟨σ.symm x, ringEquiv_apply_mem_algebraicNumbers σ.symm x.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem norm_restrictToAlgebraicNumbers_of_inert {e : Qb →+* PadicAlgCl p} {σ : ℂ ≃+* ℂ} (h : Inert e σ) (z : Qb) :
    ‖e (restrictToAlgebraicNumbers σ z)‖ = ‖e z‖ := by
  set τ := restrictToAlgebraicNumbers σ with hτ
  have ball : ∀ w : Qb, ‖e w‖ ≤ 1 → ‖e (τ w)‖ ≤ 1 := by
    intro w hw
    have h1 := h w (τ w) rfl hw
    calc ‖e (τ w)‖ = ‖(e (τ w) - e w) + e w‖ := by rw [sub_add_cancel]
      _ ≤ max ‖e (τ w) - e w‖ ‖e w‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le h1.le hw
  have hp : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
      Padic.norm_p]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnc : ∀ (u : Qb) (n : ℕ) (k : ℤ),
      ‖e (u ^ n * (p : Qb) ^ (k + 1))‖ = ‖e u‖ ^ n / (p : ℝ) ^ (k + 1) := by
    intro u n k
    rw [map_mul, map_pow, map_zpow₀, map_natCast, norm_mul, norm_pow, norm_zpow, hp, _root_.inv_zpow,
      div_eq_mul_inv]
  have le : ∀ w : Qb, ‖e (τ w)‖ ≤ ‖e w‖ := by
    intro w
    by_contra hlt
    push_neg at hlt
    have hw : w ≠ 0 := by
      rintro rfl
      simp at hlt
    have hA : 0 < ‖e w‖ := norm_pos_iff.2 ((map_ne_zero e).2 hw)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p : ℝ) ((one_lt_div hA).2 hlt)
    obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow (pow_pos hA n) hp1
    rw [div_pow, lt_div_iff₀ (pow_pos hA n)] at hn
    have hBn : (p : ℝ) ^ (k + 1) < ‖e (τ w)‖ ^ n := by
      rw [zpow_add_one₀ hp0.ne']
      nlinarith [mul_lt_mul_of_pos_right hk1 hp0]
    have hτc : τ (w ^ n * (p : Qb) ^ (k + 1)) = (τ w) ^ n * (p : Qb) ^ (k + 1) := by
      rw [map_mul, map_pow, map_zpow₀, map_natCast]
    have hle1 : ‖e (w ^ n * (p : Qb) ^ (k + 1))‖ ≤ 1 := by
      rw [hnc, div_le_one (zpow_pos hp0 _)]
      exact hk2
    have := ball _ hle1
    rw [hτc, hnc, div_le_one (zpow_pos hp0 _)] at this
    linarith
  by_cases hz : z = 0
  · simp [hz]
  apply le_antisymm (le z)
  have h2 := le z⁻¹
  simp only [map_inv₀, norm_inv] at h2
  have hA : 0 < ‖e z‖ := norm_pos_iff.2 ((map_ne_zero e).2 hz)
  have hB : 0 < ‖e (τ z)‖ := norm_pos_iff.2 ((map_ne_zero e).2 ((map_ne_zero τ).2 hz))
  exact (inv_le_inv₀ hB hA).1 h2

theorem padicAlgCl_norm_aut_apply (s : Gp p) (a : PadicAlgCl p) : ‖s a‖ = ‖a‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq, spectralNorm, spectralNorm,
    minpoly.algEquiv_eq]

theorem exists_galois_extending_of_inert {e : Qb →+* PadicAlgCl p} {σ : ℂ ≃+* ℂ} (h : Inert e σ) :
    ∃ s : Gp p, ∀ x : Qb, s (e x) = e (restrictToAlgebraicNumbers σ x) := by
  set τ := restrictToAlgebraicNumbers σ with hτ
  have hbE : Function.Bijective e.rangeRestrict :=
    ⟨fun x y hxy => e.injective (congrArg Subtype.val hxy), e.rangeRestrict_surjective⟩
  let E : Qb ≃+* e.range := RingEquiv.ofBijective e.rangeRestrict hbE
  let i : e.range →+* ℂ_[p] := UniformSpace.Completion.coeRingHom.comp e.range.subtype
  let fR : e.range →+* ℂ_[p] :=
    UniformSpace.Completion.coeRingHom.comp (e.comp (τ.toRingHom.comp E.symm.toRingHom))
  have ue : IsUniformInducing i :=
    IsUniformInducing.comp (UniformSpace.Completion.isUniformInducing_coe (α := PadicAlgCl p))
      (isUniformInducing_val _)
  have hdR : DenseRange (Subtype.val : e.range → PadicAlgCl p) := by
    have hr : Set.range (Subtype.val : e.range → PadicAlgCl p) = Set.range e := by
      ext y
      simp [RingHom.mem_range]
    rw [DenseRange, hr]
    exact denseRange_place e
  have dr0 : DenseRange (((↑) : PadicAlgCl p → ℂ_[p]) ∘ (Subtype.val : e.range → PadicAlgCl p)) :=
    DenseRange.comp (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)) hdR
      (UniformSpace.Completion.continuous_coe (α := PadicAlgCl p))
  have dr : DenseRange i := dr0
  have h1 : ∀ z : Qb, fR (E z) = ((e (τ z) : PadicAlgCl p) : ℂ_[p]) := by
    intro z
    show ((e (τ (E.symm (E z))) : PadicAlgCl p) : ℂ_[p]) = _
    rw [RingEquiv.symm_apply_apply]
  have hfuc : UniformContinuous fR := by
    refine Isometry.uniformContinuous (Isometry.of_dist_eq fun x y => ?_)
    obtain ⟨x', rfl⟩ := E.surjective x
    obtain ⟨y', rfl⟩ := E.surjective y
    rw [h1, h1]
    change dist ((e (τ x') : PadicAlgCl p) : ℂ_[p]) ((e (τ y') : PadicAlgCl p) : ℂ_[p]) =
      dist (e x') (e y')
    rw [UniformSpace.Completion.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub,
      ← map_sub, hτ, norm_restrictToAlgebraicNumbers_of_inert h]
  let sh : ℂ_[p] →+* ℂ_[p] := IsDenseInducing.extendRingHom ue dr hfuc
  have hsh : ∀ z : Qb, sh ((e z : PadicAlgCl p) : ℂ_[p]) = ((e (τ z) : PadicAlgCl p) : ℂ_[p]) := by
    intro z
    have := IsDenseInducing.extend_eq (ue.isDenseInducing dr) hfuc.continuous (E z)
    rw [h1] at this
    exact this
  have hshc : Continuous sh := (uniformContinuous_uniformly_extend ue dr hfuc).continuous
  have hfix : sh.comp (UniformSpace.Completion.coeRingHom.comp (algebraMap ℚ_[p] (PadicAlgCl p))) =
      UniformSpace.Completion.coeRingHom.comp (algebraMap ℚ_[p] (PadicAlgCl p)) := by
    have hc : Continuous (UniformSpace.Completion.coeRingHom.comp
        (algebraMap ℚ_[p] (PadicAlgCl p)) : ℚ_[p] → ℂ_[p]) :=
      UniformSpace.Completion.continuous_coeRingHom.comp
        (continuous_algebraMap ℚ_[p] (PadicAlgCl p))
    apply DFunLike.coe_injective
    apply (Padic.denseRange_ratCast (p := p)).equalizer (hshc.comp hc) hc
    funext q
    simp [map_ratCast]
  have hroot : ∀ a : PadicAlgCl p, ∃ b : PadicAlgCl p, sh (a : ℂ_[p]) = (b : ℂ_[p]) := by
    intro a
    have hFm : ((minpoly ℚ_[p] a).map (algebraMap ℚ_[p] (PadicAlgCl p))).Monic :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral a)).map _
    have hFprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hFm
      IsAlgClosed.card_roots_eq_natDegree
    have h0 : (minpoly ℚ_[p] a).eval₂ (algebraMap ℚ_[p] (PadicAlgCl p)) a = 0 := by
      rw [← Polynomial.aeval_def]
      exact minpoly.aeval ℚ_[p] a
    have h1 : sh (UniformSpace.Completion.coeRingHom
        ((minpoly ℚ_[p] a).eval₂ (algebraMap ℚ_[p] (PadicAlgCl p)) a)) = 0 := by
      rw [h0, map_zero, map_zero]
    rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, hfix, ← Polynomial.eval_map,
      ← Polynomial.map_map, ← hFprod, Polynomial.map_multiset_prod,
      Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at h1
    simp only [Multiset.map_map, Function.comp_apply, Multiset.mem_map, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at h1
    obtain ⟨b, -, hb⟩ := h1
    exact ⟨b, sub_eq_zero.1 hb⟩
  choose sf hsf using hroot
  have hinj : Function.Injective ((↑) : PadicAlgCl p → ℂ_[p]) :=
    UniformSpace.Completion.coe_injective (α := PadicAlgCl p)
  let s1 : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p :=
    { toFun := sf
      map_one' := hinj (by rw [← hsf, UniformSpace.Completion.coe_one, map_one])
      map_mul' := fun x y => hinj (by
        rw [← hsf, UniformSpace.Completion.coe_mul, UniformSpace.Completion.coe_mul, map_mul,
          hsf, hsf])
      map_zero' := hinj (by
        rw [← hsf, UniformSpace.Completion.coe_zero, map_zero])
      map_add' := fun x y => hinj (by
        rw [← hsf, UniformSpace.Completion.coe_add, UniformSpace.Completion.coe_add, map_add,
          hsf, hsf])
      commutes' := fun c => hinj (by
        rw [← hsf]
        exact RingHom.congr_fun hfix c) }
  have hbij : Function.Bijective s1 := Algebra.IsAlgebraic.algHom_bijective s1
  refine ⟨AlgEquiv.ofBijective s1 hbij, fun x => hinj ?_⟩
  show ((sf (e x) : PadicAlgCl p) : ℂ_[p]) = _
  rw [← hsf, hsh]

theorem Inert.extend {e : Qb →+* PadicAlgCl p} {σ : ℂ ≃+* ℂ} (h : Inert e σ) :
    ∃ s : Gp p, Ine s ∧ ∀ x y : Qb, (y : ℂ) = σ x → e y = s (e x) := by
  obtain ⟨s, hs⟩ := exists_galois_extending_of_inert h
  refine ⟨s, fun a ha => ?_, fun x y hxy => ?_⟩
  · obtain ⟨r, hr⟩ := Metric.denseRange_iff.1 (denseRange_place e) a (1 / 2) (by norm_num)
    rw [dist_eq_norm] at hr
    have hr1 : ‖e r‖ ≤ 1 := by
      calc ‖e r‖ = ‖a + (e r - a)‖ := by ring_nf
        _ ≤ max ‖a‖ ‖e r - a‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le ha (by rw [norm_sub_rev]; linarith)
    have h2 := h r (restrictToAlgebraicNumbers σ r) rfl hr1
    have h3 : s a - a = s (a - e r) + ((e (restrictToAlgebraicNumbers σ r) - e r) + (e r - a)) := by
      rw [map_sub, hs]
      ring
    rw [h3]
    calc ‖s (a - e r) + ((e (restrictToAlgebraicNumbers σ r) - e r) + (e r - a))‖
        ≤ max ‖s (a - e r)‖ ‖(e (restrictToAlgebraicNumbers σ r) - e r) + (e r - a)‖ :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ max ‖s (a - e r)‖ (max ‖e (restrictToAlgebraicNumbers σ r) - e r‖ ‖e r - a‖) :=
          max_le_max le_rfl (IsUltrametricDist.norm_add_le_max _ _)
      _ < 1 := by
        rw [padicAlgCl_norm_aut_apply, norm_sub_rev (e r) a]
        exact max_lt (by linarith) (max_lt h2 (by linarith))
  · have hy : y = restrictToAlgebraicNumbers σ x := Subtype.ext hxy
    rw [hs, hy]

end MumfordTateTateForms
