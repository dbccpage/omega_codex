module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Fiber.Proper
public import Gln.AbcConjecture.NumberFields.Preliminaries.Analysis.LocalInverse
public import Gln.AbcConjecture.NumberFields.Preliminaries.Analysis.ConnectedComplement
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.HolomorphicBranches
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def ThetaNormalization.valueSet {M : ℕ} (N : ThetaNormalization g M) (y : BaseRing g) (w₀ : BaseIndex g → ℂ) :
    Set ℂ :=
  {v | ∃ x : baseOpen g, (∀ i, (N.form i).1 x = w₀ i) ∧ y.1 x = v}

open Classical in
def ThetaNormalization.valueEsymm {M : ℕ} (N : ThetaNormalization g M) (y : BaseRing g) (j : ℕ)
    (w₀ : BaseIndex g → ℂ) : ℂ :=
  if hf : (N.valueSet y w₀).Finite then hf.toFinset.val.esymm j else 0

private theorem form_mem_modularRingC {M : ℕ} (N : ThetaNormalization g M) (i : BaseIndex g) :
    N.form i ∈ modularRingC g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (thetaNull_mem_modularRing M a)) _

private theorem aeval_form_mem {M : ℕ} (N : ThetaNormalization g M) (p : MvPolynomial (BaseIndex g) ℂ) :
    MvPolynomial.aeval N.form p ∈ modularRingC g M :=
  Algebra.adjoin_le (Set.range_subset_iff.2 (form_mem_modularRingC N))
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

private theorem eval₂_mem {M : ℕ} (N : ThetaNormalization g M) (P : Polynomial (MvPolynomial (BaseIndex g) ℂ))
    {F : BaseRing g} (hF : F ∈ modularRingC g M) :
    P.eval₂ (MvPolynomial.aeval N.form).toRingHom F ∈ modularRingC g M := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (aeval_form_mem N _) (Subalgebra.pow_mem _ hF n)

private theorem aeval_form_apply {M : ℕ} (N : ThetaNormalization g M) (p : MvPolynomial (BaseIndex g) ℂ)
    (x : baseOpen g) : (MvPolynomial.aeval N.form p).1 x = MvPolynomial.eval (fun i => (N.form i).1 x) p := by
  change smoothRing.value x (MvPolynomial.aeval N.form p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem eval₂_apply {M : ℕ} (N : ThetaNormalization g M) (P : Polynomial (MvPolynomial (BaseIndex g) ℂ))
    (F : BaseRing g) (x : baseOpen g) :
    (P.eval₂ (MvPolynomial.aeval N.form).toRingHom F).1 x =
      (P.map (MvPolynomial.eval fun i => (N.form i).1 x)).eval (F.1 x) := by
  have h : (smoothRing.value x).toRingHom.comp (MvPolynomial.aeval N.form).toRingHom =
      MvPolynomial.eval fun i => (N.form i).1 x := RingHom.ext fun p => aeval_form_apply N p x
  change (smoothRing.value x).toRingHom _ = _
  rw [Polynomial.hom_eval₂, h, Polynomial.eval_map]
  rfl

private theorem exists_eval₂_eq_zero {M : ℕ} (N : ThetaNormalization g M) {F : BaseRing g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.form)) F) :
    ∃ P : Polynomial (MvPolynomial (BaseIndex g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.form).toRingHom F = 0 := by
  obtain ⟨p, hp, hpF⟩ := hF
  have hind : AlgebraicIndependent ℂ N.form := N.algebraicIndependent
  let e := hind.aevalEquiv
  refine ⟨p.map e.symm.toAlgHom.toRingHom, fun h => hp (Polynomial.map_injective _ e.symm.injective
    (h.trans (Polynomial.map_zero _).symm)), ?_⟩
  have he : (MvPolynomial.aeval N.form).toRingHom.comp e.symm.toAlgHom.toRingHom =
      algebraMap (Algebra.adjoin ℂ (Set.range N.form)) (BaseRing g) := by
    refine RingHom.ext fun a => ?_
    have := hind.algebraMap_aevalEquiv (e.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rw [Polynomial.eval₂_map, he, ← Polynomial.aeval_def, hpF]

private theorem exists_ne_zero_of_ne_zero {M : ℕ} (N : ThetaNormalization g M) {F : BaseRing g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.form)) F) (hF0 : F ≠ 0) :
    ∃ q : MvPolynomial (BaseIndex g) ℂ, q ≠ 0 ∧
      ∀ x : baseOpen g, MvPolynomial.eval (fun i => (N.form i).1 x) q ≠ 0 → F.1 x ≠ 0 := by
  obtain ⟨P, hP, hPF⟩ := exists_eval₂_eq_zero N hF
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  rw [map_zero, sub_zero] at hPQ hQ
  have hQF : Q.eval₂ (MvPolynomial.aeval N.form).toRingHom F = 0 := by
    rw [hPQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hPF
    exact (mul_eq_zero.1 hPF).resolve_left (pow_ne_zero _ hF0)
  refine ⟨Q.coeff 0, fun h => hQ (Polynomial.X_dvd_iff.2 h), fun x hx hFx => hx ?_⟩
  have h := eval₂_apply N Q F x
  rw [hQF, hFx, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h.symm

private theorem exists_eval₂_derivative_ne_zero {M : ℕ} (N : ThetaNormalization g M) {F : BaseRing g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.form)) F) :
    ∃ P : Polynomial (MvPolynomial (BaseIndex g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.form).toRingHom F = 0 ∧
      P.derivative.eval₂ (MvPolynomial.aeval N.form).toRingHom F ≠ 0 := by
  classical
  have hex : ∃ n, ∃ P : Polynomial (MvPolynomial (BaseIndex g) ℂ), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval N.form).toRingHom F = 0 ∧ P.natDegree = n := by
    obtain ⟨P, hP, hPF⟩ := exists_eval₂_eq_zero N hF
    exact ⟨_, P, hP, hPF, rfl⟩
  obtain ⟨P, hP, hPF, hPn⟩ := Nat.find_spec hex
  refine ⟨P, hP, hPF, fun hD => ?_⟩
  by_cases hd : P.natDegree = 0
  · have hinj : Function.Injective (MvPolynomial.aeval N.form) := N.algebraicIndependent
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at hPF
    have h0 : P.coeff 0 = 0 := hinj (hPF.trans (map_zero _).symm)
    exact hP (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])
  · have h1 := Nat.find_min' hex ⟨P.derivative, Polynomial.derivative_ne_zero.2 hd, hD, rfl⟩
    have h2 := Polynomial.natDegree_derivative_lt hd
    omega

private theorem derivation_aeval (D : Derivation ℂ (BaseRing g) (BaseRing g)) (f : BaseIndex g → BaseRing g)
    (P : MvPolynomial (BaseIndex g) ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem derivation_eval₂ {M : ℕ} (N : ThetaNormalization g M) (D : Derivation ℂ (BaseRing g) (BaseRing g))
    (P : Polynomial (MvPolynomial (BaseIndex g) ℂ)) (z : BaseRing g) :
    D (P.eval₂ (MvPolynomial.aeval N.form).toRingHom z) =
      P.derivative.eval₂ (MvPolynomial.aeval N.form).toRingHom z * D z +
        ∑ i, (P.sum fun n a => z ^ n * MvPolynomial.aeval N.form (MvPolynomial.pderiv i a)) * D (N.form i) := by
  have hder : P.derivative.eval₂ (MvPolynomial.aeval N.form).toRingHom z =
      P.sum fun n a => MvPolynomial.aeval N.form a * n * z ^ (n - 1) := by
    rw [Polynomial.derivative_apply, Polynomial.eval₂_sum]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  rw [hder, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.leibniz,
    Derivation.leibniz_pow, derivation_aeval, smul_eq_mul, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem exists_jacobian_ne_zero {M : ℕ} (N : ThetaNormalization g M)
    (halg : ∀ F ∈ modularRingC g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.form)) F) (f : Frame g M)
    (hf : frameForm M f ≠ 0) : ∃ q : MvPolynomial (BaseIndex g) ℂ, q ≠ 0 ∧
      ∀ x : baseOpen g, MvPolynomial.eval (fun i => (N.form i).1 x) q ≠ 0 → (smoothRing.jacobian N.form).1 x ≠ 0 := by
  have hθ : ∀ s, thetaNull M (f s) ∈ modularRingC g M := fun s => Algebra.subset_adjoin (thetaNull_mem_modularRing M _)
  choose P _ hPz hPd using fun s => exists_eval₂_derivative_ne_zero N (halg _ (hθ s))
  choose q hq0 hq using fun s => exists_ne_zero_of_ne_zero N (halg _ (eval₂_mem N (P s).derivative (hθ s))) (hPd s)
  obtain ⟨q₀, hq₀0, hq₀⟩ := exists_ne_zero_of_ne_zero N (halg _ (Algebra.subset_adjoin (frameForm_mem_modularRing M f))) hf
  refine ⟨q₀ * ∏ s, q s, mul_ne_zero hq₀0 (Finset.prod_ne_zero_iff.2 fun s _ => hq0 s), fun x hx hJ => ?_⟩
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  let e : BaseIndex g → BaseRing g := fun s => (P s).derivative.eval₂ (MvPolynomial.aeval N.form).toRingHom (thetaNull M (f s))
  let c : Matrix (BaseIndex g) (BaseIndex g) (BaseRing g) := Matrix.of fun s i =>
    -((P s).sum fun n a => thetaNull M (f s) ^ n * MvPolynomial.aeval N.form (MvPolynomial.pderiv i a))
  have hmat : Matrix.diagonal e * Matrix.of (fun s t => smoothRing.derivation (baseOpen g) (Pi.single t 1) (thetaNull M (f s))) =
      c * Matrix.of (fun i t => smoothRing.derivation (baseOpen g) (Pi.single t 1) (N.form i)) := by
    refine Matrix.ext fun s t => ?_
    have h := derivation_eval₂ N (smoothRing.derivation (baseOpen g) (Pi.single t 1)) (P s) (thetaNull M (f s))
    rw [hPz s, map_zero] at h
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.of_apply, c, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h.symm
  have hv := congrArg (smoothRing.value x) (congrArg Matrix.det hmat)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul, map_prod] at hv
  change _ * (smoothRing.jacobian fun s => thetaNull M (f s)).1 x = _ * (smoothRing.jacobian N.form).1 x at hv
  rw [hJ, mul_zero, mul_eq_zero, Finset.prod_eq_zero_iff] at hv
  rcases hv with ⟨s, -, hs⟩ | hθx
  · exact hq s x (hx.2 s (Finset.mem_univ s)) hs
  · apply hq₀ x hx.1
    change smoothRing.value x (modularJacobian fun s => thetaNull M (f s)) = 0
    rw [modularJacobian, map_smul, map_mul]
    change _ • (_ * (smoothRing.jacobian fun s => thetaNull M (f s)).1 x) = 0
    rw [hθx, mul_zero, smul_zero]

private theorem exists_frameForm_ne_zero_of_levelGood {M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    ∃ f : Frame g M, frameForm M f ≠ 0 := by
  obtain ⟨K, -, hK⟩ := exists_exp_le_norm_frameJacobian_of_analyticGood g hL.pos_c
  obtain ⟨C, hC, hCJ⟩ := hK M hL.pos hL.analyticGood
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.reducesTo le_rfl (siegelMatrix t) ht
  have hpos := lt_of_lt_of_le (mul_pos hC (Real.exp_pos _)) (hCJ _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, frameJacobian M (Γ.act (siegelMatrix t)) f ≠ 0 := by
    by_contra! H
    rw [show frameJacobian M (Γ.act (siegelMatrix t)) = 0 from funext H, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hκ⟩ := exists_baseOpen hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h1 := frameForm_apply M f x
  rw [h0, hκ, hx, one_pow, one_mul] at h1
  exact h1.symm

private theorem exists_frameForm_ne_zero (h : ExactReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∃ f : Frame g M, frameForm M f ≠ 0 := by
  obtain ⟨c, M₀, hL⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hM hM0 h4 => exists_frameForm_ne_zero_of_levelGood (hL M hM hM0 h4)⟩

theorem ThetaNormalization.exists_valueSet_of_levelGood {M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    ∀ (N : ThetaNormalization g M) (y : BaseRing g), y ∈ modularRingC g M →
      ∃ (δ : MvPolynomial (BaseIndex g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.valueSet y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.valueEsymm y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.valueEsymm y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  intro N y hy
  have halg : ∀ F ∈ modularRingC g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.form)) F :=
    fun F hF => ThetaNormalization.isAlgebraic_of_mem_of_levelGood hL N F hF
  obtain ⟨δ₀, hδ₀, hprop⟩ := ThetaNormalization.exists_proper_of_levelGood hL N
  obtain ⟨C, D, hCD⟩ := ThetaNormalization.exists_norm_le_of_levelGood hL N y hy
  obtain ⟨f, hf⟩ := exists_frameForm_ne_zero_of_levelGood hL
  obtain ⟨qJ, hqJ0, hqJ⟩ := exists_jacobian_ne_zero N halg f hf
  obtain ⟨P, hP0, hPy, hPd⟩ := exists_eval₂_derivative_ne_zero N (halg y hy)
  obtain ⟨qd, hqd0, hqd⟩ := exists_ne_zero_of_ne_zero N (halg _ (eval₂_mem N P.derivative hy)) hPd
  have hδ : δ₀ * P.leadingCoeff * qd * qJ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hδ₀ (Polynomial.leadingCoeff_ne_zero.2 hP0)) hqd0) hqJ0
  have hUf : ∀ w₀ : BaseIndex g → ℂ, MvPolynomial.eval w₀ (δ₀ * P.leadingCoeff * qd * qJ) ≠ 0 →
      MvPolynomial.eval w₀ δ₀ ≠ 0 ∧ MvPolynomial.eval w₀ P.leadingCoeff ≠ 0 ∧
        MvPolynomial.eval w₀ qd ≠ 0 ∧ MvPolynomial.eval w₀ qJ ≠ 0 := by
    intro w₀ hw₀
    simp only [map_mul, mul_ne_zero_iff] at hw₀
    exact ⟨hw₀.1.1.1, hw₀.1.1.2, hw₀.1.2, hw₀.2⟩
  have hVS : ∀ w₀, N.valueSet y w₀ = fiberValues (fun x i => (N.form i).1 x) y.1 w₀ := fun w₀ =>
    Set.ext fun v => by simp only [ThetaNormalization.valueSet, fiberValues, Set.mem_ofPred_eq, funext_iff]
  have hU := isConnected_setOf_eval_ne_zero hδ
  obtain ⟨K, hK, hdiff⟩ := exists_card_fiberValues (fun x i => (N.form i).1 x) y.1
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) hU.isPreconnected hU.nonempty P
    (fun x => by rw [← eval₂_apply N P y x, hPy]; rfl)
    (fun w₀ hw₀ h0 => (hUf w₀ hw₀).2.1 (by simpa [Polynomial.coeff_map] using congrArg (·.coeff P.natDegree) h0))
    (fun x hx => by rw [Polynomial.derivative_map, ← eval₂_apply N P.derivative y x]; exact hqd x (hUf _ hx).2.2.1)
    (fun x hx => by
      obtain ⟨r, ψ, hr, hψd, hψ0, hψ⟩ := smoothRing.exists_localInverse N.form x (hqJ x (hUf _ hx).2.2.2)
      refine ⟨r, hr, fun v => smoothRing.extend y (ψ v), fun v hv =>
        (smoothRing.differentiableAt_extend y (hψ v hv).1).comp_differentiableWithinAt v (hψd v hv), ?_, ?_⟩
      · change smoothRing.extend y (ψ fun i => (N.form i).1 x) = y.1 x
        rw [hψ0]
        exact smoothRing.extend_coe y x
      · intro u hu
        obtain ⟨hu', hψu⟩ := hψ u hu
        exact ⟨⟨ψ u, hu'⟩, funext hψu, (smoothRing.extend_coe y ⟨ψ u, hu'⟩).symm⟩)
    (fun w₀ hw₀ s hs => by
      obtain ⟨x₀, φ, hφ, hF⟩ := hprop w₀ (hUf w₀ hw₀).1 s hs
      exact ⟨x₀, funext fun i => tendsto_nhds_unique (hF _ (form_mem_modularRingC N i))
        ((tendsto_pi_nhds.1 hs i).comp hφ.tendsto_atTop), φ, hφ, hF y hy⟩)
  have hfin : ∀ w₀, (fiberValues (fun x i => (N.form i).1 x) y.1 w₀).Finite → (N.valueSet y w₀).Finite :=
    fun w₀ hf => by rw [hVS]; exact hf
  have htf : ∀ w₀ (h1 : (N.valueSet y w₀).Finite) (hf : (fiberValues (fun x i => (N.form i).1 x) y.1 w₀).Finite),
      h1.toFinset = hf.toFinset := fun w₀ h1 hf => Finset.ext fun v => by
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, hVS]
  refine ⟨_, K, hδ, fun w₀ hw₀ => ?_, fun j => hdiff j _ fun w₁ _ hf => ?_, fun j => ?_⟩
  · obtain ⟨hf, hc⟩ := hK w₀ hw₀
    exact ⟨hfin w₀ hf, by rw [htf _ _ hf, hc]⟩
  · rw [ThetaNormalization.valueEsymm, dite_eq_left (hfin w₁ hf), htf _ _ hf]
  · refine ⟨K.choose j * max C 0 ^ j, D * j, fun w₀ hw₀ => ?_⟩
    obtain ⟨hf, hc⟩ := hK w₀ hw₀
    rw [ThetaNormalization.valueEsymm, dite_eq_left (hfin w₀ hf), htf _ _ hf]
    have hb : ∀ v ∈ hf.toFinset, ‖v‖ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
      intro v hv
      rw [Set.Finite.mem_toFinset] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      calc ‖y.1 x‖ ≤ C * (1 + ‖fun i => (N.form i).1 x‖) ^ D := hCD x
        _ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
          rw [show (fun i => (N.form i).1 x) = w₀ from hx]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc _ ≤ (hf.toFinset.card.choose j : ℝ) * (max C 0 * (1 + ‖w₀‖) ^ D) ^ j := norm_esymm_le _ j hb
      _ = _ := by rw [hc, mul_pow, ← pow_mul, mul_assoc]

theorem ThetaNormalization.exists_valueSet (h : ExactReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : ThetaNormalization g M) (y : BaseRing g), y ∈ modularRingC g M →
      ∃ (δ : MvPolynomial (BaseIndex g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.valueSet y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.valueEsymm y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.valueEsymm y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  obtain ⟨c, M₀, hL⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hM hM0 h4 => ThetaNormalization.exists_valueSet_of_levelGood (hL M hM hM0 h4)⟩

end AbcNumberFields.ThetaHeights
