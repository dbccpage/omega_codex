import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries TrivSqZeroExt Matrix
open scoped MvPowerSeries.WithPiTopology
theorem exists_pow_eigenvectors_of_all_pow {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : Module.End K V) :
    ∃ M ≠ 0, ∃ S : Finset K, ∀ N ≠ 0, ∀ v (a : K), (T ^ N) v = a • v → ∃ μ ∈ S, (T ^ M) v = μ • v := by
  classical
  have up : ∀ (μ : K) n m v, n ∣ m → (T ^ n) v = μ ^ n • v → (T ^ m) v = μ ^ m • v := by
    rintro μ n _ v ⟨k, rfl⟩ e
    induction k with
    | zero => simp
    | succ k i => rw [mul_add_one, pow_add, Module.End.mul_apply, e, map_smul, i, smul_smul, ← pow_add, add_comm]
  have st : ∀ μ : K, ∃ n : ℕ, ∀ m, n ≤ m → (T ^ n.factorial).eigenspace (μ ^ n.factorial) = (T ^ m.factorial).eigenspace (μ ^ m.factorial) := fun μ =>
    monotone_stabilizes_iff_noetherian.2 inferInstance ⟨fun n => (T ^ n.factorial).eigenspace (μ ^ n.factorial), fun n m l v o =>
      Module.End.mem_eigenspace_iff.2 (up μ _ _ v (Nat.factorial_dvd_factorial l) (Module.End.mem_eigenspace_iff.1 o))⟩
  choose n hn using st
  have f := Module.End.finite_spectrum T
  refine ⟨(f.toFinset.sup n).factorial, Nat.factorial_ne_zero _, insert 0 (f.toFinset.image (· ^ (f.toFinset.sup n).factorial)), fun N h v a e => ?_⟩
  by_cases v0 : v = 0
  · exact ⟨0, Finset.mem_insert_self _ _, by simp [v0]⟩
  have s := Module.End.hasEigenvalue_iff_mem_spectrum.1 (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, v0⟩)
  rw [spectrum.map_pow_of_pos _ (Nat.pos_of_ne_zero h)] at s
  obtain ⟨μ, m, rfl⟩ := s
  have m' := f.mem_toFinset.2 m
  refine ⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m'), Module.End.mem_eigenspace_iff.1 ?_⟩
  rw [← hn μ _ (Finset.le_sup m'), hn μ _ (le_max_left _ N)]
  exact Module.End.mem_eigenspace_iff.2 (up μ _ _ v (Nat.dvd_factorial (Nat.pos_of_ne_zero h) (le_max_right _ _)) e)
variable {p : ℕ} [Fact p.Prime] {I : Type}
theorem const_quotient_of_pderiv_eq {f g : MvPowerSeries I ℤ_[p]} (g0 : g ≠ 0) (w : ∀ k, g * pderiv (R := ℤ_[p]) k f = f * pderiv (R := ℤ_[p]) k g) (d e) : coeff d f * coeff e g = coeff e f * coeff d g := by
  have a : ∀ (d : I →₀ ℕ) u v, g * u = f * v → ∃ u' v', ∃ m : ℤ_[p], m ≠ 0 ∧ g * u' = f * v' ∧ constantCoeff u' = m * coeff d u ∧ constantCoeff v' = m * coeff d v := fun d => by
    induction hn : d.degree generalizing d with
    | zero => exact fun u v e => ⟨u, v, 1, one_ne_zero, e, by simp [(Finsupp.degree_eq_zero_iff d).1 hn]⟩
    | succ n ih =>
      intro u v e
      obtain ⟨k, hk⟩ := DFunLike.ne_iff.1 (show d ≠ 0 by rintro rfl; simp at hn)
      obtain ⟨d, rfl⟩ : ∃ c, d = c + .single k 1 := ⟨d - .single k 1, (tsub_add_cancel_of_le (by simpa [Nat.one_le_iff_ne_zero] using hk)).symm⟩
      obtain ⟨u', v', m, m0, e', h1, h2⟩ := ih d (by simpa using hn) (pderiv (R := ℤ_[p]) k u) (pderiv (R := ℤ_[p]) k v) (mul_left_cancel₀ g0 (by
        have := congrArg (pderiv (R := ℤ_[p]) k) e
        simp only [Derivation.leibniz, smul_eq_mul] at this
        linear_combination g * this + v * w k - pderiv (R := ℤ_[p]) k g * e))
      exact ⟨u', v', m * (d k + 1), mul_ne_zero m0 (by exact_mod_cast (d k).succ_ne_zero), e', by rw [h1, coeff_pderiv]; ring, by rw [h2, coeff_pderiv]; ring⟩
  obtain ⟨u, v, m, m0, e1, h1, h2⟩ := a d f g (mul_comm _ _)
  obtain ⟨u', v', m', m0', e2, h3, h4⟩ := a e f g (mul_comm _ _)
  have := congrArg constantCoeff (mul_left_cancel₀ g0 (by linear_combination v' * e1 - v * e2) : u * v' = u' * v)
  rw [map_mul, map_mul, h1, h2, h3, h4] at this
  exact mul_left_cancel₀ (mul_ne_zero m0 m0') (by linear_combination this)
def isFiniteOrderPoint (e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]) : Prop := Continuous e ∧ ∃ n : ℕ, ∀ i, (1 + e (X i)) ^ p ^ n = 1
theorem padicInt_to_padicComplex_injective : Function.Injective (zC p) := (AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).injective
theorem eq_zero_of_finiteOrderPoint_vanishing [Finite I] {f : MvPowerSeries I ℤ_[p]} (h : ∀ e, isFiniteOrderPoint e → e f = 0) : f = 0 := MvPowerSeries.ext fun d => by
  have := seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => f) (fun _ => 1) (fun e c t => by rw [Fintype.sum_unique, h e ⟨c, t⟩, mul_zero]) d
  rwa [Fintype.sum_unique, one_mul, ← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero] at this
theorem continuous_ringHom_apply_C {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]} (c : Continuous e) (a : ℤ_[p]) : e (C a) = zC p a :=
  congrFun (PadicInt.denseRange_intCast.equalizer (g := e ∘ C) (c.comp WithPiTopology.continuous_C) continuous_padicInt_to_padicComplex₂ (funext fun n => by simp)) a
theorem exists_form_vanishing_on_coeffs [Fintype I] {S : Type} [Fintype S] (g : I → MvPowerSeries I ℤ_[p]) (l : S → I → ℂ_[p]) (h : ∀ e, isFiniteOrderPoint e → ∃ s, ∑ i, l s i * e (g i) = 0) :
    ∃ s, ∀ d, ∑ i, l s i * zC p (coeff d (g i)) = 0 := by
  classical
  have t := seriesVanishingAtTorsionPoints_holds p I (S → I) (fun j => ∏ s, g (j s)) (fun j => ∏ s, l s (j s)) fun e c t => by
    obtain ⟨s, hs⟩ := h e ⟨c, t⟩
    have := Finset.prod_eq_zero (f := fun s => ∑ i, l s i * e (g i)) (Finset.mem_univ s) hs
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ] at this
    simpa only [map_prod, Finset.prod_mul_distrib] using this
  have : ∏ s, ∑ i, C (l s i) * MvPowerSeries.map (zC p) (g i) = 0 := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    ext1 d
    simp only [Finset.prod_mul_distrib, ← map_prod, map_sum, coeff_C_mul, coeff_map, map_zero]
    exact t d
  obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.1 this
  exact ⟨s, fun d => by simpa only [map_sum, coeff_C_mul, coeff_map, map_zero] using congrArg (coeff d) hs⟩
theorem onePlusXMulPderiv_mul (i : I) (f g : MvPowerSeries I ℤ_[p]) : onePlusXMulPderiv i (f * g) = f * onePlusXMulPderiv i g + g * onePlusXMulPderiv i f := by
  simp only [onePlusXMulPderiv, Derivation.leibniz, smul_eq_mul]; ring
theorem continuous_onePlusXMulPderiv (i : I) : Continuous (onePlusXMulPderiv (p := p) i) := continuous_const.mul (continuous_pi fun d =>
  Continuous.congr ((WithPiTopology.continuous_coeff _ (d + .single i 1)).mul continuous_const) fun f => (coeff_pderiv f d).symm)
theorem onePlusXMulPderiv_chain_rule [Fintype I] {σ : MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℤ_[p]} (c : Continuous σ) (i : I) (a : I → MvPowerSeries I ℤ_[p]) (h : ∀ j, onePlusXMulPderiv i (σ (1 + X j)) = a j * σ (1 + X j)) (f) :
    onePlusXMulPderiv i (σ f) = ∑ j, a j * σ (onePlusXMulPderiv j f) := by
  classical
  let e : MvPowerSeries I ℤ_[p] →+* DualNumber (MvPowerSeries I ℤ_[p]) :=
    { toFun := fun f => inl (σ f) + inr (onePlusXMulPderiv i (σ f) - ∑ j, a j * σ (onePlusXMulPderiv j f))
      map_one' := by ext1 <;> simp [onePlusXMulPderiv]
      map_zero' := by ext1 <;> simp [onePlusXMulPderiv]
      map_add' := fun f g => by
        ext1
        · simp
        · simp [onePlusXMulPderiv, mul_add, Finset.sum_add_distrib]; ring
      map_mul' := fun f g => by
        ext1
        · simp
        · simp only [onePlusXMulPderiv_mul, map_add, map_mul, DualNumber.snd_mul, snd_add, fst_add, fst_inl, snd_inl, fst_inr, snd_inr, add_zero, zero_add,
            mul_add, Finset.sum_add_distrib, mul_left_comm (a _), ← Finset.mul_sum]
          ring }
  have ce : Continuous e := (TrivSqZeroExt.continuous_inl.comp c).add (TrivSqZeroExt.continuous_inr.comp (((continuous_onePlusXMulPderiv i).comp c).sub
    (continuous_finsetSum _ fun j _ => continuous_const.mul (c.comp (continuous_onePlusXMulPderiv j)))))
  have := continuous_eval_mvPowerSeries_ext ce (e' := (inlHom _ _).comp σ) (TrivSqZeroExt.continuous_inl.comp c) fun j => by
    ext1
    · simp [e]
    · simpa [e, onePlusXMulPderiv, pderiv_X, Pi.single_apply, apply_ite, sub_eq_zero] using h j
  simpa [e, sub_eq_zero] using congrArg snd (DFunLike.congr_fun this f)
theorem exists_pow_eq_one_of_rank_one [Fintype I] [DecidableEq I] [Nontrivial I] (Γ : Set (MvPowerSeries I ℤ_[p])) (σ : ℕ → MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℤ_[p]) (A : Matrix I I ℤ_[p]) (hA : A.det ≠ 0)
    (hD : ∀ n i f, onePlusXMulPderiv i (σ n f) = ∑ j, C ((A ^ n) j i) * σ n (onePlusXMulPderiv j f)) (hΓ : ∀ n, ∀ γ ∈ Γ, σ n γ ∈ Γ) (rk : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, ∀ a b, onePlusXMulPderiv a γ * onePlusXMulPderiv b γ' = onePlusXMulPderiv b γ * onePlusXMulPderiv a γ')
    (sp : ∀ l : I → ℂ_[p], (∀ γ ∈ Γ, ∀ d, ∑ i, l i * zC p (coeff d (onePlusXMulPderiv i γ)) = 0) → l = 0) (fx : ∀ e, isFiniteOrderPoint e → ∃ N ≠ 0, ∀ m f, e (σ (N * m) f) = e f) : ∃ n ≠ 0, A ^ n = 1 := by
  obtain ⟨γ, hγ, i0, g0⟩ : ∃ γ ∈ Γ, ∃ i, onePlusXMulPderiv i γ ≠ 0 := by
    by_contra! o
    exact one_ne_zero (sp 1 fun γ m d => by simp [o γ m])
  replace sp : ∀ l : I → ℂ_[p], (∀ d, ∑ i, l i * zC p (coeff d (onePlusXMulPderiv i γ)) = 0) → l = 0 := fun l h => sp l fun γ' m => kl_div _ g0 _ _ fun d => by
    simp only [rk γ hγ γ' m i0, coeff_mul, map_sum, map_mul, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h, zero_mul, Finset.sum_const_zero]
  have wd := fun n a b => rk γ hγ _ (hΓ n γ hγ) a b
  simp only [hD] at wd
  generalize hg : (fun i => onePlusXMulPderiv i γ) = g
  simp only [congrFun hg] at wd sp g0
  obtain ⟨M, M0, S, hS⟩ := exists_pow_eigenvectors_of_all_pow (toLin' (A.map (zC p))ᵀ)
  have tp : ∀ N v i, (toLin' (A.map (zC p))ᵀ ^ N) v i = ∑ j, zC p ((A ^ N) j i) * v j := fun N v i => by
    rw [← toLin'_pow, ← transpose_pow, ← Matrix.map_pow]; rfl
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ k j, zC p ((A ^ M) j k) = if j = k then μ else 0 := by
    by_contra! o
    choose k hk using o
    obtain ⟨s, hs⟩ := exists_form_vanishing_on_coeffs g (fun (s : S) j => zC p ((A ^ M) j (k s)) - if j = k s then s.1 else 0) fun e t => by
      obtain ⟨N, N0, h⟩ := fx e t
      obtain ⟨a, ha⟩ : ∃ a : ℂ_[p], (toLin' (A.map (zC p))ᵀ ^ N) (e ∘ g) = a • (e ∘ g) := by
        by_cases v : e ∘ g = 0
        · exact ⟨0, by simp [v]⟩
        obtain ⟨i, v⟩ := Function.ne_iff.1 v
        refine ⟨(toLin' (A.map (zC p))ᵀ ^ N) (e ∘ g) i / e (g i), funext fun j => ?_⟩
        have := congrArg e (wd (N * 1) i j)
        simp only [map_mul, map_sum, h, continuous_ringHom_apply_C t.1] at this
        rw [Pi.smul_apply, tp, tp, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (show e (g i) ≠ 0 from v), ← mul_one N]
        simp only [Function.comp_apply]
        linear_combination this
      obtain ⟨s, m, hs⟩ := hS N N0 _ a ha
      refine ⟨⟨s, m⟩, ?_⟩
      have := congrFun hs (k s)
      rw [tp] at this
      simpa [sub_mul, sub_eq_zero] using this
    obtain ⟨j, hj⟩ := hk s
    exact hj (sub_eq_zero.1 (congrFun (sp _ hs) j))
  obtain ⟨a, ha⟩ : ∃ a : ℤ_[p], A ^ M = a • 1 := ⟨(A ^ M) i0 i0, Matrix.ext fun j k => padicInt_to_padicComplex_injective (by simp [hμ, Matrix.one_apply, apply_ite (zC p)])⟩
  have a0 : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero M hA (by rw [← det_pow, ha, zero_smul, det_zero])
  have pw : ∀ N, A ^ (N * M) = a ^ N • 1 := fun N => by rw [mul_comm, pow_mul, ha, smul_pow, one_pow]
  by_contra! o
  have sm : ∀ N (u : I → MvPowerSeries I ℤ_[p]) i, ∑ j, C ((A ^ (N * M)) j i) * u j = C (a ^ N) * u i := fun N u i => by simp [pw, Matrix.one_apply, apply_ite]
  obtain ⟨i, hi⟩ := exists_ne i0
  have w := const_quotient_of_pderiv_eq (f := g i) g0 fun k => mul_left_cancel₀ (a := 1 + X k) (fun z => by simpa using congrArg constantCoeff z) (sub_eq_zero.1 (eq_zero_of_finiteOrderPoint_vanishing fun e t => by
    obtain ⟨N, N0, h⟩ := fx e t
    have n : zC p (a ^ N) - 1 ≠ 0 := fun z => o _ (mul_ne_zero N0 M0) (by rw [pw, padicInt_to_padicComplex_injective ((sub_eq_zero.1 z).trans (map_one _).symm), one_smul])
    have := wd (N * M) i i0
    rw [sm, sm, mul_left_comm, mul_left_comm (g i0)] at this
    have := congrArg (fun f => e (onePlusXMulPderiv k f)) (mul_left_cancel₀ (fun z => pow_ne_zero N a0 (by simpa using congrArg constantCoeff z)) this)
    simp only [onePlusXMulPderiv_mul, hD, sm, map_add, map_mul, h, continuous_ringHom_apply_C t.1] at this
    refine mul_left_cancel₀ n ?_
    simp only [onePlusXMulPderiv, map_mul, map_sub] at this ⊢
    linear_combination -this))
  obtain ⟨d, hd⟩ := not_forall.1 (mt MvPowerSeries.ext g0)
  have := congrFun (sp (Pi.single i (zC p (coeff d (g i0))) - Pi.single i0 (zC p (coeff d (g i)))) fun e => by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← map_mul, w d e]
    rw [mul_comm, sub_self]) i
  exact hd (padicInt_to_padicComplex_injective (by simpa [hi] using this))
end ProPGrothendieck.IR
