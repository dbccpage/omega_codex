import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.CommutatorSubmodule

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n]
def kbC (φ : n → X.Q → ℚ_[p]) : (n → ℂ_[p]) →ₗ[ℂ_[p]] X.F :=
  ⟨⟨cb φ, fun a b => funext fun q => by simp [cb, Finset.sum_add_distrib]⟩, fun a b => funext fun q => by simp [cb, Finset.mul_sum]⟩
def matrixBaseChangeAlgHom : Matrix n n ℚ_[p] →ₐ[ℚ_[p]] Matrix n n ℂ_[p] := (Algebra.ofId _ _).mapMatrix
def kbP (φ : n → X.Q → ℚ_[p]) : Matrix n n ℚ_[p] →ₗ[ℚ_[p]] (n → ℂ_[p]) → X.F :=
  ⟨⟨fun M x => kbC φ (matrixBaseChangeAlgHom M *ᵥ x), fun a b => funext fun x => by simp [add_mulVec]⟩, fun a b => funext fun x => by simp [smul_mulVec]⟩
theorem combination_matrixBaseChange_mulVec (φ : n → X.Q → ℚ_[p]) (M x y) : kbC φ (matrixBaseChangeAlgHom M *ᵥ x) y = ∑ i, (∑ k, M k i * φ k y) • x i := by
  show ∑ k, φ k y • ∑ i, algebraMap _ ℂ_[p] (M k i) * x i = _
  simp only [Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp only [← Algebra.smul_def, smul_smul, mul_comm (φ _ _)]
theorem ker_combination_eq_bot_of_linearIndependent {φ : n → X.Q → ℚ_[p]} (h : LinearIndependent ℚ_[p] φ) : LinearMap.ker (kbP φ) = ⊥ := LinearMap.ker_eq_bot'.2 fun M e => Matrix.ext fun k i =>
  Fintype.linearIndependent_iff.1 h (M · i) (funext fun y => by
    simpa [Pi.single_apply] using (combination_matrixBaseChange_mulVec φ M (Pi.single i 1) y).symm.trans (congrFun (congrFun e _) y)) k
theorem exists_matrix_combination_eq_comp (φ : n → X.Q → ℚ_[p]) (t : X.Q → X.Q) (h : ∀ x, ∃ x', (fun y => cb φ x (t y)) = cb φ x') : ∃ M, ∀ x y, kbC φ (matrixBaseChangeAlgHom M *ᵥ x) y = kbC φ x (t y) := by
  obtain ⟨g, e⟩ := (Algebra.linearMap ℚ_[p] ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[p] ℂ_[p]).injective)
  have e1 : g 1 = 1 := by simpa using LinearMap.congr_fun e 1
  choose z hz using h
  refine ⟨of fun k i => g (z (Pi.single i 1) k), fun x y => (combination_matrixBaseChange_mulVec _ _ _ _).trans (Finset.sum_congr rfl fun i _ => congrArg (· • x i) ?_)⟩
  simpa [cb, Pi.single_apply, e1, mul_comm] using congrArg g (congrFun (hz (Pi.single i 1)) y).symm
theorem kb : LogarithmConvergenceBounds → WordsAreLogarithmCombinations → StableLevelsAndProductFunctions → LevelCommutatorInner := by
  intro an li dc p _ X ν T O c w nt cm op o
  obtain ⟨N, le, oN, -, sN, -, dc⟩ := dc p X O o
  obtain ⟨d, ρ, φ, tf, ind, sp, pl⟩ := ((an p X).2 N c oN).2.2
  replace pl := pl sN
  have ce := LinearMap.isClosedEmbedding_of_injective (ker_combination_eq_bot_of_linearIndependent ind)
  have ex : ∀ {M M'}, (∀ x y, kbC φ (matrixBaseChangeAlgHom M *ᵥ x) y = kbC φ (matrixBaseChangeAlgHom M' *ᵥ x) y) → M = M' := fun h => ce.injective (funext fun x => funext (h x))
  have lim : ∀ (M : ℕ → _) (F : _ → X.F), (∀ x y, Tendsto (fun k => kbC φ (matrixBaseChangeAlgHom (M k) *ᵥ x) y) atTop (nhds (F x y))) → ∃ L, (∀ x, kbC φ (matrixBaseChangeAlgHom L *ᵥ x) = F x) ∧ Tendsto M atTop (nhds L) := fun M F h => by
    have t : Tendsto (kbP φ ∘ M) atTop (nhds F) := tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 (h x)
    obtain ⟨L, rfl⟩ := ce.isClosed_range.mem_of_tendsto t (.of_forall fun k => ⟨_, rfl⟩)
    exact ⟨L, fun _ => rfl, ce.isInducing.tendsto_nhds_iff.2 t⟩
  have lim1 : ∀ M : ℕ → _, (∀ x y, Tendsto (fun k => kbC φ (matrixBaseChangeAlgHom (M k) *ᵥ x) y) atTop (nhds (kbC φ x y))) → Tendsto M atTop (nhds 1) := fun M h => by
    obtain ⟨L, a, b⟩ := lim M _ h
    rwa [← show L = 1 from ex fun x y => by simp [a]]
  have hρ : ∀ e x y, kbC φ (matrixBaseChangeAlgHom (ρ e) *ᵥ x) y = kbC φ x (X.κ e⁻¹ y) := fun e x y => by rw [combination_matrixBaseChange_mulVec]; simp only [← (tf.2 _).2]; rfl
  choose L hL using fun q => exists_matrix_combination_eq_comp φ (q * ·) fun x => sp _ ((dc c _ (pl x)).1 q).1
  choose R hR using fun q => exists_matrix_combination_eq_comp φ (· * q) fun x => sp _ ((dc c _ (pl x)).1 q).2
  have ms : ∀ x, kbC φ x ∈ evS X := fun x => mem_evS_of_polynomialOnSubgroup an oN (pl x)
  choose l hl tl using fun e => lim (fun k => ((p : ℚ_[p]) ^ k)⁻¹ • (ρ (e ^ p ^ k)⁻¹ - 1)) (fun x => ActionLogarithm e (kbC φ x)) fun x y => (ev_lim an e (ms x) y).congr fun k => by
    simp only [map_smul, map_sub, map_one, smul_mulVec, sub_mulVec, LinearMap.map_smul_of_tower, Pi.smul_apply, Pi.sub_apply, hρ, one_mulVec, inv_inv]
    simp [Algebra.smul_def]
  have t1 : ∀ e, Tendsto (fun k => ρ (e ^ p ^ k)) atTop (nhds 1) := fun e => lim1 _ fun x y => by simpa only [hρ, inv_pow] using tendsto_action_pow_prime_pow an e⁻¹ (ms x) y
  let I := Submodule.span ℚ_[p] (Set.range fun q => L q - R q)
  have mI : ∀ q, L q - R q ∈ I := fun q => Submodule.subset_span ⟨q, rfl⟩
  have st : ∀ e, ∀ Y ∈ I, ρ e * Y * ρ e⁻¹ ∈ I := fun e Y m => (Submodule.span_le (p := I.comap (LinearMap.mulLeftRight ℚ_[p] (ρ e, ρ e⁻¹)))).2 (by
    rintro _ ⟨q, rfl⟩
    refine show ρ e * _ * ρ e⁻¹ ∈ I from Set.mem_of_eq_of_mem (ex fun x y => ?_) (mI (X.κ e q))
    simp only [map_mul, map_sub, ← mulVec_mulVec, sub_mulVec, Pi.sub_apply, hρ, hL, hR]
    simp) m
  have hj : ∀ e q, ρ (X.j q) * l e * ρ (X.j q)⁻¹ - l e ∈ I := fun e q => by
    have t2 : Tendsto (fun k => L (q * X.κ (e⁻¹ ^ p ^ k) q⁻¹)) atTop (nhds 1) := lim1 _ fun x y => by
      simpa only [hL, hR, mul_assoc, mul_inv_cancel_left] using tendsto_action_pow_prime_pow an e⁻¹ (ms (matrixBaseChangeAlgHom (R y) *ᵥ matrixBaseChangeAlgHom (L q) *ᵥ x)) q⁻¹
    have := I.closed_of_finiteDimensional.mem_of_tendsto (t2.mul (((((tl e).const_mul (ρ (X.j q))).mul_const (ρ (X.j q)⁻¹)).sub (tl e)).mul (t1 e))) (.of_forall fun k => by
      refine Set.mem_of_eq_of_mem ?_ (I.smul_mem ((p : ℚ_[p]) ^ k)⁻¹ (I.neg_mem (mI (q * X.κ (e⁻¹ ^ p ^ k) q⁻¹))))
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, neg_sub]
      refine congrArg _ (ex fun x y => ?_)
      simp only [map_mul, map_sub, map_one, one_mulVec, ← mulVec_mulVec, sub_mulVec, Pi.sub_apply, hρ, hL, hR]
      simp [(X.inn 1 q).2.1, mul_assoc])
    simpa using this
  have hw : ∀ u x, wd u (kbC φ x) = kbC φ (matrixBaseChangeAlgHom (kbW l u) *ᵥ x) := fun u => by
    induction u with
    | ih1 e => exact fun x => (hl e x).symm
    | ih2 u v a b => exact fun x => show wd v (wd u _) - wd u (wd v _) = kbC φ (matrixBaseChangeAlgHom (_ * _ - _ * _) *ᵥ x) by simp only [a, b, map_mul, map_sub, ← mulVec_mulVec, sub_mulVec]
  let K : Submodule ℂ_[p] (Matrix (Fin d) (Fin d) ℂ_[p]) := .span ℂ_[p] (Set.range fun q => matrixBaseChangeAlgHom (L q - R q))
  have hK : Submodule.span ℂ_[p] (bc '' (I : Set (Matrix (Fin d) (Fin d) ℚ_[p]))) ≤ K := Submodule.span_le.2 (by
    rintro _ ⟨Y, m, rfl⟩
    exact (Submodule.span_le (p := (K.restrictScalars ℚ_[p]).comap matrixBaseChangeAlgHom.toLinearMap)).2 (by rintro _ ⟨q, rfl⟩; exact Submodule.subset_span ⟨q, rfl⟩) m)
  have key := commutator_word_mem_of_hasGeometricBracket l (ν _ ρ) K (fun u g => by
    obtain ⟨z, e⟩ := li p X N c u oN g
    refine Set.mem_of_eq_of_mem (y := z.sum fun u r => r • l u) (ex fun x y => ?_) (Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, u.2, rfl⟩))
    rw [← hw, e (kbC φ x) (pl x)]
    simp [Finsupp.sum, sum_mulVec, smul_mulVec, hl]) fun u g v _ =>
      hK (double_commutator_mem_span_baseChange nt cm ρ tf.1 (fun e m => ex fun x y => by simp [hρ, show X.κ e = 1 from m]) I st _ (hj v) _ (fun k => inv_mem (pow_mem g _)) (tl u) (by simpa using t1 u))
  obtain ⟨z, hz⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (K.sum_mem fun u (_ : u ∈ w.support) => K.smul_of_tower_mem (w u) (key u.1 u.2))
  refine ⟨z, fun f h y => ?_⟩
  obtain ⟨x, rfl⟩ := sp f (polynomialOnSubgroup_mono h le le_rfl)
  have o1 : ∀ x, T (kbC φ x) = kbC φ (ν _ ρ *ᵥ x) := op _ ρ φ tf
  have o2 : ∀ x, ev w (kbC φ x) = kbC φ ((∑ u ∈ w.support, w u • matrixBaseChangeAlgHom (kbW l u.1)) *ᵥ x) := fun x => by simp [ev, Finsupp.sum, hw, sum_mulVec, smul_mulVec]
  show ev w (T (kbC φ x)) y - T (ev w (kbC φ x)) y = z.sum fun q r => r * (kbC φ x _ - kbC φ x _)
  rw [o1, o2, o2, o1, ← Pi.sub_apply, ← map_sub, mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  refine (congrArg (fun M => kbC φ (M *ᵥ x) y) hz).symm.trans ?_
  simp [Finsupp.sum, sum_mulVec, smul_mulVec, sub_mulVec, hL, hR]
end ProPGrothendieck.SurfaceGroupOuterActions.B
