import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CoverDescent.InvariantGenerators

namespace AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
open Polynomial
noncomputable section
variable {K : Type} [Field K] {L : Type} [Field L] [Algebra K[X] L]
  [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] [FiniteDimensional (RatFunc K) L]
  [IsGalois (RatFunc K) L] [IsAlgClosed K]

theorem dn_big : ∃ N : ℕ, ∀ g : L ≃ₐ[RatFunc K] L, (∀ w ∈ boundedPoleFunctions₂ K L N, g (w : L) = w) → g = 1 := by
  have h : ∀ g : L ≃ₐ[RatFunc K] L, ∃ N : ℕ, (∀ w ∈ boundedPoleFunctions₂ K L N, g (w : L) = w) → g = 1 := by
    intro g
    by_cases hg : g = 1
    · exact ⟨0, fun _ => hg⟩
    obtain ⟨z, hz⟩ : ∃ z : L, g z ≠ z := by
      by_contra h
      push Not at h
      exact hg (AlgEquiv.ext h)
    obtain ⟨y, hy, h1⟩ := exists_integral_multiples K[X] (RatFunc K) ({z} : Finset L)
    have h2 := h1 z (Finset.mem_singleton_self z)
    obtain ⟨N, hN⟩ := dn_exN (dnI K L) (lineCoordinate₂ K L) (dn_T0 K L) (y • z) (by rw [dn_ev]; exact h2)
    refine ⟨N, fun h => absurd ?_ hz⟩
    have h3 : g (y • z) = y • z := h ⟨_, h2⟩ hN
    rw [Algebra.smul_def, map_mul, dn_gal] at h3
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (dn_inj K L)).2 hy) h3
  choose n hn using h
  exact ⟨Finset.univ.sup n, fun g hg => hn g fun w hw =>
    hg w (boundedPoleFunctions_mono K L _ _ (Finset.le_sup (Finset.mem_univ g)) w hw)⟩

theorem dn_core (k : Set K) (hk : k.Infinite) : ∃ Y : Finset (integralClosure K[X] L),
    (∀ g : L ≃ₐ[RatFunc K] L, (∀ x ∈ Y, g (x : L) = x) → g = 1) ∧ ∀ (S : L ≃+* L) (σ : K ≃+* K)
      (h : ∀ q : K[X], S (algebraMap K[X] L q) = algebraMap K[X] L (q.map (σ : K →+* K))),
      (∀ a ∈ k, σ a = a) → ∀ x ∈ Y, dnS S σ h x ∈ Y := by
  obtain ⟨N, hN⟩ := dn_big (K := K) (L := L)
  obtain ⟨D, hD, hc⟩ := hk.exists_subset_card_eq (N * Fintype.card (L ≃ₐ[RatFunc K] L) + 1)
  have hf : (⋃ a ∈ (D : Set K), pointsOverFibre K L a).Finite := D.finite_toSet.biUnion fun a _ => pointsOverFibre_finite K L a
  have hi : ∀ φ ∈ ⋃ a ∈ (D : Set K), pointsOverFibre K L a, ∀ c : K,
      φ (((algebraMap K[X] (integralClosure K[X] L)).comp C) c) = c := fun φ hφ c => by
    obtain ⟨a, -, hφ⟩ := Set.mem_iUnion₂.1 hφ
    rw [RingHom.comp_apply, hφ, eval_C]
  refine ⟨(finite_minimalSupportNormalised _ (boundedPoleFunctions₂ K L N) _ hf hi).toFinset, fun g hg => hN g ?_, fun S σ h hσ x hx => ?_⟩
  · refine minimalSupportNormalised_induction _ (boundedPoleFunctions₂ K L N) _ hf hi ?_ (sub_C_mul_mem_boundedPoleFunctions K L N) (dn_sep D N (by omega))
      (fun w => g (w : L) = w) (map_zero g) fun a x hx c h => ?_
    · show (invCoordinateEval K L).IsIntegralElem (0 * _)
      rw [zero_mul]; exact RingHom.isIntegralElem_zero _
    · change g (a - algebraMap K[X] L (C c) * x) = a - algebraMap K[X] L (C c) * x at h
      rw [map_sub, map_mul, dn_gal, hg x ((Set.Finite.mem_toFinset _).2 hx)] at h
      exact sub_left_injective h
  · rw [Set.Finite.mem_toFinset] at hx ⊢
    exact dn_keep _ N S σ h (fun a ha => hσ a (hD ha)) x hx

theorem exists_polynomial_coeff_mem_subfield_roots_faithful (k : Set K) (hk : k.Infinite) (hm : ∀ c : K, c ∉ k → ∃ (S : L ≃+* L) (σ : K ≃+* K),
      (∀ q : K[X], S (algebraMap K[X] L q) = algebraMap K[X] L (q.map (σ : K →+* K))) ∧ (∀ a ∈ k, σ a = a) ∧ σ c ≠ c) :
    ∃ P : L[X], P ≠ 0 ∧ (∀ i : ℕ, ∃ q : K[X], (∀ j : ℕ, q.coeff j ∈ k) ∧ algebraMap K[X] L q = P.coeff i) ∧
      ∀ g : L ≃ₐ[RatFunc K] L, (∀ x : L, P.eval x = 0 → g x = x) → g = 1 := by
  classical
  obtain ⟨Y, h1, h2⟩ := dn_core (L := L) k hk
  let Q : (integralClosure K[X] L)[X] := ∏ x ∈ Y, (X - C x)
  have hQ : ∀ s : integralClosure K[X] L ≃+* integralClosure K[X] L, (∀ x ∈ Y, s x ∈ Y) → ∀ i : ℕ,
      s (Q.coeff i) = Q.coeff i := by
    intro s hs i
    have h3 : Y.image s = Y := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hs)
      (Finset.card_image_of_injective Y s.injective).ge
    have h4 : Q.map (s : _ →+* _) = Q := by
      rw [Polynomial.map_prod]
      conv_rhs => rw [show Q = ∏ x ∈ Y.image s, (X - C x) by rw [h3]]
      rw [Finset.prod_image fun a _ b _ h => s.injective h]
      simp
    conv_rhs => rw [← h4, coeff_map]
    rfl
  have hmo : Q.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C x
  refine ⟨Q.map (algebraMap _ L), (hmo.map _).ne_zero, fun i => ?_, fun g hg => h1 g fun x hx => hg _ ?_⟩
  · obtain ⟨q, hq⟩ := dn_pol (Q.coeff i : L) (Q.coeff i).2 fun g =>
      congrArg Subtype.val (hQ _ (h2 g.toRingEquiv (RingEquiv.refl K) (algEquiv_algebraMap_polynomial_map_id g) fun _ _ => rfl) i)
    refine ⟨q, fun j => ?_, by rw [coeff_map]; exact hq⟩
    by_contra hc
    obtain ⟨S, σ, h, h3, h4⟩ := hm _ hc
    have h5 : S (Q.coeff i) = Q.coeff i := congrArg Subtype.val (hQ _ (h2 S σ h h3) i)
    rw [← hq, h] at h5
    have h6 := congrArg (fun r : K[X] => r.coeff j) (dn_inj K L h5)
    simp only [coeff_map] at h6
    exact h4 h6
  · have : Q.eval x = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero hx (by simp)
    rw [eval_map]
    exact (eval₂_at_apply (algebraMap (integralClosure K[X] L) L) x).trans (by rw [this, map_zero])

end
end AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
