import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CoverDescent.MinimalSupportVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.CoverDescent.BoundedPole

namespace AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
open Polynomial
noncomputable section
variable {K : Type} [Field K] {L : Type} [Field L] [Algebra K[X] L]

theorem dn_sym (S : L ≃+* L) (σ : K ≃+* K)
    (h : ∀ q : K[X], S (algebraMap K[X] L q) = algebraMap K[X] L (q.map (σ : K →+* K))) (q : K[X]) :
    S.symm (algebraMap K[X] L q) = algebraMap K[X] L (q.map (σ.symm : K →+* K)) := by
  rw [RingEquiv.symm_apply_eq, h, Polynomial.map_map]
  simp

def dnS (S : L ≃+* L) (σ : K ≃+* K)
    (h : ∀ q : K[X], S (algebraMap K[X] L q) = algebraMap K[X] L (q.map (σ : K →+* K))) :
    integralClosure K[X] L ≃+* integralClosure K[X] L where
  toFun z := ⟨S z, isIntegral_semilinear_map (S : L →+* L) σ h z z.2⟩
  invFun z := ⟨S.symm z, isIntegral_semilinear_map (S.symm : L →+* L) σ.symm (dn_sym S σ h) z z.2⟩
  left_inv z := Subtype.ext (S.symm_apply_apply _)
  right_inv z := Subtype.ext (S.apply_symm_apply _)
  map_mul' a b := Subtype.ext (S.map_mul _ _)
  map_add' a b := Subtype.ext (S.map_add _ _)

theorem dn_keep (D : Set K) (N : ℕ) (S : L ≃+* L) (σ : K ≃+* K)
    (h : ∀ q : K[X], S (algebraMap K[X] L q) = algebraMap K[X] L (q.map (σ : K →+* K))) (hD : ∀ a ∈ D, σ a = a)
    (w : integralClosure K[X] L) (hw : w ∈ minimalSupportNormalised ((algebraMap K[X] _).comp C) (boundedPoleFunctions₂ K L N) (⋃ a ∈ D, pointsOverFibre K L a)) :
    dnS S σ h w ∈ minimalSupportNormalised ((algebraMap K[X] _).comp C) (boundedPoleFunctions₂ K L N) (⋃ a ∈ D, pointsOverFibre K L a) := by
  have hs : ∀ q : K[X], dnS S σ h (algebraMap K[X] _ q) = algebraMap K[X] _ (q.map (σ : K →+* K)) :=
    fun q => Subtype.ext (h q)
  have hs' : ∀ q : K[X], (dnS S σ h).symm (algebraMap K[X] _ q) = algebraMap K[X] _ (q.map (σ.symm : K →+* K)) :=
    fun q => Subtype.ext (dn_sym S σ h q)
  have he : ∀ (τ : K →+* K) (q : K[X]) (a : K), τ a = a → (q.map τ).eval a = τ (q.eval a) := fun τ q a ha => by
    conv_lhs => rw [← ha]
    rw [eval_map, eval₂_at_apply]
  refine map_mem_minimalSupportNormalised _ _ _ (dnS S σ h) σ (fun c => ?_) (fun z => ⟨fun hz => ?_, fun hz => ?_⟩) (fun φ hφ => ?_)
    (fun φ hφ => ?_) w hw
  · rw [RingHom.comp_apply, hs, map_C]; rfl
  · exact isIntegralElem_invCoordinateEval_semilinear_map (S : L →+* L) σ h _ N hz
  · have := isIntegralElem_invCoordinateEval_semilinear_map (S.symm : L →+* L) σ.symm (dn_sym S σ h) _ N hz
    change (invCoordinateEval K L).IsIntegralElem (S.symm (S z) * _) at this
    rwa [S.symm_apply_apply] at this
  · obtain ⟨a, ha, hφ⟩ := Set.mem_iUnion₂.1 hφ
    refine ⟨((σ : K →+* K).comp φ).comp (dnS S σ h).symm, Set.mem_iUnion₂.2 ⟨a, ha, fun q => ?_⟩, fun z => by simp⟩
    show σ (φ ((dnS S σ h).symm _)) = _
    rw [hs', hφ, he _ q a (σ.symm_apply_eq.2 (hD a ha).symm)]
    simp
  · obtain ⟨a, ha, hφ⟩ := Set.mem_iUnion₂.1 hφ
    refine ⟨((σ.symm : K →+* K).comp φ).comp (dnS S σ h), Set.mem_iUnion₂.2 ⟨a, ha, fun q => ?_⟩, fun z => by simp⟩
    show σ.symm (φ (dnS S σ h _)) = _
    rw [hs, hφ, he _ q a (hD a ha)]
    simp

variable [Algebra (RatFunc K) L] [IsScalarTower K[X] (RatFunc K) L] [FiniteDimensional (RatFunc K) L]
  [IsGalois (RatFunc K) L] [IsAlgClosed K]

theorem algEquiv_algebraMap_polynomial_map_id (g : L ≃ₐ[RatFunc K] L) (q : K[X]) :
    (g : L →+* L) (algebraMap K[X] L q) = algebraMap K[X] L (q.map (RingHom.id K)) := by
  rw [Polynomial.map_id]; exact dn_gal g q

theorem dn_sep (D : Finset K) (N : ℕ) (hD : N * Fintype.card (L ≃ₐ[RatFunc K] L) < D.card)
    (w : integralClosure K[X] L) (hw : w ∈ boundedPoleFunctions₂ K L N) (h : ∀ φ ∈ ⋃ a ∈ (D : Set K), pointsOverFibre K L a, φ w = 0) : w = 0 := by
  classical
  let u : (L ≃ₐ[RatFunc K] L) → integralClosure K[X] L := fun g => ⟨g w, isIntegral_semilinear_map (g : L →+* L) _ (algEquiv_algebraMap_polynomial_map_id g) _ w.2⟩
  have hu : ((∏ g, u g : integralClosure K[X] L) : L) = ∏ g : L ≃ₐ[RatFunc K] L, g w := by
    rw [SubmonoidClass.coe_finset_prod]
  obtain ⟨q, hq⟩ := dn_pol ((∏ g, u g : integralClosure K[X] L) : L) (∏ g, u g).2 fun g => by
    rw [hu, ← Algebra.norm_eq_prod_automorphisms, AlgEquiv.commutes]
  have hd : q.natDegree ≤ N * Fintype.card (L ≃ₐ[RatFunc K] L) := by
    apply dn_deg (dnI K L) (lineCoordinate₂ K L) (dn_T0 K L) (invCoordinateEval_injective K L)
    rw [eval2_lineCoordinate_eq_algebraMap, hq, hu, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_induction _ _ (fun a b ha hb => RingHom.IsIntegralElem.mul _ ha hb)
      (RingHom.isIntegralElem_one _) fun g _ => isIntegralElem_invCoordinateEval_semilinear_map (g : L →+* L) _ (algEquiv_algebraMap_polynomial_map_id g) _ N hw
  have hq0 : q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q D (fun a ha => ?_) (hd.trans_lt hD)
    obtain ⟨φ, hφ⟩ := dn_hom (dn_inj K L) a
    rw [← hφ, show algebraMap K[X] (integralClosure K[X] L) q = ∏ g, u g from Subtype.ext hq, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (h φ (Set.mem_iUnion₂.2 ⟨a, ha, hφ⟩))
  rw [hq0, map_zero, hu, eq_comm, Finset.prod_eq_zero_iff] at hq
  obtain ⟨g, -, hg⟩ := hq
  exact Subtype.ext (g.map_eq_zero_iff.1 hg)

end
end AbsoluteGrothendieck.PuncturedLineGroup.CoverDescent₂
