import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.IndependentEigensections

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections PowerSeries Matrix
noncomputable section

theorem r1_split0 {S : Type} [CommRing S] [IsDomain S] [IsPrincipalIdealRing S] {R : ℕ}
    (N : Submodule S (Fin R → S)) : ∃ (r : ℕ) (A : Matrix (Fin r) (Fin R) S) (B : Matrix (Fin R) (Fin r) S),
      A * B = 1 ∧ ∀ v, A *ᵥ v = 0 ↔ ∃ c : S, c ≠ 0 ∧ c • v ∈ N := by
  classical
  let Q := ((Fin R → S) ⧸ N) ⧸ Submodule.torsion S ((Fin R → S) ⧸ N)
  have : Module.Free S Q := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasis S Q
  let π : (Fin R → S) →ₗ[S] (Fin (Module.finrank S Q) → S) :=
    b.equivFun.toLinearMap ∘ₗ (Submodule.torsion S ((Fin R → S) ⧸ N)).mkQ ∘ₗ N.mkQ
  have hπ : LinearMap.range π = ⊤ := LinearMap.range_eq_top.2
    (b.equivFun.surjective.comp ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)))
  obtain ⟨g, hg⟩ := LinearMap.exists_rightInverse_of_surjective π hπ
  refine ⟨_, LinearMap.toMatrix' π, LinearMap.toMatrix' g, ?_, fun v => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  · rw [LinearMap.toMatrix'_mulVec]
    show b.equivFun ((Submodule.torsion S ((Fin R → S) ⧸ N)).mkQ (N.mkQ v)) = 0 ↔ _
    rw [map_eq_zero_iff _ b.equivFun.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, nonZeroDivisors.coe_ne_zero c, (Submodule.Quotient.mk_eq_zero N).1 hc⟩
    · rintro ⟨c, hc, h⟩
      exact ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩, (Submodule.Quotient.mk_eq_zero N).2 h⟩

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R n : ℕ}

theorem r1_split (K : Subfield CC) (w : Fin n → Fin R → PowerSeries CC) (hw : ∀ f r m, coeff m (w f r) ∈ K) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin R) (PowerSeries CC)) (B : Matrix (Fin R) (Fin r) (PowerSeries CC)),
      (∀ i j m, coeff m (A i j) ∈ K) ∧ (∀ i j m, coeff m (B i j) ∈ K) ∧ A * B = 1 ∧
      ∀ v, A *ᵥ v = 0 ↔ v ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w)) := by
  classical
  let φ : PowerSeries K →+* PowerSeries CC := PowerSeries.map K.subtype
  have hφ : Function.Injective φ := PowerSeries.map_injective _ K.subtype_injective
  let w0 : Fin n → Fin R → PowerSeries K := fun f r => mk fun m => ⟨coeff m (w f r), hw f r m⟩
  have h0 : ∀ f r, φ (w0 f r) = w f r := fun f r => by ext m; simp [φ, w0]
  obtain ⟨r, A, B, hAB, hk⟩ := r1_split0 (Submodule.span (PowerSeries K) (Set.range w0))
  have hm : ∀ (f : PowerSeries K) m, coeff m (φ f) ∈ K := fun f m => by simp [φ]
  have hAB' : A.map φ * B.map φ = 1 := by rw [← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨r, A.map φ, B.map φ, fun i j m => hm _ m, fun i j m => hm _ m, hAB', fun v => ⟨fun hv => ?_, ?_⟩⟩
  · have e : v = ∑ j, v j • fun i => φ ((1 - B * A : Matrix _ _ _) i j) := by
      have e1 : ((1 - B * A).map φ) *ᵥ v = v := by
        rw [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), sub_mulVec,
          one_mulVec, ← mulVec_mulVec, hv, mulVec_zero, sub_zero]
      funext i
      rw [← congrFun e1 i]
      simp [mulVec, dotProduct, mul_comm]
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    obtain ⟨c, hc, hs⟩ := (hk fun i => (1 - B * A : Matrix _ _ _) i j).1 (by
      have e2 : A * (1 - B * A) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAB, Matrix.one_mul, sub_self]
      funext i
      exact congrFun (congrFun e2 i) j)
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hs
    refine ⟨φ c, fun h => hc (hφ (h.trans (map_zero φ).symm)),
      (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun f => φ (g f), funext fun i => ?_⟩⟩
    have := congrArg φ (congrFun hg i)
    simpa [h0] using this
  · rintro ⟨c, hc, hs⟩
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hs
    have e3 : ∀ f, A.map φ *ᵥ w f = 0 := fun f => by
      have e4 := (hk (w0 f)).2 ⟨1, one_ne_zero, by rw [one_smul]; exact Submodule.subset_span ⟨f, rfl⟩⟩
      funext i
      have := congrArg φ (congrFun e4 i)
      simpa [mulVec, dotProduct, h0] using this
    have e5 : c • (A.map φ *ᵥ v) = 0 := by
      rw [← mulVec_smul, ← hg, mulVec_sum]
      simp [mulVec_smul, e3]
    exact (smul_eq_zero.1 e5).resolve_left hc

theorem r1_coef {S ι : Type} [CommRing S] [IsDomain S] (O : Subring S) (J : Finset ι) :
    ∀ (v : Fin R → S) (w : ι → Fin R → S), (∀ r, v r ∈ O) → (∀ f r, w f r ∈ O) →
      (∃ (c : S) (g : ι → S), c ≠ 0 ∧ c • v = ∑ f ∈ J, g f • w f) →
      ∃ (c : S) (g : ι → S), c ≠ 0 ∧ c ∈ O ∧ (∀ f, g f ∈ O) ∧ c • v = ∑ f ∈ J, g f • w f := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rintro v w - - ⟨c, g, hc, h⟩
    rw [Finset.sum_empty] at h
    exact ⟨1, 0, one_ne_zero, one_mem _, fun _ => zero_mem _, by simp [(smul_eq_zero.1 h).resolve_left hc]⟩
  | insert j J hj ih =>
    rintro v w hv hw ⟨c, g, hc, h⟩
    rw [Finset.sum_insert hj] at h
    by_cases h0 : w j = 0
    · obtain ⟨c', g', h1, h2, h3, h4⟩ := ih v w hv hw ⟨c, g, hc, by rwa [h0, smul_zero, zero_add] at h⟩
      exact ⟨c', g', h1, h2, h3, by rw [Finset.sum_insert hj, h0, smul_zero, zero_add, h4]⟩
    obtain ⟨r, hr⟩ := Function.ne_iff.1 h0
    obtain ⟨c', g', h1, h2, h3, h4⟩ := ih (w j r • v - v r • w j) (fun f => w j r • w f - w f r • w j)
      (fun i => sub_mem (mul_mem (hw j r) (hv i)) (mul_mem (hv r) (hw j i)))
      (fun f i => sub_mem (mul_mem (hw j r) (hw f i)) (mul_mem (hw f r) (hw j i))) ⟨c, g, hc, funext fun i => by
        have e1 := congrFun h i
        have e2 := congrFun h r
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib, mul_left_comm _ (w j r), ← mul_assoc _ _ (w j i), ← Finset.mul_sum,
          ← Finset.sum_mul] at e1 e2 ⊢
        linear_combination w j r * e1 - w j i * e2⟩
    refine ⟨c' * w j r, fun f => if f = j then c' * v r - ∑ f ∈ J, g' f * w f r else g' f * w j r,
      mul_ne_zero h1 hr, mul_mem h2 (hw j r), fun f => ?_, funext fun i => ?_⟩
    · beta_reduce
      split_ifs
      · exact sub_mem (mul_mem h2 (hv r)) (sum_mem fun f _ => mul_mem (h3 f) (hw f r))
      · exact mul_mem (h3 f) (hw j r)
    · beta_reduce
      rw [Finset.sum_insert hj, if_pos rfl, Finset.sum_congr (g := fun f => (g' f * w j r) • w f) rfl fun f hf => by
        rw [if_neg (show f ≠ j from fun e => hj (e ▸ hf))]]
      have e1 := congrFun h4 i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at e1 ⊢
      linear_combination e1

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
