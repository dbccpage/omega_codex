import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.RestrictionKernel.Rationality

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Module Submodule Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {h : ℕ}
def k0B {C : Type} [CommRing C] (K : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) C) (x : Fin h ⊕ Fin h → V) : (V → C) →ₗ[C] (V → C) →ₗ[C] C :=
  ∑ i, ∑ j, K i j • (LinearMap.mul C C).compl₁₂ (LinearMap.proj (x i) : (V → C) →ₗ[C] C) (LinearMap.proj (x j) : (V → C) →ₗ[C] C)
omit [Group V] [TopologicalSpace V] in
theorem matrix_form_apply_eq_double_sum {C : Type} [CommRing C] (K : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) C) (x : Fin h ⊕ Fin h → V) (s t : V → C) : k0B K x s t = ∑ i, ∑ j, K i j * s (x i) * t (x j) := by
  simp [k0B, mul_assoc, -Fintype.sum_sum_type]
theorem map_orthogonal_vector_eq_comp {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ξ : Fin h ⊕ Fin h → A) (j) : f (symplecticRow ξ j) = symplecticRow (f ∘ ξ) j := by cases j <;> simp [symplecticRow]
theorem k0_q (Ψ : ContinuousCharacterPoint p V) (y : V) : vl Ψ (uc p V y⁻¹ - 1) = invCharacter Ψ.1 y - 1 := rfl
omit [TopologicalSpace V] in
theorem invCharacter_apply_ne_one {ψ : Pt p V} {y} (n : ψ y ≠ 1) : invCharacter ψ y ≠ 1 := fun e => n (by simpa [e] using DFunLike.congr_fun (invCharacter_mul_self ψ) y)
variable [IsTopologicalGroup V] [IsDomain (Br p V)] {x : Fin h ⊕ Fin h → V} {κ : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (Br p V)}
  (z1 : ∀ w, mu (⇑(uc p V) ∘ x - 1) w = 0 → ∃ s ∈ CocycleSectionsAlongFamily (uc p V), s ∘ x = w)
  (z3 : ∀ (Ψ : ContinuousCharacterPoint p V) w, mu (⇑Ψ.1 ∘ x - 1) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles Ψ.1, c ∘ x = w)
  (pr : ∀ Ψ : ContinuousCharacterPoint p V, ∀ s ∈ ContinuousTwistedCocycles (invCharacter Ψ.1), ∀ c ∈ ContinuousTwistedCocycles Ψ.1, (∃ b, IsCupProductPrimitive₂ (invCharacter Ψ.1) Ψ.1 s c b) ↔ k0B (κ.map (vl Ψ)) x s c = 0)
  (rd : ∀ Ψ : ContinuousCharacterPoint p V, pq Ψ.1 (ContinuousTwistedCocycles (invCharacter Ψ.1)) = TwistedCoboundaries Ψ.1 ∧ pq Ψ.1 (TwistedCoboundaries (invCharacter Ψ.1)) = ContinuousTwistedCocycles Ψ.1)
include z3 in
omit [IsDomain (Br p V)] in
theorem sum_value_mul_cocycle_generators_eq_zero (Ψ : ContinuousCharacterPoint p V) (v) (hv : v ∈ ContinuousTwistedCocycles (invCharacter Ψ.1)) : ∑ i, (vl Ψ ∘ symplecticRow fun i => uc p V (x i)⁻¹ - 1) i * (v ∘ x) i = 0 := by
  have := (z3 ⟨invCharacter Ψ.1, continuous_invCharacter Ψ.2⟩ (v ∘ x)).2 ⟨v, hv, rfl⟩
  rw [mu_eq_symplecticRow_dotProduct] at this
  simp only [Function.comp_apply, map_orthogonal_vector_eq_comp]
  rwa [show (vl Ψ ∘ fun i => uc p V (x i)⁻¹ - 1) = ⇑(invCharacter Ψ.1) ∘ x - 1 from funext fun i => k0_q Ψ (x i)]
include pr rd in
omit [IsDomain (Br p V)] in
theorem matrix_form_coboundary_cocycle_eq_zero (Ψ : ContinuousCharacterPoint p V) (c) (mc : c ∈ ContinuousTwistedCocycles Ψ.1) : k0B (κ.map (vl Ψ)) x (fun u => invCharacter Ψ.1 u - 1) c = 0 :=
  ((mem_pq_iff_bilinear_eq_zero (pr Ψ) (span_le.2 (by rintro _ rfl; exact character_sub_one_mem_Zc (continuous_invCharacter Ψ.2))) c).1 ((rd Ψ).2.ge mc)).2 _ (subset_span rfl)
include z1 z3 pr rd in
theorem k0_rep (Ψ₀ : ContinuousCharacterPoint p V) (o) (n : Ψ₀.1 (x o) ≠ 1) : ∃ d : Br p V, vl Ψ₀ d ≠ 0 ∧ ∀ l : Fin h ⊕ Fin h → Br p V, ∑ i, l i * (uc p V (x i)⁻¹ - 1) = 0 →
    ∃ s ∈ CocycleSectionsAlongFamily (uc p V), ∀ Ψ : ContinuousCharacterPoint p V, ∀ v ∈ ContinuousTwistedCocycles (invCharacter Ψ.1), k0B (κ.map (vl Ψ)) x v (vl Ψ ∘ s) = vl Ψ d * ∑ i, vl Ψ (l i) * v (x i) := by
  have n' : invCharacter Ψ₀.1 (x o) - 1 ≠ 0 := sub_ne_zero.2 (invCharacter_apply_ne_one n)
  obtain ⟨d, d0, H⟩ := k0_bd (vl Ψ₀) κ (symplecticRow (⇑(uc p V) ∘ x - 1)) (symplecticRow fun i => uc p V (x i)⁻¹ - 1) o (by
    intro w t u E E2 E3
    obtain ⟨c, mc, rfl⟩ := (z3 Ψ₀ w).1 (by
      rw [mu_eq_symplecticRow_dotProduct]
      simp only [map_orthogonal_vector_eq_comp] at E2
      exact E2)
    have key : ∀ v ∈ ContinuousTwistedCocycles (invCharacter Ψ₀.1), k0B (κ.map (vl Ψ₀)) x v c = -(u * v (x o)) := fun v hv => by
      rw [matrix_form_apply_eq_double_sum]
      exact (k0_id (κ.map (vl Ψ₀)) (c ∘ x) (vl Ψ₀ ∘ symplecticRow fun i => uc p V (x i)⁻¹ - 1) (v ∘ x) 0 t u o E (sum_value_mul_cocycle_generators_eq_zero z3 Ψ₀ v hv)).trans (by simp)
    have u0 : u = 0 := by
      have a := key _ (character_sub_one_mem_Zc (continuous_invCharacter Ψ₀.2))
      rw [matrix_form_coboundary_cocycle_eq_zero pr rd Ψ₀ c mc] at a
      exact (mul_eq_zero.1 (neg_eq_zero.1 a.symm)).resolve_right n'
    subst u0
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 ((rd Ψ₀).1.le ((mem_pq_iff_bilinear_eq_zero (pr Ψ₀) le_rfl c).2 ⟨mc, fun v hv => by simpa using key v hv⟩))
    obtain rfl : r = 0 := (mul_eq_zero.1 (show r * (Ψ₀.1 (x o) - 1) = 0 from E3)).resolve_right (sub_ne_zero.2 n)
    have tz : ∀ i, t * vl Ψ₀ (symplecticRow (fun i => uc p V (x i)⁻¹ - 1) i) = 0 := fun i => by simpa using E i
    refine ⟨by ext; simp, ?_, rfl⟩
    rcases o with k | k
    · exact (mul_eq_zero.1 (tz (.inr k))).resolve_right fun e => n' ((k0_q Ψ₀ _).symm.trans e)
    · exact (mul_eq_zero.1 (tz (.inl k))).resolve_right fun e => n' ((k0_q Ψ₀ _).symm.trans (neg_eq_zero.1 ((map_neg (vl Ψ₀) _).symm.trans e))))
  refine ⟨d, d0, fun l hl => ?_⟩
  obtain ⟨w, t, u, E, E2⟩ := H l
  obtain ⟨s, ms, rfl⟩ := z1 w (by rw [mu_eq_symplecticRow_dotProduct]; exact E2)
  have key : ∀ Ψ : ContinuousCharacterPoint p V, ∀ v ∈ ContinuousTwistedCocycles (invCharacter Ψ.1), k0B (κ.map (vl Ψ)) x v (vl Ψ ∘ s) = vl Ψ d * ∑ i, vl Ψ (l i) * v (x i) - vl Ψ u * v (x o) := fun Ψ v hv => by
    rw [matrix_form_apply_eq_double_sum, Finset.mul_sum]
    refine (k0_id (κ.map (vl Ψ)) (vl Ψ ∘ s ∘ x) (vl Ψ ∘ symplecticRow fun i => uc p V (x i)⁻¹ - 1) (v ∘ x) (fun i => vl Ψ d * vl Ψ (l i)) (vl Ψ t) (vl Ψ u) o (fun i => ?_) (sum_value_mul_cocycle_generators_eq_zero z3 Ψ v hv)).trans (by simp [mul_assoc])
    simpa [apply_ite (vl Ψ)] using congrArg (vl Ψ) (E i)
  have u0 : u = 0 := by
    refine (mul_eq_zero.1 (show u * (uc p V (x o)⁻¹ - 1) = 0 from boundedFunctionRing_ext fun Ψ => ?_)).resolve_right fun e => n' ((k0_q Ψ₀ _).symm.trans (by rw [e, map_zero]))
    have a := key Ψ _ (character_sub_one_mem_Zc (continuous_invCharacter Ψ.2))
    have b : ∑ i, vl Ψ (l i) * (invCharacter Ψ.1 (x i) - 1) = 0 := by simpa [k0_q] using congrArg (vl Ψ) hl
    rw [matrix_form_coboundary_cocycle_eq_zero pr rd Ψ _ (mem_zs_uc_iff.1 ms Ψ), b, mul_zero, zero_sub, zero_eq_neg] at a
    rw [map_mul, k0_q, a, map_zero]
  exact ⟨s, ms, fun Ψ v hv => by rw [key Ψ v hv, u0]; simp⟩
variable (z2 : ∀ Ψ : ContinuousCharacterPoint p V, ∀ c ∈ ContinuousTwistedCocycles Ψ.1, c ∘ x = 0 → c = 0)
  (z2' : ∀ y, ∃ α : Fin h ⊕ Fin h → Br p V, ∑ i, α i * (uc p V (x i)⁻¹ - 1) = uc p V y⁻¹ - 1 ∧ ∀ Ψ : ContinuousCharacterPoint p V, ∀ c ∈ ContinuousTwistedCocycles (invCharacter Ψ.1), c y = ∑ i, vl Ψ (α i) * c (x i))
  (dn : ∀ Ψ : ContinuousCharacterPoint p V, (∀ i, Ψ.1 (x i) = 1) → Ψ.1 = 1)
include z1 z3 pr rd z2 z2' dn in
theorem k0_fill {D : Set V} (Ψ : ContinuousCharacterPoint p V) {z} (hz : z ∈ D) (n : Ψ.1 z ≠ 1) : pq Ψ.1 (cocyclesBoundaryOn D (invCharacter Ψ.1)) ≤ pp (sat (cocyclesBoundaryOn D)) Ψ.1 := by
  obtain ⟨o, no⟩ : ∃ o, Ψ.1 (x o) ≠ 1 := by
    by_contra! e
    exact n (by rw [dn Ψ e]; rfl)
  obtain ⟨d, d0, H⟩ := k0_rep z1 z3 pr rd Ψ o no
  obtain ⟨αz, az, bz⟩ := z2' z
  have R : ∀ a ∈ D, ∃ s ∈ sc (fun ψ : Pt p V => ⨅ χ, ⨅ _ : χ * ψ = 1, pq ψ (sat (cocyclesBoundaryOn D) χ)), ∀ v ∈ ContinuousTwistedCocycles (invCharacter Ψ.1),
      k0B (κ.map (vl Ψ)) x v (vl Ψ ∘ s) = vl Ψ d * ((invCharacter Ψ.1 z - 1) * v a - (invCharacter Ψ.1 a - 1) * v z) := fun a ha => by
    obtain ⟨αa, aa, ba⟩ := z2' a
    obtain ⟨s, ms, hs⟩ := H (fun i => (uc p V z⁻¹ - 1) * αa i - (uc p V a⁻¹ - 1) * αz i) (by
      simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, aa, az]; ring)
    have e : ∀ Ψ' : ContinuousCharacterPoint p V, ∀ v ∈ ContinuousTwistedCocycles (invCharacter Ψ'.1), k0B (κ.map (vl Ψ')) x v (vl Ψ' ∘ s) = vl Ψ' d * ((invCharacter Ψ'.1 z - 1) * v a - (invCharacter Ψ'.1 a - 1) * v z) := fun Ψ' v hv => by
      rw [hs Ψ' v hv, ba Ψ' v hv, bz Ψ' v hv]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_sub, map_mul, map_mul, k0_q, k0_q]; ring
    refine ⟨s, mem_sc_iff.2 ⟨ms, Th_iff_exists_ne_zero_function.2 ⟨uc p V z - 1, Br_ne_zero_iff_exists_value_ne_zero.2 ⟨Ψ, sub_ne_zero.2 n⟩, fun Ψ' o' c => ?_⟩⟩, e Ψ⟩
    rw [iInf_mul_eq_one_eq_invCharacter (fun χ => pq Ψ'.1 (sat (cocyclesBoundaryOn D) χ))]
    have nz : invCharacter Ψ'.1 z ≠ 1 := invCharacter_apply_ne_one fun e => o' (sub_eq_zero.2 e)
    have le := k0_le (Ψ := ⟨invCharacter Ψ'.1, continuous_invCharacter Ψ'.2⟩) hz nz
    refine (mem_pq_iff_bilinear_eq_zero (pr Ψ') (le.trans fun _ m => (k0_m.1 m).1) _).2 ⟨mem_zs_uc_iff.1 ms Ψ', fun v hv => ?_⟩
    rw [e Ψ' v (k0_m.1 (le hv)).1, ((k0_z (sub_ne_zero.2 nz) (.inl ⟨hz, rfl⟩)).1 (le hv)).2 a ha, mul_zero]
  intro c₀ hc
  obtain ⟨mc, oc⟩ := (mem_pq_iff_bilinear_eq_zero (pr Ψ) (fun _ m => (k0_m.1 m).1) c₀).1 hc
  have : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles Ψ.1) := finite_of_comp_eq_zero_imp x (z2 Ψ)
  refine mem_of_bilinear_double_annihilator ((k0B (κ.map (vl Ψ)) x).domRestrict₁₂ (ContinuousTwistedCocycles (invCharacter Ψ.1)) (ContinuousTwistedCocycles Ψ.1)) ((pp (sat (cocyclesBoundaryOn D)) Ψ.1).comap (ContinuousTwistedCocycles Ψ.1).subtype)
    (fun r o => (show TwistedCoboundaries Ψ.1 ≤ pp (sat (cocyclesBoundaryOn D)) Ψ.1 from le_sup_left) ((rd Ψ).1.le ((mem_pq_iff_bilinear_eq_zero (pr Ψ) le_rfl _).2 ⟨r.2, fun s k => o ⟨s, k⟩⟩))) (t := ⟨c₀, mc⟩)
    fun v m => oc _ ((k0_z (sub_ne_zero.2 (invCharacter_apply_ne_one n)) (.inl ⟨hz, rfl⟩)).2 ⟨v.2, fun a ha => ?_⟩)
  obtain ⟨s, ms, es⟩ := R a ha
  have := m ⟨vl Ψ ∘ s, mem_zs_uc_iff.1 (mem_sc_iff.1 ms).1 Ψ⟩ ((sat_eq_coboundaries_sup_vs Ψ).ge (mem_sup_right (comp_mem_valueSpan _ ms)))
  exact (mul_eq_zero.1 ((es v.1 v.2).symm.trans this)).resolve_left d0
end ProPGrothendieck.SO.U
