import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.ArtinianHensel
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.KuranishiAtP
open Polynomial IsLocalRing ArtinAllFields ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA
open scoped TensorProduct

theorem bNil_mem {S : Type} [CommRing S] [IsLocalRing S] (hN : IsNilpotent (maximalIdeal S)) {x : S}
    (hx : x ∈ maximalIdeal S) : IsNilpotent x := by
  obtain ⟨N, hN⟩ := hN
  refine ⟨N, ?_⟩
  have := Ideal.pow_mem_pow hx N
  rwa [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at this

section
variable {κ : Type} [Field κ]

theorem residueMap_algHom {R R' : ArtinLocalAlgebra κ} (f : R.S →ₐ[κ] R'.S) (x : R.S) : R'.r (f x) = R.r x := by
  have hm : x - algebraMap κ R.S (R.r x) ∈ maximalIdeal R.S :=
    (residueMap_eq_zero_iff₂ R).mp (by rw [map_sub, R.r.commutes]; exact sub_self _)
  have hn := (bNil_mem (isNilpotent_maximalIdeal_artinian R) hm).map f
  have h2 : f (x - algebraMap κ R.S (R.r x)) ∈ maximalIdeal R'.S := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨N, hN⟩ := hn
    have := hu.pow N
    rw [hN] at this
    exact not_isUnit_zero this
  have h3 := (residueMap_eq_zero_iff₂ R').mpr h2
  rw [map_sub, map_sub, f.commutes, R'.r.commutes, sub_eq_zero] at h3
  exact h3

variable {W : Type} [CommRing W] [Algebra κ W]

theorem tensorProduct_map_id_eq_rTensor {A B : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B] (f : A →ₐ[κ] B)
    (t : A ⊗[κ] W) : Algebra.TensorProduct.map f (AlgHom.id κ W) t = f.toLinearMap.rTensor W t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.TensorProduct.map_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem bUnit_iff (R : ArtinLocalAlgebra κ) (t : R.S ⊗[κ] W) :
    IsUnit t ↔ IsUnit (Algebra.TensorProduct.map R.r (AlgHom.id κ W) t) := by
  constructor
  · exact fun h => h.map _
  · intro hu
    set π := Algebra.TensorProduct.map R.r (AlgHom.id κ W) with hπ
    set σ := Algebra.TensorProduct.map (Algebra.ofId κ R.S) (AlgHom.id κ W) with hσ
    have hπσ : ∀ z, π (σ z) = z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [hπ, hσ, Algebra.TensorProduct.map_tmul, R.r.commutes]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    let J : Ideal (R.S ⊗[κ] W) := Ideal.map (Algebra.TensorProduct.includeLeft : R.S →ₐ[κ] R.S ⊗[κ] W) (maximalIdeal R.S)
    have hJ : ∀ z, z - σ (π z) ∈ J := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        have hm : x - algebraMap κ R.S (R.r x) ∈ maximalIdeal R.S :=
          (residueMap_eq_zero_iff₂ R).mp (by rw [map_sub, R.r.commutes]; exact sub_self _)
        have e : x ⊗ₜ[κ] y - σ (π (x ⊗ₜ[κ] y)) =
            (Algebra.TensorProduct.includeLeft (S := κ) : R.S →ₐ[κ] R.S ⊗[κ] W) (x - algebraMap κ R.S (R.r x)) * ((1 : R.S) ⊗ₜ[κ] y) := by
          simp [hπ, hσ, Algebra.TensorProduct.map_tmul, TensorProduct.sub_tmul, sub_mul, Algebra.TensorProduct.tmul_mul_tmul]
        rw [e]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hm)
      | add x y hx hy =>
        have e : x + y - σ (π (x + y)) = (x - σ (π x)) + (y - σ (π y)) := by
          rw [map_add, map_add]; abel
        rw [e]; exact Ideal.add_mem _ hx hy
    have hJn : ∀ z ∈ J, IsNilpotent z := by
      obtain ⟨N, hN⟩ := isNilpotent_maximalIdeal_artinian R
      intro z hz
      refine ⟨N, ?_⟩
      have h1 := Ideal.pow_mem_pow hz N
      rw [← Ideal.map_pow, hN, Ideal.zero_eq_bot, Ideal.map_bot, Ideal.mem_bot] at h1
      exact h1
    obtain ⟨v, hv⟩ := hu
    have hπu : π (t * σ ↑v⁻¹) = 1 := by
      rw [map_mul, hπσ, ← hv, Units.mul_inv]
    have hn : t * σ ↑v⁻¹ - 1 ∈ J := by
      have := hJ (t * σ ↑v⁻¹)
      rwa [hπu, map_one] at this
    have hu1 : IsUnit (t * σ ↑v⁻¹) := by
      have := (hJn _ hn).isUnit_one_add
      rwa [add_sub_cancel] at this
    exact isUnit_of_mul_isUnit_left hu1

theorem bUnit_map {R R' : ArtinLocalAlgebra κ} (f : R.S →ₐ[κ] R'.S) (t : R.S ⊗[κ] W) :
    IsUnit (f.toLinearMap.rTensor W t) ↔ IsUnit t := by
  have h : ∀ z, Algebra.TensorProduct.map R'.r (AlgHom.id κ W) (Algebra.TensorProduct.map f (AlgHom.id κ W) z) =
      Algebra.TensorProduct.map R.r (AlgHom.id κ W) z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [Algebra.TensorProduct.map_tmul, residueMap_algHom]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  rw [← tensorProduct_map_id_eq_rTensor, bUnit_iff R', bUnit_iff R t, h]

theorem bInv_map {A B : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B] (Φ : A →ₐ[κ] B) (u : A)
    (h : IsUnit (Φ u) ↔ IsUnit u) : Φ (Ring.inverse u) = Ring.inverse (Φ u) := by
  by_cases hu : IsUnit u
  · obtain ⟨v, rfl⟩ := hu
    have : Φ ↑v = ↑(Units.map (Φ : A →* B) v) := rfl
    rw [Ring.inverse_unit, this, Ring.inverse_unit, ← map_inv]
    rfl
  · rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ (mt h.mp hu), map_zero]

end

theorem bIsCont_map {Λ T M M' : Type} [CommRing Λ] [TopologicalSpace T] [AddCommGroup M] [Module Λ M]
    [AddCommGroup M'] [Module Λ M'] (g : M →ₗ[Λ] M') {ψ : T → M} (h : IsCont Λ ψ) : IsCont Λ (g ∘ ψ) := by
  unfold IsCont at h ⊢
  obtain ⟨N, hN, h1, h2⟩ := h
  refine ⟨N.map g, hN.map g, fun t => Submodule.mem_map_of_mem (h1 t), fun n t => (h2 n t).mono fun t' ht' => ?_⟩
  have := Submodule.mem_map_of_mem (f := g) ht'
  rw [Submodule.map_smul''] at this
  simpa [map_sub] using this

theorem bIsCont_smul {Λ T M : Type} [CommRing Λ] [TopologicalSpace T] [AddCommGroup M] [Module Λ M]
    {ψ : T → M} (h : IsCont Λ ψ) (c : T → Λ)
    (hc : ∀ (n : ℕ) (t : T), ∀ᶠ t' in nhds t, c t' - c t ∈ Ring.jacobson Λ ^ n) :
    IsCont Λ (fun t => c t • ψ t) := by
  unfold IsCont at h ⊢
  obtain ⟨N, hN, h1, h2⟩ := h
  refine ⟨N, hN, fun t => N.smul_mem _ (h1 t), fun n t => ((h2 n t).and (hc n t)).mono fun t' hh => ?_⟩
  obtain ⟨ha, hb⟩ := hh
  have e : c t' • ψ t' - c t • ψ t = c t' • (ψ t' - ψ t) + (c t' - c t) • ψ t := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ ha) (Submodule.smul_mem_smul hb (h1 t))

theorem bZp_cont {p : ℕ} [Fact p.Prime] {O Λ T : Type} [CommRing O] [ArtinAllFields.EF.IsScal p O] [PComplete p O]
    [CommRing Λ] [IsLocalRing Λ] [Algebra O Λ] [IsLocalHom (algebraMap O Λ)] [TopologicalSpace T]
    (ξ : T → ℤ_[p]) (hξ : Continuous ξ) (n : ℕ) (t : T) :
    ∀ᶠ t' in nhds t, algebraMap O Λ (padicIntHom p O (ξ t')) - algebraMap O Λ (padicIntHom p O (ξ t)) ∈ Ring.jacobson Λ ^ n := by
  rw [ringJacobson_eq_maximalIdeal]
  have hball : ∀ᶠ t' in nhds t, ξ t' ∈ Metric.closedBall (ξ t) ((p : ℝ) ^ (-(n : ℤ))) :=
    (hξ.tendsto t).eventually (Metric.closedBall_mem_nhds (ξ t) (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _))
  filter_upwards [hball] with t' ht'
  rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow] at ht'
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp ht'
  have e : algebraMap O Λ (padicIntHom p O (ξ t')) - algebraMap O Λ (padicIntHom p O (ξ t)) =
      algebraMap O Λ (padicIntHom p O w) * (p : Λ) ^ n := by
    rw [← map_sub, ← map_sub, ← hw, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast]
  rw [e]
  apply Ideal.mul_mem_left
  apply Ideal.pow_mem_pow
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' : IsUnit (algebraMap O Λ (p : O)) := by rwa [map_natCast]
  have := isUnit_of_map_unit (algebraMap O Λ) _ hu'
  exact ((IsLocalRing.mem_maximalIdeal _).mp (ArtinAllFields.EF.IsScal.p_mem (p := p) (O := O))) this

end ArtinAllFieldsProofs.KuranishiAtP
