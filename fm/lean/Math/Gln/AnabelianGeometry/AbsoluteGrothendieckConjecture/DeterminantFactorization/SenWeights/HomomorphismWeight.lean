import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SenWeights.WeightExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.CoboundaryVanishing

namespace AbsoluteGrothendieck.DeterminantFactorization.SenWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem inertia_smul_smul (a b : padicInertiaSubgroup p) (x : ℂ_[p]) : a • b • x = (a * b) • x := by
  rw [padicInertia_smul_eq_coe_smul a, padicInertia_smul_eq_coe_smul b, padicInertia_smul_eq_coe_smul (a * b), Subgroup.coe_mul]
  exact (mul_smul _ _ _).symm

theorem hasSenWeight_smul_of_mem (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p)))
    (la : padicInertiaSubgroup p → ℚ_[p]) (hadd : ∀ σ ∈ H, ∀ τ ∈ H, la (σ * τ) = la σ + la τ) (w : ℂ_[p])
    (hw : HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) w) (σ0 : padicInertiaSubgroup p) (hσ0 : σ0 ∈ H) :
    HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) (σ0 • w) := by
  obtain ⟨H', v, hH', hv⟩ := hw
  have hKo : IsOpen ((H' ⊓ H ⊓ cyclotomicKerModPow p 1 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) :=
    (hH'.inter hH).inter (cyclotomicKerModPow_open 1)
  refine ⟨(H' ⊓ H ⊓ cyclotomicKerModPow p 1).comap (MulAut.conj σ0⁻¹).toMonoidHom, σ0 • v, ?_,
    fun τ hτ => ?_⟩
  · have hc : Continuous fun τ : padicInertiaSubgroup p => σ0⁻¹ * τ * σ0⁻¹⁻¹ :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact hKo.preimage hc
  · have hτ' : σ0⁻¹ * τ * σ0 ∈ H' ⊓ H ⊓ cyclotomicKerModPow p 1 := by simpa using hτ
    have hcomm : σ0 * (σ0⁻¹ * τ * σ0) = τ * σ0 := by group
    have hτH : τ ∈ H := by
      have e : τ = σ0 * (σ0⁻¹ * τ * σ0) * σ0⁻¹ := by group
      rw [e]
      exact H.mul_mem (H.mul_mem hσ0 hτ'.1.2) (H.inv_mem hσ0)
    have hla : la (σ0⁻¹ * τ * σ0) = la τ := by
      rw [hadd _ (H.mul_mem (H.inv_mem hσ0) hτH) _ hσ0, hadd _ (H.inv_mem hσ0) _ hτH,
        additive_on_subgroup_map_inv hadd hσ0]
      ring
    have hχu : inertiaCyclotomicChar p (σ0⁻¹ * τ * σ0) = inertiaCyclotomicChar p τ := by
      rw [map_mul, map_mul, map_inv, mul_comm ((inertiaCyclotomicChar p) σ0)⁻¹, mul_assoc, inv_mul_cancel,
        mul_one]
    have hχ : inertiaCyclotomicCharVal p (σ0⁻¹ * τ * σ0) = inertiaCyclotomicCharVal p τ := by
      show ((inertiaCyclotomicChar p (σ0⁻¹ * τ * σ0) : ℤ_[p]ˣ) : ℤ_[p]) = ((inertiaCyclotomicChar p τ : ℤ_[p]ˣ) : ℤ_[p])
      rw [hχu]
    have hA : σ0 • algebraMap ℚ_[p] ℂ_[p] (la (σ0⁻¹ * τ * σ0)) =
        algebraMap ℚ_[p] ℂ_[p] (la (σ0⁻¹ * τ * σ0)) :=
      padicAbsGalois_smul_algebraMap (σ0 : padicAbsGaloisGroup p) _
    have hL : σ0 • padicLogSeries p (padicIntToComplexPadic p (inertiaCyclotomicCharVal p (σ0⁻¹ * τ * σ0))) =
        padicLogSeries p (padicIntToComplexPadic p (inertiaCyclotomicCharVal p (σ0⁻¹ * τ * σ0))) := by
      have hfix : σ0 • (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (σ0⁻¹ * τ * σ0)) =
          (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p (σ0⁻¹ * τ * σ0)) := AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ0 _
      rw [padicInertia_smul_eq_coe_smul, smul_padicLogSeries _ (chi_disc hτ'.2), ← padicInertia_smul_eq_coe_smul]
      exact congrArg (padicLogSeries p) hfix
    have e := hv _ hτ'.1.1
    beta_reduce at e ⊢
    have e2 := congrArg (fun x => σ0 • x) e
    beta_reduce at e2
    rw [padicInertia_smul_sub₂, inertia_smul_mul₇, hA, hL, padicInertia_smul_sub₂, inertia_smul_smul, hcomm, ← inertia_smul_smul, hla, hχ] at e2
    exact e2

theorem continuousOn_integralTruncation (la : padicInertiaSubgroup p → ℚ_[p]) (S : Set (padicInertiaSubgroup p)) (hS : ∀ σ ∈ S, ‖la σ‖ ≤ 1)
    (hc : ContinuousOn la S) : ContinuousOn (integralTruncation la) S := by
  rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
  have e : S.domRestrict (integralTruncation la) = fun x : S => (⟨la x, hS x x.2⟩ : ℤ_[p]) := by
    funext x
    apply PadicInt.ext
    exact g_coe la (hS x x.2)
  rw [e]
  exact hc.subtype_mk _

theorem additive_on_subgroup_map_pow {H : Subgroup (padicInertiaSubgroup p)} {la : padicInertiaSubgroup p → ℚ_[p]}
    (hadd : ∀ σ ∈ H, ∀ τ ∈ H, la (σ * τ) = la σ + la τ) {σ : padicInertiaSubgroup p} (hσ : σ ∈ H) (n : ℕ) :
    la (σ ^ n) = (n : ℚ_[p]) * la σ := by
  induction n with
  | zero => simp [additive_on_subgroup_map_one hadd]
  | succ n ih =>
    rw [pow_succ, hadd _ (H.pow_mem hσ n) _ hσ, ih]
    push_cast
    ring

theorem additive_eq_zero_of_senWeight_zero (H : Subgroup (padicInertiaSubgroup p)) (la : padicInertiaSubgroup p → ℚ_[p])
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hc : ContinuousOn la H)
    (hadd : ∀ σ ∈ H, ∀ τ ∈ H, la (σ * τ) = la σ + la τ)
    (h0 : HasSenWeight p (fun σ => algebraMap ℚ_[p] ℂ_[p] (la σ)) 0) : ∀ σ ∈ H, la σ = 0 := by
  obtain ⟨H', v, hH', hv⟩ := h0
  set K2 := H' ⊓ integralValueSubgroup H la hadd with hK2
  have hK2o : IsOpen (K2 : Set (padicInertiaSubgroup p)) := hH'.inter (isOpen_integralValueSubgroup H la hadd hH hc)
  have hS1 := AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.hom_eq_zero_of_coboundary_holds p K2 (integralTruncation la) v hK2o
    (continuousOn_integralTruncation la _ (fun σ hσ => hσ.2.2) (hc.mono fun σ hσ => hσ.2.1))
    (fun σ hσ τ hτ => by
      apply PadicInt.ext
      rw [PadicInt.coe_add, g_coe la (K2.mul_mem hσ hτ).2.2, g_coe la hσ.2.2,
        g_coe la hτ.2.2]
      exact hadd σ hσ.2.1 τ hτ.2.1)
    (fun τ hτ => by
      have e := hv τ hτ.1
      beta_reduce at e
      rw [zero_mul, sub_zero] at e
      rw [← e]
      exact (padicIntToComplexPadic_eq_algebraMap_of_norm_le_one la hτ.2.2).symm)
  have hK0 : ∀ τ ∈ K2, la τ = 0 := by
    intro τ hτ
    rw [← g_coe la hτ.2.2, hS1 τ hτ]
    rfl
  intro σ hσ
  have : Finite (padicInertiaSubgroup p ⧸ K2) := K2.quotient_finite_of_isOpen hK2o
  obtain ⟨n, hn, -, hmem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := K2)) σ
  have h := hK0 _ hmem
  rw [additive_on_subgroup_map_pow hadd hσ n] at h
  have hn0 : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  exact (mul_eq_zero.1 h).resolve_left hn0

theorem homWeightExistsUnique_holds (p : ℕ) [Fact p.Prime] : HomWeightExistsUnique p := by
  intro hp H la hH hc hadd
  obtain ⟨w, hw⟩ := exists_senWeight_of_continuous_additive hp H la hH hc hadd
  refine ⟨⟨w, hw, fun w' hw' => hasSenWeight_unique hp _ _ _ hw' hw⟩, fun w' hw' σ hσ =>
    hasSenWeight_unique hp _ _ _ (hasSenWeight_smul_of_mem H hH la hadd w' hw' σ hσ) hw',
    fun h0 σ hσ => additive_eq_zero_of_senWeight_zero H la hH hc hadd h0 σ hσ⟩

end

end AbsoluteGrothendieck.DeterminantFactorization.SenWeights
