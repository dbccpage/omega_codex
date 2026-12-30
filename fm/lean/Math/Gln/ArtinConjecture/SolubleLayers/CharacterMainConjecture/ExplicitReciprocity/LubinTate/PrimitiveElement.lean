import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.CanonicalTopology
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}

namespace Prim
open PadicHodge.O

theorem dvd {ϖ : OE E} (hϖ : IsUnif E ϖ) (σ : Sg E) {m : ℕ} (hm : 1 < m) {x y : IntegersTensorAinf E} (h : sO σ ϖ + thS σ x ^ m = 0) (hy : thS σ y = 0) :
    O.eps (jS σ) * (algebraMap _ _ ϖ + x ^ m) + (1 - O.eps (jS σ)) ∣ y := by
  have := isAdicComplete_TO_span_of_dvd_p (u_dvd_p hϖ) hϖ.2.2.1
  refine dvd_of_iter (algebraMap _ (IntegersTensorAinf E) ϖ) _ (thS σ · = 0) (fun y hy => ?_) y hy
  set z := O.eps (jS σ) * (algebraMap _ _ ϖ + x ^ m) + (1 - O.eps (jS σ)) with hz
  have nr (r : IntegersTensorAinf E) : ‖thS σ r - (red (jS σ) r).untilt‖ ≤ ‖(ϖ : Qp p)‖ := by
    obtain ⟨c, e⟩ := th_lift hϖ σ r
    rw [e, add_sub_cancel_left, norm_mul, norm_embedding_integer]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_thetaEmbedding_le_one _ _)
  have nx : ‖thS σ x‖ ^ m = ‖(ϖ : Qp p)‖ := by rw [← norm_pow, eq_neg_of_add_eq_zero_right h, norm_neg, norm_embedding_integer]
  have le : ‖thS σ x‖ ≤ nF (red (jS σ) x) := by
    have := IsUltrametricDist.norm_add_le_max (thS σ x - (red (jS σ) x).untilt) (red (jS σ) x).untilt
    rw [sub_add_cancel, le_max_iff] at this
    exact this.resolve_left fun l => (pow_lt_self_of_lt_one₀ (norm_pos_iff.2 hϖ.2.1) hϖ.2.2.1 hm).not_ge
      (nx.ge.trans (pow_le_pow_left₀ (norm_nonneg _) (l.trans (nr x)) m))
  have d (ψ : SpecialFibreComponents E) : red ψ z ∣ red ψ y := by
    rw [hz, map_add, map_mul, map_sub, map_add, map_one, map_pow, red_eps, red_aT, J_small ψ hϖ.2.2.1]
    split_ifs with e
    · rw [e, sub_self, add_zero, one_mul, zero_add, tilt_dvd_iff_nF_le, tiltNorm_pow₃]
      have := nr y
      rw [hy, zero_sub, norm_neg, ← nx] at this
      exact this.trans (pow_le_pow_left₀ (norm_nonneg _) le m)
    · simp
  choose b hb using d
  obtain ⟨r, hr⟩ := red_surj b
  obtain ⟨c, e⟩ := (red_ker' hϖ (y - z * r)).1 fun ψ => by rw [map_sub, map_mul, hr, hb, sub_self]
  refine ⟨r, c, ?_, sub_eq_iff_eq_add'.1 e⟩
  have z0 : thS σ z = 0 := by rw [hz, map_add, map_mul, map_sub, map_add, map_one, map_pow, thetaEmbedding_algebraMap, h, thetaEmbedding_idempotent]; simp
  have e := congrArg (‖thS σ ·‖) e
  simp only [RingHom.map_sub, RingHom.map_mul, hy, z0, thetaEmbedding_algebraMap, norm_mul, norm_embedding_integer, zero_mul, sub_self, norm_zero, zero_eq_mul, norm_eq_zero] at e
  exact e.resolve_left hϖ.2.1

theorem one_sub_mem (I : Ideal (IntegersTensorAinf E)) (j : SpecialFibreComponents E) (h : ∀ ψ ≠ j, ∃ r ∈ I, IsUnit (red ψ r)) : 1 - O.eps j ∈ I := by
  classical
  have := Fintype.ofFinite (SpecialFibreComponents E)
  choose! r m u using h
  have u : IsUnit (O.eps j + ∑ ψ ∈ {j}ᶜ, O.eps ψ * r ψ) := unit_of_red _ fun ψ => by
    rw [map_add, map_sum]
    by_cases e : ψ = j <;> simp [red_eps, e, u]
  rw [← I.unit_mul_mem_iff_mem u, add_mul, (eps_idem j).mul_one_sub_self, zero_add]
  exact I.mul_mem_right _ (I.sum_mem fun ψ h => I.mul_mem_left _ (m ψ (by simpa using h)))

variable (E) in
noncomputable def incl : IntegersTensorAinf E →+* TensorAinf p := (Algebra.TensorProduct.map (OE E).val (.id ℤ_[p] (Ainf p))).toRingHom

theorem incl_tmul (a : OE E) (b : Ainf p) : incl E (a ⊗ₜ b) = a.1 ⊗ₜ b := rfl

theorem th_incl (r : IntegersTensorAinf E) : th (incl E r) = thS E.val r := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [RingHom.map_zero]
  | add x y a b => simp only [RingHom.map_add, a, b]
  | tmul a b => rw [incl_tmul, th, RingHom.comp_apply, cmp_tmul, map_mul, G.thetaBdR_algClosureToBdRPlus, G.thetaBdR_ainfToBdRPlus]; rfl

theorem kills {f : ℕ} (hf : 0 < f) (dig : ∀ a : OE E, ∃ t : OE E, t.1 ^ p ^ f = t ∧ ‖a.1 - t‖ < 1) {u : TensorAinf p} (hu : InTeichmullerDigitSummand f u) :
    incl E (1 - O.eps (jS E.val)) * u = 0 := by
  refine (Submodule.mem_annihilator_span_singleton u _).1 (one_sub_mem (.comap (incl E) (Submodule.span (TensorAinf p) {u}).annihilator) _ fun ψ n => ?_)
  obtain ⟨a, n⟩ := DFunLike.ne_iff.1 n
  obtain ⟨t, e, l⟩ := dig a
  have c (ψ : SpecialFibreComponents E) : ψ a = ψ t := by rw [← sub_eq_zero, ← map_sub]; exact J_small ψ l
  obtain ⟨y, fy, hy⟩ := ReciprocityPeriods.fD_digit_eq_teichmuller hf e
  have hy := congrArg (thD p) hy
  rw [G.thetaBdR_algClosureToBdRPlus, G.thetaBdR_ainfToBdRPlus, theta_teichmuller_eq_untilt₂] at hy
  have j := jS_eq_pi0_of_norm_sub_untilt_lt_one E.val t y (by rw [show sO E.val t = y.untilt from hy]; simp)
  refine ⟨algebraMap _ _ t - iT E (tm y), (Submodule.mem_annihilator_span_singleton u _).2 ?_, ?_⟩
  · rw [map_sub, smul_eq_mul, sub_mul, sub_eq_zero, aT_eq, ainfInclusion_eq_one_tmul, incl_tmul, incl_tmul]
    exact (Algebra.smul_def t.1 u).symm.trans (hu t y fy hy)
  · rw [map_sub, red_aT, reduction_ainfInclusion, coeffZero_teichmuller, integerTilt_isUnit_iff_tiltNorm_eq_one]
    refine (tiltNorm_le_one₃ _).eq_of_not_lt ?_
    rwa [← pi0_small, map_sub, ← j, residueProj_eq_self (component_mem_residueField ψ t), sub_eq_zero, ← c, ← c]

theorem quot {f m : ℕ} (hf : 0 < f) (hm : 1 < m) (dig : ∀ a : OE E, ∃ t : OE E, t.1 ^ p ^ f = t ∧ ‖a.1 - t‖ < 1) {π : Qp p} (hπ : IsUnif E π)
    {x y : TensorAinf p} (hx : x ∈ Lat E) (hy : y ∈ Lat E) (h : π + th x ^ m = 0) (h0 : th y = 0) :
    ∃ η, ∀ u, InTeichmullerDigitSummand f u → u * (η * (algebraMap (Qp p) _ π + x ^ m)) = u * y := by
  obtain ⟨x, rfl⟩ : ∃ r, incl E r = x := hx
  obtain ⟨y, rfl⟩ : ∃ r, incl E r = y := hy
  obtain ⟨π, rfl⟩ : ∃ a : OE E, a.1 = π := ⟨⟨π, hπ.1, hπ.2.2.1.le⟩, rfl⟩
  rw [th_incl] at h h0
  obtain ⟨b, rfl⟩ := dvd hπ E.val hm h h0
  refine ⟨incl E b, fun u hu => ?_⟩
  have k := kills hf dig hu
  rw [show algebraMap (Qp p) (TensorAinf p) π = incl E (algebraMap _ _ π) from rfl]
  simp only [RingHom.map_mul, RingHom.map_add, RingHom.map_sub, RingHom.map_one, RingHom.map_pow] at k ⊢
  linear_combination incl E b * (incl E (algebraMap _ _ π) + incl E x ^ m - 1) * k

end Prim

theorem exists_quot (odd : p ≠ 2) {x y : TensorAinf p} (hx : x ∈ Lat (K.map s.toAlgHom)) (hy : y ∈ Lat (K.map s.toAlgHom))
    (h : emb K s U.π + th x ^ (p ^ U.f - 1) = 0) (h0 : th y = 0) :
    ∃ η, ∀ u, InTeichmullerDigitSummand U.f u → u * (η * (algebraMap (Qp p) _ (s U.π) + x ^ (p ^ U.f - 1))) = u * y := by
  refine Prim.quot (E := K.map s.toAlgHom) U.f_pos ?_ ?_ (π := s U.π) ⟨⟨_, U.π.2, rfl⟩, by simpa using U.ne, (PadicHodge.norm_gal s _).trans_lt U.lt, ?_⟩ hx hy h h0
  · have := Nat.le_self_pow U.f_pos.ne' p; have := hp.out.two_le; omega
  · rintro ⟨_, ⟨a, ha, rfl⟩, l⟩
    have l : ‖a‖ ≤ 1 := (PadicHodge.norm_gal s a).ge.trans l
    obtain ⟨t, ⟨e, n⟩, -⟩ := U.existsUnique_digit (a := ⟨a, ha⟩) l
    have t1 : ‖t‖ ≤ 1 := not_lt.1 fun l => (lt_self_pow₀ l (Nat.one_lt_pow U.f_pos.ne' hp.out.one_lt)).ne (by rw [← norm_pow, e])
    exact ⟨⟨s t, ⟨_, t.2, rfl⟩, (PadicHodge.norm_gal s _).trans_le t1⟩, show s t ^ _ = s t by rw [← map_pow, ← IntermediateField.coe_pow, e],
      show ‖s a - s t‖ < 1 by rw [← map_sub, PadicHodge.norm_gal]; exact n⟩
  · rintro _ ⟨a, ha, rfl⟩
    change ‖s a‖ < 1 → ‖s a‖ ≤ _
    rw [PadicHodge.norm_gal, PadicHodge.norm_gal]; exact U.max ⟨a, ha⟩

end ArtinSoluble.C.Rec.Leg
