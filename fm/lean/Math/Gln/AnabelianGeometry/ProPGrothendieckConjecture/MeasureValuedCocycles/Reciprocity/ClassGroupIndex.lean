import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusPowersGenerate
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Places.Part04

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField
open scoped Pointwise nonZeroDivisors
variable {K Ω B : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [CommGroup B] [IsAlgClosure K Ω]

open Classical in
def idealClassOrOne (I : Ideal (𝓞 K)) : ClassGroup (𝓞 K) := if h : I ∈ (Ideal (𝓞 K))⁰ then ClassGroup.mk0 ⟨I, h⟩ else 1

theorem om_ur_k_eq_classGroup_mk0 (I : (Ideal (𝓞 K))⁰) : om idealClassOrOne (I : Ideal (𝓞 K)) = ClassGroup.mk0 I := by
  have e : ∀ I : (Ideal (𝓞 K))⁰, idealClassOrOne (I : Ideal (𝓞 K)) = ClassGroup.mk0 I := fun I => dif_pos I.2
  rw [idealExtension_eq_of_map_mul idealClassOrOne _ _ (nonZeroDivisors.coe_ne_zero I), e]
  · rw [← Ideal.one_eq_top]; exact (e 1).trans (map_one _)
  · intro I J hI hJ
    have := e (⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ * ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩)
    rw [map_mul, ← e, ← e] at this
    exact this

theorem k_span (a : 𝓞 K) : om idealClassOrOne (Ideal.span {a}) = 1 := by
  by_cases ha : Ideal.span {a} = ⊥
  · rw [ha, om_bot_eq_one]
  · exact (om_ur_k_eq_classGroup_mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero ha⟩).trans ((ClassGroup.mk0_eq_one_iff _).2 ⟨a, rfl⟩)

theorem k_onto (p : ℕ) [Fact p.Prime] (y : ClassGroup (𝓞 K)) : ∃ I, IsNonzeroCoprimeIdeal p I ∧ om idealClassOrOne I = y := by
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective y⁻¹
  have h0 : (J : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
  have hp : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by simpa using (Fact.out : p.Prime).ne_zero
  obtain ⟨a, ha⟩ := IsDedekindDomain.exists_sup_span_eq (I := J.1 * Ideal.span {(p : 𝓞 K)}) (J := J.1) Ideal.mul_le_left (mul_ne_zero h0 hp)
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 (le_sup_right.trans ha.le)
  rw [hI, ← Ideal.mul_sup] at ha
  have h1 : I ⊔ Ideal.span {(p : 𝓞 K)} = ⊤ := by
    rw [sup_comm, ← Ideal.one_eq_top]
    exact mul_left_cancel₀ h0 (ha.trans (mul_one _).symm)
  have h2 : I ≠ ⊥ := by
    rintro rfl
    obtain ⟨v, hv, hpv⟩ := gal_place K p
    rw [bot_sup_eq] at h1
    exact hv.ne_top (top_le_iff.1 (h1 ▸ (Ideal.span_singleton_le_iff_mem _).2 hpv))
  refine ⟨I, ⟨h2, h1⟩, ?_⟩
  have := k_span a
  rw [hI, idealExtension_mul₂ _ h0 h2, om_ur_k_eq_classGroup_mk0, hJ, inv_mul_eq_one] at this
  exact this.symm

theorem exists_classGroup_subgroup_card_range_le_index (hAC : AmbiguousClasses) [IsTotallyComplex K] [IsCyclic B] (ψ : (Ω ≃ₐ[K] Ω) →* B) (ho : IsOpen (ψ.ker : Set (Ω ≃ₐ[K] Ω)))
    (hi : ∀ w : Ideal (𝓞 Ω), w.IsMaximal → w.inertia (Ω ≃ₐ[K] Ω) ≤ ψ.ker) : ∃ H : Subgroup (ClassGroup (𝓞 K)), Nat.card ψ.range ≤ H.index ∧
      ∀ g ∈ ψ.ker, ∀ q k, q.IsMaximal → actsAsFrobeniusPow g q k → idealClassOrOne (q.comap (algebraMap (𝓞 K) (𝓞 Ω))) ^ k ∈ H := by
  obtain ⟨L, hL, e⟩ := exists_finiteDimensional_fixingSubgroup_eq ψ.ker ho
  haveI : NumberField L := NumberField.of_module_finite K L
  haveI : IsAlgClosure L Ω := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  haveI : IsGalois K L := (InfiniteGalois.normal_iff_isGalois L).1 (e ▸ inferInstance)
  have ek : (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L).ker = ψ.ker := L.restrictNormalHom_ker.trans e
  let ε : (L ≃ₐ[K] L) ≃* ψ.range := ((QuotientGroup.quotientKerEquivOfSurjective _ (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) Ω)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq ek)).trans (QuotientGroup.quotientKerEquivRange ψ)
  haveI : IsCyclic (L ≃ₐ[K] L) := isCyclic_of_surjective ε.symm ε.symm.surjective
  obtain ⟨H, h1, h2⟩ := hAC K L fun Q hQ => by
    obtain ⟨w, hw, rfl⟩ := gal_over L Ω Q
    rw [← thIS K Ω L w hw, Subgroup.map_eq_bot_iff, ek]
    exact hi w hw
  refine ⟨H, ?_, fun g hg q k hq hP => ?_⟩
  · rwa [← Nat.card_congr ε.toEquiv, IsGalois.card_aut_eq_finrank]
  · obtain ⟨f, e1, -, e3⟩ := exists_residueDegree_actsAsFrobeniusPow L q hq
    obtain ⟨j, rfl⟩ := e3 g (e ▸ hg) k hP
    have hm : (q.comap (algebraMap (𝓞 K) (𝓞 Ω))).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal q
    have h0 : Ideal.relNorm (𝓞 K) (q.comap (algebraMap (𝓞 L) (𝓞 Ω))) ∈ (Ideal (𝓞 K))⁰ := by
      rw [e1]; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (ringOfIntegers_ne_bot_of_isMaximal hm))
    have := h2 _ h0
    rw [← om_ur_k_eq_classGroup_mk0] at this
    simp only [e1, idealExtension_pow, om_of_isMaximal _ hm] at this
    rw [pow_mul]
    exact H.pow_mem this j
end ProPGrothendieck.MeasureValuedCocycles
