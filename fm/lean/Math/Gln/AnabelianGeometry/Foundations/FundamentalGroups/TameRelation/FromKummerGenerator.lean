import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameRelation.KummerGeneratorStatement

noncomputable section

namespace PadicSections
namespace G

theorem kummerTameRelation_of_kummerGenerator (hK : ConstantCharacterHasKummerGenerator) (hV : DecompositionPreservesValuation) :
    KummerTameRelation := by
  intro p l _ hl hpl F K' _ _ _ _ _ hKf th a hin r hr hrp u hu0 hfix s ph ta d hs hFr hta hgeo
  classical
  have : Fact r.Prime := ⟨hr⟩
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have : CharP (HE.Cl K') p :=
    charP_of_injective_algebraMap (algebraMap K' (HE.Cl K')).injective p
  have : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap
      (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective p
  have hpr : ¬ p ∣ r := fun h => hrp ((Nat.prime_dvd_prime_iff_eq (Fact.out) hr).mp h).symm
  have : NeZero (r : HE.Cl (RatFunc (ZMod p))) :=
    ⟨fun h => hpr ((CharP.cast_eq_zero_iff _ p r).mp h)⟩
  have : NeZero (r : HE.Cl K') := ⟨fun h => hpr ((CharP.cast_eq_zero_iff _ p r).mp h)⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have hmu : ∀ g, IsTrivialOnConstants p g → ∀ z : HE.Cl (RatFunc (ZMod p)), z ^ r = 1 →
      th g z = z := fun g hg z hz =>
    (hin.ker g).mpr hg z ⟨r - 1, by have := hr.two_le; omega, pow_pow_sub_one_eq_self_of_pow_prime_eq_one p r hr hrp z hz⟩
  have hχr : ∀ g, IsTrivialOnConstants p g → (th g u / u) ^ r = 1 := by
    intro g hg
    rw [div_pow, ← map_pow, hfix g hg, div_self (pow_ne_zero _ hu0)]
  have hχmul : ∀ g h, IsTrivialOnConstants p g → IsTrivialOnConstants p h →
      th (g * h) u / u = (th g u / u) * (th h u / u) := by
    intro g h hg hh
    have e2 : th (g * h) u = th g (th h u) := by rw [map_mul]; rfl
    have e3 : th g (th h u) = (th h u / u) * th g u := by
      conv_lhs => rw [show th h u = (th h u / u) * u by field_simp]
      rw [map_mul, hmu g hg _ (hχr h hh)]
    rw [e2, e3]; field_simp
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl (RatFunc (ZMod p))) r
  obtain ⟨ω', hω'⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl K') r
  let e : rootsOfUnity r (HE.Cl (RatFunc (ZMod p))) ≃* rootsOfUnity r (HE.Cl K') :=
    mulEquivOfPrimeCardEq hω.card_rootsOfUnity hω'.card_rootsOfUnity
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : HE.GK K' → HE.Cl K', ψ = fun g =>
      if hg : IsTrivialOnConstants p g then
        ((e (rootsOfUnity.mkOfPowEq _ (hχr g hg)) : (HE.Cl K')ˣ) : HE.Cl K') else 1 := ⟨_, rfl⟩
  have hψ : ∀ g (hg : IsTrivialOnConstants p g),
      ψ g = ((e (rootsOfUnity.mkOfPowEq _ (hχr g hg)) : (HE.Cl K')ˣ) : HE.Cl K') :=
    fun g hg => by rw [hψdef]; exact dif_pos hg
  have hψr : ∀ g, IsTrivialOnConstants p g → ψ g ^ r = 1 := by
    intro g hg
    rw [hψ g hg, ← Units.val_pow_eq_pow_val,
      (mem_rootsOfUnity _ _).mp (e (rootsOfUnity.mkOfPowEq _ (hχr g hg))).2, Units.val_one]
  have hψ0 : ∀ g, IsTrivialOnConstants p g → ψ g ≠ 0 := by
    intro g hg; rw [hψ g hg]; exact Units.ne_zero _
  have hψk : ∀ g, IsTrivialOnConstants p g → ψ g ∈ HE.kSet (K := K') p := fun g hg =>
    ⟨r - 1, by have := hr.two_le; omega, pow_pow_sub_one_eq_self_of_pow_prime_eq_one p r hr hrp _ (hψr g hg)⟩
  have hψmul : ∀ g h, IsTrivialOnConstants p g → IsTrivialOnConstants p h → ψ (g * h) = ψ g * ψ h := by
    intro g h hg hh
    have hgh := isTrivialOnConstants_mul p g h hg hh
    have hm : rootsOfUnity.mkOfPowEq _ (hχr (g * h) hgh) =
        rootsOfUnity.mkOfPowEq _ (hχr g hg) * rootsOfUnity.mkOfPowEq _ (hχr h hh) := by
      apply Subtype.ext; apply Units.ext
      simp only [rootsOfUnity.coe_mkOfPowEq, Subgroup.coe_mul, Units.val_mul]
      exact hχmul g h hg hh
    rw [hψ _ hgh, hψ g hg, hψ h hh, hm, map_mul]
    rfl
  obtain ⟨N, hNo, hN1⟩ : ∃ N : Subgroup (HE.GK K'), IsOpen (N : Set (HE.GK K')) ∧ ∀ g ∈ N, ψ g = 1 := by
    have hfd : FiniteDimensional (RatFunc (ZMod p))
        (IntermediateField.adjoin (RatFunc (ZMod p)) {u}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral u)
    refine ⟨Subgroup.comap th (IntermediateField.adjoin (RatFunc (ZMod p)) {u}).fixingSubgroup,
      ?_, ?_⟩
    · rw [Subgroup.coe_comap]
      exact (IntermediateField.fixingSubgroup_isOpen _).preimage hin.cont
    · intro g hg
      have hgu : th g u = u := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg u
        (IntermediateField.mem_adjoin_simple_self _ u)
      by_cases hgg : IsTrivialOnConstants p g
      · rw [hψ g hgg]
        have h1 : rootsOfUnity.mkOfPowEq _ (hχr g hgg) = 1 := by
          apply Subtype.ext; apply Units.ext
          simp only [rootsOfUnity.coe_mkOfPowEq, hgu, div_self hu0, OneMemClass.coe_one, Units.val_one]
        rw [h1, map_one]; rfl
      · rw [hψdef]; exact dif_neg hgg
  obtain ⟨v, hv0, hvg⟩ := hK p K' ψ hψmul hψ0 hψk ⟨N, hNo, hN1⟩
  have hphinv : ∀ y, ph⁻¹ (ph y) = y := fun y => by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hphinv' : ∀ y, ph (ph⁻¹ y) = y := fun y => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hta' := isTrivialOnConstants_conj p ph ta hgeo
  have hvr : ∀ g, IsTrivialOnConstants p g → g (v ^ r) = v ^ r := by
    intro g hg; rw [map_pow, hvg g hg, mul_pow, hψr g hg, one_mul]
  have hw0 : ph⁻¹ v ≠ 0 := by
    intro h; apply hv0; rw [← hphinv' v, h, map_zero]
  have hwr : ta ((ph⁻¹ v) ^ r) = (ph⁻¹ v) ^ r := by
    rw [← map_pow]
    have h1 : (ph * ta * ph⁻¹) (v ^ r) = v ^ r := hvr _ hta'
    have h2 : (ph * ta * ph⁻¹) (v ^ r) = ph (ta (ph⁻¹ (v ^ r))) := rfl
    rw [h2] at h1
    rw [← hphinv (ta (ph⁻¹ (v ^ r))), h1]
  have hξr : (ta (ph⁻¹ v) / ph⁻¹ v) ^ r = 1 := by
    rw [div_pow, ← map_pow, hwr, div_self (pow_ne_zero _ hw0)]
  have hsinv : ∀ y, ph⁻¹ y ∈ s ↔ y ∈ s := by
    intro y
    have := hFr.2.1 (ph⁻¹ y)
    rw [hphinv'] at this
    exact this.symm
  have hval : s.valuation ((ph⁻¹ v) ^ r) = s.valuation (v ^ r) := by
    rw [← map_pow]; exact hV K' s ph⁻¹ hsinv _
  have hvr0 : s.valuation (v ^ r) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact pow_ne_zero _ hv0
  have hx1 : s.valuation (ph⁻¹ v / v) = 1 := by
    apply eq_one_of_pow_eq_one_linearOrdered _ r hr.ne_zero
    rw [← map_pow, div_pow, Valuation.map_div, hval, div_self hvr0]
  have hxs : ph⁻¹ v / v ∈ s := (s.valuation_le_one_iff _).mp hx1.le
  have hψt0 := hψ0 ta hgeo
  have htx : ta (ph⁻¹ v / v) = (ta (ph⁻¹ v) / ph⁻¹ v / ψ ta) * (ph⁻¹ v / v) := by
    rw [map_div₀, hvg ta hgeo]; field_simp
  have hξ : ta (ph⁻¹ v) / ph⁻¹ v = ψ ta := by
    have hη : (ta (ph⁻¹ v) / ph⁻¹ v / ψ ta) ^ r = 1 := by
      rw [div_pow, hξr, hψr ta hgeo, div_one]
    have hlt : s.valuation (ta (ph⁻¹ v) / ph⁻¹ v / ψ ta - 1) < 1 := by
      have hx0 : ph⁻¹ v / v ≠ 0 := div_ne_zero hw0 hv0
      have e1 : ta (ph⁻¹ v) / ph⁻¹ v / ψ ta - 1 =
          (ta (ph⁻¹ v / v) - ph⁻¹ v / v) / (ph⁻¹ v / v) := by
        rw [htx]; field_simp
      rw [e1, Valuation.map_div, hx1, div_one]
      exact hta.2 _ hxs
    have := eq_one_of_pow_prime_eq_one_of_valuation_sub_lt_one p s r hr hrp _ hη hlt
    rwa [div_eq_one_iff_eq hψt0] at this
  have hξs : ta (ph⁻¹ v) / ph⁻¹ v ∈ s :=
    (s.valuation_le_one_iff _).mp (valuation_eq_one_of_pow_eq_one₁₁ s r hr.ne_zero _ hξr).le
  have hfr : ph (ta (ph⁻¹ v) / ph⁻¹ v) = (ta (ph⁻¹ v) / ph⁻¹ v) ^ (p ^ d) := by
    set ξ := ta (ph⁻¹ v) / ph⁻¹ v with hξdef
    have hq0 : ξ ^ (p ^ d) ≠ 0 := pow_ne_zero _ (by rw [hξ]; exact hψt0)
    have hq1 : s.valuation (ξ ^ (p ^ d)) = 1 := by
      rw [map_pow, valuation_eq_one_of_pow_eq_one₁₁ s r hr.ne_zero _ hξr, one_pow]
    have hζ : (ph ξ / ξ ^ (p ^ d)) ^ r = 1 := by
      rw [div_pow, ← map_pow, hξr, map_one, ← pow_mul, mul_comm, pow_mul, hξr, one_pow, div_one]
    have hlt : s.valuation (ph ξ / ξ ^ (p ^ d) - 1) < 1 := by
      have e1 : ph ξ / ξ ^ (p ^ d) - 1 = (ph ξ - ξ ^ (p ^ d)) / ξ ^ (p ^ d) := by
        field_simp
      rw [e1, Valuation.map_div, hq1, div_one]
      exact hFr.2.2 ξ hξs
    have := eq_one_of_pow_prime_eq_one_of_valuation_sub_lt_one p s r hr hrp _ hζ hlt
    rwa [div_eq_one_iff_eq hq0] at this
  have hconj : ψ (ph * ta * ph⁻¹) = ψ ta ^ (p ^ d) := by
    have h1 : (ph * ta * ph⁻¹) v = ph (ta (ph⁻¹ v)) := rfl
    have h2 : ta (ph⁻¹ v) = (ta (ph⁻¹ v) / ph⁻¹ v) * ph⁻¹ v := by field_simp
    rw [h2, map_mul, hfr, hphinv', hξ] at h1
    rw [hvg _ hta'] at h1
    exact mul_right_cancel₀ hv0 h1
  rw [hψ _ hta', hψ ta hgeo] at hconj
  have h3 : e (rootsOfUnity.mkOfPowEq _ (hχr _ hta')) =
      e (rootsOfUnity.mkOfPowEq _ (hχr ta hgeo) ^ (p ^ d)) := by
    rw [map_pow]; apply Subtype.ext; apply Units.ext
    rw [hconj]; rfl
  have h4 := congrArg (fun z : rootsOfUnity r (HE.Cl (RatFunc (ZMod p))) =>
    ((z : (HE.Cl (RatFunc (ZMod p)))ˣ) : HE.Cl (RatFunc (ZMod p)))) (e.injective h3)
  simpa only [rootsOfUnity.coe_mkOfPowEq, Subgroup.coe_pow, Units.val_pow_eq_pow_val] using h4

end G
end PadicSections
