import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part01
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RepresentationPullback.Part02
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FiniteFibres.ProEllImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants

noncomputable section

namespace PadicSections
namespace G

def DecompositionPreservedAtHit : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K' : Type) [Field K'] (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))),
    Continuous th →
  ∀ (r : ℕ) (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
    r.Prime → r ≠ p → IsInertialPair p th r s W →
    ∀ z : HE.GK K', (∀ x, z x ∈ s ↔ x ∈ s) →
      ∃ γ : HE.GK K', HE.InertAt γ s ∧ ∀ x, th (γ * z) x ∈ W ↔ x ∈ W

def HitDegreePositive : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime], p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a →
  ∀ (H : Subgroup (HE.GK (RatFunc (ZMod p)))), IsOpen (H : Set (HE.GK (RatFunc (ZMod p)))) →
  ∀ (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] (V : H →* Matrix.GeneralLinearGroup (Fin 2) E),
    (∀ i j, Continuous fun g => (V g : Matrix (Fin 2) (Fin 2) E) i j) →
    (∀ (g : H) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), W ≠ ⊤ →
      HE.InertAt (g : HE.GK (RatFunc (ZMod p))) W → V g = 1) →
    (∀ g i j, HE.InPrimeSqIntegralClosure l ((V g : Matrix (Fin 2) (Fin 2) E) i j - (1 : Matrix (Fin 2) (Fin 2) E) i j)) →
  ∀ (r : ℕ) (s : ValuationSubring (HE.Cl K')) (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))),
    r.Prime → r ≠ p → IsInertialPair p th r s W →
  ∀ (z : HE.GK K') (hz : th z ∈ H) (n : ℕ), HE.Fr p z s n → (∀ x, th z x ∈ W ↔ x ∈ W) →
    ∃ τ h : H, HasPositiveFrobeniusDegree p h (HE.act (τ : HE.GK (RatFunc (ZMod p))) W) ∧
      ∃ k k' : ℕ, 1 ≤ k ∧ 1 ≤ k' ∧ V ⟨th z, hz⟩ ^ k = V h ^ k'

theorem pullbackFrobeniusAtHit_of_decomposition_of_degree (hKeep : DecompositionPreservedAtHit) (hDeg : HitDegreePositive) :
    PullbackFrobeniusAtHit := by
  intro hUnr h1a h1d p l _ _ hpl F K' _ _ _ _ _ hK th a hin H hHo E _ _ _ _ _ V hVc hVi hVl
    M hMH hMfd φ Φ hφ hΦ r s W hr hrp hh
  haveI : FiniteDimensional K' M := hMfd
  have hs : s ≠ ⊤ := by
    rintro rfl
    obtain ⟨ta, -, -, -, hta, -, hne, -⟩ := hh
    exact hne (by rw [eq_one_of_inertAt_top₃ ta hta, map_one])
  set u : ValuationSubring (HE.Cl M) := s.comap φ.toRingHom with hu
  have hbu : HE.below u = s.comap M.val.toRingHom := by
    ext x
    show φ (algebraMap M (HE.Cl M) x) ∈ s ↔ (x : HE.Cl K') ∈ s
    rw [hφ x]
  have hne : s.comap M.val.toRingHom ≠ ⊤ := by
    intro htop; apply hs; apply valuationSubring_eq_top_of_algebraMap_mem s; intro y
    have : (⟨algebraMap K' _ y, M.algebraMap_mem y⟩ : M) ∈ s.comap M.val.toRingHom := by
      rw [htop]; exact ValuationSubring.mem_top _
    exact this
  have huTop : u ≠ ⊤ := by
    intro h; apply hne; rw [← hbu, h, below_top_eq_top]
  letI : Algebra F M := ((algebraMap K' M).comp (algebraMap F K')).toAlgebra
  haveI : IsScalarTower F K' M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hKM := isFunField_algebraicClosure_of_finiteDimensional₂ (k := F) (L := K') (M := M) hK
  haveI := finite_algebraicClosure_of_isFunField (k := F) (L := K') (M := M) hK
  haveI := finite_residueField_below hKM u huTop
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap F M).injective p
  obtain ⟨Fr0, hF0k, hF0⟩ := exists_frobenius_algClosure_pow_card u 1
  refine ⟨hne, ⟨u, hbu, Fr0, hF0k, by simpa only [pow_one] using hF0⟩, ?_⟩
  intro w' hw' g hg
  obtain ⟨σ0, hσ0⟩ := InfinitelyManyPlacesLemmas.conj u w' (hbu.trans hw'.symm)
  subst hσ0
  have hg1 : HE.FrobAt (σ0⁻¹ * g * σ0) u := frobAt_conj_of_frobAt_act σ0 g u hg
  obtain ⟨f, hf1, hq⟩ := card_residueField_below_eq_prime_pow p (σ0⁻¹ * g * σ0) u hg1
  obtain ⟨hy0k, hy0v⟩ := mem_iff_and_valuation_sub_pow_lt_one_of_comap φ (σ0⁻¹ * g * σ0) (Φ (σ0⁻¹ * g * σ0) : HE.GK K')
    (hΦ _) s _ hg1.1 hg1.2
  rw [hq] at hy0v
  set y0 : HE.GK K' := (Φ (σ0⁻¹ * g * σ0) : HE.GK K') with hy0
  have hy0H : th y0 ∈ H := hMH (Φ (σ0⁻¹ * g * σ0)).2
  obtain ⟨γ, hγ, hγW⟩ := hKeep p K' th hin.cont r s W hr hrp hh y0 hy0k
  obtain ⟨j, hj, hjM⟩ := exists_pow_mem_fixingSubgroup₂ M (γ * y0)
  have hzH : th ((γ * y0) ^ j) ∈ H := hMH hjM
  have hγy0k : ∀ x, (γ * y0) x ∈ s ↔ x ∈ s := mul_apply_mem_valuationSubring_iff hγ.1 hy0k
  have hγy0v : ∀ x ∈ s, s.valuation ((γ * y0) x - x ^ (p ^ f)) < 1 := by
    intro x hx
    have e : (γ * y0) x - x ^ (p ^ f) = (γ (y0 x) - y0 x) + (y0 x - x ^ (p ^ f)) := by
      rw [AlgEquiv.mul_apply]; ring
    rw [e]; exact Valuation.map_add_lt _ (hγ.2 _ ((hy0k x).2 hx)) (hy0v x hx)
  have hzv : ∀ x ∈ s, s.valuation (((γ * y0) ^ j) x - x ^ (p ^ (f * j))) < 1 := by
    intro x hx
    have := valuation_pow_apply_sub_pow_lt_one hγy0k (p ^ f) hγy0v j x hx
    rwa [← pow_mul] at this
  have hzk := pow_apply_mem_valuationSubring_iff hγy0k j
  have hzFr : HE.Fr p ((γ * y0) ^ j) s (f * j) :=
    ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hzk, hzv⟩
  have hzW : ∀ x, th ((γ * y0) ^ j) x ∈ W ↔ x ∈ W := by
    rw [map_pow]; exact pow_apply_mem_valuationSubring_iff hγW j
  obtain ⟨τ, h, hpos, k, k', hk, hk', hVk⟩ :=
    hDeg p l hpl F K' hK th a hin H hHo E V hVc hVi hVl r s W hr hrp hh _ hzH (f * j) hzFr hzW
  have hpowFrobCongr : ∀ x ∈ s, s.valuation ((y0 ^ j) x - x ^ (p ^ (f * j))) < 1 := by
    intro x hx
    have := valuation_pow_apply_sub_pow_lt_one hy0k (p ^ f) hy0v j x hx
    rwa [← pow_mul] at this
  have hi : HE.InertAt ((γ * y0) ^ j * (y0 ^ j)⁻¹) s :=
    inertAt_mul_inv_of_valuation_sub_pow_lt_one hzk (pow_apply_mem_valuationSubring_iff hy0k j) _ hzv hpowFrobCongr
  have hpowImageMem : th (y0 ^ j) ∈ H := by rw [map_pow]; exact H.pow_mem hy0H j
  have hiH : th ((γ * y0) ^ j * (y0 ^ j)⁻¹) ∈ H := by
    rw [map_mul, map_inv]; exact H.mul_mem hzH (H.inv_mem hpowImageMem)
  have hVi1 := hUnr h1a h1d p l hpl F K' hK th a hin H hHo E V hVc hVi hVl s _ hiH hs hi
  have hVz : V ⟨th ((γ * y0) ^ j), hzH⟩ = V ⟨th y0, hy0H⟩ ^ j := by
    have e : (⟨th ((γ * y0) ^ j), hzH⟩ : H) =
        ⟨th ((γ * y0) ^ j * (y0 ^ j)⁻¹), hiH⟩ * ⟨th y0, hy0H⟩ ^ j := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_pow, map_mul, map_inv, map_pow, inv_mul_cancel_right]
    rw [e, map_mul, hVi1, one_mul, map_pow]
  set c : H := ⟨th (Φ σ0 : HE.GK K'), hMH (Φ σ0).2⟩ with hc
  have hx : th (Φ g : HE.GK K') = (c : HE.GK (RatFunc (ZMod p))) * th y0 * (c : HE.GK (RatFunc (ZMod p)))⁻¹ := by
    have hg_eq : g = σ0 * (σ0⁻¹ * g * σ0) * σ0⁻¹ := by group
    conv_lhs => rw [hg_eq]
    simp only [hc, hy0, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]
  refine ⟨c * τ, c * h * c⁻¹, ?_, c * ⟨th y0, hy0H⟩ * c⁻¹, j * k, k', ?_, ?_, hk', ?_⟩
  · have := hasPositiveResidueDegree_conj p (c : HE.GK (RatFunc (ZMod p))) (h : HE.GK (RatFunc (ZMod p))) _ hpos
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, act_mul₂] using this
  · rw [hx]; simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, conj_pow, conj_pow, pow_mul, ← hVz, hVk]

end G
end PadicSections

end
