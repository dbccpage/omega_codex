import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.ProductOverDivisor
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InducedLocalFactor
open HE HR
open InductionInGroup LocalFrobenius ComapCoprimePartFixed
variable {K R : Type} [Field K] [CommRing R] {p : ℕ} {H H' : Subgroup (GK K)} {s : ClosureValuationSubring K} {Z : ValuationSubringSet K}
theorem bij (E : LocalFrobeniusFacts p K) (h : IsOpenGaloisSubgroup₂ H) (h' : IsOpenGaloisSubgroup₂ H') (hl : H' ≤ H) (hz : H.carrier ∩ InertiaOff₂ Z ⊆ H') (hs : IsPlaceOff Z s) {κ : GK K → R[X]}
    (hκ : IsNormalizedPolynomialClassFunction H' Z κ) (g : H) (hg : g.1 = (fr p H s)⁻¹) :
    ∃ T : Finset (PlaceOrbitQuotient H'), (∀ o, o ∈ T ↔ ∃ g ∈ H, act g s = o.out) ∧
      expand R (dg p H s) (ik H' H κ g) = ∏ o ∈ T, expand R (dg p H' o.out) (κ (fr p H' o.out)⁻¹) := by
  obtain ⟨T, hT, hsum⟩ := fib E h h' hl hs.1
  refine ⟨T, hT, ?_⟩
  have := fi h'
  obtain ⟨ι, _, y, m, rp, hm, hi, e⟩ := exists_inducedFactor_eq_prod_expand (H'.subgroupOf H) g
  have hF := E H h s hs.1
  have ha : ∀ i, (((y i)⁻¹ * g ^ m i * y i : H) : GK K) ∈ H' := fun i => (rp.2.2 i _).1 dvd_rfl
  rw [ik_eq_ig_subgroupOf, e, map_prod]
  let φ : ι → PlaceOrbitQuotient H' := fun i => mk H' (act (y i)⁻¹ s)
  choose u hu1 hu2 using fun i => (mk_eq (φ i)).1 rfl
  have hO : ∀ i, IsPlaceOff Z (φ i).out := fun i => hu2 i ▸ of_act _ (of_act _ hs)
  have hb : ∀ i, Fr p (u i * (((y i)⁻¹ * g ^ m i * y i : H) : GK K)⁻¹ * (u i)⁻¹) (φ i).out (dg p H s * m i) := fun i => by
    have := fr_conj p (u i) (fr_conj p (y i)⁻¹ (FunctionFieldLFunctionRoots₂.isFrobenius_pow hF.2.1 (m i) (Nat.one_le_iff_ne_zero.2 (hm i))))
    rw [hu2] at this
    convert this using 3
    simp [hg, mul_assoc]
  have hb' := fun i => H'.mul_mem (H'.mul_mem (hu1 i) (H'.inv_mem (ha i))) (H'.inv_mem (hu1 i))
  have hd := fun i => (E H' h' _ (hO i).1).2.2.2.2.1 _ (hb' i) _ (hb i)
  have hI : T = Finset.univ.image φ := by
    ext o
    rw [hT, Finset.mem_image]
    refine ⟨fun ⟨x, hx, ex⟩ => ?_, fun ⟨i, _, ei⟩ => ⟨u i * (y i)⁻¹, H.mul_mem (hl (hu1 i)) (H.inv_mem (y i).2), ?_⟩⟩
    · obtain ⟨i, k, hk⟩ := rp.1 ⟨x, hx⟩⁻¹
      refine ⟨i, Finset.mem_univ _, (mk_eq' o).2 ⟨_, hk, ?_⟩⟩
      rw [← ex]
      show act ((y i : GK K)⁻¹ * (g : GK K) ^ k * x⁻¹) _ = _
      rw [act_mul, act_inv, act_mul, hg, inv_zpow', act_fr hF.2.1]
    · rw [act_mul, ← ei]; exact hu2 i
  have d0 := frobeniusDegree_ne_zero E h hs.1
  obtain ⟨inj, hw⟩ := ProductOverDivisor.cnt φ (fun o => dg p H' o.out) (fun i => dg p H s * m i) (fun i => frobeniusDegree_ne_zero E h' (hO i).1)
    (fun i => Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero d0 (hm i))) (hd i).1) (by
      rw [← hI, ← Finset.mul_sum, hi]
      refine mul_left_cancel₀ hF.2.2.1 ?_
      rw [Finset.mul_sum, ← mul_assoc, mul_comm _ (Subgroup.index _)]
      refine Eq.trans (Finset.sum_congr rfl fun o ho => ?_) hsum
      obtain ⟨x, hx, ex⟩ := (hT o).1 ho
      rw [ramificationIdx_eq_of_isPlaceOff E h hl hz (ex ▸ of_act x hs), ← ex, ramificationIdx_act_eq_of_open E h hs.1 hx])
  rw [hI, Finset.prod_image fun a _ b _ e => inj e]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h3 := (hd i).2
  rw [← hw i, Nat.div_self (Nat.pos_of_ne_zero (frobeniusDegree_ne_zero E h' (hO i).1)), pow_one] at h3
  have h4 := ((hκ _ (H'.inv_mem (hb' i))).2 _ (H'.mul_mem (hb' i) (H'.inv_mem (E H' h' _ (hO i).1).1))).2 ⟨_, hO i, h3⟩
  rw [inv_mul_cancel_left] at h4
  rw [h4, expand_expand, ← hw i, ← ((hκ _ (ha i)).2 _ (hu1 i)).1]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.InducedLocalFactor
