import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.FrobeniusUniqueness
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.DegreeRelation
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.FibreCard
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusTraces.FrobeniusPowers

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem places_over_eq_doubleCosets : PlacesOverAsDoubleCosets := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK N _ hNo hNi _ hlN C hC ka' _ hK' r hr hfin j x
  let _ : Fintype ka := Fintype.ofFinite ka
  obtain ⟨k, -, hk⟩ := FiniteField.card ka p
  have hkn : Nat.card ka = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hk]
  have hx := FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg hp hK x
  have hxd : 0 < x.deg := FunctionFieldLFunctionRoots.place_deg_pos_of_isFunField hp hK x
  obtain ⟨u, hb, hgF⟩ := isFrobeniusOverPlace_chosenFrobenius hp hK x
  have hu0 : u ≠ ⊤ := by
    intro h; apply x.2.2; rw [← hb, h]; ext z; simp [HE.below]
  have hcu : Nat.card (IsLocalRing.ResidueField (HE.below u)) = p ^ ((k : ℕ) * x.deg) := by
    rw [ResidueCardinalityDegree.card_res_congr hb, hx, hkn, ← pow_mul]
  have hd : HE.DegIs p u ((k : ℕ) * x.deg) := hcu
  have hg : HE.Fr p (frX x) u ((k : ℕ) * x.deg) :=
    fr_of_frobAt_of_degIs _ u _ (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero k.ne_zero hxd.ne')) hgF hd
  have hbq : ∀ σ : HE.GK K, HE.below (HE.act σ u) = x.1 := fun σ => by
    rw [GaloisActionOnPlaces₄.below_act, hb]
  let F : HE.GK K ⧸ N → B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) :=
    fun q => GaloisActionOnPlaces₄.IntermediatePlaceBelow _ ka' x (HE.act q.out u) (hbq q.out)
  have hFe : ∀ q q' : HE.GK K ⧸ N,
      F q = F q' ↔ ∃ c ∈ C, ∃ n : ℕ, q = c * q' * (QuotientGroup.mk (frX x)) ^ n := by
    intro q q'
    have := PlaceFibreFixedField.fib_iff hp hK N hNo C u hu0 (hNi u hu0) _ (frX x) hd hg q'.out q.out
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    exact ⟨fun h => (eq_comm.trans this).1 (congrArg Subtype.val h),
      fun h => Subtype.ext ((eq_comm.trans this).2 h)⟩
  have hSeq : {y | placeLiesOver₃ x y} = Set.range F := by
    ext y; constructor
    · intro hy
      obtain ⟨σ, hσ⟩ := GaloisActionOnPlaces₄.exists_eq_comap_act_Kp _ ka' x u hb y hy
      refine ⟨QuotientGroup.mk σ, ?_⟩
      apply Subtype.ext
      change (HE.act (QuotientGroup.mk σ : HE.GK K ⧸ N).out u).comap _ = y.1
      rw [hσ, PlaceFibreFixedField.fib_iff hp hK N hNo C u hu0 (hNi u hu0) _ (frX x) hd hg]
      exact ⟨1, C.one_mem, 0, by rw [QuotientGroup.out_eq']; simp⟩
    · rintro ⟨q, rfl⟩; exact GaloisActionOnPlaces₄.placeLiesOver_Yp _ ka' x _ _
  have hSfin : {y | placeLiesOver₃ x y}.Finite := hSeq ▸ Set.finite_range F
  let ρ : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → HE.GK K ⧸ N := fun y =>
    if h : ∃ q, F q = y then Classical.choose h else 1
  have hρ : ∀ y, placeLiesOver₃ x y → F (ρ y) = y := by
    intro y hy
    have h : ∃ q, F q = y := by
      have : y ∈ Set.range F := hSeq ▸ hy
      exact this
    simp only [ρ, dif_pos h]
    exact Classical.choose_spec h
  have hexf : ∀ q : HE.GK K ⧸ N, ∃ f, 1 ≤ f ∧ q * (QuotientGroup.mk (frX x)) ^ f * q⁻¹ ∈ C :=
    fun q => ⟨orderOf (QuotientGroup.mk (frX x) : HE.GK K ⧸ N), orderOf_pos _, by
      rw [pow_orderOf_eq_one, mul_one, mul_inv_cancel]; exact C.one_mem⟩
  have hdegq : ∀ q : HE.GK K ⧸ N, r * (F q).deg = x.deg * Nat.find (hexf q) := by
    intro q
    have hf := Nat.find_spec (hexf q)
    have hmin : ∀ f', 1 ≤ f' → f' < Nat.find (hexf q) →
        q * (QuotientGroup.mk (frX x)) ^ f' * q⁻¹ ∉ C :=
      fun f' h1 h2 h3 => Nat.find_min (hexf q) h2 ⟨h1, h3⟩
    exact PlaceDegreeRelation.mul_deg_eq_deg_mul_of_minimal_frobenius_pow hp hK N hNo hNi C ka' hK' r hr x u hb _ hd (frX x) hg q.out _
      hf.1 (by rw [QuotientGroup.out_eq']; exact hf.2) (by rw [QuotientGroup.out_eq']; exact hmin)
  refine ⟨hSfin, fun y hy => ?_, ρ, fun y hy => ?_, fun q => ?_, fun y y' hy hy' c hc c' hc' a a' he => ?_⟩
  · have h := hdegq (ρ y)
    rw [hρ y hy] at h
    exact Dvd.intro _ h.symm
  · have hρy := hρ y hy
    have hf := Nat.find_spec (hexf (ρ y))
    have hmin : ∀ f', 1 ≤ f' → f' < Nat.find (hexf (ρ y)) →
        ρ y * (QuotientGroup.mk (frX x)) ^ f' * (ρ y)⁻¹ ∉ C :=
      fun f' h1 h2 h3 => Nat.find_min (hexf (ρ y)) h2 ⟨h1, h3⟩
    have hdq := hdegq (ρ y)
    rw [hρy] at hdq
    have hfv : r * y.deg / x.deg = Nat.find (hexf (ρ y)) := by
      rw [hdq, Nat.mul_div_cancel_left _ hxd]
    rw [hfv]
    set f0 := Nat.find (hexf (ρ y)) with hf0
    have hK0 : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
    have hK1 : CharP (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) p :=
      charP_of_injective_algebraMap (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))).injective p
    have hK2 : CharP ka' p := (ka'.subtype.charP_iff_charP p).2 hK1
    obtain ⟨w', hb', hFw'⟩ := isFrobeniusOverPlace_chosenFrobenius hp hK' y
    have hyd : 0 < y.deg := FunctionFieldLFunctionRoots.place_deg_pos_of_isFunField hp hK' y
    have hy' := FunctionFieldLFunctionRoots.card_residueField_eq_card_pow_deg hp hK' y
    have hdw' : HE.DegIs p w' ((k : ℕ) * (r * y.deg)) := by
      unfold HE.DegIs
      rw [ResidueCardinalityDegree.card_res_congr hb', hy', hr, hkn, ← pow_mul, ← pow_mul]
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · exfalso
        rw [h0, pow_zero] at hr
        have := Finite.one_lt_card (α := ka')
        omega
      · exact h0
    have hFr' : HE.Fr p (frX y) w' ((k : ℕ) * (r * y.deg)) :=
      fr_of_frobAt_of_degIs _ w' _ (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero k.ne_zero
        (Nat.mul_ne_zero hr0.ne' hyd.ne'))) hFw' hdw'
    have hb2c := valuationPullbackCompatibility_holds p K (preimageSubgroupGalois N C) j
    have hFrJ : HE.Fr p (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y)) (OpenSubgroupUniqueness.transportClosureValuationSubring j w') ((k : ℕ) * (r * y.deg)) :=
      (hb2c.2.1 _ _ _).1 hFr'
    have hjv : (OpenSubgroupUniqueness.transportClosureValuationSubring j w').comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) (HE.Cl K)) = y.1 := by
      rw [← hb']
      ext a
      simp only [ValuationSubring.mem_comap, mem_jv_iff, HE.below]
      rw [AlgEquiv.commutes]
    have hσy : (HE.act (ρ y).out u).comap (algebraMap (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) (HE.Cl K)) = y.1 := by
      show (F (ρ y)).1 = y.1
      rw [hρy]
    obtain ⟨h, hhfix, hhact⟩ := valuationSubringsConjugate_holds K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) (HE.act (ρ y).out u)
      (OpenSubgroupUniqueness.transportClosureValuationSubring j w') (hσy.trans hjv.symm)
    have hhH : h ∈ preimageSubgroupGalois N C := mem_of_forall_fixes_Kp _ (PlaceFibreFixedField.preimageSubgroupGalois_open N hNo C) j h hhfix
    have hpow := HR.PlaceFrobeniusPowers.fr_pow p (frX x) u _ hg f0 hf.1
    have : Fact p.Prime := ⟨hp⟩
    have hconj := FrobeniusOnConstants.fr_conj p (frX x ^ f0) (h * (ρ y).out) u _ hpow
    have hplace : u.comap ((h * (ρ y).out).symm : HE.Cl K →+* HE.Cl K) = OpenSubgroupUniqueness.transportClosureValuationSubring j w' := by
      change HE.act (h * (ρ y).out) u = _
      rw [GaloisActionOnPlaces₄.act_mul, hhact]
    rw [hplace, show f0 * ((k : ℕ) * x.deg) = (k : ℕ) * (r * y.deg) by rw [hdq]; ring] at hconj
    have hI := inertAt_inv_mul_of_fr _ _ (OpenSubgroupUniqueness.transportClosureValuationSubring j w') _ hFrJ hconj
    have hjv0 : OpenSubgroupUniqueness.transportClosureValuationSubring j w' ≠ ⊤ := by
      intro h0
      have hw : w' = ⊤ := (hb2c.2.2.2.2.2 w').2 h0
      apply y.2.2
      rw [← hb', hw]; ext z; simp [HE.below]
    have hN := hNi _ hjv0 _ hI
    have e1 : (QuotientGroup.mk (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y)) : HE.GK K ⧸ N) =
        QuotientGroup.mk (h * (ρ y).out * frX x ^ f0 * (h * (ρ y).out)⁻¹) :=
      QuotientGroup.eq.mpr hN
    have hmkh : (QuotientGroup.mk h : HE.GK K ⧸ N) ∈ C := hhH
    have hcomm : ∀ a ∈ C, ∀ b ∈ C, a * b = b * a := by
      intro a ha b hb
      letI := IsCyclic.commGroup (α := C)
      have := mul_comm (⟨a, ha⟩ : C) ⟨b, hb⟩
      exact congrArg Subtype.val this
    have e2 : (QuotientGroup.mk (h * (ρ y).out * frX x ^ f0 * (h * (ρ y).out)⁻¹) : HE.GK K ⧸ N) =
        QuotientGroup.mk h * (ρ y * (QuotientGroup.mk (frX x)) ^ f0 * (ρ y)⁻¹) *
          (QuotientGroup.mk h)⁻¹ := by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, mul_inv_rev,
        QuotientGroup.out_eq']
      group
    have e3 : QuotientGroup.mk h * (ρ y * (QuotientGroup.mk (frX x)) ^ f0 * (ρ y)⁻¹) *
        (QuotientGroup.mk h)⁻¹ = ρ y * (QuotientGroup.mk (frX x)) ^ f0 * (ρ y)⁻¹ := by
      rw [hcomm _ hmkh _ hf.2, mul_assoc, mul_inv_cancel, mul_one]
    have hcls := e1.trans (e2.trans e3)
    exact ⟨hf.1, hcls ▸ hf.2, hcls, hmin⟩
  · refine ⟨F q, GaloisActionOnPlaces₄.placeLiesOver_Yp _ ka' x _ _, ?_⟩
    exact (hFe q (ρ (F q))).1 (hρ (F q) (GaloisActionOnPlaces₄.placeLiesOver_Yp _ ka' x _ _)).symm
  · have h1 : F (c * ρ y * (QuotientGroup.mk (frX x)) ^ a) = F (ρ y) := (hFe _ _).2 ⟨c, hc, a, rfl⟩
    have h2 : F (c' * ρ y' * (QuotientGroup.mk (frX x)) ^ a') = F (ρ y') := (hFe _ _).2 ⟨c', hc', a', rfl⟩
    rw [← hρ y hy, ← hρ y' hy', ← h1, ← h2, he]

end FunctionFieldLFunctionRoots
end G
end PadicSections
