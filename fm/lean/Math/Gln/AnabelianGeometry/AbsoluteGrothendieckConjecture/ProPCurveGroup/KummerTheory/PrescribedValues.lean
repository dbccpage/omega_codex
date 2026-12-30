import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.OpenSubgroupCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.KummerCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [IsGalois M Ω] [IsAlgClosed Ω]

theorem exists_character_prescribed_values (h : DivisibilityStatement p) {ε : ℕ → k} (hε : Eps p ε) {N e : ℕ} (hNe : N = p ^ e) {ι : Type} [Fintype ι]
    (W : ι → Place k M) (hW : Function.Injective W) (a : ι → ZMod N) (ha : ∑ i, a i = 0) :
    ∃ (χ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod N)) (r : Ω), IsLocallyConstant χ ∧ (∀ δ, δ r = r → χ δ = 1) ∧
      (∀ (i : ι) (O : ValuationSubring Ω) (γ : Ω ≃ₐ[M] Ω), NuO p ε (W i) O γ → χ γ = Multiplicative.ofAdd (a i)) ∧
      ∀ (V : Place k M) (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), (∀ i, W i ≠ V) → Ine V O δ → χ δ = 1 := by
  classical
  subst hNe
  have hN : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have : NeZero (p ^ e) := ⟨hN.ne'⟩
  let D : Dv k M := ∑ i, Finsupp.single (W i) ((a i).val : ℤ)
  have hd : deg D = ∑ i, ((a i).val : ℤ) :=
    (map_sum (AddMonoidHom.mk' (deg : Dv k M → ℤ) deg_add) _ _).trans
      (Finset.sum_congr rfl fun i _ => deg_single _ _)
  have hD : ∀ V, D V = ∑ i, if W i = V then ((a i).val : ℤ) else 0 := fun V => by
    simp only [D, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.single_apply]
  have hdv : ∀ z : ℤ, (p : ℤ) ^ e ∣ z ↔ (z : ZMod (p ^ e)) = 0 := fun z => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  obtain ⟨f, hf, hf2⟩ := h k M e D (by
    rw [hdv, hd, Int.cast_sum, ← ha]
    exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω f) hN
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hr
    exact (map_ne_zero_iff _ (algebraMap M Ω).injective).2 hf hr.symm
  obtain ⟨χ, h1, h2⟩ := exists_kummer_character₂ (M := M) hN (hε e).1 hr0 (fun γ => by rw [hr, AlgEquiv.commutes])
  have h3 : ∀ δ, δ r = r → χ δ = 1 := fun δ hδ => by
    rw [h2 δ 0 (by rw [hδ, zpow_zero, one_mul])]
    simp
  refine ⟨χ, r, h1, h3, fun i O γ hγ => ?_, fun V O δ hV hδ => h3 δ (inertia_fixes_root_of_dvd_ord hδ.1 hδ.2 hN hf ?_ hr)⟩
  · have h4 := hf2 (W i)
    rw [hdv, hD, Int.cast_sub, sub_eq_zero] at h4
    rw [h2 γ _ (canonicalGenerator_apply_root p hγ hf hr), h4]
    simp [hW.eq_iff]
  · have h4 := hf2 V
    rw [hD, Finset.sum_eq_zero fun i _ => if_neg (hV i), sub_zero] at h4
    exact_mod_cast h4

omit [IsAlgClosed Ω] in
theorem exists_place_intermediateField_comap_eq (L : IntermediateField M Ω) {V : Place k M} {O : ValuationSubring Ω}
    (hO : O.comap (algebraMap M Ω) = V.1) : ∃ P : Place k L, O.comap (algebraMap L Ω) = P.1 := by
  refine ⟨⟨O.comap (algebraMap L Ω), fun c => ?_, fun h => V.2.2 ?_⟩, rfl⟩
  · show algebraMap k Ω c ∈ O
    rw [IsScalarTower.algebraMap_apply k M Ω, ← ValuationSubring.mem_comap, hO]
    exact V.2.1 c
  · rw [← hO, IsScalarTower.algebraMap_eq M L Ω, ← ValuationSubring.comap_comap, h]
    ext z
    simp

omit [IsAlgClosed Ω] in
theorem isUnif_algebraMap_of_stabiliser_trivial (L : IntermediateField M Ω) [FiniteDimensional M L] [IsGalois M L] {V : Place k M}
    {O : ValuationSubring Ω} (hO : O.comap (algebraMap M Ω) = V.1) {t : M} (ht : IsUnif V t)
    (hL : ∀ σ : Ω ≃ₐ[M] Ω, stabilisesValuationRing O σ → ∀ x ∈ L, σ x = x) {P : Place k L} (hP : O.comap (algebraMap L Ω) = P.1) :
    IsUnif P (algebraMap M L t) := by
  have hk : ∀ c : k, algebraMap k Ω c ∈ O := fun c => by
    rw [IsScalarTower.algebraMap_apply k M Ω, ← ValuationSubring.mem_comap, hO]; exact V.2.1 c
  obtain ⟨s, e, hs1, hs2, he1, -, hv, hj, -, -, -, hP4⟩ := stabiliser_action_finite_level (k := k) hO ht L
  obtain ⟨c, hc⟩ := exists_isPrimitiveRoot_of_pos (k := k) he1
  obtain ⟨ν, hν1, hν2⟩ := hP4 c hc.pow_eq_one
  unfold actsByConstant at hν2
  rw [hL ν hν1 s hs1, div_self hs2, ← map_one (algebraMap k Ω)] at hν2
  obtain rfl := eq_of_congruentToConstant_algebraMap hk hν2
  obtain rfl : e = 1 := hc.eq_orderOf.trans orderOf_one
  rw [pow_one] at hv
  have htl : O.valuation (algebraMap M Ω t) < 1 := by
    have h := ht.2.1
    rw [← hO] at h
    exact (comap_valuation_lt_one_iff₆ _ O t).1 h
  have ht0 : algebraMap M L t ≠ 0 := (map_ne_zero_iff _ (algebraMap M L).injective).2 ht.1
  have h0 : 0 < O.valuation s := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hs2)
  have h1 : O.valuation s < 1 := hv ▸ htl
  unfold IsUnif
  rw [← hP]
  refine ⟨ht0, (comap_valuation_lt_one_iff₆ _ O _).2 htl, fun a ha => ?_⟩
  by_cases ha0 : a = 0
  · simp [ha0]
  rw [ValuationSubring.valuation_le_iff]
  refine ⟨⟨a / algebraMap M L t, ?_⟩, div_mul_cancel₀ _ ht0⟩
  obtain ⟨j, hj⟩ := hj a a.2 fun h => ha0 (Subtype.ext h)
  have hj' : O.valuation (algebraMap L Ω a) = O.valuation s ^ j := hj
  rw [comap_valuation_lt_one_iff₆, hj', zpow_lt_one_iff_right_of_lt_one₀ h0 h1] at ha
  rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff, map_div₀, map_div₀, hj',
    ← IsScalarTower.algebraMap_apply, hv, div_eq_mul_inv, ← zpow_sub_one₀ h0.ne',
    zpow_le_one_iff_right_of_lt_one₀ h0 h1]
  omega

theorem map_stabiliser_eq_one_of_canonicalGenerator {ε : ℕ → k} (hε : Eps p ε) {V : Place k M} {O : ValuationSubring Ω} {γ δ : Ω ≃ₐ[M] Ω}
    (hγ : NuO p ε V O γ) (hδ : stabilisesValuationRing O δ) (φ : (Ω ≃ₐ[M] Ω) →* Multiplicative (ZMod p))
    (hφ : IsLocallyConstant φ) (h1 : φ γ = 1) : φ δ = 1 := by
  have hp : p.Prime := Fact.out
  have hn : 0 < p ^ 1 := pow_pos hp.pos 1
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) hn
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hr
    exact (map_ne_zero_iff _ (algebraMap M Ω).injective).2 ht.1 hr.symm
  obtain ⟨m, hm⟩ := exists_apply_eq_primitiveRoot_pow_mul₂ hn (hε 1).1 hr0 δ (by rw [hr, AlgEquiv.commutes])
  rw [IsScalarTower.algebraMap_apply k M Ω] at hm
  rw [(inertia_image_finite_pGroup p k M Ω ε V hε).2.2 O γ δ t 1 m r _ φ hγ ⟨hγ.1.1, hδ⟩ ht (by simp) hφ hr hm, h1, one_pow]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
