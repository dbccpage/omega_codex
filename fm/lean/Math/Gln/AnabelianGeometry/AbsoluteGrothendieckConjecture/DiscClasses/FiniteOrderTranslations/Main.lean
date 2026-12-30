import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.FiniteOrderTranslations.LocalizedTranslation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.FiniteOrderTranslations.CharacterOrthogonality

namespace AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ}

omit [IsUltrametricDist CC] [CharZero CC] in
theorem s_zpow_mul_mul_s_pow_eq (a : ℤ) (D n : ℕ) (e : (n : ℤ) = D + a) (y : PS m CC) :
    sK m CC ^ a * ik y * sK m CC ^ D = ik (X 0 ^ n * y) := by
  rw [toFractionField_X_pow_mul, ← zpow_natCast, ← zpow_natCast, e, zpow_add₀ fractionCoord_ne_zero]; ring

theorem ord_localizedTranslation_of_modIdeal (hR : Rg β r) {ψ : AddChar (Fin h → ℤ_[p]) CC} {τ : PS m CC →ₗ[CC] PS m CC}
    (hτ : isCharacterTranslation β r (coordinateAddChar 0 ψ) τ) {x : LeafSeriesFractionField m CC} {a : ℤ} {i : ℕ} (hx : MemPowerMulHolomorphicModIdeal β r x a i) :
    Ord (localizedTranslation β r τ x) a i := by
  obtain ⟨z, ⟨hz, hz'⟩, y, hy, e⟩ := hx
  obtain ⟨A, g, hg, e'⟩ := (memLocalizationAwayS_iff_exists_mul_s_pow hR).mp hz
  have h0 : transverseDegreeTruncation i g = 0 := by
    rw [transverseDegreeTruncation_congr (g := 0) fun N => by
      have := (ord_iff_memTruncationIdeal e' (N - A) i).mp (hz' _)
      simpa using this]
    simpa using transverseDegreeTruncation_sum (CC := CC) (m := m) i (∅ : Finset ℕ) fun _ => 0
  have h1 : ∀ N, memTruncationIdeal N i (τ g) := fun N => by
    have := memTruncationIdeal_sub_transverseDegreeTruncation N i (τ g)
    rwa [← (transverseDegreeTruncation_holomorphic_translation_comm hR.add i hg).2 ψ τ hτ, h0, map_zero, sub_zero] at this
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = (A + a.natAbs : ℕ) + a := ⟨((A + a.natAbs : ℕ) + a).toNat, by omega⟩
  have h2 := localizedTranslation_mul_s_pow hR hτ (x := x) (B := A + a.natAbs)
    (add_mem_holomorphic₂ hR (X_pow_mul_mem_holomorphic hR a.natAbs hg) (X_pow_mul_mem_holomorphic hR n hy))
    (by rw [map_add, ← s_zpow_mul_mul_s_pow_eq a _ n hn, ← e, toFractionField_X_pow_mul, ← e']; ring)
  rw [ord_iff_memTruncationIdeal h2, map_add, translation_X_pow_mul hR hτ _ hg, translation_X_pow_mul hR hτ _ hy, ← hn]
  exact memTruncationIdeal_add (memTruncationIdeal_mul_left _ (h1 _)) (memTruncationIdeal_X_pow_mul n i _)

theorem memPowerMulHolomorphicModIdeal_of_ord_translates (hR : Rg β r) {q : ℕ} {χ : Fin q → AddChar (Fin h → ℤ_[p]) CC}
    {τ : Fin q → PS m CC →ₗ[CC] PS m CC} {T0 : AddSubgroup (Fin h → ℤ_[p])} {Ξ : Finset (Fin h → ℤ_[p])}
    (hΞ : ∀ a, ∃! ξ, ξ ∈ Ξ ∧ a - ξ ∈ T0) (hT : ∀ c ∈ T0, IsRestricted r (firstBracket β c)) (hq : q ≠ 0)
    (h1 : ∀ t a, a ∈ T0 → χ t a = 1) (h2 : ∀ a, a ∉ T0 → ∑ t, χ t a = 0)
    (hτ : ∀ t, isCharacterTranslation β r (coordinateAddChar 0 (χ t)) (τ t)) {x : LeafSeriesFractionField m CC} {a : ℤ} {i : ℕ} (hx : MemLocalizationAwayS β r x)
    (ho : ∀ t, Ord (localizedTranslation β r (τ t) x) a i) : MemPowerMulHolomorphicModIdeal β r x a i := by
  obtain ⟨A, f0, hf0, e0⟩ := (memLocalizationAwayS_iff_exists_mul_s_pow hR).mp hx
  obtain ⟨D, f, n, hf, e, hn⟩ : ∃ (D : ℕ) (f : PS m CC) (n : ℕ), f ∈ HolomorphicFunctions β r ∧ x * sK m CC ^ D = ik f ∧
      (n : ℤ) = D + a := ⟨A + a.natAbs, _, ((A + a.natAbs : ℕ) + a).toNat, X_pow_mul_mem_holomorphic hR a.natAbs hf0,
    by rw [toFractionField_X_pow_mul, ← e0]; ring, by omega⟩
  obtain ⟨⟨T, k, hk, ek⟩, hc⟩ := transverseDegreeTruncation_holomorphic_translation_comm hR.add i hf
  obtain ⟨H, hH, eH⟩ := exists_sum_firstBracket_eq_sum_representatives hR.add hΞ hT T (fun a => a 0) k hk
  rw [eH] at ek
  obtain ⟨y, hy, ey⟩ := exists_eq_X_pow_mul_of_translates_dvd₂ hR.add (fun j => (hR.gen j).1) hΞ hq h1 h2 hτ H hH n fun t => by
    rw [← ek, hc _ _ (hτ t), X_pow_dvd_iff]
    intro I hI
    rw [transverseDegreeTruncation, coeff_termsWithExponentsIn]
    split_ifs with h3
    · exact (ord_iff_memTruncationIdeal (localizedTranslation_mul_s_pow hR (hτ t) hf e) a i).mp (ho t) I h3 (by omega)
    · rfl
  have ez : (x - sK m CC ^ a * ik y) * sK m CC ^ D = ik (f - X 0 ^ n * y) := by
    rw [sub_mul, e, s_zpow_mul_mul_s_pow_eq a D n hn, map_sub]
  refine ⟨x - sK m CC ^ a * ik y, ⟨(memLocalizationAwayS_iff_exists_mul_s_pow hR).mpr ⟨D, _, sub_mem_holomorphic₂ hR hf (X_pow_mul_mem_holomorphic hR n hy), ez⟩,
    fun b => (ord_iff_memTruncationIdeal ez b i).mpr ?_⟩, y, hy, by ring⟩
  rw [← ey, ← ek]; exact memTruncationIdeal_sub_transverseDegreeTruncation _ i f
end

theorem finite_order_translation_properties (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.DiscClassDeformation.TranslationOfUniqueness p := by
  intro hU CC _ _ _ _ _ m h β r hR
  obtain ⟨u1, -, ⟨Ξ, hS⟩, u2⟩ := hU CC m h β r hR
  have hom : 0 < expConvergenceRadius p := padicExpRadius_pos
  have hex : ∀ a : Fin (m + 1) → Fin h → ℤ_[p], (∀ i, r i * ‖β i (a i)‖ < expConvergenceRadius p) →
      IsRestricted r (br β a) := fun a ha => by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i => r i * ‖β i (a i)‖) ⟨0, Finset.mem_univ _⟩
    exact (u1 (fun i => β i (a i)) (r j * ‖β j (a j)‖ / expConvergenceRadius p)
      (div_nonneg (mul_nonneg (radii_nonneg_of_additiveBoundedGenericRadii hR j) (norm_nonneg _)) hom.le) ((div_lt_one hom).mpr (ha j)) fun i => by
        rw [div_mul_cancel₀ _ hom.ne']; exact hj i (Finset.mem_univ _)).1.1
  let T0 := expConvergenceSubgroup (β 0) (hR.add 0) (r 0) (radii_nonneg_of_additiveBoundedGenericRadii hR 0)
  have hΞ : ∀ a, ∃! ξ, ξ ∈ Ξ 0 ∧ a - ξ ∈ T0 := fun a => by
    simpa only [T0, mem_expConvergenceSubgroup, additive_form_map_sub (β 0) (hR.add 0)] using hS 0 a
  have hT : ∀ c ∈ T0, IsRestricted r (firstBracket β c) := fun c hc => hex _ fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hc
    · simpa [Fin.succ_ne_zero, additiveForm_apply_zero hR.add] using hom
  obtain ⟨q, χ, hq, h1, h2, h3⟩ := exists_orthogonal_quotient_addChars T0 (Ξ 0) hΞ CC
  choose τ hτ using fun t => exists_translation_of_addChar hR.add hS hex (u2 Ξ hS).2 (coordinateAddChar 0 (χ t)) fun a ha => h1 t _ (ha 0)
  refine ⟨q, χ, fun t => localizedTranslation β r (τ t), h1, fun t a g hg => ?_, fun t x y => localizedTranslation_add hR (hτ t),
    fun t x y => localizedTranslation_mul hR (hτ t), fun t x hx => ?_, fun t w x => localizedTranslation_euler hR (hτ t) w,
    fun x a i hx => ⟨fun ho t => ord_localizedTranslation_of_modIdeal hR (hτ t) ho, memPowerMulHolomorphicModIdeal_of_ord_translates hR hΞ hT hq h1 h2 hτ hx⟩, fun c n i => ?_⟩
  · obtain ⟨K, -, hK⟩ := Le_of_restr hg
    rw [localizedTranslation_powerSeries hR (hτ t) ⟨K, HLe_ex a hK⟩, hτ t a g hg, mul_left_comm]; rfl
  · obtain ⟨A, f, hf, e⟩ := (memLocalizationAwayS_iff_exists_mul_s_pow hR).mp hx
    exact (memLocalizationAwayS_iff_exists_mul_s_pow hR).mpr ⟨A, _, translation_mem_holomorphic hR (hτ t) hf, localizedTranslation_mul_s_pow hR (hτ t) hf e⟩
  · obtain ⟨y, hy, hv⟩ := exists_holomorphic_prescribed_jets hR.add (radii_nonneg_of_additiveBoundedGenericRadii hR) (Ξ := Ξ 0) ((hΞ 0).exists.imp fun _ h => h.1) h3 hτ c n i
    refine ⟨y, hy, fun t => (ord_iff_memTruncationIdeal (B := 0) (g := τ t y - c t) ?_ n i).mpr (by simpa using hv t)⟩
    rw [localizedTranslation_powerSeries hR (hτ t) hy, map_sub, pow_zero, mul_one]
end
end AbsoluteGrothendieck.DiscClassDeformation.FiniteOrderTranslations
