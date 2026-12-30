import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Variation.Torsion
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Varieties
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Data.Fields
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LargeMonodromyPartners.GenericPoints
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LargeMonodromyPartners.PrincipalCongruenceSubgroup
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.LargeMonodromyPartners.PartnerVarieties

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count
open Filter Topology Matrix ProP.Family ProP.Family.Varieties ProP.Count ProP.Index
open ProP.Index.Continuation (Transforms torsionRatio)

namespace Partners
variable {g N l n : ℕ} [prime : Fact l.Prime] {I : Type} {Ω Ω' : Mat g ℂ} {Z W : I → Mat g ℂ} {β₀ : I → Quarter g}

theorem torsionPoint_zero : torsionPoint Ω N 0 = null Ω := congrArg (coord Ω) (by ext; simp)

theorem torsionRatio_of_transforms {U} (h : Transforms U Ω' Ω) (hΩ' : IsPeriodMatrix Ω') (β₁ N m β) :
    torsionRatio Ω' β₁ N m β = torsionRatio Ω β₁ N (U.val *ᵥ m) β := by
  obtain ⟨c, h⟩ := h
  have hc := left_ne_zero_of_smul (h 0 ▸ coord_ne_zero hΩ' 0)
  simp only [torsionRatio, torsionPoint, null, h, mulVec_zero, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
  congr 2 with i
  simp [mulVec, dotProduct, Finset.mul_sum, Finset.sum_div, ← mul_div_assoc, mul_left_comm]

theorem isAlgebraic_torsionRatio (hΩ : IsPeriodMatrix Ω) (β₁ N m β) :
    IsAlgebraic (moduliField Ω) (torsionRatio Ω β₁ N m β) := by
  simpa using! isAlgebraic_coord hΩ (fun i => 8 * m i / N) 0 β β₁

def torsionRatios (Z : I → Mat g ℂ) (β₀ : I → Quarter g) (N : ℕ) (j : I × (Fin (g + g) → ℤ) × Quarter g) : ℂ :=
  torsionRatio (Z j.1) (β₀ j.1) N j.2.1 j.2.2

theorem torsionRatios_zero (i β) : torsionRatios Z β₀ N (i, 0, β) = null (Z i) β / null (Z i) (β₀ i) := by
  rw [torsionRatios, torsionRatio, torsionPoint_zero]

namespace IsGenericSiegelTuple

theorem null_ne_zero (hZ : IsGenericSiegelTuple N Z) (hW : ∀ i, IsPeriodMatrix (W i)) {i β} :
    null (W i) β ≠ 0 → null (Z i) β ≠ 0 := by
  simpa only [torsionPoint_zero] using (hZ.specialisesTo W hW).ne_zero (j := (i, 0, β))

theorem specialisesTo_torsionRatios (hZ : IsGenericSiegelTuple N Z) (hW : ∀ i, IsPeriodMatrix (W i))
    (h₀ : ∀ i, null (W i) (β₀ i) ≠ 0) : SpecialisesTo (torsionRatios Z β₀ N) (torsionRatios W β₀ N) := by
  have := (hZ.specialisesTo W hW).div (fun j => (j.1, 0, β₀ j.1))
  simp only [torsionPoint_zero] at this
  exact this fun _ => h₀ _

theorem specialisesTo_mulVec (hZ : IsGenericSiegelTuple N Z) (h₀ : ∀ i, null (Z i) (β₀ i) ≠ 0)
    {U : I → GL (Fin (g + g)) ℤ} (hU : ∀ i, U i ∈ congruenceGroup g) :
    SpecialisesTo (torsionRatios Z β₀ N) fun j => torsionRatios Z β₀ N (j.1, (U j.1).val *ᵥ j.2.1, j.2.2) := by
  choose W hW law using fun i => exists_transforms_right (hU i) (hZ.isPeriodMatrix i)
  have e (i) := torsionRatio_of_transforms (law i) (hW i) (β₀ i) N
  simp only [torsionRatios, ← e]
  exact hZ.specialisesTo_torsionRatios hW fun i h => by
    simpa [torsionRatio, torsionPoint_zero, h, h₀] using e i 0 (β₀ i)

theorem exists_monodromy [Finite I] (hZ : IsGenericSiegelTuple (l ^ n) Z) (hl : l ≠ 2) (hn : n ≠ 0)
    (h₀ : ∀ i, null (Z i) (β₀ i) ≠ 0) {u : I → Mat (g + g) (ZMod (l ^ n))} (hu : ∀ i, HasMultiplier (u i) 1) :
    ∃ σ : ℂ ≃+* ℂ, FixesAlgebraic σ ∧ ∀ i, (∀ c ∈ moduli (Z i), σ c = c) ∧ ∀ σ', IsConjugate σ' (Z i) (Z i) →
      (∀ a β, σ' (torsionRatios Z β₀ (l ^ n) (i, Pi.single a 1, β)) =
        σ (torsionRatios Z β₀ (l ^ n) (i, Pi.single a 1, β))) →
      (tate l (Z i) σ').map (PadicInt.toZModPow n) = u i := by
  choose U hU lifts using fun i => exists_mem_congruenceGroup hl hn (hu i)
  obtain ⟨σ, fixes, acts⟩ := (hZ.specialisesTo_mulVec h₀ hU).exists_conj (by
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using
      (hZ.specialisesTo_mulVec h₀ fun i => inv_mem (hU i)).comp
        fun j : I × (Fin (g + g) → ℤ) × Quarter g => (j.1, (U j.1).val *ᵥ j.2.1, j.2.2))
  refine ⟨σ, fixes, fun i => ⟨?_, fun σ' conjugate agrees => ?_⟩⟩
  · rintro _ ⟨β, β', rfl⟩
    have e (β) := acts (i, 0, β)
    simp only [mulVec_zero, torsionRatios_zero] at e
    rw [← div_div_div_cancel_right₀ (h₀ i), map_div₀, e, e]
  obtain ⟨W, hW, law⟩ := exists_transforms_right (hU i) (hZ.isPeriodMatrix i)
  exact (law.map_toZModPow (hZ.isPeriodMatrix i) (h₀ i) hl (isTateMatrix_tate l (hZ.isPeriodMatrix i) conjugate)
    fun a β => ((agrees a β).trans (acts _)).trans (torsionRatio_of_transforms law hW ..).symm).trans (lifts i)

end IsGenericSiegelTuple

theorem isConjugate_of_fixes_moduli {σ : ℂ ≃+* ℂ} (hΩ : IsPeriodMatrix Ω) (roots : ∀ ζ : ℂ, ζ ^ 32 = 1 → σ ζ = ζ)
    (h : ∀ c ∈ moduli Ω, σ c = c) : IsConjugate σ Ω Ω :=
  ⟨roots, proportional_of_map_ratio (null_ne_zero hΩ) fun β β' => h _ ⟨β, β', rfl⟩⟩

theorem hasMultiplier_of_fixes_roots {σ : ℂ ≃+* ℂ} (hl : l ≠ 2) (hn : n ≠ 0) (hΩ : IsPeriodMatrix Ω)
    (h : IsConjugate σ Ω Ω) (roots : ∀ ζ : ℂ, ζ ^ l ^ n = 1 → σ ζ = ζ) :
    HasMultiplier ((tate l Ω σ).map (PadicInt.toZModPow n)) 1 := by
  have : Fact (1 < l ^ n) := ⟨Nat.one_lt_pow hn prime.out.one_lt⟩
  have hζ := Complex.isPrimitiveRoot_exp (l ^ n) (NeZero.ne _)
  convert HasMultiplier.map (multiplier_of_isTateMatrix hl hΩ hΩ h (isTateMatrix_tate l hΩ h)) (PadicInt.toZModPow n)
  refine ZMod.val_injective _ (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
  rw [← cyclotomicCharacter.spec l σ _ hζ.1, roots _ hζ.1, ZMod.val_one, pow_one]

theorem isAlgebraic_of_pow_eq_one {ζ : ℂ} (hN : 0 < N) (h : ζ ^ N = 1) : IsAlgebraic ℚ ζ :=
  .of_pow hN (h ▸ isAlgebraic_one)

theorem exists_arePartners [Finite I] (hl : l ≠ 2) (hZ : ∀ i, IsPeriodMatrix (Z i)) {G : Finset ℂ} {ψ : ℂ → ℂ}
    (hG : ∀ i, moduli (Z i) ⊆ G) (roots : ∀ ζ : ℂ, ζ ^ (32 * l ^ 3) = 1 → ζ ∈ G) (hψ : IsSpecialisation G ψ)
    (algebraic : ∀ c ∈ G, IsAlgebraic ℚ (ψ c))
    (full : ∀ u : I → Mat (g + g) (ZMod (l ^ 3)), (∀ i, HasMultiplier (u i) 1) → ∃ σ ∈ decompositionSet G ψ,
      ∀ i, IsConjugate σ (Z i) (Z i) → (tate l (Z i) σ).map (PadicInt.toZModPow 3) = u i) :
    ∃ X : I → Mat g ℂ, ArePartners l X ∧
      ∀ i β β', null (X i) β / null (X i) β' = ψ (null (Z i) β / null (Z i) β') := by
  choose X _ hX ratio _ modules using fun i => varietiesSpecialise g (Z i) G ψ (hZ i) (hG i) hψ
  choose γ unit _ commutes using fun i => modules i l hl
  refine ⟨X, ⟨fun i => ⟨hX i, fun β β' => ?_⟩, fun u hu => ?_⟩, ratio⟩
  · rw [Package.algebraicOver_empty, ratio]
    exact algebraic _ (hG i ⟨β, β', rfl⟩)
  let Sp := {u : I → Mat (g + g) (ZMod (l ^ 3)) // ∀ i, HasMultiplier (u i) 1}
  have key (u : Sp) : ∃ σ, ∀ i, IsConjugate σ (X i) (X i) ∧
      HasMultiplier ((tate l (X i) σ).map (PadicInt.toZModPow 3)) 1 ∧ (γ i).map (PadicInt.toZModPow 3) * u.1 i =
        (tate l (X i) σ).map (PadicInt.toZModPow 3) * (γ i).map (PadicInt.toZModPow 3) := by
    obtain ⟨σ, ⟨σ', lifts⟩, acts⟩ := full u.1 u.2
    have fixes {c} (hc : c ∈ G) : σ' (ψ c) = ψ c := by rw [← lifts.2 c (Specialise.subset_hull hc), lifts.1 c hc]
    have both {k} (hk : k ∣ 32 * l ^ 3) (ζ : ℂ) (h : ζ ^ k = 1) : σ ζ = ζ ∧ σ' ζ = ζ := by
      have e := orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one h).trans hk)
      exact ⟨lifts.1 _ (roots ζ e), by
        simpa only [hψ.fixesAlgebraic ζ (isAlgebraic_of_pow_eq_one (NeZero.pos _) e)] using fixes (roots ζ e)⟩
    choose above below using both (dvd_mul_right ..)
    refine ⟨σ', fun i => ?_⟩
    have conjugate : IsConjugate σ' (X i) (X i) := isConjugate_of_fixes_moduli (hX i) below <| by
      rintro _ ⟨β, β', rfl⟩
      rw [ratio, fixes (hG i ⟨β, β', rfl⟩)]
    refine ⟨conjugate, hasMultiplier_of_fixes_roots hl three_ne_zero (hX i) conjugate
      fun ζ h => (both (dvd_mul_left ..) ζ h).2, ?_⟩
    rw [← Matrix.map_mul, ← commutes i σ σ' lifts above, Matrix.map_mul,
      acts i (isConjugate_of_fixes_moduli (hZ i) above fun c hc => lifts.1 c (hG i hc))]
  choose σ conjugate keeps acts using key
  have injective : Function.Injective fun u : Sp => (⟨_, keeps u⟩ : Sp) := fun u v e =>
    Subtype.ext <| funext fun i => ((unit i).map (PadicInt.toZModPow 3).mapMatrix).mul_left_cancel <| by
      rw [RingHom.mapMatrix_apply, acts, acts]
      exact congrArg (·.1 i * _) e
  obtain ⟨v, e⟩ := Finite.surjective_of_injective injective ⟨u, hu⟩
  exact ⟨σ v, fun i => ⟨conjugate v i, congrArg (·.1 i) e⟩⟩

theorem exists_arePartners_near {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} (hilbert : HilbertApproximates ι) [Finite I]
    (hl : l ≠ 2) (hW : ∀ i, IsPeriodMatrix (W i)) (hβ : ∀ i, null (W i) (β₀ i) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : I → Mat g ℂ, ArePartners l X ∧
      ∀ i β, ‖ι (null (X i) β / null (X i) (β₀ i) - null (W i) β / null (W i) (β₀ i))‖ ≤ ε := by
  have := Fintype.ofFinite I
  obtain ⟨Z, hZ⟩ := exists_isGenericSiegelTuple (l ^ 3) hW
  have h₀ (i) := hZ.null_ne_zero hW (hβ i)
  let x (W : I → Mat g ℂ) (j : I × Quarter g) := null (W j.1) j.2 / null (W j.1) (β₀ j.1)
  have variety (i) : IsVarietyOver (Set.range (x Z)) (Z i) := ⟨hZ.isPeriodMatrix i, fun β β' => by
    have h (β) : x Z (i, β) ∈ algebraicOver (Set.range (x Z)) := Package.subset_algebraicOver ⟨_, rfl⟩
    rw [← div_div_div_cancel_right₀ (h₀ i), div_eq_mul_inv]
    exact IsAlgebraic.mul (h β) (IsAlgebraic.inv (h β'))⟩
  have pos : 0 < 32 * l ^ 3 := NeZero.pos _
  obtain ⟨G, hG⟩ : ∃ G : Finset ℂ, ∀ c, c ∈ G ↔ c ^ (32 * l ^ 3) = 1 ∨ ∃ i, c ∈ moduli (Z i) :=
    ⟨Polynomial.nthRootsFinset (32 * l ^ 3) 1 ∪
      Finset.univ.image fun j : I × Quarter g × Quarter g => null (Z j.1) j.2.1 / null (Z j.1) j.2.2,
      fun c => by simp [Polynomial.mem_nthRootsFinset pos, moduli, eq_comm (a := c)]⟩
  have subset (i) : moduli (Z i) ⊆ G := fun c hc => (hG c).2 (.inr ⟨i, hc⟩)
  have base : ↑G ⊆ algebraicOver (Set.range (x Z)) := fun c hc => by
    obtain h | ⟨i, β, β', rfl⟩ := (hG c).1 hc
    exacts [IsAlgebraic.of_pow pos (h ▸ isAlgebraic_one), (variety i).2 β β']
  let G' := Finset.univ.image fun j : I × Fin (g + g) × Quarter g =>
    torsionRatios Z β₀ (l ^ 3) (j.1, Pi.single j.2.1 1, j.2.2)
  have torsion (j) : torsionRatios Z β₀ (l ^ 3) j ∈ algebraicOver (Set.range (x Z)) :=
    mem_algebraicOver_of_isAlgebraic (variety j.1)
      (isAlgebraic_torsionRatio (hZ.isPeriodMatrix j.1) (β₀ j.1) (l ^ 3) j.2.1 j.2.2)
  have specialises : SpecialisesTo (x Z) (x W) := by
    simpa only [torsionRatios_zero] using
      (hZ.specialisesTo_torsionRatios hW hβ).comp fun j : I × Quarter g => (j.1, 0, j.2)
  obtain ⟨ψ, hψ, algebraic, near, full⟩ := hilbert _ (x Z) (x W) G G'
    (Set.range_subset_iff.2 fun j => subset j.1 ⟨_, _, rfl⟩) base
    (Finset.forall_mem_image.2 fun _ _ => torsion _) specialises ε hε
  refine Exists.elim (exists_arePartners hl hZ.isPeriodMatrix subset (fun ζ h => (hG ζ).2 (.inl h)) hψ algebraic
    fun u hu => ?_) fun X h => ⟨X, h.1, fun i β => by rw [h.2]; exact near (i, β)⟩
  obtain ⟨σ, fixes, acts⟩ := hZ.exists_monodromy hl three_ne_zero h₀ hu
  obtain ⟨σ', mem, agrees⟩ := full σ fixes fun c hc => by
    obtain h | ⟨i, h⟩ := (hG c).1 hc
    exacts [fixes c (isAlgebraic_of_pow_eq_one pos h), (acts i).1 c h]
  exact ⟨σ', mem, fun i h => (acts i).2 σ' h fun a β =>
    agrees _ (Finset.mem_image.2 ⟨(i, a, β), Finset.mem_univ _, rfl⟩)⟩

end Partners

theorem nearbyPartnersExist_of_hilbertApproximates {p : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} (hilbert : HilbertApproximates ι) :
    NearbyPartnersExist ι := by
  intro l g _ I _ Ω hl _ hΩ ε hε
  choose β₀ h₀ using fun i => show ∃ β, null (Ω i) β ≠ 0 from Function.ne_iff.1 (null_ne_zero (hΩ i))
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => ‖ι (null (Ω i) (β₀ i))‖
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε C
  obtain ⟨X, partners, near⟩ := Partners.exists_arePartners_near hilbert hl hΩ h₀ hδ
  refine ⟨X, partners, fun i => ⟨null (Ω i) (β₀ i) / null (X i) (β₀ i), fun β => ?_⟩⟩
  have := (mul_le_mul_of_nonneg (hC i) (near i β) (norm_nonneg _) hδ.le).trans small.le
  rwa [← norm_mul, ← map_mul, mul_sub, mul_div_cancel₀ _ (h₀ i), ← mul_comm_div] at this

end MainClauses.AnabelianReciprocity.ProP.Two.Count
