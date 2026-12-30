import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.InertiaGenerators

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Un
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions AbsoluteGrothendieck.LocalLinesDensityOne.Lc
noncomputable section
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [TotallyDisconnectedSpace E] {pr : E →* AbsGaloisGroup₂ k}
  {m : ℕ} {x : Fin (m + 3) → E} {K : Type} [Field K] [CharZero K] [Algebra k K] {y : Fin (m + 2) → K} {Ω : Type}
  [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]
  {ι : Kb k →+* Ω} {N : Subgroup E} [N.Normal] {π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N} {M : ℕ+} {ζ : Ω}
  {O : Fin (m + 2) → ValuationSubring Ω} {f x' : Fin (m + 2) → E} {ν : Fin (m + 2) → (Ω ≃ₐ[RatFunc K] Ω)}
  {r : Fin (m + 2) → Ω}

theorem lineCharacter_kummer_prod_roots (hK : Kum_Cut) (hy : Function.Injective y) (hL : L0d pr x K y ι N π) (hk : KilledByCharacters pr N M)
    (hζ : IsPrimitiveRoot ζ (M : ℕ)) (hD : Dat pr x K y N π M ζ O f x' ν r) {la : E → ZMod M}
    (hla : IsCharacterModOn pr.ker M la) : ∀ γ ∈ Geo K Ω, γ (∏ c : Fin (m + 2), r c ^ (lc_chi π la (ν c)).val) =
      ζ ^ (lc_chi π la γ).val * ∏ c : Fin (m + 2), r c ^ (lc_chi π la (ν c)).val := by
  have hχ := isCharacterModOn_lineCharacter hL.1 hL.2.2.1 hL.2.1 hla (hk la hla)
  refine hK K Ω (m + 2) y M ζ _ r ν O hy hζ hχ (fun O' a hA hne γ hγ => ?_) (fun c =>
    ⟨(hD c).1, (hD c).2.2.1, (hD c).2.2.2.2.2.2, (hD c).2.2.2.1 _ (hD c).2.2.2.2.2.2⟩)
  rw [lc_chi_eq hL.1 hL.2.2.1 hla (hk la hla) hγ.1 (e := 1) (by rw [hL.2.2.2.1 O' a hA hne γ hγ]; simp)]
  exact characterModOn_one hla

theorem lineCharacter_generator_eq (hm : Mark pr x) (hL : L0d pr x K y ι N π) (hk : KilledByCharacters pr N M)
    (hD : Dat pr x K y N π M ζ O f x' ν r) {la : E → ZMod M} (hla : IsCharacterModOn pr.ker M la) (c : Fin (m + 2)) :
    lc_chi π la (ν c) = la (x' c) := by
  have hNk := le_ker_of_compatible_action hL.2.2.1
  rw [lc_chi_eq hL.1 hL.2.2.1 hla (hk la hla) (hD c).2.2.1.1 (hD c).2.2.2.2.1]
  exact characterModOn_conj_eq hla (hD c).2.1.1 (cy_sup_le_ker hm hNk _ (hD c).2.2.2.2.2.1)

theorem isUnit_cusp_exponent (hK : Kum_Cut) (hm : Mark pr x) (hy : Function.Injective y) (hL : L0d pr x K y ι N π)
    (hk : KilledByCharacters pr N M) (hζ : IsPrimitiveRoot ζ (M : ℕ)) (hD : Dat pr x K y N π M ζ O f x' ν r) (c : Fin (m + 2))
    {la : E → ZMod M} (hla : IsCharacterModOn pr.ker M la) (hv : ∀ d : Fin (m + 2), la (x d.castSucc) = if d = c then 1 else 0) :
    IsUnit (la (x' c)) := by
  have hNk := le_ker_of_compatible_action hL.2.2.1
  have hP : ∏ d : Fin (m + 2), r d ^ (lc_chi π la (ν d)).val = r c ^ (la (x' c)).val := by
    rw [Finset.prod_eq_single c (fun d _ hd => by
      rw [lineCharacter_generator_eq hm hL hk hD hla d, character_eq_zero_on_cy_sup hm hNk hk hla (by rw [hv d, if_neg hd]) (hD d).2.2.2.2.2.1,
        ZMod.val_zero, pow_zero]) (by simp), lineCharacter_generator_eq hm hL hk hD hla c]
  obtain ⟨γ, hγ, hπγ⟩ := ((hD c).2.1.2 (x c.castSucc)).2 (Subgroup.mem_sup_left (self_mem_closedCyclic _))
  have h1 : lc_chi π la γ = 1 := by
    rw [lc_chi_eq hL.1 hL.2.2.1 hla (hk la hla) hγ.1 hπγ, characterModOn_conj_eq hla (hD c).2.1.1 (hm.mem _), hv c, if_pos rfl]
  obtain ⟨j, hj⟩ := exists_root_eq_pow_mul hζ hγ.1 (isAlgebraic_algebraMap (y c)) (hD c).2.2.2.2.2.2
  have h2 := lineCharacter_kummer_prod_roots hK hy hL hk hζ hD hla γ hγ.1
  rw [hP, map_pow, hj, mul_pow, ← pow_mul, h1] at h2
  have hr0 : r c ^ (la (x' c)).val ≠ 0 :=
    pow_ne_zero _ (root_X_sub_algebraic_ne_zero (isAlgebraic_algebraMap (y c)) (hD c).2.2.2.2.2.2)
  have h3 := mul_right_cancel₀ hr0 h2
  have hz0 : ζ ≠ 0 := hζ.ne_zero M.ne_zero
  have h5 : ζ ^ (((j * (la (x' c)).val : ℕ) : ℤ) - ((ZMod.val (1 : ZMod M) : ℕ) : ℤ)) = 1 := by
    rw [zpow_sub₀ hz0, zpow_natCast, zpow_natCast, h3, div_self (pow_ne_zero _ hz0)]
  have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).2 ((hζ.zpow_eq_one_iff_dvd _).1 h5)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val, sub_eq_zero] at h4
  rw [mul_comm] at h4
  exact isUnit_iff_exists_inv.2 ⟨_, h4⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un
