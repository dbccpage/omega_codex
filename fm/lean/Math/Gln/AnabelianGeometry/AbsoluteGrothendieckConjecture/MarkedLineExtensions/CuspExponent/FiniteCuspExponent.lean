import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.ExponentUnit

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

theorem sum_character_eq_zero_of_kills_infinity (hK : Kum_Cut) (hGI : InertiaMovesRootsAtInfinity) (hm : Mark pr x) (hy : Function.Injective y)
    (hL : L0d pr x K y ι N π) (hk : KilledByCharacters pr N M) (hζ : IsPrimitiveRoot ζ (M : ℕ))
    (hD : Dat pr x K y N π M ζ O f x' ν r) {la : E → ZMod M} (hla : IsCharacterModOn pr.ker M la)
    (h0 : la (x (Fin.last (m + 2))) = 0) : ∑ d : Fin (m + 2), la (x' d) = 0 := by
  have hNk := le_ker_of_compatible_action hL.2.2.1
  obtain ⟨OI, fI, hAI, hOI⟩ := hL.2.2.2.2.2
  obtain ⟨νI, hν, hνs⟩ := hGI K Ω OI M ζ hAI hζ
  obtain ⟨e, he, hπ⟩ := inertia_image_eq_conj hOI hν
  have h1 : lc_chi π la νI = 0 := by
    rw [lc_chi_eq hL.1 hL.2.2.1 hla (hk la hla) hν.1 hπ, characterModOn_conj_eq hla hOI.1 (cy_sup_le_ker hm hNk _ he)]
    exact character_eq_zero_on_cy_sup hm hNk hk hla h0 he
  have h2 := lineCharacter_kummer_prod_roots hK hy hL hk hζ hD hla νI hν.1
  rw [h1, ZMod.val_zero, pow_zero, one_mul, map_prod] at h2
  have h3 : ∀ d : Fin (m + 2), νI (r d ^ (lc_chi π la (ν d)).val) =
      ζ⁻¹ ^ (lc_chi π la (ν d)).val * r d ^ (lc_chi π la (ν d)).val := fun d => by
    rw [map_pow, root_X_sub_eq_inv_mul_at_infinity hAI hζ hν hνs (isAlgebraic_algebraMap (y d)) (hD d).2.2.2.2.2.2, mul_pow]
  rw [Finset.prod_congr rfl (fun d _ => h3 d), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at h2
  have hR : ∏ d : Fin (m + 2), r d ^ (lc_chi π la (ν d)).val ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun d _ => pow_ne_zero _ (root_X_sub_algebraic_ne_zero (isAlgebraic_algebraMap (y d)) (hD d).2.2.2.2.2.2)
  have h4 : ζ ^ (∑ d : Fin (m + 2), (lc_chi π la (ν d)).val) = 1 := by
    have := mul_right_cancel₀ hR (h2.trans (one_mul _).symm)
    rwa [inv_pow, inv_eq_one] at this
  have h5 := (ZMod.natCast_eq_zero_iff _ _).2 ((hζ.pow_eq_one_iff_dvd _).1 h4)
  rw [Nat.cast_sum] at h5
  simp only [ZMod.natCast_zmod_val] at h5
  rw [← h5]
  exact Finset.sum_congr rfl fun d _ => (lineCharacter_generator_eq hm hL hk hD hla d).symm

theorem finite_cusp_exponents_eq (hK : Kum_Cut) (hGI : InertiaMovesRootsAtInfinity) (hm : Mark pr x) (hy : Function.Injective y)
    (hL : L0d pr x K y ι N π) (hk : KilledByCharacters pr N M) (hζ : IsPrimitiveRoot ζ (M : ℕ))
    (hD : Dat pr x K y N π M ζ O f x' ν r) (la : Fin (m + 2) → E → ZMod M) (hla : ∀ c, IsCharacterModOn pr.ker M (la c))
    (hv : ∀ c d : Fin (m + 2), la c (x d.castSucc) = if d = c then 1 else 0) (i j : Fin (m + 2)) :
    la i (x' i) = la j (x' j) := by
  have hNk := le_ker_of_compatible_action hL.2.2.1
  let a : Fin (m + 2) → ZMod M := fun d => (Pi.single i (1 : ZMod M) : Fin (m + 2) → ZMod M) d -
    (Pi.single j (1 : ZMod M) : Fin (m + 2) → ZMod M) d
  obtain ⟨l, hl, hlv⟩ := ((hm.ab M).1 (Fin.snoc (α := fun _ => ZMod M) a 0)).2 (by
    rw [Fin.sum_univ_castSucc]
    simp [a, Finset.sum_sub_distrib])
  have hs := sum_character_eq_zero_of_kills_infinity hK hGI hm hy hL hk hζ hD hl (by rw [hlv]; simp)
  have h1 : ∀ d : Fin (m + 2), l (x' d) = la d (x' d) * a d := fun d => by
    rw [character_eq_mul_of_mem_closedCyclic_sup hm hNk hk (hla d) (by rw [hv d d, if_pos rfl]) (hD d).2.2.2.2.2.1 l hl, hlv]
    simp
  rw [Finset.sum_congr rfl fun d _ => h1 d] at hs
  simp only [a, Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
  exact sub_eq_zero.1 hs

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un
