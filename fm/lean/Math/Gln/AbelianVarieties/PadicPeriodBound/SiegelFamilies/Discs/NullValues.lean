import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FourTermRelation

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.C
open B
variable {g : ℕ} {Ω : Mat ℂ g}

def IsEighthRootOfUnity (z : ℂ) : Prop := ∃ k : ℕ, z = ee (1 / 8) ^ k
theorem IsEighthRootOfUnity.mul {a b : ℂ} (h : IsEighthRootOfUnity a) (h' : IsEighthRootOfUnity b) : IsEighthRootOfUnity (a * b) := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨k', rfl⟩ := h'
  exact ⟨k + k', (pow_add _ _ _).symm⟩
theorem IsEighthRootOfUnity.prod {ι : Type} [Fintype ι] {a : ι → ℂ} (h : ∀ i, IsEighthRootOfUnity (a i)) : IsEighthRootOfUnity (∏ i, a i) :=
  Finset.prod_induction _ _ (fun _ _ => IsEighthRootOfUnity.mul) ⟨0, (pow_zero _).symm⟩ fun i _ => h i
theorem exp_eighth_isRootOfUnity {x : ℝ} (k : ℤ) (h : x = k / 8) : IsEighthRootOfUnity (ee x) := by
  refine ⟨(k % 8).toNat, ?_⟩
  have a : k = ((k % 8).toNat : ℤ) + 8 * (k / 8) := by omega
  have b := congrArg (Int.cast : ℤ → ℝ) a
  rw [Int.cast_add, Int.cast_natCast, Int.cast_mul] at b
  rw [← expTwoPiI_natCast_mul]
  refine expTwoPiI_congr (k / 8) ?_
  rw [h]; push_cast at b; linarith
theorem mu_neg (k : ℤ) : IsEighthRootOfUnity ((-1) ^ k) := by rw [neg_one_zpow_eq_expTwoPiI_half]; exact exp_eighth_isRootOfUnity (4 * k) (by push_cast; ring)
theorem IsEighthRootOfUnity.ne {a : ℂ} (h : IsEighthRootOfUnity a) : a ≠ 0 := by obtain ⟨k, rfl⟩ := h; exact pow_ne_zero _ (exp_two_pi_I_ne_zero _)
theorem IsEighthRootOfUnity.mem {S : Type} [SetLike S ℂ] [SubmonoidClass S ℂ] {F : S} (hF : ee (1 / 8) ∈ F) {a : ℂ} (h : IsEighthRootOfUnity a) : a ∈ F := by
  obtain ⟨k, rfl⟩ := h; exact pow_mem hF k
theorem IsEighthRootOfUnity.fix {σ : ℂ ≃+* ℂ} (hσ : σ (ee (1 / 8)) = ee (1 / 8)) {a : ℂ} (h : IsEighthRootOfUnity a) : σ a = a := by
  obtain ⟨k, rfl⟩ := h; rw [map_pow, hσ]

def IntegralBilinearForm (a b : Fin (g + g) → ℤ) : ℤ := a ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ b
theorem realSymplectic_intToRealVec (a b : Fin (g + g) → ℤ) : RealAlternatingForm (zr a) (zr b) = IntegralBilinearForm a b := by rw [symplecticForm_intCast, IntegralBilinearForm, dotProduct_standardSymplectic_mulVec]
theorem scaledIntVector_eq_inv_natCast_smul {n : ℕ} (N : ℕ) (m : Fin n → ℤ) : rr N m = (N : ℝ)⁻¹ • zr m := by funext i; simp [rr, zr, div_eq_inv_mul]
theorem realSymplectic_smul (s t : ℝ) (x y : Vr g) : RealAlternatingForm (s • x) (t • y) = s * t * RealAlternatingForm x y := by simp [RealAlternatingForm, mulVec_smul]; ring

theorem quarter (hF : Facts g) (y : Vr g) (n : Fin (g + g) → ℤ) (hn : ∀ i, y i = n i / 4) :
    ∃ (β : CharacteristicVector₂ (g + g)) (ζ : ℂ), IsEighthRootOfUnity ζ ∧ (∀ i, ((β i : ℕ) : ℤ) = n i % 4) ∧ ∀ Ω, Sieg Ω → tr y (thetaConstantWithChar Ω) = ζ • X0 Ω β := by
  let β : CharacteristicVector₂ (g + g) := fun i => ⟨(n i % 4).toNat, by omega⟩
  let l : Fin (g + g) → ℤ := fun i => n i / 4
  have e : y = ch β + zr l := by
    funext i
    have a : n i = ((n i % 4).toNat : ℤ) + 4 * (n i / 4) := by omega
    have b := congrArg (Int.cast : ℤ → ℝ) a
    rw [Int.cast_add, Int.cast_natCast, Int.cast_mul] at b
    simp only [hn, Pi.add_apply, ch, zr, β, l]
    rw [b]; norm_num; ring
  refine ⟨β, (ee (RealAlternatingForm (zr l) (ch β) / 2))⁻¹ * (-1) ^ (fs l ⬝ᵥ sn l), IsEighthRootOfUnity.mul ?_ (mu_neg _), fun i => by simp only [β]; omega, fun Ω h => ?_⟩
  · have : (ee (RealAlternatingForm (zr l) (ch β) / 2))⁻¹ = ee (-(RealAlternatingForm (zr l) (ch β) / 2)) := by unfold ee; rw [← exp_neg]; congr 1; push_cast; ring
    rw [this]
    refine exp_eighth_isRootOfUnity (-IntegralBilinearForm l (iz β)) ?_
    rw [ch_eq, scaledIntVector_eq_inv_natCast_smul, ← one_smul ℝ (zr l), realSymplectic_smul, realSymplectic_intToRealVec]; push_cast; ring
  · rw [mul_smul, X0, ← translate_smul₂, ← hF.per Ω h, tr_tr, inv_smul_smul₀ (exp_two_pi_I_ne_zero _), e]

theorem rieMu (hF : Facts g) (hR : RieRow) (m : Fin 4 → CharacteristicVector₂ (g + g)) (hm : ∃ δ, m 0 + m 1 + m 2 + m 3 = δ + δ) :
    ∃ (κ : (Fin (g + g) → Fin 2) → ℂ) (μ : (Fin (g + g) → Fin 2) → Fin 4 → CharacteristicVector₂ (g + g)), (∀ h, IsEighthRootOfUnity (κ h)) ∧ ∀ Ω, Sieg Ω → ∀ x : Fin 4 → Vr g,
      ∏ k, X0 Ω (m k) (x k) = ∑ h, (2 ^ g)⁻¹ * κ h * ∏ k, X0 Ω (μ h k) (hd x k) := by
  obtain ⟨δ, hδ⟩ := hm
  let c : Fin 4 → Vr g := fun k => ch (m k)
  have q : ∀ (h : Fin (g + g) → Fin 2) k i, ∃ n : ℤ, (hd c k + rr 2 (iz h)) i = n / 4 := fun h k i => by
    have a := congrArg Fin.val (congrFun hδ i)
    simp only [Pi.add_apply, Fin.val_add] at a
    obtain ⟨s, hs⟩ : ∃ s : ℕ, (m 0 i : ℕ) + m 1 i + m 2 i + m 3 i = 2 * s := ⟨((m 0 i : ℕ) + m 1 i + m 2 i + m 3 i) / 2, by omega⟩
    have b : ((m 0 i : ℕ) : ℝ) + (m 1 i : ℕ) + (m 2 i : ℕ) + (m 3 i : ℕ) = 2 * s := by exact_mod_cast hs
    refine ⟨![(s : ℤ), s - (m 2 i : ℕ) - (m 3 i : ℕ), s - (m 1 i : ℕ) - (m 3 i : ℕ), s - (m 1 i : ℕ) - (m 2 i : ℕ)] k + 2 * iz h i, ?_⟩
    fin_cases k <;> simp [hd, c, ch, rr] <;> linarith
  choose n hn using q
  choose μ ζ hζ _ hμ using fun h k => quarter hF _ (n h k) (hn h k)
  refine ⟨fun h => ((-1 : ℂ) ^ (fs (iz h) ⬝ᵥ sn (iz h)) * ∏ k, ee (RealAlternatingForm (rr 2 (iz h)) (hd c k) / 2) * ζ h k), μ, fun h => ?_, fun Ω s x => ?_⟩
  · refine (mu_neg _).mul ?_
    rw [Finset.prod_mul_distrib, ← expTwoPiI_sum]
    refine (exp_eighth_isRootOfUnity (IntegralBilinearForm (iz h) (iz (m 0))) ?_).mul (IsEighthRootOfUnity.prod (hζ h))
    have : ∑ k, RealAlternatingForm (rr 2 (iz h)) (hd c k) / 2 = RealAlternatingForm (rr 2 (iz h)) (c 0) := by
      simp [Fin.sum_univ_four, hd, RealAlternatingForm, mulVec_add, mulVec_sub, mulVec_smul]
      ring
    rw [this]
    simp only [c]
    rw [ch_eq, scaledIntVector_eq_inv_natCast_smul, scaledIntVector_eq_inv_natCast_smul, realSymplectic_smul, realSymplectic_intToRealVec]; push_cast; ring
  have R := hR g Ω s (x + c)
  have e1 : ∏ k, X0 Ω (m k) (x k) = (∏ k, ee (RealAlternatingForm (hd c k) (hd x k) / 2)) * ∏ k, thetaConstantWithChar Ω ((x + c) k) := by
    rw [← expTwoPiI_sum, ← sum_realSymplectic_hadamard, expTwoPiI_sum, ← Finset.prod_mul_distrib]; rfl
  have t : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [e1, (eq_inv_mul_iff_mul_eq₀ t).2 R, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_assoc, mul_assoc, mul_left_comm (∏ k, ee _), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  have := congrFun (tr_tr (hd c k) (rr 2 (iz h)) (thetaConstantWithChar Ω)) (hd x k)
  rw [hμ h k Ω s] at this
  rw [partial_divisor_sum_add, mul_assoc]
  exact this

theorem thetaValue_neg (Ω : Mat ℂ g) (x : Vr g) : thetaConstantWithChar Ω (-x) = thetaConstantWithChar Ω x := by
  rw [thetaConstantWithChar, thetaConstantWithChar, ← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun l => ?_
  have a : zc (Equiv.neg _ l) = -zc l := by funext i; simp [zc]
  have b : rc (fs (-x)) = -rc (fs x) := by funext i; simp [rc, fs]
  have c : rc (sn (-x)) = -rc (sn x) := by funext i; simp [rc, sn]
  rw [a, b, c, smul_neg, ← neg_add, ← neg_add, mulVec_neg, neg_dotProduct_neg, neg_dotProduct_neg]

theorem thetaChar_neg_eq_rootOfUnity_mul (hF : Facts g) (β : CharacteristicVector₂ (g + g)) : ∃ ζ, IsEighthRootOfUnity ζ ∧ ∀ Ω, Sieg Ω → ∀ x, X0 Ω β (-x) = ζ * X0 Ω (-β) x := by
  obtain ⟨β', ζ, h, e, k⟩ := quarter hF (-ch β) (-iz β) fun i => by simp [ch, iz, neg_div]
  obtain rfl : β' = -β := funext fun i => by
    have := e i
    simp only [Pi.neg_apply, iz] at this ⊢
    generalize β' i = a at this ⊢
    generalize β i = b at this ⊢
    revert a b; decide
  refine ⟨ζ, h, fun Ω s x => Eq.trans ?_ (congrFun (k Ω s) x)⟩
  rw [X0, tr, tr, ← thetaValue_neg, neg_add, neg_neg]
  simp [RealAlternatingForm, mulVec_neg]

theorem pick (hP : SupRow) (s : Sieg Ω) (i j : CharacteristicVector₂ (g + g)) : ∃ p q, X0 Ω p 0 ≠ 0 ∧ X0 Ω q 0 ≠ 0 ∧ ∃ δ, i + j + p + q = δ + δ := by
  obtain ⟨a, ha⟩ := (hP g Ω s 0).1 i
  obtain ⟨b, hb⟩ := (hP g Ω s 0).1 j
  exact ⟨_, _, ha, hb, i + j + a + b, by abel⟩

end MumfordTateTateForms.LG.LevelRing.C
