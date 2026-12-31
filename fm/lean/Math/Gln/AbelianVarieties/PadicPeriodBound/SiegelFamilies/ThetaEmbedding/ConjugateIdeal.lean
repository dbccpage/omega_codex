import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FourTermRelation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.CuspLimit

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.H
open B
variable {g : ℕ} {Ω : Mat ℂ g}

def In8 (z : ℂ) : Prop := ∀ K : Subfield ℂ, ee (1 / 8) ∈ K → z ∈ K
theorem exp_eighth_mem_cyclotomic_eight (k : ℤ) {x : ℝ} (h : x = k / 8) : In8 (ee x) := fun K hK => by
  rw [h, div_eq_mul_one_div, expTwoPiI_int_mul]; exact K.zpow_mem hK k
theorem In8.fix {z} (h : In8 z) (σ : ℂ ≃+* ℂ) (hσ : σ (ee (1 / 8)) = ee (1 / 8)) : σ z = z :=
  h (RingHom.eqLocusField σ.toRingHom (RingHom.id ℂ)) hσ

theorem exists_divVec_eq_residue_add {M : ℕ} (hM : M ≠ 0) (n : Fin (g + g) → ℤ) : ∃ (a : Fin (g + g) → Fin M) (l : _), rr M n = rr M (iz a) + zr l := by
  have p : (0 : ℤ) < M := by omega
  refine ⟨fun i => ⟨(n i % M).toNat, by have := Int.emod_lt_of_pos (n i) p; omega⟩, fun i => n i / M, funext fun i => ?_⟩
  have b := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv (n i) M)
  simp only [rr, iz, zr, Pi.add_apply, Int.toNat_of_nonneg (Int.emod_nonneg _ p.ne')]
  rw [← b]; push_cast; field_simp
theorem tr_int (hF : Facts g) (h : Sieg Ω) (b l) :
    tr (b + zr l) (thetaConstantWithChar Ω) = ((ee (RealAlternatingForm (zr l) b / 2))⁻¹ * (-1) ^ (fs l ⬝ᵥ sn l)) • tr b (thetaConstantWithChar Ω) := by
  rw [mul_smul, ← translate_smul₂, ← hF.per Ω h, tr_tr, inv_smul_smul₀ (exp_two_pi_I_ne_zero _)]

theorem quarter8 (hF : Facts g) (y : Vr g) (hy : ∀ i, ∃ n : ℤ, y i = n / 4) :
    ∃ (β : CharacteristicVector₂ (g + g)) (ζ : ℂ), In8 ζ ∧ ∀ Ω, Sieg Ω → tr y (thetaConstantWithChar Ω) = ζ • X0 Ω β := by
  choose n hn using hy
  obtain ⟨β, l, e⟩ := exists_divVec_eq_residue_add (M := 4) (by norm_num) n
  have : y = ch β + zr l := by rw [ch_eq, ← e]; exact funext hn
  refine ⟨β, _, fun K hK => K.mul_mem (K.inv_mem (exp_eighth_mem_cyclotomic_eight (fs l ⬝ᵥ sn (iz β) - sn l ⬝ᵥ fs (iz β)) ?_ K hK)) (K.zpow_mem (K.neg_mem K.one_mem) _),
    fun Ω h => this ▸ tr_int hF h _ _⟩
  have := symplecticForm_intCast_div l (iz β) 1 4
  simp only [div_one] at this
  rw [ch_eq, show RealAlternatingForm (zr l) (rr 4 (iz β)) = _ from this]; ring

theorem rie8 (hF : Facts g) (hR : RieRow) (m : Fin 4 → CharacteristicVector₂ (g + g)) (hm : ∃ δ, m 0 + m 1 + m 2 + m 3 = δ + δ) :
    ∃ (κ : (Fin (g + g) → Fin 2) → ℂ) (μ : (Fin (g + g) → Fin 2) → Fin 4 → CharacteristicVector₂ (g + g)), (∀ h, In8 (κ h)) ∧ ∀ Ω, Sieg Ω → ∀ x : Fin 4 → Vr g,
      ∏ k, X0 Ω (m k) (x k) = ∑ h, κ h * ∏ k, X0 Ω (μ h k) (hd x k) := by
  obtain ⟨δ, hδ⟩ := hm
  let c : Fin 4 → Vr g := fun k => ch (m k)
  have q : ∀ (h : Fin (g + g) → Fin 2) k i, ∃ n : ℤ, (hd c k + rr 2 (iz h)) i = n / 4 := fun h k i => by
    have a := congrArg Fin.val (congrFun hδ i)
    simp only [Pi.add_apply, Fin.val_add] at a
    obtain ⟨s, hs⟩ : ∃ s : ℕ, (m 0 i : ℕ) + m 1 i + m 2 i + m 3 i = 2 * s := ⟨((m 0 i : ℕ) + m 1 i + m 2 i + m 3 i) / 2, by omega⟩
    have b : ((m 0 i : ℕ) : ℝ) + (m 1 i : ℕ) + (m 2 i : ℕ) + (m 3 i : ℕ) = 2 * s := by exact_mod_cast hs
    refine ⟨![(s : ℤ), s - (m 2 i : ℕ) - (m 3 i : ℕ), s - (m 1 i : ℕ) - (m 3 i : ℕ), s - (m 1 i : ℕ) - (m 2 i : ℕ)] k + 2 * iz h i, ?_⟩
    fin_cases k <;> simp [hd, c, ch, rr] <;> linarith
  choose μ ζ hζ hμ using fun h k => quarter8 hF _ (q h k)
  refine ⟨fun h => (2 ^ g)⁻¹ * ((-1 : ℂ) ^ (fs (iz h) ⬝ᵥ sn (iz h)) * ∏ k, ee (RealAlternatingForm (rr 2 (iz h)) (hd c k) / 2) * ζ h k), μ, fun h K hK => ?_, fun Ω s x => ?_⟩
  · refine K.mul_mem (K.inv_mem (K.pow_mem (ofNat_mem K 2) _)) (K.mul_mem (K.zpow_mem (K.neg_mem K.one_mem) _) ?_)
    rw [Finset.prod_mul_distrib, ← expTwoPiI_sum]
    refine K.mul_mem (exp_eighth_mem_cyclotomic_eight (fs (iz h) ⬝ᵥ sn (iz (m 0)) - sn (iz h) ⬝ᵥ fs (iz (m 0))) ?_ K hK) (prod_mem fun k _ => hζ h k K hK)
    have : RealAlternatingForm (rr 2 (iz h)) (rr 4 (iz (m 0))) = _ := symplecticForm_intCast_div (iz h) (iz (m 0)) 2 4
    rw [show (8 : ℝ) = 2 * 4 by norm_num, ← this, ← ch_eq]
    simp [Fin.sum_univ_four, hd, RealAlternatingForm, mulVec_add, mulVec_sub, mulVec_smul, c]
    ring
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

theorem sc_ne' (hF : Facts g) (s : Sieg Ω) (σ : ℂ ≃+* ℂ) {x} {a : ℂ} {v} (h : σ ∘ Xv Ω x = a • v) : a ≠ 0 := fun z => by
  obtain ⟨β, hβ⟩ := exists_thetaChar_ne_zero hF s x
  exact hβ (σ.map_eq_zero_iff.1 ((congrFun h β).trans (by simp [z])))

theorem conj_sub (hF : Facts g) (hR : RieRow) (hH : HalfRow) (s : Sieg Ω) (σ : ℂ ≃+* ℂ) {Ω'} {a : ℂ} (s' : Sieg Ω')
    (hσ : σ (ee (1 / 8)) = ee (1 / 8)) (e : σ ∘ nul Ω = a • nul Ω') {F} (h : F ∈ It Ω') : MvPolynomial.map σ.symm.toRingHom F ∈ It Ω := by
  obtain ⟨⟨d, hd'⟩, h⟩ := h
  refine ⟨⟨d, hd'.map _⟩, fun x => ?_⟩
  have a0 := sc_ne' hF s σ (thetaVector_zero (Ω := Ω) ▸ e)
  let P : Set (Vr g) := {x | ∃ (y : _) (b : ℂ), σ ∘ Xv Ω x = b • Xv Ω' y}
  have hh : ∀ x : Vr g, hd (fun _ => (1 / 2 : ℝ) • x) = ![x, 0, 0, 0] := fun x => by
    funext k; fin_cases k <;> simp [hd] <;> module
  have st : ∀ x ∈ P, (1 / 2 : ℝ) • x ∈ P := by
    rintro x ⟨y, b, hb⟩
    obtain ⟨m, c, hc⟩ := hH g Ω' s' ((1 / 2 : ℝ) • y) (σ ∘ Xv Ω ((1 / 2 : ℝ) • x)) (b * a ^ 3)
      (mul_ne_zero (sc_ne' hF s σ hb) (pow_ne_zero _ a0)) fun i j k l hm => by
        obtain ⟨κ, μ, hκ, R⟩ := rie8 hF hR ![i, j, k, l] hm
        have R1 := congrArg σ (R Ω s fun _ => (1 / 2 : ℝ) • x)
        have R2 := R Ω' s' fun _ => (1 / 2 : ℝ) • y
        have e1 : ∀ β, σ (nul Ω β) = a * nul Ω' β := congrFun e
        have e2 : ∀ β, σ (X0 Ω β x) = b * X0 Ω' β y := congrFun hb
        simp only [hh, Fin.prod_univ_four, cons_val, X0_zero, map_mul, map_sum, e1, e2, (hκ _).fix σ hσ] at R1 R2
        simp only [Function.comp, Xv, R1, R2, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    exact ⟨_, c, hc⟩
  have c : IsClosed {x | MvPolynomial.eval (Xv Ω x) (MvPolynomial.map σ.symm.toRingHom F) = 0} :=
    isClosed_eq ((MvPolynomial.continuous_eval _).comp (continuous_pi (continuous_thetaChar s))) continuous_const
  refine closure_minimal (s := P) ?_ c (dyadic (P := closure P) isClosed_closure (fun l => subset_closure ⟨0, a, funext fun β => ?_⟩) (fun x hx => ?_) x)
  · rintro x ⟨y, b, hb⟩
    refine σ.map_eq_zero_iff.1 ?_
    have := MvPolynomial.eval₂_comp_left σ.toRingHom σ.symm.toRingHom (Xv Ω x) F
    rw [MvPolynomial.eval_map]
    refine this.trans ?_
    rw [RingEquiv.toRingHom_comp_symm_toRingHom, MvPolynomial.eval₂_id, show σ.toRingHom ∘ Xv Ω x = _ from hb, hom_smul hd', h, mul_zero]
  · have := per4 hF s β 0 l
    rw [zero_add, symplecticForm_antisymm₃, symplecticForm_zero_right, neg_zero, zero_div, expTwoPiI_zero, one_mul, X0_zero] at this
    rw [thetaVector_zero, ← e]
    exact congrArg σ this
  · have := map_mem_closure (f := fun x : Vr g => (1 / 2 : ℝ) • x) (by fun_prop) hx st
    rwa [← two_smul ℝ x, smul_smul, one_div_mul_cancel two_ne_zero, one_smul] at this

theorem conj_eq (hF : Facts g) (hR : RieRow) (hH : HalfRow) (s : Sieg Ω) (σ : ℂ ≃+* ℂ) (Ω') (a : ℂ) (s' : Sieg Ω')
    (hσ : σ (ee (1 / 8)) = ee (1 / 8)) (e : σ ∘ nul Ω = a • nul Ω') : MvPolynomial.map σ.toRingHom '' It Ω = It Ω' := by
  have a0 := sc_ne' hF s σ (thetaVector_zero (Ω := Ω) ▸ e)
  refine Set.Subset.antisymm ?_ fun F h => ⟨_, conj_sub hF hR hH s σ s' hσ e h, ?_⟩
  · rintro _ ⟨F, h, rfl⟩
    refine conj_sub hF hR hH s' σ.symm (a := σ.symm a⁻¹) s (σ.symm_apply_eq.2 hσ.symm) (funext fun β => σ.symm_apply_eq.2 ?_) h
    have : σ (nul Ω β) = a * nul Ω' β := congrFun e β
    simp [this, a0]
  · rw [MvPolynomial.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, MvPolynomial.map_id]

end MumfordTateTateForms.LG.LevelRing.H
