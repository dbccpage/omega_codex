import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part06
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.OneUnits

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open PadicSections.G.LocalCurveModels PadicSections.G.LtL_L1_A PadicSections.G.LtL_L1_B PadicSections.G.LtL_L1_C Filter
open scoped Classical
section
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
theorem mem_B_of_co_neg_eq_zero (C : PolarGapLaurentChart D S K) {z : K} (h : ∀ j n, n < 0 → C.co z j n = 0) : z ∈ C.B :=
  ((C.ft z).2.1).2 (funext fun p => h p.1 _ (by omega))
theorem co_neg_eq_zero_of_mem_B (C : PolarGapLaurentChart D S K) {z : K} (hz : z ∈ C.B) (j : Fin (r + 1)) {n : ℤ} (hn : n < 0) : C.co z j n = 0 :=
  coeff_neg_eq_zero_of_polar_eq_zero C.toLr (((C.ft z).2.1).1 hz) j hn
def derivativeAddHom (L : Lr r S K) : K →+ K := AddMonoidHom.mk' L.de (laurentDerivative_add L)
theorem exists_mem_B_close_of_small_polar_part (C : PolarGapLaurentChart D S K) (z : K) (ρ : ℝ) (h0 : 0 ≤ ρ) (hz : ‖z‖ ≤ 1) (hn : ∀ j n, n < 0 → ‖C.co z j n‖ ≤ ρ) :
    ∃ w ∈ C.B, ‖w‖ ≤ 1 ∧ ‖z - w‖ ≤ ρ ∧ ∀ j, C.co w j 0 = C.co z j 0 := by
  have hb : ∀ j n, ‖(if n < 0 then (0 : S) else C.co z j n)‖ ≤ 1 := fun j n => by
    split_ifs
    exacts [by simp, (norm_laurentCoeff_le C.toLr z j n).trans hz]
  have hco : C.co (C.toLr.of fun j n => if n < 0 then 0 else C.co z j n) = fun j n => if n < 0 then 0 else C.co z j n :=
    laurentCoeff_of C.toLr ⟨1, hb⟩ fun j => tendsto_atBot_zero_of_neg_eq_zero _ fun n hn => if_pos hn
  refine ⟨_, mem_B_of_co_neg_eq_zero C fun j n hn => by rw [hco]; exact if_pos hn, (C.nr _ 1 zero_le_one).2 fun j n => by rw [hco]; exact hb j n,
    (C.nr _ ρ h0).2 fun j n => ?_, fun j => by rw [hco]; exact if_neg (lt_irrefl _)⟩
  rw [← laurentCoeff_sub_laurentCoeff, hco]
  show ‖C.co z j n - (if n < 0 then 0 else C.co z j n)‖ ≤ ρ
  split_ifs with h
  · rw [sub_zero]; exact hn j n h
  · rw [sub_self, norm_zero]; exact h0
theorem u_mem_and_v_mem_subring (T : Subring K) (lam x : K) (hlT : lam ∈ T) (hxT : x ∈ T) : LegendreBezoutCubicCoeff lam x ∈ T ∧ LegendreBezoutDerivCoeff lam x ∈ T := by
  simp only [LegendreBezoutCubicCoeff, LegendreBezoutDerivCoeff]
  exact ⟨T.add_mem (T.mul_mem (T.mul_mem (T.neg_mem (natCast_mem T 6)) (T.add_mem (T.sub_mem (T.pow_mem hlT 2) hlT) T.one_mem)) hxT)
      (T.add_mem (T.sub_mem (T.sub_mem (T.mul_mem (natCast_mem T 4) (T.pow_mem hlT 3)) (T.mul_mem (natCast_mem T 3) (T.pow_mem hlT 2)))
        (T.mul_mem (natCast_mem T 3) hlT)) (natCast_mem T 4)),
    T.add_mem (T.sub_mem (T.mul_mem (T.mul_mem (natCast_mem T 2) (T.add_mem (T.sub_mem (T.pow_mem hlT 2) hlT) T.one_mem)) (T.pow_mem hxT 2))
      (T.mul_mem (T.add_mem (T.sub_mem (T.sub_mem (T.mul_mem (natCast_mem T 2) (T.pow_mem hlT 3)) (T.pow_mem hlT 2)) hlT) (natCast_mem T 2)) hxT))
      (T.mul_mem hlT (T.pow_mem (T.sub_mem hlT T.one_mem) 2))⟩
end
section
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
structure PadicCoefficientData (C : PolarGapLaurentChart D ℂ_[l] K) (la : ℂ_[l]) (ρ : ℝ) (x y : K) (e : Fin (r + 1) → ℕ) where
  a : Fin (r + 1) → ℂ_[l]
  (α β β' p q s ω : K)
  a1 : ∀ j, ‖a j‖ ≤ 1
  coα : ∀ j n, C.co α j n = if n = 0 then a j else 0
  h0 : α * (α - 1) * (α - C.c la) = 0
  hβ : β = 3 * α ^ 2 - 2 * (1 + C.c la) * α + C.c la
  hββ : β * β' = 1
  βB : β ∈ C.B ∧ ‖β‖ ≤ 1 ∧ β' ∈ C.B ∧ ‖β'‖ ≤ 1
  dα : C.de α = 0 ∧ C.de β = 0
  pB : p ∈ C.B ∧ ‖p‖ ≤ 1 ∧ q ∈ C.B ∧ ‖q‖ ≤ 1
  hc : q ^ 2 = p * (p - 1) * (p - C.c la)
  hs : (p - α) * s = 1
  ωB : ω ∈ C.B
  hp : C.de p = 2 * q * ω
  hq : C.de q = (3 * p ^ 2 - 2 * (1 + C.c la) * p + C.c la) * ω
  dx : ‖α + β * s - x‖ ≤ ρ
  dy : ‖-(β * q * s ^ 2) - y‖ ≤ ρ
  c1 : ∀ j, 0 < e j → ‖C.co (p - α) j 0‖ ≤ ρ
  c0 : ∀ j, e j = 0 → ‖C.co x j 0 - a j‖ = 1 ∧ ‖(C.co x j 0 - a j) * C.co (p - α) j 0 - C.co β j 0‖ ≤ ρ
theorem nonempty_padicCoefficientData (C : PolarGapLaurentChart D ℂ_[l] K) (la : ℂ_[l]) (ρ : ℝ) (x y : K) (e : Fin (r + 1) → ℕ) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hla : ‖la‖ = 1) (hla1 : ‖la - 1‖ = 1) (h2 : ‖(2 : ℂ_[l])‖ = 1) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hc : y ^ 2 = x * (x - 1) * (x - C.c la))
    (hxl : ∀ j n, n < -(2 * e j : ℤ) → ‖C.co x j n‖ ≤ ρ) (hyl : ∀ j n, n < -(3 * e j : ℤ) → ‖C.co y j n‖ ≤ ρ)
    (hxe : ∀ j, 0 < e j → ‖C.co x j (-(2 * e j : ℤ))‖ = 1) : Nonempty (PadicCoefficientData C la ρ x y e) := by
  have hU : IsUltrametricDist K := C.um.1
  have hUS : IsUltrametricDist ℂ_[l] := C.ul.1
  have hK1 : ‖(1 : K)‖ ≤ 1 := C.um.2.2.1
  let Bl := ClosedUnitBallSubring₅ hU hK1
  let T : Subring K := C.B ⊓ Bl
  have hcT : ∀ s : ℂ_[l], ‖s‖ ≤ 1 → C.c s ∈ T := fun s hs =>
    ⟨mem_B_of_co_neg_eq_zero C fun j n hn => by rw [C.cs, if_neg (by omega)], (boundedLaurentRing_norm_const C.toLr s).le.trans hs⟩
  have o1 : ∀ _ : Fin (r + 1), ‖(1 : ℂ_[l])‖ ≤ 1 := fun _ => by simp
  obtain ⟨m, hm⟩ : ∃ m : K, m = ScaledDiscMonomial C.toLr (fun j => -(e j : ℤ)) fun _ => 1 := ⟨_, rfl⟩
  have hmm : ∀ z j n, C.co (m * z) j n = C.co z j (n - e j) := fun z j n => by
    rw [hm, coeff_scaledDiscMonomial_mul C.toLr _ _ o1]; simp [sub_eq_add_neg]
  have hmco : ∀ j n, C.co m j n = if n = (e j : ℤ) then 1 else 0 := fun j n => by
    rw [hm, coeff_scaledDiscMonomial C.toLr _ _ o1]; simp
  have hmT : m ∈ T := ⟨mem_B_of_co_neg_eq_zero C fun j n hn => by rw [hmco, if_neg (by omega)], (C.nr m 1 zero_le_one).2 fun j n => by
    rw [hmco]; split_ifs <;> simp⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin (r + 1) → ℂ_[l], a = fun j => if e j = 0 ∧ ‖C.co x j 0‖ < 1 then 1 else 0 := ⟨_, rfl⟩
  have ha01 : ∀ j, a j = 0 ∨ a j = 1 := fun j => by
    rw [ha]; by_cases h : e j = 0 ∧ ‖C.co x j 0‖ < 1 <;> simp [h]
  have ha1 : ∀ j, ‖a j‖ ≤ 1 := fun j => by rcases ha01 j with h | h <;> simp [h]
  obtain ⟨α, hα⟩ : ∃ α : K, α = ScaledDiscMonomial C.toLr (fun _ => 0) a := ⟨_, rfl⟩
  have hαco : ∀ j n, C.co α j n = if n = 0 then a j else 0 := fun j n => by
    rw [hα, coeff_scaledDiscMonomial C.toLr _ _ ha1]; simp
  have hαm : ∀ z j n, C.co (α * z) j n = a j * C.co z j n := fun z j n => by
    rw [hα, coeff_scaledDiscMonomial_mul C.toLr _ _ ha1]; simp
  have hαα : α * α = α := laurentCoeff_injective C.toLr (funext fun j => funext fun n => by
    rw [hαm, hαco]; rcases ha01 j with h | h <;> simp [h])
  have hαT : α ∈ T := ⟨mem_B_of_co_neg_eq_zero C fun j n hn => by rw [hαco, if_neg (by omega)], (C.nr α 1 zero_le_one).2 fun j n => by
    rw [hαco]; split_ifs
    exacts [ha1 j, by simp]⟩
  have hdα : C.de α = 0 := laurentCoeff_injective C.toLr (funext fun j => funext fun n => by
    rw [laurentCoeff_derivative_apply, hαco, map_zero]; by_cases h : n + 1 = 0 <;> simp [h])
  have hl0 : la ≠ 0 := fun h => by rw [h, norm_zero] at hla; exact zero_ne_one hla
  have hl1 : 1 - la ≠ 0 := fun h => by rw [norm_sub_rev, h, norm_zero] at hla1; exact zero_ne_one hla1
  have h2ne : (2 : ℂ_[l]) ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
  obtain ⟨lam, hlam⟩ : ∃ lam : K, lam = C.c la := ⟨_, rfl⟩
  obtain ⟨i0, hi0⟩ : ∃ z : K, z = C.c la⁻¹ := ⟨_, rfl⟩
  obtain ⟨i1, hi1⟩ : ∃ z : K, z = C.c (1 - la)⁻¹ := ⟨_, rfl⟩
  obtain ⟨i2, hi2⟩ : ∃ z : K, z = C.c 2⁻¹ := ⟨_, rfl⟩
  have e0 : lam * i0 = 1 := by rw [hlam, hi0, ← map_mul, mul_inv_cancel₀ hl0, map_one]
  have e1 : (1 - lam) * i1 = 1 := by rw [hlam, hi1, ← map_one C.c, ← map_sub, ← map_mul, mul_inv_cancel₀ hl1]
  have e2 : 2 * i2 = 1 := by rw [hi2, show (2 : K) = C.c 2 by rw [map_ofNat], ← map_mul, mul_inv_cancel₀ h2ne, map_one]
  have hlamT : lam ∈ T := hlam ▸ hcT la hla.le
  have hi0T : i0 ∈ T := hi0 ▸ hcT _ (by rw [norm_inv, hla, inv_one])
  have hi1T : i1 ∈ T := hi1 ▸ hcT _ (by rw [norm_inv, norm_sub_rev, hla1, inv_one])
  have hi2T : i2 ∈ T := hi2 ▸ hcT _ (by rw [norm_inv, h2, inv_one])
  obtain ⟨iD, hiD⟩ : ∃ z : K, z = i0 ^ 2 * i1 ^ 2 := ⟨_, rfl⟩
  have eD : lam ^ 2 * (lam - 1) ^ 2 * iD = 1 := by
    rw [hiD]; linear_combination ((lam * i0 + 1) * ((1 - lam) * i1) ^ 2) * e0 + ((1 - lam) * i1 + 1) * e1
  have hiDT : iD ∈ T := hiD ▸ T.mul_mem (T.pow_mem hi0T 2) (T.pow_mem hi1T 2)
  obtain ⟨β, hβ⟩ : ∃ β : K, β = 3 * α ^ 2 - 2 * (1 + lam) * α + lam := ⟨_, rfl⟩
  obtain ⟨β', hβ'⟩ : ∃ z : K, z = (1 - α) * i0 + α * i1 := ⟨_, rfl⟩
  have hββ : β * β' = 1 := by
    rw [hβ, hβ']
    linear_combination (3 * (i1 - i0) * (α + 1) + 3 * i0 - (2 + 2 * lam) * (i1 - i0)) * hαα + α * e1 - α * e0 + e0
  have hα0 : α * (α - 1) * (α - lam) = 0 := by linear_combination (α - lam) * hαα
  have hβT : β ∈ T := hβ ▸ T.add_mem (T.sub_mem (T.mul_mem (ofNat_mem T 3) (T.pow_mem hαT 2))
    (T.mul_mem (T.mul_mem (ofNat_mem T 2) (T.add_mem T.one_mem hlamT)) hαT)) hlamT
  have hβ'T : β' ∈ T := hβ' ▸ T.add_mem (T.mul_mem (T.sub_mem T.one_mem hαT) hi0T) (T.mul_mem hαT hi1T)
  have hLd : ∀ u v, derivativeAddHom C.toLr (u * v) = u * derivativeAddHom C.toLr v + v * derivativeAddHom C.toLr u := laurentDerivative_mul C.toLr
  have hdα' : derivativeAddHom C.toLr α = 0 := hdα
  have hdl : derivativeAddHom C.toLr lam = 0 := by rw [hlam]; exact laurent_deriv_const C la
  have hdβ : derivativeAddHom C.toLr β = 0 := by
    have : β = (α * α + α * α + α * α) - ((α + lam * α) + (α + lam * α)) + lam := by rw [hβ]; ring
    rw [this]; simp only [map_add, map_sub, hLd, hdα', hdl, mul_zero, add_zero, sub_zero]
  have hm2 : ∀ z j n, C.co (m ^ 2 * z) j n = C.co z j (n - e j - e j) := fun z j n => by rw [pow_two, mul_assoc, hmm, hmm]
  have hm3 : ∀ z j n, C.co (m ^ 3 * z) j n = C.co z j (n - e j - e j - e j) := fun z j n => by
    rw [pow_succ, pow_two, mul_assoc, mul_assoc, hmm, hmm, hmm]
  have hxαB : x - α ∈ Bl := Bl.sub_mem hx hαT.2
  have hZ1 : m ^ 2 * (x - α) ∈ Bl := Bl.mul_mem (Bl.pow_mem hmT.2 2) hxαB
  have hY1 : m ^ 3 * y ∈ Bl := Bl.mul_mem (Bl.pow_mem hmT.2 3) hy
  have hZco : ∀ j n, C.co (m ^ 2 * (x - α)) j n = C.co x j (n - e j - e j) - if n - e j - e j = 0 then a j else 0 := fun j n => by
    rw [hm2, ← laurentCoeff_sub_laurentCoeff, hαco]
  obtain ⟨U, hUB, hU1, nsZ, hU0⟩ := exists_mem_B_close_of_small_polar_part C (m ^ 2 * (x - α)) ρ h0 hZ1 fun j n hn => by
    rw [hZco, if_neg (by omega), sub_zero]; exact hxl j _ (by omega)
  obtain ⟨Yh, hYB, hYh1, nsY, -⟩ := exists_mem_B_close_of_small_polar_part C (m ^ 3 * y) ρ h0 hY1 fun j n hn => by
    rw [hm3]; exact hyl j _ (by omega)
  have hQ0 : ∀ j, ‖C.co U j 0‖ = 1 ∧ (e j = 0 → C.co U j 0 = C.co x j 0 - a j) := fun j => by
    have hq : C.co U j 0 = C.co x j (0 - e j - e j) - if (0 : ℤ) - e j - e j = 0 then a j else 0 := by rw [hU0, hZco]
    rcases Nat.eq_zero_or_pos (e j) with h | h
    · have hq' : C.co U j 0 = C.co x j 0 - a j := by rw [hq, h]; simp
      refine ⟨?_, fun _ => hq'⟩
      rw [hq']
      by_cases hs : ‖C.co x j 0‖ < 1
      · have : a j = 1 := by rw [ha]; simp [h, hs]
        rw [this, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_one]; exact hs.ne), norm_neg, norm_one,
          max_eq_right hs.le]
      · have : a j = 0 := by rw [ha]; simp [hs]
        rw [this, sub_zero]; exact le_antisymm ((norm_laurentCoeff_le C.toLr x j 0).trans hx) (not_lt.1 hs)
    · refine ⟨?_, fun h' => absurd h' h.ne'⟩
      rw [hq, if_neg (by omega), sub_zero, show (0 : ℤ) - e j - e j = -(2 * (e j : ℤ)) by ring]
      exact hxe j h
  have hQne : ∀ j, C.co U j 0 ≠ 0 := fun j h => by have := (hQ0 j).1; rw [h, norm_zero] at this; exact zero_ne_one this
  obtain ⟨V, hUV, hV1, -, hVn⟩ := exists_inverse_series_without_polar_part C.toLr ⊤ (C.co U) (fun j n hn => co_neg_eq_zero_of_mem_B C hUB j hn) (fun j n => (norm_laurentCoeff_le C.toLr U j n).trans hU1)
    (fun _ _ => Subring.mem_top _) fun j => ⟨(C.co U j 0)⁻¹, Subring.mem_top _, mul_inv_cancel₀ (hQne j), by rw [norm_inv, (hQ0 j).1, inv_one]⟩
  rw [of_eq_of_laurentCoeff_eq C.toLr rfl] at hUV
  have hVT : V ∈ T := ⟨mem_B_of_co_neg_eq_zero C hVn, hV1⟩
  have nsV : ‖(m ^ 2 * (x - α) - U) * V‖ ≤ ρ := norm_mul_le_of_le_of_le_one nsZ hV1
  obtain ⟨g, hg, ng⟩ := exists_oneUnit_inverse_norm_sub_one_le C.toCe (u := 1 + (m ^ 2 * (x - α) - U) * V) (by
    show ‖1 + (m ^ 2 * (x - α) - U) * V - 1‖ < 1
    rw [add_sub_cancel_left]; exact nsV.trans_lt h1)
  rw [add_sub_cancel_left] at ng
  have ng' : ‖g - 1‖ ≤ ρ := ng.trans nsV
  have hgB : g ∈ Bl := norm_le_one_of_norm_sub_one_le_one₂ C.toCe (ng'.trans h1.le)
  obtain ⟨t, ht⟩ : ∃ t : K, t = m ^ 2 * (V * g) := ⟨_, rfl⟩
  have hxt : (x - α) * t = 1 := by rw [ht]; linear_combination g * hUV + hg
  have htB : t ∈ Bl := ht ▸ Bl.mul_mem (Bl.pow_mem hmT.2 2) (Bl.mul_mem hV1 hgB)
  have hc0 := legendre_translate_two_torsion lam α β t x y hα0 hβ hxt (by rw [hlam]; exact hc)
  obtain ⟨ph, hph⟩ : ∃ z : K, z = α + β * (m ^ 2 * V) := ⟨_, rfl⟩
  obtain ⟨qh, hqh⟩ : ∃ z : K, z = -(β * (m * Yh * V ^ 2)) := ⟨_, rfl⟩
  have hphT : ph ∈ T := hph ▸ T.add_mem hαT (T.mul_mem hβT (T.mul_mem (T.pow_mem hmT 2) hVT))
  have hqhT : qh ∈ T := hqh ▸ T.neg_mem (T.mul_mem hβT (T.mul_mem (T.mul_mem hmT ⟨hYB, hYh1⟩) (T.pow_mem hVT 2)))
  have np0 : ‖α + β * t‖ ≤ 1 := Bl.add_mem hαT.2 (Bl.mul_mem hβT.2 htB)
  have nq0 : ‖-(β * y * t ^ 2)‖ ≤ 1 := Bl.neg_mem (Bl.mul_mem (Bl.mul_mem hβT.2 hy) (Bl.pow_mem htB 2))
  have dph : ‖ph - (α + β * t)‖ ≤ ρ := by
    have : ph - (α + β * t) = -(β * m ^ 2 * V) * (g - 1) := by rw [hph, ht]; ring
    rw [this]; exact norm_mul_le_of_le_one_of_le (Bl.neg_mem (Bl.mul_mem (Bl.mul_mem hβT.2 (Bl.pow_mem hmT.2 2)) hV1)) ng'
  have dqh : ‖qh - -(β * y * t ^ 2)‖ ≤ ρ := by
    have : qh - -(β * y * t ^ 2) = (β * m * V ^ 2) * (m ^ 3 * y * ((g - 1) * (g + 1)) + (m ^ 3 * y - Yh)) := by rw [hqh, ht]; ring
    rw [this]
    exact norm_mul_le_of_le_one_of_le (Bl.mul_mem (Bl.mul_mem hβT.2 hmT.2) (Bl.pow_mem hV1 2)) (ultrametric_norm_add_le_of_le₂ hU (norm_mul_le_of_le_one_of_le hY1 (norm_mul_le_of_le_of_le_one ng' (Bl.add_mem hgB Bl.one_mem))) nsY)
  have hF := norm_legendre_equation_le_of_close hU hK1 lam (α + β * t) (-(β * y * t ^ 2)) ph qh ρ hlamT.2 np0 nq0 hphT.2 hqhT.2 dph dqh hc0
  obtain ⟨p, hpB, q, hqB, hdp, hdq, hpq⟩ := exists_legendre_solution_near_newton ⟨hU, C.um.2.1, hK1⟩ C.B C.um.2.2.2 lam iD i2 ph qh ρ hlamT.2 hiDT.2 hi2T.2 eD e2
    hlamT.1 hiDT.1 hi2T.1 hphT.1 hqhT.1 hphT.2 hqhT.2 h0 h1 hF
  have np : ‖p‖ ≤ 1 := by
    have : p = ph + (p - ph) := by ring
    rw [this]; exact ultrametric_norm_add_le_of_le₂ hU hphT.2 (hdp.trans h1.le)
  have nq : ‖q‖ ≤ 1 := by
    have : q = qh + (q - qh) := by ring
    rw [this]; exact ultrametric_norm_add_le_of_le₂ hU hqhT.2 (hdq.trans h1.le)
  have nδ : ‖p - (α + β * t)‖ ≤ ρ := by
    have : p - (α + β * t) = (p - ph) + (ph - (α + β * t)) := by ring
    rw [this]; exact ultrametric_norm_add_le_of_le₂ hU hdp dph
  have nδq : ‖q - -(β * y * t ^ 2)‖ ≤ ρ := by
    have : q - -(β * y * t ^ 2) = (q - qh) + (qh - -(β * y * t ^ 2)) := by ring
    rw [this]; exact ultrametric_norm_add_le_of_le₂ hU hdq dqh
  have hs0B : β' * (x - α) ∈ Bl := Bl.mul_mem hβ'T.2 hxαB
  have nw : ‖β' * (x - α) * (p - (α + β * t))‖ ≤ ρ := norm_mul_le_of_le_one_of_le hs0B nδ
  obtain ⟨g2, hg2, ng2⟩ := exists_oneUnit_inverse_norm_sub_one_le C.toCe (u := 1 + β' * (x - α) * (p - (α + β * t))) (by
    show ‖1 + β' * (x - α) * (p - (α + β * t)) - 1‖ < 1
    rw [add_sub_cancel_left]; exact nw.trans_lt h1)
  rw [add_sub_cancel_left] at ng2
  have ng2' : ‖g2 - 1‖ ≤ ρ := ng2.trans nw
  have hg2B : g2 ∈ Bl := norm_le_one_of_norm_sub_one_le_one₂ C.toCe (ng2'.trans h1.le)
  obtain ⟨s, hs⟩ : ∃ z : K, z = β' * (x - α) * g2 := ⟨_, rfl⟩
  have hps : (p - α) * s = 1 := by
    rw [hs]; linear_combination (g2 * t * (x - α)) * hββ + g2 * hxt + hg2
  have dx : ‖α + β * s - x‖ ≤ ρ := by
    have : α + β * s - x = (x - α) * (g2 - 1) := by rw [hs]; linear_combination ((x - α) * g2) * hββ
    rw [this]; exact norm_mul_le_of_le_one_of_le hxαB ng2'
  have dy : ‖-(β * q * s ^ 2) - y‖ ≤ ρ := by
    have : -(β * q * s ^ 2) - y = -(β * (β' * (x - α)) ^ 2) * (q * ((g2 - 1) * (g2 + 1)) + (q - -(β * y * t ^ 2))) := by
      rw [hs]
      linear_combination (y * (β * β' * ((x - α) * t) + 1) * ((x - α) * t)) * hββ + (y * (β * β' * ((x - α) * t) + 1)) * hxt
    rw [this]
    exact norm_mul_le_of_le_one_of_le (Bl.neg_mem (Bl.mul_mem hβT.2 (Bl.pow_mem hs0B 2))) (ultrametric_norm_add_le_of_le₂ hU (norm_mul_le_of_le_one_of_le nq (norm_mul_le_of_le_of_le_one ng2' (Bl.add_mem hg2B Bl.one_mem))) nδq)
  obtain ⟨hp', hq'⟩ := legendre_regular_form_at_point (derivativeAddHom C.toLr) hLd lam iD i2 p q (LegendreBezoutCubicCoeff lam p) (LegendreBezoutDerivCoeff lam p) hdl eD e2 hpq (legendre_bezout_identity lam p)
  obtain ⟨huB, hvB⟩ := u_mem_and_v_mem_subring C.B lam p hlamT.1 hpB
  have hωB : iD * (LegendreBezoutCubicCoeff lam p * q * i2 * derivativeAddHom C.toLr p + LegendreBezoutDerivCoeff lam p * derivativeAddHom C.toLr q) ∈ C.B :=
    C.B.mul_mem hiDT.1 (C.B.add_mem (C.B.mul_mem (C.B.mul_mem (C.B.mul_mem huB hqB) hi2T.1) (deriv_mem_B C p hpB)) (C.B.mul_mem hvB (deriv_mem_B C q hqB)))
  have hk : ∀ j, C.co U j 0 * C.co (ph - α) j 0 = C.co β j (0 - e j - e j) := fun j => by
    have : U * (ph - α) = m ^ 2 * β := by rw [hph]; linear_combination (β * m ^ 2) * hUV
    rw [← co_zero_mul_of_polar_part_eq_zero C.toLr (((C.ft U).2.1).1 hUB) (((C.ft _).2.1).1 (C.B.sub_mem hphT.1 hαT.1)), this, hm2]
  have hsp : ∀ j, C.co (p - α) j 0 = C.co (ph - α) j 0 + C.co (p - ph) j 0 := fun j => by
    rw [← laurentCoeff_add₃]; congr 2; ring
  have nd0 : ∀ j, ‖C.co (p - ph) j 0‖ ≤ ρ := fun j => (norm_laurentCoeff_le C.toLr _ j 0).trans hdp
  subst hlam
  exact ⟨{
    a := a, α := α, β := β, β' := β', p := p, q := q, s := s, ω := _, a1 := ha1, coα := hαco, h0 := hα0, hβ := hβ, hββ := hββ,
    βB := ⟨hβT.1, hβT.2, hβ'T.1, hβ'T.2⟩, dα := ⟨hdα, hdβ⟩, pB := ⟨hpB, np, hqB, nq⟩, hc := hpq, hs := hps, ωB := hωB, hp := hp', hq := hq', dx := dx, dy := dy,
    c1 := fun j h => by
      have h3 := hk j
      rw [co_neg_eq_zero_of_mem_B C hβT.1 j (by omega)] at h3
      rw [hsp, (mul_eq_zero.1 h3).resolve_left (hQne j), zero_add]; exact nd0 j
    c0 := fun j h => by
      have h3 := hk j
      rw [h] at h3
      simp only [Nat.cast_zero, sub_zero] at h3
      rw [← (hQ0 j).2 h]
      refine ⟨(hQ0 j).1, ?_⟩
      rw [hsp, mul_add, h3, add_sub_cancel_left, norm_mul, (hQ0 j).1, one_mul]; exact nd0 j }⟩
end
end ProPGrothendieck.ProPGrothendieckLemmas
