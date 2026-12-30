import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NondeformingTorsionPoint
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.SupersingularDefs
section
open Polynomial WeierstrassCurve
noncomputable section
namespace TotallyRealModularity.P.V

def wt (n : ℕ) : ℕ := if Even n then n ^ 2 - 4 else n ^ 2 - 1

lemma wO (n k : ℕ) (h : n = 2 * k + 1) : wt n = 4 * k ^ 2 + 4 * k := by
  subst h
  rw [wt, if_neg (by simp)]
  have : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
  omega

lemma wE (n k : ℕ) (h : n = 2 * k + 2) : wt n = 4 * k ^ 2 + 8 * k := by
  subst h
  rw [wt, if_pos (by simp [Nat.even_add])]
  have : (2 * k + 2) ^ 2 = 4 * k ^ 2 + 8 * k + 4 := by ring
  omega

lemma pre_scale {R : Type} [CommRing R] (u b c d : R) (n : ℕ) :
    preNormEDS' (u ^ 12 * b) (u ^ 8 * c) (u ^ 12 * d) n = u ^ wt n * preNormEDS' b c d n := by
  induction n using normEDSRec with
  | zero => simp
  | one => simp [wt]
  | two => simp [wt]
  | three => rw [wO 3 1 rfl]; simp
  | four => rw [wE 4 1 rfl]; simp
  | even m h1 h2 h3 h4 h5 =>
    rw [preNormEDS'_even, preNormEDS'_even, h1, h2, h3, h4, h5]
    obtain ⟨k, rfl | rfl⟩ := m.even_or_odd'
    · rw [wO (2 * k + 1) k rfl, wE (2 * k + 2) k rfl, wO (2 * k + 3) (k + 1) (by ring),
        wE (2 * k + 4) (k + 1) (by ring), wO (2 * k + 5) (k + 2) (by ring), wE (2 * (2 * k + 3)) (2 * k + 2) (by ring)]
      ring
    · rw [wE (2 * k + 1 + 1) k rfl, wO (2 * k + 1 + 2) (k + 1) (by ring), wE (2 * k + 1 + 3) (k + 1) (by ring),
        wO (2 * k + 1 + 4) (k + 2) (by ring), wE (2 * k + 1 + 5) (k + 2) (by ring),
        wE (2 * (2 * k + 1 + 3)) (2 * k + 3) (by ring)]
      ring
  | odd m h1 h2 h3 h4 =>
    rw [preNormEDS'_odd, preNormEDS'_odd, h1, h2, h3, h4]
    obtain ⟨k, rfl | rfl⟩ := m.even_or_odd'
    · rw [if_pos (even_two_mul k), if_pos (even_two_mul k), if_pos (even_two_mul k), if_pos (even_two_mul k),
        wO (2 * k + 1) k rfl, wE (2 * k + 2) k rfl, wO (2 * k + 3) (k + 1) (by ring),
        wE (2 * k + 4) (k + 1) (by ring), wO (2 * (2 * k + 2) + 1) (2 * k + 2) (by ring)]
      ring
    · have e : ¬ Even (2 * k + 1) := by simp
      rw [if_neg e, if_neg e, if_neg e, if_neg e,
        wE (2 * k + 1 + 1) k rfl, wO (2 * k + 1 + 2) (k + 1) (by ring), wE (2 * k + 1 + 3) (k + 1) (by ring),
        wO (2 * k + 1 + 4) (k + 2) (by ring), wO (2 * (2 * k + 1 + 2) + 1) (2 * k + 3) (by ring)]
      ring

section sub
variable {R : Type} [CommRing R]

lemma sub_pre (W W' : WeierstrassCurve R) (g U : R[X]) (h2 : W.Ψ₂Sq.comp g = U ^ 6 * W'.Ψ₂Sq)
    (h3 : W.Ψ₃.comp g = U ^ 8 * W'.Ψ₃) (h4 : W.preΨ₄.comp g = U ^ 12 * W'.preΨ₄) (n : ℕ) :
    (W.preΨ' n).comp g = U ^ wt n * W'.preΨ' n := by
  have := map_preNormEDS' (compRingHom g) (W.Ψ₂Sq ^ 2) W.Ψ₃ W.preΨ₄ n
  simp only [map_pow, coe_compRingHom, h2, h3, h4] at this
  rw [show ((U ^ 6 * W'.Ψ₂Sq) ^ 2) = U ^ 12 * W'.Ψ₂Sq ^ 2 by ring, pre_scale] at this
  exact this

lemma sc_pre (u a b : R) (n : ℕ) : ((cv (u ^ 2 * a) (u ^ 4 * b)).preΨ' n).comp (C u ^ 2 * X) =
    C u ^ wt n * (cv a b).preΨ' n := by
  refine sub_pre _ _ _ _ ?_ ?_ ?_ n
  · simp [Ψ₂Sq, cv, b₂, b₄, b₆, map_ofNat]
    ring
  · simp [Ψ₃, cv, b₂, b₄, b₆, b₈, map_ofNat]
    ring
  · simp [preΨ₄, cv, b₂, b₄, b₆, b₈, map_ofNat]
    ring

lemma nodal_preDivisionPolynomial_comp (u : R) (n : ℕ) : ((cv (-2 * u ^ 2) (u ^ 4)).preΨ' n).comp (C u ^ 2 * (X + 1)) =
    C u ^ wt n * (cv 1 0).preΨ' n := by
  refine sub_pre _ _ _ _ ?_ ?_ ?_ n
  · simp [Ψ₂Sq, cv, b₂, b₄, b₆, map_ofNat]
    ring
  · simp [Ψ₃, cv, b₂, b₄, b₆, b₈, map_ofNat]
    ring
  · simp [preΨ₄, cv, b₂, b₄, b₆, b₈, map_ofNat]
    ring
end sub

section fld
variable {K : Type} [Field K]

lemma wt_l {l : ℕ} (ho : Odd l) : wt l = l * ((l - 1) / 2) * 2 + (l - 1) := by
  obtain ⟨q, rfl⟩ := ho
  rw [wO _ q rfl, show (2 * q + 1 - 1) / 2 = q by omega, show 2 * q + 1 - 1 = 2 * q by omega]
  ring

lemma hs_sc {l : ℕ} (ho : Odd l) {u : K} (hu : u ≠ 0) (a b : K) :
    hs l (cv (u ^ 2 * a) (u ^ 4 * b)) = u ^ (l - 1) * hs l (cv a b) := by
  have h : (((cv (u ^ 2 * a) (u ^ 4 * b)).preΨ' l).comp (C u ^ 2 * X)).coeff (l * ((l - 1) / 2)) =
      (C u ^ wt l * (cv a b).preΨ' l).coeff (l * ((l - 1) / 2)) := by rw [sc_pre]
  rw [← C_pow, comp_C_mul_X_coeff, ← C_pow, coeff_C_mul, wt_l ho] at h
  refine mul_right_cancel₀ (pow_ne_zero (l * ((l - 1) / 2)) (pow_ne_zero 2 hu)) ?_
  rw [hs, hs, h]
  ring

lemma node (l : ℕ) [CharP K l] (hl : l.Prime) (h2 : l ≠ 2) {u : K} (hu : u ≠ 0) :
    hs l (cv (-2 * u ^ 2) (u ^ 4)) ≠ 0 := by
  have e := nodal_preDivisionPolynomial_comp u l
  rw [D.nodal l K hl h2] at e
  have hv : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  set k := l * ((l - 1) / 2)
  set q := (cv (-2 * u ^ 2) (u ^ 4)).preΨ' l with hq
  set g : K[X] := C (u ^ 2)⁻¹ * (X - C (u ^ 2)) with hg
  have fg : (C u ^ 2 * (X + 1)).comp g = X := by
    have : (C (u ^ 2)⁻¹ * C (u ^ 2) : K[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hv, C_1]
    simp only [mul_comp, add_comp, X_comp, one_comp, C_comp, ← C_pow]
    rw [hg]
    linear_combination (X - C (u ^ 2)) * this
  have hq' : q = C u ^ wt l * g ^ k := by
    have := congrArg (·.comp g) e
    simp only [comp_assoc, fg, comp_X, mul_comp, pow_comp, C_comp, X_comp] at this
    exact this
  have hm := (monic_X_sub_C (u ^ 2)).pow k
  have hd : ((X - C (u ^ 2)) ^ k).natDegree = k := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [hs, ← hq, hq', hg, mul_pow, ← C_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul]
  have h1 := hd ▸ hm.coeff_natDegree
  rw [h1, mul_one]
  exact mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ (inv_ne_zero hv))

lemma twoTorsionCurve_discriminant₂ (a b : K) : (cv a b).Δ = 16 * b ^ 2 * (a ^ 2 - 4 * b) := by
  simp [cv, Δ, b₂, b₄, b₆, b₈]
  ring

lemma ev_A (l : ℕ) (a : K) : (hs l (cv (X : K[X]) 1)).eval a = hs l (cv a 1) := by
  have := S.hs_map (evalRingHom a) l (X : K[X]) 1
  simp only [coe_evalRingHom, eval_X, eval_one] at this
  exact this

lemma ev_B (l : ℕ) (t : K) : (hs l (cv (1 : K[X]) (X ^ 4))).eval t = hs l (cv 1 (t ^ 4)) := by
  have := S.hs_map (evalRingHom t) l (1 : K[X]) (X ^ 4)
  simp only [coe_evalRingHom, eval_X, eval_one, eval_pow] at this
  exact this

theorem exists_supersingular_curve [IsAlgClosed K] (l : ℕ) [CharP K l] (hl : l.Prime) (h5 : 5 ≤ l) :
    ∃ a b : K, (cv a b).Δ ≠ 0 ∧ hs l (cv a b) = 0 := by
  have hl2 : l ≠ 2 := by omega
  have ho : Odd l := hl.odd_of_ne_two hl2
  have h2K : (2 : K) ≠ 0 := fun h => hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1
    ((CharP.cast_eq_zero_iff K l 2).1 (by exact_mod_cast h)))
  obtain ⟨G, ev⟩ : ∃ G : K[X], ∀ a, G.eval a = hs l (cv a 1) := ⟨_, ev_A l⟩
  by_cases hG : G.degree = 0
  · exfalso
    have hc := eq_C_of_degree_eq_zero hG
    generalize G.coeff 0 = c at hc
    obtain ⟨H, ev'⟩ : ∃ H : K[X], ∀ t, H.eval t = hs l (cv 1 (t ^ 4)) := ⟨_, ev_B l⟩
    have hv : ∀ t : K, t ≠ 0 → H.eval t = c * t ^ (l - 1) := fun t ht => by
      have h := hs_sc ho (inv_ne_zero ht) 1 (t ^ 4)
      rw [show t⁻¹ ^ 4 * t ^ 4 = 1 by field_simp, ← ev, hc, eval_C, ← ev'] at h
      have := pow_ne_zero (l - 1) ht
      rw [h, inv_pow]
      field_simp
    have hz : X * (H - C c * X ^ (l - 1)) = 0 := funext fun t => by
      by_cases ht : t = 0
      · simp [ht]
      · simp [hv t ht]
    have hH := sub_eq_zero.1 ((mul_eq_zero.1 hz).resolve_left X_ne_zero)
    have := ev' 0
    rw [hH] at this
    simp [show l - 1 ≠ 0 by omega] at this
    exact D.two'.2 l K hl hl2 this.symm
  · obtain ⟨A, hA⟩ := IsAlgClosed.exists_root G hG
    refine ⟨A, 1, fun h => ?_, by rw [← ev]; exact hA⟩
    have h16 : (16 : K) ≠ 0 := by
      rw [show (16 : K) = 2 ^ 4 by norm_num]; exact pow_ne_zero 4 h2K
    rw [twoTorsionCurve_discriminant₂] at h
    have hA2 : A ^ 2 = 4 := by
      have := (mul_eq_zero.1 h).resolve_left (by simpa using h16)
      linear_combination this
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-A / 2) two_pos
    have u0 : u ≠ 0 := fun e => by
      have hz : A = 0 := by
        rw [e] at hu
        have : -A / 2 = 0 := by simpa using hu.symm
        simpa [h2K] using this
      rw [hz] at hA2
      exact h16 (by linear_combination (-4 : K) * hA2)
    have := node l hl hl2 u0
    rw [show -2 * u ^ 2 = A by rw [hu]; field_simp, show u ^ 4 = 1 by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu]; field_simp; linear_combination hA2, ← ev] at this
    exact this hA
end fld
end TotallyRealModularity.P.V

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing
open EllipticTateModule (IsValuationRingOf IsIntegralUnitDiscriminant)
open scoped Classical
namespace TotallyRealModularity.P.V

structure SupersingularResidueData {K : Type} [Field K] (l : ℕ) (a b m : K) : Prop where
  Δ : (cv a b).Δ ≠ 0
  h : hs l (cv a b) = 0
  m0 : m ≠ 0
  nu : m ^ (l ^ 2 - 1) * ((cv a b).preΨ' l).eval 0 + 1 = 0

lemma SupersingularResidueData.map {K L : Type} [Field K] [Field L] {l : ℕ} {a b m : K} (h : SupersingularResidueData l a b m) (f : K →+* L) :
    SupersingularResidueData l (f a) (f b) (f m) := by
  have i := fun z => map_ne_zero (f := f) (a := z)
  refine ⟨?_, ?_, (i _).2 h.m0, ?_⟩
  · have := (i _).2 h.Δ
    rwa [S.Δ_map] at this
  · rw [← S.hs_map, h.h, map_zero]
  · have := congrArg f h.nu
    simpa only [map_add, map_mul, map_pow, map_one, map_zero, S.ev_map] using this

theorem sd_of {l : ℕ} {O : ValuationSubring Qb} (a b m : O)
    (h : SupersingularResidueData l (residue O a) (residue O b) (residue O m)) : SupersingularReductionData l O a b m := by
  have eh : hs l (cv (a : Qb) b) = (hs l (cv a b) : O) := (S.hs_map O.subtype l a b).symm
  have ee : ((cv (a : Qb) b).preΨ' l).eval 0 = (((cv a b).preΨ' l).eval 0 : O) := by
    have := S.ev_map O.subtype l a b 0
    rw [map_zero] at this
    exact this.symm
  have eD : (cv (a : Qb) b).Δ = ((cv a b).Δ : O) := (S.Δ_map O.subtype a b).symm
  have en : (m : Qb) ^ (l ^ 2 - 1) * ((cv (a : Qb) b).preΨ' l).eval 0 + 1 =
      (m ^ (l ^ 2 - 1) * ((cv a b).preΨ' l).eval 0 + 1 : O) := by
    rw [ee]; simp
  have hle := fun w : O => O.valuation_le_one w
  refine ⟨⟨by simp [cv], hle a, by simp [cv], hle b, by simp [cv], ?_⟩, ?_, (T.unit_res O m).2 h.m0, ?_⟩
  · rw [eD, T.unit_res, S.Δ_map]; exact h.Δ
  · rw [eh, ← S.residue_eq_zero_iff_valuation_lt_one₆, S.hs_map]; exact h.h
  · rw [en, ← S.residue_eq_zero_iff_valuation_lt_one₆]
    simp only [map_add, map_mul, map_pow, map_one]
    rw [S.ev_map, map_zero]
    exact h.nu

theorem supersingularData_holds : SsD := by
  intro l hl h5
  by_cases hE : ∃ O : ValuationSubring Qb, O.valuation l < 1
  swap
  · exact ⟨cyc 1, fd_cyc one_pos, T.unram_cyc' one_pos (Nat.coprime_one_right l),
      fun P O _ hP hc => absurd ⟨O, by simpa using (hc l).2.1 hP⟩ hE⟩
  obtain ⟨O₀, hv₀⟩ := hE
  have := D.resAlgClosed O₀
  have := T.charP_res O₀ hl hv₀
  obtain ⟨a, b, hΔ, hh⟩ := exists_supersingular_curve (K := ResidueField O₀) l hl h5
  have b0 : b ≠ 0 := fun c => hΔ (by rw [twoTorsionCurve_discriminant₂, c]; simp)
  obtain ⟨e, he⟩ := D.eval_zero_preDivisionPolynomial_odd _ a b l (hl.odd_of_ne_two (by omega))
  have hψ : ((cv a b).preΨ' l).eval 0 ≠ 0 := by
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (pow_ne_zero _ b0)
  have hp : l ^ 2 - 1 ≠ 0 := by
    have : 1 < l ^ 2 := Nat.one_lt_pow two_ne_zero hl.one_lt
    omega
  obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq (-(((cv a b).preΨ' l).eval 0)⁻¹) (n := l ^ 2 - 1) (by omega)
  have D₀ : SupersingularResidueData l a b m := ⟨hΔ, hh, fun c => by
    rw [c, zero_pow hp] at hm
    exact inv_ne_zero hψ (neg_eq_zero.1 hm.symm), by rw [hm]; field_simp; ring⟩
  obtain ⟨f, f0, hq⟩ := T.pow_res O₀ hl hv₀ {a, b, m}
  obtain ⟨n, hn⟩ : ∃ n, l ^ f = n + 1 := ⟨l ^ f - 1, (Nat.sub_add_cancel (Nat.pow_pos hl.pos)).symm⟩
  have n0 : 0 < n := by
    have := Nat.le_self_pow f0.ne' l
    have := hl.two_le
    omega
  have hc : Nat.Coprime l n := (Nat.Prime.coprime_iff_not_dvd hl).2 fun c =>
    hl.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right c).1 (hn ▸ dvd_pow_self l f0.ne')))
  refine ⟨cyc n, fd_cyc n0, T.unram_cyc' n0 hc, fun P O hP hlP hO => ?_⟩
  have vO : O.valuation l < 1 := by simpa using (hO l).2.1 hlP
  obtain ⟨φ⟩ := T.hom_res O₀ hl hv₀ vO
  have lf : ∀ z ∈ ({a, b, m} : Finset _), ∃ w : O, (w : Qb) ∈ cyc n ∧ residue O w = φ z := fun z hz =>
    T.lift_q n0 _ (by rw [← hn, ← map_pow, hq z hz])
  obtain ⟨a', ia, ra⟩ := lf a (by simp)
  obtain ⟨b', ib, rb⟩ := lf b (by simp)
  obtain ⟨m', im, rm⟩ := lf m (by simp)
  exact ⟨a', ia, b', ib, m', im, sd_of a' b' m' (by rw [ra, rb, rm]; exact D₀.map φ)⟩
end TotallyRealModularity.P.V
end
end
section
namespace TotallyRealModularity.P

theorem ssD : SsD := V.supersingularData_holds

end TotallyRealModularity.P
end
