import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.MatchingCharacters

noncomputable section

namespace PadicSections
namespace G
namespace KummerClassPolynomials

open Polynomial ConstantSubfieldAlgClosed KummerClassLinearFactors

section
variable {p : ℕ} [hp : Fact p.Prime] [CharP (HE.Cl (RatFunc (ZMod p))) p]
  {K : Type} [Field K] {j : HE.RatFuncZModClosure p → HE.Cl K} {x : HE.RatFuncZModGaloisGroup p} {g : HE.GK K}

local notation "k1" => HE.kSet (K := RatFunc (ZMod p)) p
local notation "k2" => HE.kSet (K := K) p
local notation "S1" => kSub (F := RatFunc (ZMod p)) p

theorem good_poly {y : HE.Cl K} (hy : y ∉ k2) (hgy : g y = y) (hjB : Set.BijOn j k1 k2)
    (hjm : ∀ a ∈ k1, ∀ b ∈ k1, j (a * b) = j a * j b) (hj0 : j 0 = 0) (hj1 : j 1 = 1)
    (hx0 : ∀ c ∈ k1, x c = c) (hg0 : ∀ c ∈ k2, g c = c)
    (hK : ∀ c ∈ k1, ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ (w : HE.Cl (RatFunc (ZMod p))) (w' : HE.Cl K),
        w ^ n = HE.ratFuncVariableInClosure (F := ZMod p) - c → w' ^ n = y - j c → j (x w / w) = g w' / w')
    (J : S1 →+* HE.Cl K) (hJ : ∀ a : S1, J a = j a) :
    ∀ (d : ℕ) (f : S1[X]), f.natDegree = d → f ≠ 0 →
      Good j x g ((f.map (kSub (F := RatFunc (ZMod p)) p).subtype).eval (HE.cX p)) ((f.map J).eval y) := by
  intro d
  induction d with
  | zero =>
    intro f hd hf
    rw [eq_C_of_natDegree_eq_zero hd]
    simp only [Polynomial.map_C, eval_C]
    have h0 : f.coeff 0 ≠ 0 := by
      intro h; apply hf; rw [eq_C_of_natDegree_eq_zero hd, h, C_0]
    rw [hJ]
    exact good_const hjB hj0 hj1 hx0 hg0 (f.coeff 0).2 (fun h => h0 (Subtype.ext h))
  | succ d ih =>
    intro f hd hf
    have hdeg : f.degree ≠ 0 := by
      rw [degree_eq_natDegree hf, hd]; exact_mod_cast Nat.succ_ne_zero d
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f hdeg
    have hsplit : (X - C r) * (f /ₘ (X - C r)) = f := mul_divByMonic_eq_iff_isRoot.mpr hr
    set q := f /ₘ (X - C r) with hq
    have hq0 : q ≠ 0 := by
      intro h; apply hf; rw [← hsplit, h, mul_zero]
    have hqd : q.natDegree = d := by
      rw [hq, natDegree_divByMonic _ (monic_X_sub_C r), hd, natDegree_X_sub_C]; omega
    rw [← hsplit]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, eval_mul,
      eval_sub, eval_X, eval_C]
    rw [hJ]
    exact good_mul hjm (good_lin hy hgy hjB hx0 hg0 hK r.2) (ih q hqd hq0)

end

section
variable {p : ℕ} [hp : Fact p.Prime] [CharP (HE.Cl (RatFunc (ZMod p))) p]
  {K : Type} [Field K] {j : HE.RatFuncZModClosure p → HE.Cl K}

theorem map_matching_aux {L : Type} [CommRing L] (φ : kSub (F := RatFunc (ZMod p)) p →+* L)
    (a : ℕ → kSub (F := RatFunc (ZMod p)) p) (s : Finset ℕ) :
    (∑ n ∈ s, monomial n (a n)).map φ = ∑ n ∈ s, monomial n (φ (a n)) := by
  rw [← coe_mapRingHom, map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [coe_mapRingHom, Polynomial.map_monomial]

theorem mk_poly (J : kSub (F := RatFunc (ZMod p)) p →+* HE.Cl K)
    (hJ : ∀ a : kSub (F := RatFunc (ZMod p)) p, J a = j a)
    {R : Type} [CommRing R] (ψ : R → HE.RatFuncZModClosure p) (P : R[X]) (hP0 : P ≠ 0)
    (hP : ∀ n, P.coeff n ≠ 0 → ψ (P.coeff n) ≠ 0 ∧ ψ (P.coeff n) ∈ HE.kSet (K := RatFunc (ZMod p)) p) :
    ∃ f : (kSub (F := RatFunc (ZMod p)) p)[X], f ≠ 0 ∧
      f.map (kSub (F := RatFunc (ZMod p)) p).subtype = ∑ n ∈ P.support, monomial n (ψ (P.coeff n)) ∧
      f.map J = ∑ n ∈ P.support, monomial n (j (ψ (P.coeff n))) := by
  classical
  let a : ℕ → kSub (F := RatFunc (ZMod p)) p := fun n =>
    if h : P.coeff n ≠ 0 then ⟨ψ (P.coeff n), (hP n h).2⟩ else 0
  have ha : ∀ n ∈ P.support, (a n : HE.RatFuncZModClosure p) = ψ (P.coeff n) := by
    intro n hn
    have h : P.coeff n ≠ 0 := mem_support_iff.1 hn
    simp only [a, dif_pos h]
  refine ⟨∑ n ∈ P.support, monomial n (a n), ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, P.coeff n ≠ 0 := by
      by_contra h
      push Not at h
      exact hP0 (Polynomial.ext (fun n => by rw [h n, coeff_zero]))
    intro hf
    have h1 := congrArg (fun f => f.coeff n) hf
    simp only [finsetSum_coeff, coeff_monomial, coeff_zero] at h1
    rw [Finset.sum_eq_single n (fun b _ hb => if_neg hb) (fun h => absurd (mem_support_iff.2 hn) h),
      if_pos rfl] at h1
    have h2 := congrArg Subtype.val h1
    rw [ha n (mem_support_iff.2 hn)] at h2
    exact (hP n hn).1 h2
  · rw [map_matching_aux]
    exact Finset.sum_congr rfl (fun n hn => by rw [Subfield.subtype_apply, ha n hn])
  · rw [map_matching_aux]
    exact Finset.sum_congr rfl (fun n hn => by rw [hJ, ha n hn])

end

end KummerClassPolynomials

open Polynomial ConstantSubfieldAlgClosed KummerClassLinearFactors KummerClassPolynomials in
theorem kummer_classes_of_linear_factors : PadicSections.G.KummerClassesOfLinearFactors := by
  intro p _ K _ _ j y x g hjB hjR hy hgy hg0 hx0 hK R _ ψ P Q hP0 hQ0 hP hQ N hN hpN v v' hv hv'
  have : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))).injective p
  have hp : p.Prime := Fact.out
  have hz : (0 : HE.RatFuncZModClosure p) ∈ HE.kSet (K := RatFunc (ZMod p)) p := ⟨1, le_rfl, by simp [hp.ne_zero]⟩
  have ho : (1 : HE.RatFuncZModClosure p) ∈ HE.kSet (K := RatFunc (ZMod p)) p := ⟨1, le_rfl, by simp⟩
  have hj0 : j 0 = 0 := PointwiseConstantAutomorphism.zero_of_add j (hjR 0 hz 0 hz).1
  have hj1 : j 1 = 1 := by
    have h := (hjR 1 ho 1 ho).2
    rw [mul_one] at h
    have hne : j 1 ≠ 0 := by
      intro h0
      exact one_ne_zero (hjB.injOn ho hz (h0.trans hj0.symm))
    have h' : j 1 * (j 1 - 1) = 0 := by rw [mul_sub, ← h, mul_one, sub_self]
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd h'' hne
    · exact sub_eq_zero.1 h''
  have hjm : ∀ a ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ b ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      j (a * b) = j a * j b := fun a ha b hb => (hjR a ha b hb).2
  let J : kSub (F := RatFunc (ZMod p)) p →+* HE.Cl K :=
    { toFun := fun a => j a
      map_one' := hj1
      map_mul' := fun a b => (hjR a a.2 b b.2).2
      map_zero' := hj0
      map_add' := fun a b => (hjR a a.2 b b.2).1 }
  have hJ : ∀ a : kSub (F := RatFunc (ZMod p)) p, J a = j a := fun _ => rfl
  have hji : ∀ a ∈ HE.kSet (K := RatFunc (ZMod p)) p, a ≠ 0 → j a⁻¹ = (j a)⁻¹ := by
    intro a ha ha0
    have hai : a⁻¹ ∈ HE.kSet (K := RatFunc (ZMod p)) p :=
      (mem_kSub p).1 ((kSub (F := RatFunc (ZMod p)) p).inv_mem ((mem_kSub p).2 ha))
    have h := (hjR a ha a⁻¹ hai).2
    rw [mul_inv_cancel₀ ha0, hj1] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  obtain ⟨fP, hfP0, hfP1, hfP2⟩ := mk_poly J hJ ψ P hP0 hP
  obtain ⟨fQ, hfQ0, hfQ1, hfQ2⟩ := mk_poly J hJ ψ Q hQ0 hQ
  have gP := good_poly hy hgy hjB hjm hj0 hj1 hx0 hg0 hK J hJ _ fP rfl hfP0
  have gQ := good_poly hy hgy hjB hjm hj0 hj1 hx0 hg0 hK J hJ _ fQ rfl hfQ0
  rw [hfP1, hfP2] at gP
  rw [hfQ1, hfQ2] at gQ
  have gR := good_mul hjm gP (good_inv hji gQ)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at gR
  exact gR.2.2.2.2 N hN hpN v v' hv hv'

end G
end PadicSections
