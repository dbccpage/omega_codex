import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistedNonvanishing.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.EnlargingPlaces.EulerFactorExponential
import Gln.ArtinConjecture.GaloisFields.LFunctions.EnlargingPlaces.InducedPowerSums
import Gln.ArtinConjecture.GaloisFields.LFunctions.EnlargingPlaces.PolynomialFactors
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.goodEnlarge
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.Pair

variable {k : Fld} [NumberField k] [IsCMField k]

theorem member_unit (f : RamanujanSelberg.Form k) (hf : UnitaryTraceFormula.RegAlg f) (v : RamanujanSelberg.Pl k) (a : Multiset ℂ) (h : RamanujanSelberg.Sat v f.φ a) :
    ∀ z ∈ a, ‖z‖ = 1 := by
  obtain ⟨τ⟩ : Nonempty (k →+* ℂ) := inferInstance
  obtain ⟨l, hl, -, hm⟩ := hf τ
  refine (CyclicBaseChange.ramAlg k (Or.inr inferInstance) f ⟨τ, l, hl, fun x hx y hy => ?_⟩).2.2.2.1 v a h
  obtain ⟨m, rfl⟩ := hm x hx
  obtain ⟨m', rfl⟩ := hm y hy
  exact ⟨m - m', by simp⟩

theorem append_pairs {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ) (L : Multiset (ℂ × ℕ)) :
    ∃ (J' : ℕ) (α' : Fin J' → ℂ) (qq' : Fin J' → ℕ), J' = J + L.card ∧
      (∀ i, (∃ j, (α' i, qq' i) = (α j, qq j)) ∨ (α' i, qq' i) ∈ L) ∧
      ∀ g : ℂ → ℕ → ℂ, ∏ i, g (α' i) (qq' i) = (∏ i, g (α i) (qq i)) * (L.map fun p => g p.1 p.2).prod := by
  obtain ⟨l, rfl⟩ : ∃ l : List (ℂ × ℕ), L = (l : Multiset (ℂ × ℕ)) := ⟨L.toList, L.coe_toList.symm⟩
  refine ⟨J + l.length, Fin.append α (fun i : Fin l.length => (l.get i).1),
    Fin.append qq (fun i : Fin l.length => (l.get i).2), by simp, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left j => left; exact ⟨j, by simp⟩
    | right j => right; simp
  · intro g
    rw [Fin.prod_univ_add, Multiset.map_coe, Multiset.prod_coe]
    simp only [Fin.append_left, Fin.append_right]
    congr 1
    exact (Fin.prod_univ_fun_getElem l fun p => g p.1 p.2)

theorem q_cast (v : RamanujanSelberg.Pl k) : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) = ((RamanujanSelberg.q v : ℝ) : ℂ) := by simp [RamanujanSelberg.q]

theorem place_pow (v : RamanujanSelberg.Pl k) :
    ∃ p j : ℕ, p.Prime ∧ 1 ≤ j ∧ Ideal.absNorm v.asIdeal = p ^ j ∧ (p : 𝓞 k) ∈ v.asIdeal := by
  haveI := v.isMaximal
  obtain ⟨q, n, hn, hq, hqp, h⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  exact ⟨q, n, hqp, hn, h, hq⟩

theorem enlarge (Tw : Tower k) (β : RamanujanSelberg.Pl k → Multiset ℂ) (φd : ArtinGalois.Pair.Dat k) (D : ℕ)
    (hφ : ∀ v m, φd v m = ps (β v) m) (hD : ∀ v, (β v).card ≤ D) (hβ : ∀ v, ∀ z ∈ β v, ‖z‖ ^ 2 < RamanujanSelberg.q v)
    (Sig Sig' : Finset (RamanujanSelberg.Pl k)) (hs : Sig ⊆ Sig') (c : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) :
    ∃ c' : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants, c'.C₀ = c.C₀ ∧ c'.d = c.d ∧ ∀ e (t : Tw.Dat), (∀ w, (t w).card = Tw.N) →
      (∀ w, ∀ z ∈ t w, ‖z‖ = 1) → ArtinGalois.TwistedNonvanishingTowers₂.Good Tw Sig φd c e t → ArtinGalois.TwistedNonvanishingTowers₂.Good Tw Sig' φd c' e t := by
  set A := added Tw Sig Sig' with hA
  obtain ⟨r, hr0, hr⟩ := exists_exponent β hβ (A.image (·.1))
  refine ⟨{ c with
    CM := fun M => max (c.CM M) 0 * ∏ w ∈ A, (2 * RamanujanSelberg.q w.1 ^ M) ^ (Tw.N * D)
    J₀ := c.J₀ + A.card * (Tw.N * D)
    ϑB := min c.ϑB r }, rfl, rfl, fun e t hcard hunit hgood => ?_⟩
  have hF : Fine Tw t β D := ⟨hcard, hunit, hD, hβ⟩
  obtain ⟨G, hGd, hGL, hG1, Q, μ, J, α, qq, hμ, hQ, hJ, hqq, hϑ, hα, θ, hθ⟩ := hgood
  refine ⟨fun u => G u * ∏ w ∈ A, fac t β w u, hGd.mul (Differentiable.fun_finsetProd fun w _ => fac_diff w),
    fun u hu => ?_, fun M hM u hu => ?_, ?_⟩
  · simp only [hGL u hu, hA, twistedPartialEulerProduct_enlarge hF hφ hs hu]
  · have hX : 0 ≤ Tw.X e :=
      pow_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (q_pos w).le _) _
    have hB : 0 ≤ (Tw.X e * (1 + ‖u‖) ^ Tw.N) ^ (c.C₀ * M) := by positivity
    have h1 : ‖G u‖ ≤ max (c.CM M) 0 * (Tw.X e * (1 + ‖u‖) ^ Tw.N) ^ (c.C₀ * M) :=
      (hG1 M hM u hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    have h2 : ‖∏ w ∈ A, fac t β w u‖ ≤ ∏ w ∈ A, (2 * RamanujanSelberg.q w.1 ^ M) ^ (Tw.N * D) := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun w _ => norm_nonneg _) fun w _ => fac_bound hF w M hu
    rw [norm_mul]
    refine (mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (le_max_right _ _) hB)).trans_eq ?_
    ring
  set L : Multiset (ℂ × ℕ) := A.val.bind fun w => (al t β w).map fun a => (a, Ideal.absNorm w.1.asIdeal) with hL
  obtain ⟨J', α', qq', hJ', hmem, hprod⟩ := append_pairs α qq L
  have hLc : L.card ≤ A.card * (Tw.N * D) := by
    rw [hL, Multiset.card_bind]
    refine (Multiset.sum_le_card_nsmul _ (Tw.N * D) fun x hx => ?_).trans (by simp)
    obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hx
    simpa using card_al_le hF w
  have hLmem : ∀ p ∈ L, ∃ w ∈ A, p.2 = Ideal.absNorm w.1.asIdeal ∧ p.1 ∈ al t β w := by
    intro p hp
    obtain ⟨w, hw, hp⟩ := Multiset.mem_bind.1 hp
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    exact ⟨w, hw, rfl, ha⟩
  have hnorm : ∀ w ∈ A, ∀ a ∈ al t β w, ‖a‖ ≤ RamanujanSelberg.q w.1 ^ (-r) := fun w hw =>
    norm_le_q_rpow_neg_of_mem_al hF w (hr w.1 (Finset.mem_image_of_mem _ hw))
  refine ⟨Q, μ, J', α', qq', hμ, hQ, by show _ ≤ c.J₀ + _; omega, fun i => ?_, lt_min hϑ hr0, fun i => ?_,
    θ, fun y => ?_⟩
  · rcases hmem i with ⟨j, hj⟩ | hi
    · obtain ⟨p, n, hp, hn, hpn, w, hw, hpw⟩ := hqq j
      rw [Prod.mk.injEq] at hj
      exact ⟨p, n, hp, hn, hj.2.trans hpn, w, hw.imp id (fun h => hs h), hpw⟩
    · obtain ⟨w, hw, h2, -⟩ := hLmem _ hi
      obtain ⟨p, n, hp, hn, hpn, hpw⟩ := place_pow w.1
      refine ⟨p, n, hp, hn, h2.trans hpn, w.1, Or.inr ?_, hpw⟩
      rw [hA, added, Finset.mem_subtype, Finset.mem_sdiff] at hw
      exact hw.1
  · show ‖α' i‖ ≤ (qq' i : ℝ) ^ (-min c.ϑB r)
    rcases hmem i with ⟨j, hj⟩ | hi
    · obtain ⟨p, n, hp, hn, hpn, -⟩ := hqq j
      rw [Prod.mk.injEq] at hj
      rw [hj.1, hj.2]
      refine (hα j).trans (Real.rpow_le_rpow_of_exponent_le ?_ (neg_le_neg (min_le_left _ _)))
      rw [hpn]
      exact_mod_cast Nat.one_le_pow _ _ hp.pos
    · obtain ⟨w, hw, h2, h1⟩ := hLmem _ hi
      simp only at h1 h2
      rw [h2]
      exact (hnorm w hw _ h1).trans (Real.rpow_le_rpow_of_exponent_le (by linarith [two_le_q w.1]) (neg_le_neg (min_le_right _ _)))
  · have hne : ∏ w ∈ A, fac t β w (y * Complex.I) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun w hw => ?_
      rw [fac, Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
      rintro ⟨a, ha, h0⟩
      have h1 := congrArg (‖·‖) (sub_eq_zero.1 h0)
      simp only [norm_one, norm_mul, norm_q_cpow] at h1
      have h2 := hnorm w hw a ha
      have h3 : RamanujanSelberg.q w.1 ^ (-r) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith [two_le_q w.1]) (neg_neg_of_pos hr0)
      simp at h1
      linarith
    have hnew : (L.map fun p => (1 - p.1 * (p.2 : ℂ) ^ (-(y * Complex.I)))⁻¹).prod =
        (∏ w ∈ A, fac t β w (y * Complex.I))⁻¹ := by
      rw [hL, Multiset.map_bind, Multiset.prod_bind, ← Finset.prod_inv_distrib, Finset.prod]
      refine congrArg _ (Multiset.map_congr rfl fun w _ => ?_)
      rw [fac, ← Multiset.prod_map_inv, Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
      simp [RamanujanSelberg.q]
    have h := hθ y
    rw [hprod (fun a q => (1 - a * (q : ℂ) ^ (-(y * Complex.I)))⁻¹), hnew]
    convert h using 3
    field_simp

end ArtinGaloisProofs.goodEnlarge

open DworkFamily.St ArtinGalois.FieldTowers ArtinGaloisProofs.goodEnlarge in
theorem ArtinGalois.PAN.goodEnlargeN_holds : ArtinGalois.PAN.GoodEnlargeN := by
  unfold ArtinGalois.PAN.GoodEnlargeN ArtinGalois.TwistedNonvanishingTowers₂.GoodEnlarge'
  intro _ _ k k' L K _ _ _ _ hS T Tw Sig Sig' c _ hs _
  letI := ArtinGalois.alg (hS.le1.trans hS.le2)
  obtain ⟨c', h1, h2, h3⟩ := enlarge Tw.toTower (inducedInverseRoots k T.B) T.φd (T.B.n * Module.finrank k K)
    (fun v m => ind_eq T.B v m) (card_bet_le T.B) (norm_sq_lt_of_mem_bet T.B) Sig Sig' hs c
  refine ⟨c', h1, h2, fun e t ht hg => ?_⟩
  obtain ⟨f, hP, -, hsat, -⟩ := ht
  exact h3 e t (fun w => ((hsat w).1).trans hP.1) (fun w => member_unit f hP.2.2.2.1 _ _ (hsat w)) hg
