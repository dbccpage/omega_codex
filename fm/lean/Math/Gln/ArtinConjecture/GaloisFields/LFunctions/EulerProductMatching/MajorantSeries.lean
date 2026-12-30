import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductMatching.PowerSums
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.entMatch
open ArtinGalois.Pair

section glob
variable {F : DworkFamily.St.Fld} [NumberField F] [IsCMField F] {K : Type} [Field K] [NumberField K] [Algebra F K]

def eulerProductPowerSumDatum (Tw : ArtinGalois.FieldTowers.Tower F) (Sig : Finset (RamanujanSelberg.Pl F)) (t : Tw.Dat) : Dat F := fun w M =>
  if h : w ∉ Tw.S then (if w ∈ Sig then 0 else star (ps (t ⟨w, h⟩) M)) else 0

theorem lSeries_eq_exp_tsum (Tw : ArtinGalois.FieldTowers.Tower F) (Sig : Finset (RamanujanSelberg.Pl F)) (bB : Dat K) (t : Tw.Dat) (u : ℂ)
    (hs : Summable (term bB (res K (eulerProductPowerSumDatum Tw Sig t)) (u - 1 / 2))) :
    ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct Tw Sig (ind F bB) t u = Complex.exp (∑' x, term bB (res K (eulerProductPowerSumDatum Tw Sig t)) (u - 1 / 2) x) := by
  unfold ArtinGalois.TwistedNonvanishingTowers₂.TwistedPartialEulerProduct
  congr 1
  set z := u - 1 / 2 with hz
  have e1 : ∀ p : {w : RamanujanSelberg.Pl F // w ∉ Tw.S} × ℕ, (if p.1.1 ∈ Sig then 0 else
      ps (t p.1) (p.2 + 1) * ind F bB p.1.1 (p.2 + 1) /
        ((p.2 + 1 : ℂ) * ((RamanujanSelberg.q p.1.1 : ℝ) : ℂ) ^ ((p.2 + 1 : ℂ) * (1 / 2 + u)))) =
      term (ind F bB) (eulerProductPowerSumDatum Tw Sig t) z (p.1.1, p.2) := by
    rintro ⟨⟨w, hw⟩, m⟩
    simp only [term, eulerProductPowerSumDatum, dif_pos hw]
    have h2 : (1 : ℂ) + z = 1 / 2 + u := by rw [hz]; ring
    rw [h2]
    split_ifs with h
    · simp
    · rw [star_star, mul_comm (ps _ _)]
  rw [tsum_congr e1]
  have hinj : Function.Injective (fun p : {w : RamanujanSelberg.Pl F // w ∉ Tw.S} × ℕ => ((p.1.1, p.2) : RamanujanSelberg.Pl F × ℕ)) := by
    rintro ⟨⟨a, ha⟩, m⟩ ⟨⟨b, hb⟩, m'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hsupp : Function.support (term (ind F bB) (eulerProductPowerSumDatum Tw Sig t) z) ⊆
      Set.range (fun p : {w : RamanujanSelberg.Pl F // w ∉ Tw.S} × ℕ => ((p.1.1, p.2) : RamanujanSelberg.Pl F × ℕ)) := by
    rintro ⟨w, m⟩ h
    by_cases hw : w ∉ Tw.S
    · exact ⟨(⟨w, hw⟩, m), rfl⟩
    · exfalso; apply h
      simp only [term, eulerProductPowerSumDatum, dif_neg hw, star_zero, mul_zero, zero_div]
  rw [hinj.tsum_eq (f := term (ind F bB) (eulerProductPowerSumDatum Tw Sig t) z) hsupp]
  rw [tsum_congr (ArtinGaloisProofs.e_adj.term_ind bB (eulerProductPowerSumDatum Tw Sig t) z)]
  exact ArtinGaloisProofs.e_adj.tsum_fib hs

end glob

theorem hasProd_split {β : Type} (f L : β → ℂ) (P : Finset β) {a : ℂ} (hL : HasSum L a)
    (hfL : ∀ b ∉ P, f b = Complex.exp (L b)) (hL0 : ∀ b ∈ P, L b = 0) :
    HasProd f (Complex.exp a * ∏ b ∈ P, f b) := by
  have h1 : HasProd (Complex.exp ∘ L) (Complex.exp a) := hL.cexp
  have h2 : HasProd (fun b => if b ∈ P then f b else 1) (∏ b ∈ P, f b) := by
    have : HasProd (fun b => if b ∈ P then f b else 1) (∏ b ∈ P, if b ∈ P then f b else 1) :=
      hasProd_prod_of_ne_finset_one (fun b hb => by simp [hb])
    rwa [Finset.prod_congr rfl fun b hb => if_pos hb] at this
  convert h1.mul h2 using 1
  funext b
  by_cases hb : b ∈ P
  · simp [hb, hL0 b hb]
  · simp [hb, hfL b hb]

theorem summable_q_rpow_neg_mul_succ {K : Type} [Field K] [NumberField K] {σ : ℝ} (hσ : 1 < σ) :
    Summable fun x : RamanujanSelberg.Pl K × ℕ => RamanujanSelberg.q x.1 ^ (-(σ * ((x.2 : ℝ) + 1))) := by
  have hq2 : ∀ v : RamanujanSelberg.Pl K, (2 : ℝ) ≤ RamanujanSelberg.q v := fun v => by
    show ((2 : ℕ) : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ)
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hr : ∀ v : RamanujanSelberg.Pl K, RamanujanSelberg.q v ^ (-σ) ≤ 1 / 2 := fun v => by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [hq2 v]) (by linarith : -σ ≤ -1)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) (hq2 v)
  have hpos : ∀ v : RamanujanSelberg.Pl K, 0 ≤ RamanujanSelberg.q v ^ (-σ) := fun v => Real.rpow_nonneg (by linarith [hq2 v]) _
  have he : ∀ (v : RamanujanSelberg.Pl K) (m : ℕ), RamanujanSelberg.q v ^ (-(σ * ((m : ℝ) + 1))) = (RamanujanSelberg.q v ^ (-σ)) ^ (m + 1) := fun v m => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hq2 v])]
    push_cast; ring_nf
  refine (summable_prod_of_nonneg (fun x => Real.rpow_nonneg (by linarith [hq2 x.1]) _)).2 ⟨fun v => ?_, ?_⟩
  · simp only [he]
    exact (summable_geometric_of_lt_one (hpos v) (by linarith [hr v])).comp_injective (add_left_injective 1)
  · refine Summable.of_nonneg_of_le (fun v => tsum_nonneg fun m => Real.rpow_nonneg (by linarith [hq2 v]) _)
      (fun v => ?_) ((ArtinGaloisProofs.a12_ht.q_summable (F := K) hσ).mul_left 2)
    simp only [he, pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (hpos v) (by linarith [hr v])]
    have h1 : (1 - RamanujanSelberg.q v ^ (-σ))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [hr v]) (by norm_num)]; linarith [hr v]
    nlinarith [hpos v]

end ArtinGaloisProofs.entMatch
