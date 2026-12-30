import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.PowerSumData
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.SphericalConvergence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusEigenvalueBound.Families
set_option autoImplicit false
open NumberField Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.i0
open DworkFamily.St ArtinGalois.EulerProductComparison ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

theorem absNorm_place_pos (w : RamanujanSelberg.Pl k) : 0 < Ideal.absNorm w.asIdeal := by
  have := ArtinGaloisProofs.PlaceNormCount.two_le_absNorm w
  omega

theorem one_lt_absNorm_place (w : RamanujanSelberg.Pl k) : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by
  have := ArtinGaloisProofs.PlaceNormCount.two_le_absNorm w
  exact_mod_cast (by omega : 1 < Ideal.absNorm w.asIdeal)

theorem bad_root (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (f : RamanujanSelberg.Form k) (hN : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f) (w : RamanujanSelberg.Pl k)
    (h : ¬ ∃ a, RamanujanSelberg.Sat w f.φ a) : ∀ z ∈ roots f w, ‖z‖ ≤ Real.sqrt (Ideal.absNorm w.asIdeal : ℝ) := by
  intro z hz
  have hsph : ArtinGalois.Aut.Sph f.φ := hN.1
  have hle : ‖z‖ ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ (1 / 2 - 1 / ((f.n : ℝ) ^ 2 + 1)) := by
    unfold ArtinGalois.PW.roots at hz
    rw [dif_neg h] at hz
    split_ifs at hz with h2
    · obtain ⟨hΦ, ⟨a, ε, r, hL, hP⟩, -⟩ := h2.choose_spec.choose_spec
      obtain ⟨φ, hφ⟩ := ArtinGaloisProofs.msd.fam hT hL f hsph
      obtain ⟨hh, hI⟩ := (hT.compF a ε r hL k f hsph).2.2 φ hφ
      exact ArtinGaloisProofs.msd.root_bound hh _ (φ.fin w) ((hI w _).1 hP) _ ((hT.ms a ε r hL k f φ hsph hφ).1 w) _ hΦ _ z hz
    · simp at hz
  rw [Real.sqrt_eq_rpow]
  refine hle.trans (Real.rpow_le_rpow_of_exponent_le (one_lt_absNorm_place w).le ?_)
  have : (0 : ℝ) < 1 / ((f.n : ℝ) ^ 2 + 1) := by positivity
  linarith

theorem good_roots (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) (h : ∃ a, RamanujanSelberg.Sat w f.φ a) :
    roots f w = ArtinGalois.Pair.sat f.φ w := by
  unfold ArtinGalois.PW.roots ArtinGalois.Pair.sat
  rw [dif_pos h, dif_pos h]

def B (f : RamanujanSelberg.Form k) (σ : ℝ) (x : RamanujanSelberg.Pl k × ℕ+) : ℝ :=
  ‖dl f x.1 x.2‖ ^ 2 * (((Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) : ℕ) : ℝ)) ^ (-σ)

theorem B_nonneg (f : RamanujanSelberg.Form k) (σ : ℝ) (x : RamanujanSelberg.Pl k × ℕ+) : 0 ≤ B f σ x :=
  mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem norm_tm_le_half_add (f g : RamanujanSelberg.Form k) (z : ℂ) (x : RamanujanSelberg.Pl k × ℕ+) :
    ‖ArtinGalois.EulerProductComparison.tm f g z x‖ ≤ (B f z.re x + B g z.re x) / 2 := by
  have hpos : 0 < Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) := pow_pos (absNorm_place_pos x.1) _
  unfold ArtinGalois.EulerProductComparison.tm B
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_natCast_cpow_of_pos hpos, Complex.neg_re]
  have ht : 0 ≤ (((Ideal.absNorm x.1.asIdeal ^ (x.2 : ℕ) : ℕ) : ℝ)) ^ (-z.re) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  nlinarith [mul_nonneg ht (sq_nonneg (‖dl f x.1 x.2‖ - ‖dl g x.1 x.2‖))]

theorem absNorm_pow_rpow_neg (w : RamanujanSelberg.Pl k) (m : ℕ) (σ : ℝ) :
    (((Ideal.absNorm w.asIdeal ^ m : ℕ) : ℝ)) ^ (-σ) = ((Ideal.absNorm w.asIdeal : ℝ) ^ (-σ)) ^ m := by
  have h0 : (0 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := Nat.cast_nonneg _
  push_cast
  rw [← Real.rpow_natCast ((Ideal.absNorm w.asIdeal : ℝ) ^ (-σ)), ← Real.rpow_mul h0,
    ← Real.rpow_natCast (Ideal.absNorm w.asIdeal : ℝ), ← Real.rpow_mul h0, mul_comm]

theorem B_good (f : RamanujanSelberg.Form k) (σ : ℝ) (x : RamanujanSelberg.Pl k × ℕ+) (h : ∃ a, RamanujanSelberg.Sat x.1 f.φ a) :
    B f σ x = ‖ArtinGalois.Pair.term (ArtinGalois.Pair.cuspFormDatum f) (ArtinGalois.Pair.cuspFormDatum f) (σ : ℂ) (x.1, (x.2 : ℕ) - 1)‖ := by
  obtain ⟨v, m⟩ := x
  have hm : (m : ℕ) - 1 + 1 = m := Nat.sub_add_cancel m.pos
  have hc : (((m : ℕ) - 1 : ℕ) : ℂ) + 1 = ((m : ℕ) : ℂ) := by rw [← Nat.cast_add_one, hm]
  have hN : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by exact_mod_cast absNorm_place_pos v
  have hm0 : (0 : ℝ) < ((m : ℕ) : ℝ) := by exact_mod_cast m.pos
  have hq : (0 : ℝ) < RamanujanSelberg.q v := ArtinGaloisProofs.i0.q_pos v
  simp only [B, dl, ArtinGalois.Pair.term, ArtinGalois.Pair.cuspFormDatum, ArtinGalois.Pair.ps, hm, hc]
  rw [good_roots f v h]
  rw [norm_div, norm_div, norm_mul, norm_star, norm_mul, Complex.norm_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (by positivity), absNorm_pow_rpow_neg]
  have hre : (((m : ℕ) : ℂ) * (1 + (σ : ℂ))).re = ((m : ℕ) : ℝ) * (1 + σ) := by simp
  rw [hre]
  have hqe : RamanujanSelberg.q v = (Ideal.absNorm v.asIdeal : ℝ) := rfl
  rw [hqe, mul_add, mul_one, Real.rpow_add hN, Real.rpow_natCast,
    ← Real.rpow_natCast ((Ideal.absNorm v.asIdeal : ℝ) ^ (-σ)), ← Real.rpow_mul hN.le]
  have h3 : (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ * ((m : ℕ) : ℝ)) =
      ((Ideal.absNorm v.asIdeal : ℝ) ^ (((m : ℕ) : ℝ) * σ))⁻¹ := by
    rw [← Real.rpow_neg hN.le]; ring_nf
  rw [h3]
  have h4 : 0 < (Ideal.absNorm v.asIdeal : ℝ) ^ (((m : ℕ) : ℝ) * σ) := Real.rpow_pos_of_pos hN _
  field_simp

theorem B_bad (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (f : RamanujanSelberg.Form k) (hN : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f) (σ : ℝ) (w : RamanujanSelberg.Pl k)
    (h : ¬ ∃ a, RamanujanSelberg.Sat w f.φ a) (m : ℕ+) :
    B f σ (w, m) ≤ (Multiset.card (roots f w) : ℝ) ^ 2 * ((Ideal.absNorm w.asIdeal : ℝ) ^ (-σ)) ^ (m : ℕ) := by
  have hN0 : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := by exact_mod_cast absNorm_place_pos w
  set R := Real.sqrt (Ideal.absNorm w.asIdeal : ℝ) ^ (m : ℕ) with hR
  have hR0 : 0 < R := pow_pos (Real.sqrt_pos.2 hN0) _
  have hP : ‖((roots f w).map (· ^ (m : ℕ))).sum‖ ≤ (Multiset.card (roots f w) : ℝ) * R := by
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _ R ?_).trans ?_
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
      simp only [Function.comp_apply, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (bad_root hT f hN w h z hz) _
    · simp [nsmul_eq_mul]
  have hS : R ≤ Real.sqrt (((m : ℕ) : ℝ) * (Ideal.absNorm w.asIdeal : ℝ) ^ (m : ℕ)) := by
    have h2 : R ^ 2 = (Ideal.absNorm w.asIdeal : ℝ) ^ (m : ℕ) := by
      rw [hR, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hN0.le]
    rw [← Real.sqrt_sq hR0.le, h2]
    refine Real.sqrt_le_sqrt (le_mul_of_one_le_left (by positivity) ?_)
    exact_mod_cast m.pos
  have hd : ‖dl f w m‖ ≤ (Multiset.card (roots f w) : ℝ) := by
    unfold dl
    rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_of_le_mul₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      (hP.trans (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)))
  unfold B
  rw [absNorm_pow_rpow_neg]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2) (pow_nonneg (Real.rpow_nonneg hN0.le _) _)

theorem summable_B_of_pos (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (f : RamanujanSelberg.Form k) (hN : ArtinGalois.AutomorphicAnalyticInputs.IsNormalizedForm f) (σ : ℝ) (hσ : 0 < σ) :
    Summable (B f σ) := by
  have hS : {w : RamanujanSelberg.Pl k | ¬ ∃ a, RamanujanSelberg.Sat w f.φ a}.Finite := Filter.eventually_cofinite.1 hN.1
  have inj : Function.Injective fun x : RamanujanSelberg.Pl k × ℕ+ => ((x.1, (x.2 : ℕ) - 1) : RamanujanSelberg.Pl k × ℕ) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : (b : ℕ) = d := by have := b.pos; have := d.pos; omega
    rw [PNat.coe_inj.1 this]
  have hG : Summable fun x : RamanujanSelberg.Pl k × ℕ+ =>
      ‖ArtinGalois.Pair.term (ArtinGalois.Pair.cuspFormDatum f) (ArtinGalois.Pair.cuspFormDatum f) (σ : ℂ) (x.1, (x.2 : ℕ) - 1)‖ :=
    (ArtinGaloisProofs.i0.conv f hN.1 σ hσ).comp_injective inj
  have hBad : ∀ w ∈ hS.toFinset, Summable fun x : RamanujanSelberg.Pl k × ℕ+ => if x.1 = w then B f σ x else 0 := by
    intro w hw
    have hw' : ¬ ∃ a, RamanujanSelberg.Sat w f.φ a := by simpa using hw
    have hN1 : (1 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := one_lt_absNorm_place w
    have hr0 : 0 ≤ (Ideal.absNorm w.asIdeal : ℝ) ^ (-σ) := Real.rpow_nonneg (by linarith) _
    have hr1 : (Ideal.absNorm w.asIdeal : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)
    have hgeo : Summable fun m : ℕ+ =>
        (Multiset.card (roots f w) : ℝ) ^ 2 * ((Ideal.absNorm w.asIdeal : ℝ) ^ (-σ)) ^ (m : ℕ) :=
      ((summable_geometric_of_lt_one hr0 hr1).comp_injective PNat.coe_injective).mul_left _
    have hsm : Summable fun m : ℕ+ => B f σ (w, m) :=
      Summable.of_nonneg_of_le (fun m => B_nonneg f σ _) (B_bad hT f hN σ w hw') hgeo
    refine (Function.Injective.summable_iff (g := fun m : ℕ+ => (w, m))
      (f := fun x : RamanujanSelberg.Pl k × ℕ+ => if x.1 = w then B f σ x else 0) (fun a b h => (Prod.mk.inj h).2) ?_).1 ?_
    · rintro ⟨v, m⟩ hv
      by_cases hvw : v = w
      · subst hvw; exact absurd ⟨m, rfl⟩ hv
      · simp [hvw]
    · simpa [Function.comp_def] using hsm
  refine Summable.of_nonneg_of_le (B_nonneg f σ) (fun x => ?_) (hG.add (summable_sum hBad))
  by_cases hx : ∃ a, RamanujanSelberg.Sat x.1 f.φ a
  · have h0 : ∑ w ∈ hS.toFinset, (if x.1 = w then B f σ x else 0) = 0 :=
      Finset.sum_eq_zero fun w hw => if_neg fun e => by
        subst e
        exact absurd hx (by simpa using hw)
    rw [h0, add_zero, B_good f σ x hx]
  · have hmem : x.1 ∈ hS.toFinset := by simpa using hx
    rw [Finset.sum_eq_single_of_mem x.1 hmem (fun w _ hw => if_neg (Ne.symm hw)), if_pos rfl]
    linarith [norm_nonneg (ArtinGalois.Pair.term (ArtinGalois.Pair.cuspFormDatum f) (ArtinGalois.Pair.cuspFormDatum f) (σ : ℂ) (x.1, (x.2 : ℕ) - 1))]

end ArtinGaloisProofs.i0
