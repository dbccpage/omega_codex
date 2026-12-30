import Gln.ArtinConjecture.GaloisFields.LFunctions.SpacedPointMeans.CoefficientMajorant
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.TrivialBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PairingTailMeanProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.HankelTransformContinuation

variable {B : Base}

def cl (W : TowerWithFamilies B) (o : Option B.Form) (p : B.P) : ℝ := ‖off W.S (dt B o) p‖ ^ 2

theorem base_pow_le {x L C ε₁ : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hε1 : ε₁ ≤ 1)
    (hx : 1 ≤ x) (hxT : x ≤ 3 * Real.exp L ^ 2) {ex : ℝ} (h0 : 0 ≤ ex) (h : ex ≤ 2 * C / L + ε₁) :
    x ^ ex ≤ Real.exp (8 * C + 2) * Real.exp L ^ (2 * ε₁) := by
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  calc x ^ ex ≤ (Real.exp (2 + 2 * L)) ^ ex := by
        refine Real.rpow_le_rpow (by linarith) (hxT.trans ?_) h0
        rw [Real.exp_add, ← Real.exp_nat_mul]
        exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = Real.exp ((2 + 2 * L) * ex) := by rw [← Real.exp_mul]
    _ ≤ Real.exp (8 * C + 2 + L * (2 * ε₁)) := by
        refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left h (by linarith)).trans ?_)
        have e : (2 + 2 * L) * (2 * C / L + ε₁) = 4 * C / L + 4 * C + 2 * ε₁ + L * (2 * ε₁) := by field_simp; ring
        have : 4 * C / L ≤ 4 * C := div_le_self (by positivity) hL
        linarith
    _ = _ := by rw [Real.exp_add, ← Real.exp_mul]

theorem exists_letter_majorant {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) :
    ∃ r₀ : ℕ, (r₀ : ℝ) ≤ c.C ∧ ∀ ε > (0 : ℝ), ∃ K : ℝ, 1 ≤ K ∧ ∀ i, 1 ≤ Real.log (W.T i) → 2 / c.ϑ ≤ Real.log (W.T i) →
      ∀ o : Option B.Form, (∀ π, o = some π → B.rank π ≤ c.R ∧ B.cond π ≤ W.T i) →
      ∃ (e : ℕ → ℝ) (G : ℂ → ℂ), IsMajorantPair (cl W o) e ∧ AnalyticOnNhd ℂ G {z | -c.ϑ ≤ z.re} ∧
        (∀ z : ℂ, 0 < z.re → exp (expo (cl W o) e z) = G z / z ^ (r₀ + 1)) ∧
        (∀ z : ℂ, -c.ϑ ≤ z.re → ‖G z‖ ≤ K * W.T i ^ (2 * (c.C + 1)) * (1 + ‖z‖) ^ (2 * c.C + 2)) ∧
        ∀ z : ℂ, ‖z‖ ≤ 2 / Real.log (W.T i) → ‖G z‖ ≤ K * W.T i ^ ε := by
  obtain ⟨b, r₀, Gm, Km, hr, hb, hb0, hb1, hGm, hKm, hz⟩ := hW.a4.maj
  refine ⟨r₀, hr, fun ε hε => ?_⟩
  obtain ⟨K₁, hK₁⟩ := hW.a4.b42 (min (ε / 2) 1) (by positivity)
  have hC : 1 ≤ c.C := hW.A1.2.2.1
  have hϑ : 0 < c.ϑ := by simp only [Consts.ϑ]; positivity
  have hϑ1 : c.ϑ ≤ 1 := by
    simp only [Consts.ϑ]
    exact (div_le_one (by positivity)).2 (by nlinarith)
  set P : ℝ := Real.exp (8 * c.C + 2) * 3 ^ (c.C + 1) with hP
  have hP1 : 1 ≤ P :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by linarith)) (Real.one_le_rpow (by norm_num) (by linarith))
  refine ⟨(|K₁| + |Km| + 1) * P, one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg K₁, abs_nonneg Km]) hP1, ?_⟩
  intro i hL hLϑ o ho
  have hT2 : 2 ≤ W.T i := hW.T1 i
  have hTexp : Real.exp (Real.log (W.T i)) = W.T i := Real.exp_log (by linarith)
  set L := Real.log (W.T i) with hLdef
  have hn2 : ∀ p : B.P, 2 ≤ nm p := fun p => (ArtinGaloisProofs.A6Mono.bar_facts hW.pl p).2.2.2
  have hn : ∀ (p : B.P) (z : ℂ), ‖(nm p : ℂ) ^ (-z)‖ = (nm p : ℝ) ^ (-z.re) := fun p z =>
    norm_npow _ (by have := hn2 p; omega) z
  have hK0 : ∀ z : ℂ, ‖z‖ ≤ 2 / L → -c.ϑ ≤ z.re ∧ max (-z.re) 0 ≤ 2 / L ∧ 1 + ‖z‖ ≤ 3 := by
    intro z hz'
    have h1 := Complex.abs_re_le_norm z
    have h2 : 2 / L ≤ c.ϑ := by
      rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hϑ] at hLϑ
      linarith
    have h3 : 2 / L ≤ 2 := div_le_self (by norm_num) hL
    exact ⟨by linarith [(abs_le.1 h1).1], max_le (by linarith [(abs_le.1 h1).1]) (by positivity), by linarith⟩
  have hTε : ∀ y : ℝ, 0 ≤ y → 1 ≤ W.T i ^ y := fun y hy => Real.one_le_rpow (by linarith) hy
  have hKK : |K₁| ≤ |K₁| + |Km| + 1 ∧ |Km| ≤ |K₁| + |Km| + 1 := ⟨by linarith [abs_nonneg Km], by linarith [abs_nonneg K₁]⟩
  rcases o with _ | π
  · have hc : ∀ p, cl W none p = ‖W.φ p‖ ^ 2 := fun p => rfl
    have hfin : ∀ m, {p : B.P | nm p = m}.Finite := fun m => (hW.pl.2.choose_spec m).1
    set F : ℕ → ℝ := fun m => ∑ p ∈ (hfin m).toFinset, ‖W.φ p‖ ^ 2 with hF
    have hFb : ∀ m, F m ≤ b m := fun m => (le_of_eq (finsum_mem_eq_finite_toFinset_sum _ (hfin m)).symm).trans (hb m)
    have hF0 : ∀ m, 0 ≤ F m := fun m => Finset.sum_nonneg fun p _ => sq_nonneg _
    have hcs : ∀ x : ℝ, 0 < x → Summable fun p => ‖W.φ p‖ ^ 2 * (nm p : ℝ) ^ (-x) := by
      intro x hx
      refine (ArtinGaloisProofs.A6Triv.summable_norm_sh_phi_sq hW (x / 2) (by positivity) hn2).congr fun p => ?_
      simp only [sh, norm_mul, hn, mul_pow, Complex.ofReal_re]
      rw [← Real.rpow_natCast ((nm p : ℝ) ^ (-(x / 2))) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 2
      push_cast
      ring
    have hbs : ∀ x : ℝ, 0 < x → Summable fun n : ℕ => b (n + 2) * ((n + 2 : ℕ) : ℝ) ^ (-x) := fun x hx =>
      (summable_nat_add_iff 2 (f := fun m : ℕ => b m * (m : ℝ) ^ (-x))).2 (by simpa using (hz (x : ℂ) (by simpa using hx)).1)
    refine ⟨fun n => b (n + 2) - F (n + 2), fun z => Gm z * z, ⟨fun p => sq_nonneg _, fun n => sub_nonneg.2 (hFb _),
      fun x hx => (hcs x hx).congr fun p => by rw [hc],
      fun x hx => (hbs x hx).of_nonneg_of_le (fun n => mul_nonneg (sub_nonneg.2 (hFb _)) (by positivity))
        fun n => mul_le_mul_of_nonneg_right (sub_le_self _ (hF0 _)) (by positivity)⟩, hGm.mul analyticOnNhd_id, ?_, ?_, ?_⟩
    · intro z hz0
      have hs : Summable fun p : B.P => (‖W.φ p‖ ^ 2 : ℝ) * (nm p : ℂ) ^ (-z) :=
        Summable.of_norm ((hcs _ hz0).congr fun p => by rw [norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)])
      set g : B.P → ℕ := fun p => nm p - 2 with hg
      have exists_place_above₆ : HasSum (fun n : ℕ => (F (n + 2) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z))
          (∑' p : B.P, ((‖W.φ p‖ ^ 2 : ℝ) : ℂ) * (nm p : ℂ) ^ (-z)) := by
        refine ((Equiv.sigmaFiberEquiv g).hasSum_iff.2 hs.hasSum).sigma fun n => ?_
        have : Fintype {p : B.P // g p = n} := ((hfin (n + 2)).subset fun p (hp : g p = n) => by
          have := hn2 p; simp [hg] at hp ⊢; omega).fintype
        have e : (F (n + 2) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z) =
            ∑ p : {p : B.P // g p = n}, ((‖W.φ p.1‖ ^ 2 : ℝ) : ℂ) * (nm p.1 : ℂ) ^ (-z) := by
          rw [← Finset.sum_subtype (hfin (n + 2)).toFinset (fun p => by
            have := hn2 p; simp [hg]; omega) (fun p => ((‖W.φ p‖ ^ 2 : ℝ) : ℂ) * (nm p : ℂ) ^ (-z)), hF, Complex.ofReal_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(hfin (n + 2)).mem_toFinset] at hp
          rw [show nm p = n + 2 from hp]
        rw [e]
        exact hasSum_fintype _
      have hbs' : Summable fun m : ℕ => (b m : ℂ) * (m : ℂ) ^ (-z) := by
        refine (summable_nat_add_iff 2).1 (Summable.of_norm ((hbs _ hz0).congr fun n => ?_))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ((hF0 _).trans (hFb _)), norm_npow _ (by omega)]
      have hb2 : HasSum (fun n : ℕ => (b (n + 2) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z)) (∑' m : ℕ, (b m : ℂ) * (m : ℂ) ^ (-z)) := by
        refine (hasSum_nat_add_iff (f := fun m : ℕ => (b m : ℂ) * (m : ℂ) ^ (-z)) 2).2 ?_
        simpa [Finset.sum_range_succ, hb0, hb1] using hbs'.hasSum
      have he : expo (cl W none) (fun n => b (n + 2) - F (n + 2)) z = ∑' m : ℕ, (b m : ℂ) * (m : ℂ) ^ (-z) := by
        have h := hb2.sub exists_place_above₆
        simp only [← sub_mul, ← Complex.ofReal_sub] at h
        simp only [expo, hc, h.tsum_eq]
        ring
      have hz' : z ≠ 0 := fun h => by simp [h] at hz0
      beta_reduce
      rw [he, (hz z hz0).2, pow_succ]
      field_simp
    · intro z hz'
      rw [norm_mul]
      have h1 : ‖z‖ ≤ (1 + ‖z‖) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith [norm_nonneg z]
      calc ‖Gm z‖ * ‖z‖ ≤ |Km| * (1 + ‖z‖) ^ (c.C + 1) := by
            rw [Real.rpow_add (by positivity), ← mul_assoc]
            refine mul_le_mul ((hKm z hz').trans ?_) h1 (norm_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ (|K₁| + |Km| + 1) * P * W.T i ^ (2 * (c.C + 1)) * (1 + ‖z‖) ^ (2 * c.C + 2) := by
            refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by linarith))
              (by positivity) (by positivity)
            exact hKK.2.trans ((le_mul_of_one_le_right (by positivity) hP1).trans (le_mul_of_one_le_right (by positivity) (hTε _ (by linarith))))
    · intro z hz'
      obtain ⟨h1, h2, h3⟩ := hK0 z hz'
      rw [norm_mul]
      calc ‖Gm z‖ * ‖z‖ ≤ |Km| * 3 ^ c.C * 3 := by
            refine mul_le_mul ((hKm z h1).trans (mul_le_mul (le_abs_self _)
              (Real.rpow_le_rpow (by positivity) h3 (by linarith)) (by positivity) (abs_nonneg _)))
              (by linarith [norm_nonneg z]) (norm_nonneg _) (by positivity)
        _ = |Km| * 3 ^ (c.C + 1) := by rw [Real.rpow_add_one (by norm_num)]; ring
        _ ≤ (|K₁| + |Km| + 1) * P * W.T i ^ ε := by
            refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (hTε _ hε.le))
            exact mul_le_mul hKK.2 (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by linarith))) (by positivity) (by positivity)
  · obtain ⟨hπ, hcond⟩ := ho π rfl
    have hc1 : 1 ≤ B.cond π := (hW.a4.rank π).2
    have hc : ∀ p, cl W (some π) p = ‖W.dat π p‖ ^ 2 := fun p => rfl
    have hcs : ∀ x : ℝ, 0 < x → Summable fun p => cl W (some π) p * (nm p : ℝ) ^ (-x) := by
      intro x hx
      refine (hW.a4.summ π hπ (x / 2) (by positivity)).congr fun p => ?_
      simp only [hc, sh, norm_mul, hn, mul_pow, Complex.ofReal_re]
      rw [← Real.rpow_natCast ((nm p : ℝ) ^ (-(x / 2))) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 2
      push_cast
      ring
    have hbase : ∀ z : ℂ, 1 ≤ B.cond π * B.cond π * (1 + ‖z‖) ∧ B.cond π * B.cond π * (1 + ‖z‖) ≤ W.T i ^ 2 * (1 + ‖z‖) := by
      intro z
      refine ⟨one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hc1 hc1) (by linarith [norm_nonneg z]), ?_⟩
      rw [sq]
      gcongr
    refine ⟨0, fun z => W.DD π π z * (z + 1) * z ^ r₀, ⟨fun p => sq_nonneg _, fun n => le_rfl, hcs,
      fun x hx => by simpa using summable_zero⟩,
      (((hW.a4.hol π π hπ hπ).mul (analyticOnNhd_id.add analyticOnNhd_const)).mul (analyticOnNhd_id.pow r₀)), ?_, ?_, ?_⟩
    · intro z hz0
      have e : expo (cl W (some π)) 0 z = pr (sh (W.dat π) z) (st (W.dat π)) := by
        simp only [expo, Pi.zero_apply, Complex.ofReal_zero, zero_mul, tsum_zero, add_zero, pr, st]
        refine tsum_congr fun p => ?_
        rw [(ArtinGaloisProofs.A6Mono.bar_facts hW.pl p).1, hc, sh, mul_right_comm, Complex.mul_conj', Complex.ofReal_pow]
      have h := hW.a4.eq π π hπ hπ z hz0
      rw [DL, if_pos rfl] at h
      have hz' : z ≠ 0 := fun h => by simp [h] at hz0
      rw [e, ← D, ← h, pow_succ]
      field_simp
    · intro z hz'
      rw [norm_mul, norm_mul, norm_pow]
      have hm : max (-z.re) 0 ≤ 1 := max_le (by linarith) zero_le_one
      have hA : ‖W.DD π π z‖ ≤ |K₁| * (W.T i ^ (2 * (c.C + 1)) * (1 + ‖z‖) ^ (c.C + 1)) := by
        refine (hK₁ π π hπ hπ z hz').trans (mul_le_mul (le_abs_self _) ?_
          (Real.rpow_nonneg (by linarith [(hbase z).1]) _) (abs_nonneg _))
        refine ((Real.rpow_le_rpow_of_exponent_le (hbase z).1 (z := c.C + 1) ?_).trans
          (Real.rpow_le_rpow (by linarith [(hbase z).1]) (hbase z).2 (by linarith))).trans (le_of_eq ?_)
        · exact add_le_add (mul_le_of_le_one_right (by linarith) hm) (min_le_right _ _)
        · rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by linarith)]
          norm_num
      have hB1 : ‖z + 1‖ * ‖z‖ ^ r₀ ≤ (1 + ‖z‖) * (1 + ‖z‖) ^ (r₀ : ℝ) := by
        rw [Real.rpow_natCast]
        refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _) (by positivity) (by positivity)
        linarith [norm_add_le z 1, (norm_one : ‖(1 : ℂ)‖ = 1)]
      rw [mul_assoc]
      refine (mul_le_mul hA hB1 (by positivity) (by positivity)).trans ?_
      calc |K₁| * (W.T i ^ (2 * (c.C + 1)) * (1 + ‖z‖) ^ (c.C + 1)) * ((1 + ‖z‖) * (1 + ‖z‖) ^ (r₀ : ℝ))
          = |K₁| * W.T i ^ (2 * (c.C + 1)) * (1 + ‖z‖) ^ (c.C + 1 + 1 + (r₀ : ℝ)) := by
            rw [Real.rpow_add (by positivity) (c.C + 1 + 1), Real.rpow_add_one (by positivity) (c.C + 1)]; ring
        _ ≤ _ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (hKK.1.trans (le_mul_of_one_le_right (by positivity) hP1)) (by positivity))
              (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z]) (by linarith)) (by positivity) (by positivity)
    · intro z hz'
      obtain ⟨h1, h2, h3⟩ := hK0 z hz'
      rw [norm_mul, norm_mul, norm_pow]
      have hA : ‖W.DD π π z‖ ≤ |K₁| * (Real.exp (8 * c.C + 2) * W.T i ^ ε) := by
        refine (hK₁ π π hπ hπ z h1).trans (mul_le_mul (le_abs_self _) ?_
          (Real.rpow_nonneg (by linarith [(hbase z).1]) _) (abs_nonneg _))
        refine (base_pow_le (C := c.C) (ε₁ := min (ε / 2) 1) hL (by linarith) (min_le_right _ _) (hbase z).1 ?_
          (add_nonneg (mul_nonneg (by linarith) (le_max_right _ _)) (le_min (by positivity) zero_le_one)) ?_).trans ?_
        · rw [hTexp]
          exact (hbase z).2.trans (by nlinarith)
        · refine add_le_add_left ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans (le_of_eq (by ring))) _
        · rw [hTexp]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left (ε / 2) 1]))
            (Real.exp_pos _).le
      have hB1 : ‖z + 1‖ * ‖z‖ ^ r₀ ≤ 3 ^ (c.C + 1) := by
        rw [Real.rpow_add_one (by norm_num), mul_comm (3 ^ c.C : ℝ)]
        refine mul_le_mul (by linarith [norm_add_le z 1, (norm_one : ‖(1 : ℂ)‖ = 1)]) ?_ (by positivity) (by norm_num)
        refine (pow_le_pow_left₀ (norm_nonneg _) (show ‖z‖ ≤ 3 by linarith [norm_nonneg z]) _).trans ?_
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
      rw [mul_assoc]
      refine (mul_le_mul hA hB1 (by positivity) (by positivity)).trans ?_
      calc |K₁| * (Real.exp (8 * c.C + 2) * W.T i ^ ε) * 3 ^ (c.C + 1) = |K₁| * P * W.T i ^ ε := by rw [hP]; ring
        _ ≤ _ := by gcongr; exact hKK.1

theorem exists_family_majorant {c : Consts} {W : TowerWithFamilies B} (hW : W.Ax c) (h k : ℕ) :
    ∃ r : ℕ, ∀ ε > (0 : ℝ), ∃ K : ℝ, 1 ≤ K ∧ ∀ i, 1 ≤ Real.log (W.T i) → 2 / c.ϑ ≤ Real.log (W.T i) →
      ∀ ψ : Fin h → Option B.Form, (∀ a π, ψ a = some π → B.rank π ≤ c.R ∧ B.cond π ≤ W.T i) →
      ∃ (e : ℕ → ℝ) (G : ℂ → ℂ),
        IsMajorantPair (fun p => (k : ℝ) * (‖W.φ p‖ ^ 2 + ∑ a, cl W (ψ a) (bar p))) e ∧ AnalyticOnNhd ℂ G {z | -c.ϑ ≤ z.re} ∧
        (∀ z : ℂ, 0 < z.re → exp (expo (fun p => (k : ℝ) * (‖W.φ p‖ ^ 2 + ∑ a, cl W (ψ a) (bar p))) e z) = G z / z ^ r) ∧
        (∀ z : ℂ, -c.ϑ ≤ z.re → ‖G z‖ ≤ K * W.T i ^ ((((h + 1) * k : ℕ) : ℝ) * (2 * (c.C + 1))) *
          (1 + ‖z‖) ^ ((((h + 1) * k : ℕ) : ℝ) * (2 * c.C + 2))) ∧
        ∀ z : ℂ, ‖z‖ ≤ 2 / Real.log (W.T i) → ‖G z‖ ≤ K * W.T i ^ ε := by
  obtain ⟨r₀, hr₀, hl⟩ := exists_letter_majorant hW
  refine ⟨(r₀ + 1) * ((h + 1) * k), fun ε hε => ?_⟩
  obtain ⟨K, hK, hl⟩ := hl (ε / ((((h + 1) * k : ℕ) : ℝ) + 1)) (by positivity)
  refine ⟨K ^ ((h + 1) * k), one_le_pow₀ hK, fun i hL hLϑ ψ hψ => ?_⟩
  have hT : 2 ≤ W.T i := hW.T1 i
  choose e G hM hG hex hQ hκ using fun a => hl i hL hLϑ (ψ a) (hψ a)
  obtain ⟨e', G', hM', hG', hex', hQ', hκ'⟩ := hl i hL hLϑ none (fun π h => by simp at h)
  have hbb : ∀ p : B.P, bar (bar p) = p := fun p => (ArtinGaloisProofs.A6Mono.bar_facts hW.pl p).1
  set σb : B.P ≃ B.P := ⟨bar, bar, hbb, hbb⟩
  have hnb : ∀ p : B.P, nm (σb p) = nm p := fun p => (ArtinGaloisProofs.A6Mono.bar_facts hW.pl p).2.1
  have hφ : ∀ p, cl W none p = ‖W.φ p‖ ^ 2 := fun p => rfl
  have hca : ∀ a, ∀ x : ℝ, 0 < x → Summable fun p => cl W (ψ a) (bar p) * (nm p : ℝ) ^ (-x) := fun a x hx =>
    ((σb.summable_iff (f := fun p => cl W (ψ a) p * (nm p : ℝ) ^ (-x))).2 ((hM a).cs x hx)).congr fun p => by
      simp only [Function.comp_apply, hnb p]
      rfl
  refine ⟨fun n => (k : ℝ) * (e' n + ∑ a, e a n), fun z => (G' z * ∏ a, G a z) ^ k, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun p => mul_nonneg k.cast_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _)),
      fun n => mul_nonneg k.cast_nonneg (add_nonneg (hM'.e0 n) (Finset.sum_nonneg fun a _ => (hM a).e0 n)),
      fun x hx => ?_, fun x hx => ?_⟩
    · refine (((hM'.cs x hx).add (summable_sum (s := Finset.univ) fun a _ => hca a x hx)).mul_left (k : ℝ)).congr fun p => ?_
      rw [← Finset.sum_mul, hφ]; ring
    · refine (((hM'.es x hx).add (summable_sum (s := Finset.univ) fun a _ => (hM a).es x hx)).mul_left (k : ℝ)).congr fun p => ?_
      rw [← Finset.sum_mul]; ring
  · exact (hG'.mul (Finset.univ.analyticOnNhd_fun_prod fun a _ => hG a)).pow k
  · intro z hz
    have hn : ∀ (n : ℕ), 0 < n → ‖(n : ℂ) ^ (-z)‖ = (n : ℝ) ^ (-z.re) := fun n hn => norm_npow n hn z
    have sC : ∀ (f : B.P → ℝ), (∀ p, 0 ≤ f p) → Summable (fun p => f p * (nm p : ℝ) ^ (-z.re)) →
        Summable fun p => (f p : ℂ) * (nm p : ℂ) ^ (-z) := fun f h0 hs => Summable.of_norm (hs.congr fun p => by
      rw [norm_mul, hn _ (placeNorm_pos_of_two_le hW.pl.1 p), Complex.norm_real, Real.norm_of_nonneg (h0 p)])
    have sE : ∀ (f : ℕ → ℝ), (∀ p, 0 ≤ f p) → Summable (fun p : ℕ => f p * ((p + 2 : ℕ) : ℝ) ^ (-z.re)) →
        Summable fun p : ℕ => (f p : ℂ) * ((p + 2 : ℕ) : ℂ) ^ (-z) := fun f h0 hs => Summable.of_norm (hs.congr fun p => by
      rw [norm_mul, hn _ (by omega), Complex.norm_real, Real.norm_of_nonneg (h0 p)])
    have ea : ∀ a, (∑' p, (cl W (ψ a) (bar p) : ℂ) * (nm p : ℂ) ^ (-z)) = ∑' p, (cl W (ψ a) p : ℂ) * (nm p : ℂ) ^ (-z) :=
      fun a => by
        rw [← σb.tsum_eq (fun p => (cl W (ψ a) p : ℂ) * (nm p : ℂ) ^ (-z))]
        exact tsum_congr fun p => by rw [hnb]; rfl
    have h1 := ((sC _ (hM').c0 (hM'.cs _ hz)).hasSum.add
      (hasSum_sum (s := Finset.univ) fun a _ => (sC (fun p => cl W (ψ a) (bar p)) (fun p => sq_nonneg _) (hca a _ hz)).hasSum)).mul_left (k : ℂ)
    have h2 := ((sE _ hM'.e0 (hM'.es _ hz)).hasSum.add
      (hasSum_sum (s := Finset.univ) fun a _ => (sE _ (hM a).e0 ((hM a).es _ hz)).hasSum)).mul_left (k : ℂ)
    have he : expo (fun p => (k : ℝ) * (‖W.φ p‖ ^ 2 + ∑ a, cl W (ψ a) (bar p))) (fun n => (k : ℝ) * (e' n + ∑ a, e a n)) z =
        (k : ℂ) * (expo (cl W none) e' z + ∑ a, expo (cl W (ψ a)) (e a) z) := by
      unfold expo
      rw [show (fun p => (((k : ℝ) * (‖W.φ p‖ ^ 2 + ∑ a, cl W (ψ a) (bar p)) : ℝ) : ℂ) * (nm p : ℂ) ^ (-z)) = _ from
        funext fun p => (show _ = (k : ℂ) * ((cl W none p : ℂ) * (nm p : ℂ) ^ (-z) + ∑ a, (cl W (ψ a) (bar p) : ℂ) * (nm p : ℂ) ^ (-z)) by
          rw [hφ, ← Finset.sum_mul]; push_cast; ring), h1.tsum_eq]
      rw [show (fun n : ℕ => (((k : ℝ) * (e' n + ∑ a, e a n) : ℝ) : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z)) = _ from
        funext fun n => (show _ = (k : ℂ) * ((e' n : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z) + ∑ a, (e a n : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z)) by
          rw [← Finset.sum_mul]; push_cast; ring), h2.tsum_eq]
      simp only [ea, Finset.sum_add_distrib]
      ring
    rw [he, Complex.exp_nat_mul, Complex.exp_add, Complex.exp_sum, hex' z hz, Finset.prod_congr rfl (fun a _ => hex a z hz),
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_mul_div_comm, div_pow,
      ← pow_succ', ← pow_mul, ← pow_mul]
  · intro z hz
    simp only [norm_pow, norm_mul, norm_prod]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul (hQ' z hz) (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _)
      fun a _ => hQ a z hz) (by positivity) (by positivity)) k).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_succ', ← pow_mul, mul_pow, mul_pow,
      mul_comm _ (2 * (c.C + 1)), mul_comm _ (2 * c.C + 2), Real.rpow_mul_natCast (by linarith),
      Real.rpow_mul_natCast (by positivity)]
  · intro z hz
    simp only [norm_pow, norm_mul, norm_prod]
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul (hκ' z hz) (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _)
      fun a _ => hκ a z hz) (by positivity) (by positivity)) k).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_succ', ← pow_mul, mul_pow,
      ← Real.rpow_mul_natCast (by linarith)]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

end ArtinGaloisProofs.PairingTailMeanProof
