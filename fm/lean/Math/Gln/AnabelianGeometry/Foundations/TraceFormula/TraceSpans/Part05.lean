import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.IndependenceBaseChange
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
noncomputable section
open Classical Filter Topology ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S S' : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] {sq : PadicAlgCl l}
theorem j4z_holds : J4z := by
  intro ke ks l _ ka K _ _ _ C _ S j sq h hl hsq A N n₀ T mu i io hT ci hu m1 ht
  obtain ⟨-, e3, -⟩ := ke
  obtain ⟨-, hav, -, -, -, -, ho, -⟩ := ks
  have av := hav l ka K C S j sq h hl hsq
  obtain ⟨n₁, H⟩ := eventually_atTop.1 ((system_traces_independent_off_small_set ho h hl av T hT io 0 0).and ((eventually_ge_atTop 1).and (eventually_ge_atTop n₀)))
  refine ⟨n₁, fun n hn => ?_⟩
  obtain ⟨h3, h4, h5⟩ := H n hn
  obtain ⟨d, d1, hd'⟩ : ∃ d, 1 ≤ d ∧ ∀ ρ, (T ρ).c ∣ d :=
    ⟨∏ ρ, (T ρ).c, Nat.succ_le_of_lt (Finset.prod_pos fun ρ _ => (T ρ).hc), fun ρ => Finset.dvd_prod_of_mem (fun ρ => (T ρ).c) (Finset.mem_univ ρ)⟩
  have hact : ∀ ρ a k, (T ρ).c ∣ a + d * k ↔ (T ρ).c ∣ a := fun ρ a k => (Nat.dvd_add_iff_left ((hd' ρ).mul_right k)).symm
  have e : ∀ m, n * (1 + d * m) = n + d * (n * m) := fun m => by ring
  have z0 : ∀ m ρ, ¬ (T ρ).c ∣ n → ∀ y ∈ RationalChartPoints C S n, (T ρ).tr (n * (1 + d * m)) y = 0 := fun m ρ x y hy =>
    tr_eq_zero_of_not_dvd av _ (by rw [e]; omega) (((av.1 n h4).2 y hy).2.1 _) (by rwa [e, hact])
  obtain ⟨De, a1, a2, a3⟩ := exists_denominator_by_cramer (η := Unit) (rationalPointFinset C S n) (fun m ρ y => io ((T ρ).tr (n * (1 + d * m)) y)) (fun ρ => (T ρ).c ∣ n)
    (fun m _ ρ => if (T ρ).c ∣ n then io (mu (n * (1 + d * m)) ρ) else 0) (fun m i ρ x => if_neg x)
    (fun ρ y hy => by
      have hy := (mem_rationalPointFinset av h4).1 hy
      by_cases x : (T ρ).c ∣ n
      · convert powerSum_mem_unitModulusGeometricSums io _ ((hT.1 ρ).2 io n y hy) 1 d using 3 with m
        rw [Sys.tr, (((av.2.2.2.2 (T ρ)).1 n h4 y hy).1 x).2.2.2 _ (by omega), psm]
      · convert unitModulusGeometricSums.zero_mem using 1
        ext m
        rw [z0 m ρ x y hy, map_zero]; rfl)
    (fun i y hy => by
      have hy := (mem_rationalPointFinset av h4).1 hy
      obtain ⟨V, ⟨⟨u, a, b⟩, x, ⟨r, hr⟩, -⟩, -⟩ := ((av.1 n h4).2 y hy).2.2
      convert powerSum_mem_unitModulusGeometricSums io _ (fun a ha => hu V x a ha) r (r * d) using 2 with m
      have := m1 (n * (1 + d * m)) (by rw [e]; omega) y (((av.1 n h4).2 y hy).2.1 _)
      rw [av_eq_powerSum h _ _ a V b, show n * (1 + d * m) / V.deg = r + r * d * m from
        Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero fun z => by rw [z] at hr; omega) (by rw [hr]; ring)] at this
      rw [this, map_sum]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      split_ifs with x
      · simp
      · simp [z0 m ρ x y hy])
    (by
      simp only [mul_zero, add_zero, mul_one]
      exact coeff_eq_zero_of_sum_map_eq_zero io _ (fun ρ y => (T ρ).tr n y) _ (fun ρ x y hy => tr_eq_zero_of_not_dvd av _ h4 ((mem_rationalPointFinset av h4).1 hy) x) fun w hw => h3 ∅ (by simp) w fun y hy _ => hw y hy)
  have a4 := a3 () i
  simp only [ci, one_dvd, if_true] at a4
  obtain ⟨c, hc⟩ := bounded_of_mem_unitModulusGeometricSums a1
  have t : Tendsto (fun m => n * (1 + d * m)) atTop atTop := tendsto_atTop_mono (fun m => by
    have := Nat.mul_le_mul d1 (Nat.mul_le_mul h4 (le_refl m)); rw [e]; simp only [id]; omega) tendsto_id
  have := congrFun (eq_zero_of_mem_unitModulusGeometricSums_of_tendsto e3 a4 (squeeze_zero_norm (a := fun m => c * ‖io (mu (n * (1 + d * m)) i)‖)
    (fun m => by rw [norm_mul]; gcongr; exact hc m) (by simpa using (ht.comp t).norm.const_mul c))) 0
  simpa [a2] using this
end PadicSections.G.FunctionFieldLanglands
