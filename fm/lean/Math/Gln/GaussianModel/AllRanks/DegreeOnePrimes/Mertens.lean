import Gln.GaussianModel.AllRanks.DegreeOnePrimes.PrimeIdeals
import Gln.GaussianModel.Foundations.Hecke.Equidistribution
import Gln.GaussianModel.AllRanks.AmbientModel.Codes.SplitPrimes

noncomputable section

namespace Grand.FPrime
open NumberField Filter Finset Module Topology Real MeasureTheory
open GaussianFoundations.Integers (primesIn mem_primesIn)
open GaussianFoundations.Ideles (DegOne pnorm)
variable (F : Type) [Field F] [NumberField F] {θ : ℝ}

theorem mertens : ∃ C, ∀ x ≥ (1 : ℝ), |∑ 𝔭 ∈ upTo F x, log (𝔭.p : ℕ) / (𝔭.p : ℕ) - log x| ≤ C := by
  have e (𝔭 : FPrime F) : 𝔭.place.asIdeal.absNorm = _ := 𝔭.pnorm_place
  obtain ⟨C, -, h⟩ := RankTwoForms.Lattices.PrimeSums.mertens (place_injective (F := F)) ((eventually_cofinite.1 (eventually_place F)).subset fun _ h k => h.2 (k h.1))
    (S := upTo F) fun _ _ => by rw [e, mem_upTo]
  exact ⟨C, by simpa only [e] using h⟩

theorem chebyshev {x : ℝ} (z : 0 ≤ x) : ∑ 𝔭 ∈ upTo F x, log (𝔭.p : ℕ) ≤ finrank ℚ F * (log 4 * x) :=
  (sum_le_rat (T := {q ∈ Ioc 0 ⌊x⌋₊ | q.Prime}) (f := (log ·)) (fun 𝔭 m => by simp [𝔭.p.2, 𝔭.p.2.pos, Nat.le_floor (mem_upTo.1 m)]) fun _ _ => by positivity).trans
    (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x z) (by positivity))

variable {F} in
theorem eventually_window {P : FPrime F → Prop} (h : ∀ᶠ 𝔭 in cofinite, P 𝔭) : ∀ᶠ s in atTop, ∀ θ, ∀ 𝔭 ∈ window F θ s, P 𝔭 :=
  (tendsto_exp_atTop.eventually (eventually_iff.1 h)).mono fun _ h _ 𝔭 m => h 𝔭 ((le_log_iff_exp_le (mod_cast 𝔭.p.2.pos)).1 (mem_window.1 m).1)

open GaussianFoundations GaussianFoundations.Ideles in
theorem tendsto_sum (z : 0 ≤ θ) : Tendsto (fun s => ∑ 𝔭 ∈ window F θ s, Real.log (𝔭.p : ℕ) / (𝔭.p : ℕ)) atTop (𝓝 θ) := by
  have := HeckeCharacters₂.tendsto_primeMass (x := fun a (v : DegOne F) => Real.log (pnorm v.1) - a) (l := atTop) (μ := volume)
    (fun a S k => k.bddAbove.elim fun y b => (finite_log_le F (y + a)).subset fun _ m => sub_le_iff_le_add.1 (b m))
    (fun f c k => by
      have p := (inferInstance : Facts F).measurePreserving_pos
      rw [← p.map_eq, integral_map p.aemeasurable c.aestronglyMeasurable]
      simpa [Function.comp_def, sub_eq_add_neg] using (HeckeCharacters₂.equidistribution F _ (c.comp continuous_pos)
        (HeckeCharacters₂.hasCompactSupport_comp continuous_id (fun _ => rfl) k)).comp (f := Ideles.real F) (x := atTop) (by simp [Function.comp_def, Tendsto, ← map_le_iff_le_comap]))
    (Metric.isBounded_Ico 0 θ) ((convex_Ico 0 θ).addHaar_frontier _)
  rw [Real.volume_real_Ico_of_le z, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [(eventually_cofinite.1 (eventually_place F)).eventually_all.2 fun v _ => eventually_gt_atTop (Real.log (pnorm v))] with s far
  rw [← finsum_mem_coe_finset]
  refine (finsum_mem_eq_of_bijOn (fun 𝔭 => ⟨𝔭.place, 𝔭.pnorm_place ▸ 𝔭.p.2⟩) ⟨fun 𝔭 m => ?_, fun _ _ _ _ e => place_injective (congrArg Subtype.val e), fun v m => ?_⟩
    fun 𝔭 _ => by simp only [pnorm_place]).symm
  · have ⟨a, b⟩ := mem_window.1 m
    simp only [Set.mem_preimage, pnorm_place]; constructor <;> linarith
  · have ⟨a, b⟩ := m
    obtain ⟨𝔭, e⟩ := not_not.1 (mt (far v.1) (sub_nonneg.1 a).not_gt) v.2
    simp only [← e, pnorm_place] at a b
    exact ⟨𝔭, mem_window.2 ⟨by linarith, by linarith⟩, Subtype.ext e⟩

theorem eventually_nonempty (z : 0 < θ) : ∀ᶠ s in atTop, (window F θ s).Nonempty := ((tendsto_sum F z.le).eventually_ne z.ne').mono fun _ => nonempty_of_sum_ne_zero

instance instInfinite : Infinite (FPrime F) := ⟨fun _ =>
  let ⟨_, ⟨𝔭, m⟩, h⟩ := ((eventually_nonempty F one_pos).and (eventually_window (F := F) (P := fun _ => False) (by simp))).exists
  h _ 𝔭 m⟩

open Classical in
theorem exists_le_sum_splits : ∃ c > (0 : ℝ), ∀ θ > (0 : ℝ), ∀ᶠ s in atTop, c * θ ≤ ∑ q ∈ primesIn θ s with SplitsIn F (q : Nat.Primes), log (q : ℕ) / (q : ℕ) := by
  obtain ⟨l, f, -⟩ := (RankTwoForms.Planes.Adm.eventually_layer (IsAlgClosed.lift (R := ℚ) (S := F) (M := GaussianFoundations.Motives.Qbar)).toRingHom).exists
  have d : (0 : ℝ) < finrank ℚ (GaussianFoundations.Motives.Fields.layer l) := mod_cast finrank_pos
  refine ⟨(finrank ℚ (GaussianFoundations.Motives.Fields.layer l) : ℝ)⁻¹ * 2⁻¹, by positivity, fun θ z => ?_⟩
  filter_upwards [(tendsto_sum (GaussianFoundations.Motives.Fields.layer l) z.le).eventually_const_le (half_lt_self z),
    eventually_window (F := GaussianFoundations.Motives.Fields.layer l) (tendsto_p.eventually (SplitPrimes.eventually_fermat (GaussianFoundations.Motives.Fields.layer l)))] with s le split
  rw [mul_assoc, inv_mul_le_iff₀ d, inv_mul_eq_div]
  refine le_of_le_of_eq ?_ (congrArg (_ * ·) (sum_image (f := fun q : ℕ => log q / q) Nat.Primes.coe_nat_injective.injOn))
  exact le.trans (sum_le_rat (f := fun q : ℕ => log q / q) (fun 𝔭 m => mem_image_of_mem _ (mem_filter.2 ⟨mem_primesIn.2 (mem_window.1 m),
    .of_hom f (split θ 𝔭 m 𝔭.p.2 ⟨_, SplitPrimes.mem_ofNorm.2 𝔭.pnorm_place⟩)⟩)) fun _ _ => by positivity)

theorem frequently_splits : ∃ᶠ q : Nat.Primes in cofinite, SplitsIn F q := fun h => by
  classical
  obtain ⟨c, z, k⟩ := exists_le_sum_splits F
  obtain ⟨s, le, far⟩ := ((k 1 one_pos).and ((eventually_cofinite.1 h).eventually_all.2 fun q _ => eventually_gt_atTop (log (q : ℕ)))).exists
  obtain ⟨q, m⟩ := nonempty_of_sum_ne_zero ((mul_pos z one_pos).trans_le le).ne'
  exact (far q (not_not.2 (mem_filter.1 m).2)).not_ge (mem_primesIn.1 (mem_filter.1 m).1).1

end Grand.FPrime
