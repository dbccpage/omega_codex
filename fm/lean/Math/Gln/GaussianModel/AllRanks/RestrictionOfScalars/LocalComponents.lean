import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Adeles
import Gln.GaussianModel.AllRanks.TestFunctions.LocalComponents

noncomputable section
namespace Grand
open Matrix NumberField 𝔸
open GaussianFoundations.Ideles (Adele Idele arch integral)
open RamanujanBound.Cusp (GA comp)
local notation "evF" => GaussianFoundations.Ideles.ev

variable {n : ℕ} [HasField n] {p : ℕ} [prime : Fact p.Prime] {w : GaussianFoundations.Ideles.Place (Fld n)} {x y : Adele (Fld n)} {r s : 𝔸}

theorem Restrict.exists_below (w : GaussianFoundations.Ideles.Place (Fld n)) : ∃ p : Nat.Primes, (∀ m : ℕ, ↑m ∈ w.asIdeal ↔ p.1 ∣ m) ∧
    (∀ r, ‖evF w (adeleInclusion n r)‖ ≤ 1 ↔ ‖ev p r.2‖ ≤ 1) ∧ ∀ r, evF w (adeleInclusion n r) = 0 ↔ ev p r.2 = 0 := by
  obtain ⟨e, z, h⟩ := Restrict.norm_ev_adeleMap (K := ℚ) w
  generalize w.under (𝓞 ℚ) = v at h
  obtain ⟨p, rfl⟩ := place_surjective v
  have a (r) : ‖evF w (adeleInclusion n r)‖ ≤ 1 ↔ ‖ev p r.2‖ ≤ 1 := by rw [adeleInclusion_eq, h, pow_le_one_iff_of_nonneg (norm_nonneg _) z, ← toPadic_ev, norm_toPadic]
  refine ⟨p, fun m => ?_, a, fun r => by rw [← norm_eq_zero, adeleInclusion_eq, h, pow_eq_zero_iff z, ← toPadic_ev, norm_eq_zero, (toPadic p).map_eq_zero_iff]⟩
  obtain rfl | ne := eq_or_ne m 0
  · simp
  have := a (algebraMap ℚ 𝔸 (m : ℚ)⁻¹)
  rw [adeleInclusion_rat, GaussianFoundations.Ideles.ev_algebraMap, show (algebraMap ℚ 𝔸 (m : ℚ)⁻¹).2 = algebraMap ℚ 𝔸f (m : ℚ)⁻¹ from rfl, ev_algebraMap] at this
  simp only [Rat.cast_inv, Rat.cast_natCast, map_inv₀, map_natCast, norm_inv] at this
  rw [inv_le_one₀ (norm_pos_iff.2 (mod_cast ne)), inv_le_one₀ (norm_pos_iff.2 (mod_cast ne))] at this
  rw [← Padic.norm_natCast_lt_one_iff, ← not_le, ← this, not_le, ← FinitePlace.norm_lt_one_iff_mem (Fld n), map_natCast, map_natCast]

theorem exists_prime_mem (w : GaussianFoundations.Ideles.Place (Fld n)) : ∃ p : Nat.Primes, ↑p.1 ∈ w.asIdeal := (Restrict.exists_below w).imp fun _ h => (h.1 _).2 dvd_rfl

theorem Restrict.of_below (h : ↑p ∈ w.asIdeal) : (∀ m : ℕ, ↑m ∈ w.asIdeal ↔ p ∣ m) ∧
    (∀ r, ‖evF w (adeleInclusion n r)‖ ≤ 1 ↔ ‖ev p r.2‖ ≤ 1) ∧ ∀ r, evF w (adeleInclusion n r) = 0 ↔ ev p r.2 = 0 := by
  obtain ⟨⟨q, P⟩, a⟩ := exists_below w
  obtain rfl : q = p := (Nat.prime_dvd_prime_iff_eq P prime.1).1 ((a.1 p).1 h)
  exact a

theorem norm_ev_adeleInclusion (h : ↑p ∈ w.asIdeal) : ‖evF w (adeleInclusion n r)‖ ≤ 1 ↔ ‖ev p r.2‖ ≤ 1 := (Restrict.of_below h).2.1 r
theorem ev_adeleInclusion_eq_zero (h : ↑p ∈ w.asIdeal) : evF w (adeleInclusion n r) = 0 ↔ ev p r.2 = 0 := (Restrict.of_below h).2.2 r
theorem ev_adeleInclusion_eq (h : ↑p ∈ w.asIdeal) : evF w (adeleInclusion n r) = evF w (adeleInclusion n s) ↔ ev p r.2 = ev p s.2 := by
  simpa only [map_sub, Prod.snd_sub, sub_eq_zero] using ev_adeleInclusion_eq_zero h (r := r - s)

open Classical in
theorem ev_adeleInclusion_single : evF w (adeleInclusion n (0, 𝔸.single p 1)) = if ↑p ∈ w.asIdeal then 1 else 0 := by
  split_ifs with h
  · simpa only [map_one] using (ev_adeleInclusion_eq h (r := (0, 𝔸.single p 1)) (s := 1)).2 (by simp)
  · obtain ⟨q, m⟩ := exists_prime_mem w
    exact (ev_adeleInclusion_eq_zero m).2 (ev_single_ne (fun e : q.1 = p => h (e ▸ m)) 1)

theorem adeleInclusion_mem_integral (h : r.2 ∈ Zhat) : adeleInclusion n r ∈ integral (Fld n) := fun w =>
  have ⟨q, m⟩ := exists_prime_mem w
  (norm_ev_adeleInclusion m).2 (mem_Zhat_iff.1 h q)

theorem ev_adeleCoordEquiv_eq_zero : (∀ a, ev p (adeleCoordEquiv n x a).2 = 0) ↔ ∀ w, ↑p ∈ w.asIdeal → evF w x = 0 := by
  trans adeleInclusion n (0, 𝔸.single p 1) * x = 0
  · rw [← map_eq_zero_iff _ (adeleCoordEquiv n).injective, adeleCoordEquiv_adeleInclusion_mul, funext_iff]
    exact forall_congr' fun a => by simp [Prod.ext_iff, mul_comm (𝔸.single p 1), mul_single, map_eq_zero_iff _ (single_injective p)]
  · refine ⟨fun h w m => by simpa [ev_adeleInclusion_single, m] using congrArg (evF w) h, fun h => GaussianFoundations.Ideles.Adele.ext (by simp only [map_mul, arch_adeleInclusion, map_zero, zero_mul]) fun w => ?_⟩
    by_cases m : ↑p ∈ w.asIdeal <;> simp [ev_adeleInclusion_single, m, h]

theorem ev_adeleCoordEquiv_eq : (∀ a, ev p (adeleCoordEquiv n x a).2 = ev p (adeleCoordEquiv n y a).2) ↔ ∀ w, ↑p ∈ w.asIdeal → evF w x = evF w y := by
  simpa only [map_sub, Pi.sub_apply, Prod.snd_sub, sub_eq_zero] using ev_adeleCoordEquiv_eq_zero (p := p) (x := x - y)

theorem finite_adeleCoordEquiv_eq : (∀ a, (adeleCoordEquiv n x a).2 = (adeleCoordEquiv n y a).2) ↔ ∀ w, evF w x = evF w y :=
  ⟨fun h w => have ⟨_, m⟩ := exists_prime_mem w; ev_adeleCoordEquiv_eq.1 (fun a => congrArg _ (h a)) w m, fun h a => ext_ev fun _ _ => ev_adeleCoordEquiv_eq.2 (fun w _ => h w) a⟩

theorem latticeDenominator_mul_mem_integral (h : ∀ a, (adeleCoordEquiv n x a).2 ∈ Zhat) : latticeDenominator n * x ∈ integral (Fld n) := by
  rw [← sum_adeleCoordEquiv n x, Finset.mul_sum]
  refine sum_mem fun a _ => ?_
  rw [mul_left_comm, ← map_natCast (algebraMap (Fld n) _), ← map_mul]
  exact mul_mem (adeleInclusion_mem_integral (h a)) (Restrict.isIntegral_iff.1 (latticeDenominator_basis n a))

theorem adeleCoordEquiv_nat_mul (N : ℕ) (x a) : (adeleCoordEquiv n (N * x) a).2 = N * (adeleCoordEquiv n x a).2 := by
  rw [← map_natCast (adeleInclusion n), adeleCoordEquiv_adeleInclusion_mul]; simp

theorem mem_integral_of_adeleCoordEquiv (h : ∀ a, (adeleCoordEquiv n x a).2 ∈ multiples (latticeDenominator n)) : x ∈ integral (Fld n) := by
  have := latticeDenominator_mul_mem_integral (x := adeleInclusion n (algebraMap ℚ 𝔸 (latticeDenominator n : ℚ)⁻¹) * x) fun a => by
    rw [adeleCoordEquiv_adeleInclusion_mul, Pi.smul_apply, algebraMap_smul]; exact (mem_multiples_iff (NeZero.ne _)).1 (h a)
  rwa [← mul_assoc, ← map_natCast (adeleInclusion n), ← map_natCast (algebraMap ℚ 𝔸), ← map_mul, ← map_mul, mul_inv_cancel₀ (NeZero.ne _), map_one, map_one, one_mul] at this

theorem latticeDenominator_adeleCoordEquiv (h : x ∈ integral (Fld n)) (a) : latticeDenominator n * (adeleCoordEquiv n x a).2 ∈ Zhat := by
  choose q m using fun a => exists_sub_mem_multiples (NeZero.ne (latticeDenominator n : ℚ)) (adeleCoordEquiv n x a).2
  obtain ⟨c, rfl⟩ := (fieldBasis n).equivFun.surjective q
  have i := sub_mem h (mem_integral_of_adeleCoordEquiv (x := x - algebraMap (Fld n) _ c) fun a => by rw [map_sub, adeleCoordEquiv_algebraMap]; exact m a)
  rw [sub_sub_cancel] at i
  have := add_mem (mul_mem (natCast_mem Zhat (latticeDenominator n)) (mem_Zhat_of_multiples (m a))) (algebraMap_mem_Zhat.2 (latticeDenominator_repr (Restrict.isIntegral_iff.2 i) a))
  simpa [mul_sub] using this

theorem norm_ev_adeleCoordEquiv (good : ¬p ∣ latticeDenominator n) : (∀ a, ‖ev p (adeleCoordEquiv n x a).2‖ ≤ 1) ↔ ∀ w, ↑p ∈ w.asIdeal → ‖evF w x‖ ≤ 1 := by
  have one : ‖(latticeDenominator n : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (prime.1.coprime_iff_not_dvd.2 good)
  have e (c a) : (adeleCoordEquiv n (adeleInclusion n (0, 𝔸.single p c) * x) a).2 = 𝔸.single p (ev p (adeleCoordEquiv n x a).2 * c) := by
    rw [adeleCoordEquiv_adeleInclusion_mul, ← mul_single, mul_comm]; rfl
  refine ⟨fun h w m => ?_, fun h a => ?_⟩
  · simpa [ev_adeleInclusion_single, m] using mem_integral_of_adeleCoordEquiv (x := adeleInclusion n (0, 𝔸.single p 1) * x) (fun a => by
      rw [e, single_mem_multiples (NeZero.ne _)]; simpa [one] using h a) w
  · simpa [e, one] using mem_Zhat_iff.1 (latticeDenominator_adeleCoordEquiv (x := adeleInclusion n (0, 𝔸.single p 1) * x) (fun w => by
      by_cases m : ↑p ∈ w.asIdeal <;> simp [ev_adeleInclusion_single, m, h]) a) p

theorem norm_fieldBasis (good : ¬p ∣ latticeDenominator n) (m : ↑p ∈ w.asIdeal) (b) : ‖evF w (algebraMap (Fld n) _ (fieldBasis n b))‖ ≤ 1 :=
  (norm_ev_adeleCoordEquiv good).1 (fun a => by
    rw [show adeleCoordEquiv n (algebraMap _ _ (fieldBasis n b)) = _ from (Restriction.adele n).repr_basis b, Pi.single_apply]; split_ifs <;> simp) w m

variable (n) in
theorem forall_restrictionIndexEquiv {P : Fin n → Prop} : (∀ i, P i) ↔ ∀ i a, P (restrictionIndexEquiv n (i, a)) := (restrictionIndexEquiv n).surjective.forall.trans Prod.forall

variable {u v : Fin (frank n) → Adele (Fld n)} {A B : Matrix (Fin (frank n)) (Fin (frank n)) (Adele (Fld n))} {g h : GA (frank n) (Fld n)}

theorem ev_adelicCoordinates_eq : (∀ i, ev p (adelicCoordinates n u i).2 = ev p (adelicCoordinates n v i).2) ↔ ∀ j w, ↑p ∈ w.asIdeal → evF w (u j) = evF w (v j) := by
  simp only [forall_restrictionIndexEquiv n, adelicCoordinates_restrictionIndexEquiv, ev_adeleCoordEquiv_eq]
theorem finite_adelicCoordinates_eq : finite (adelicCoordinates n u) = finite (adelicCoordinates n v) ↔ ∀ j w, evF w (u j) = evF w (v j) := by
  simp only [funext_iff, finite_apply, forall_restrictionIndexEquiv n, adelicCoordinates_restrictionIndexEquiv, finite_adeleCoordEquiv_eq]
theorem norm_ev_adelicCoordinates (good : ¬p ∣ latticeDenominator n) : (∀ i, ‖ev p (adelicCoordinates n u i).2‖ ≤ 1) ↔ ∀ j w, ↑p ∈ w.asIdeal → ‖evF w (u j)‖ ≤ 1 := by
  simp only [forall_restrictionIndexEquiv n, adelicCoordinates_restrictionIndexEquiv, norm_ev_adeleCoordEquiv good]
theorem adelicCoordinates_mem_lattice (h : ∀ j, u j ∈ integral (Fld n)) : finite (adelicCoordinates n u) ∈ lattice (Fin n) (latticeDenominator n : ℚ)⁻¹ :=
  mem_lattice.2 fun i => (mem_multiples_inv (latticeDenominator_ne_zero n)).2 (by rw [finite_apply, adelicCoordinates_apply]; exact latticeDenominator_adeleCoordEquiv (h _) _)
theorem mem_integral_of_adelicCoordinates (h : finite (adelicCoordinates n u) ∈ lattice (Fin n) (latticeDenominator n)) (j) : u j ∈ integral (Fld n) :=
  mem_integral_of_adeleCoordEquiv fun a => by simpa using mem_lattice.1 h (restrictionIndexEquiv n (j, a))

theorem ev_resMat_eq : (∀ i j, ev p (resMat n A i j).2 = ev p (resMat n B i j).2) ↔ ∀ i j w, ↑p ∈ w.asIdeal → evF w (A i j) = evF w (B i j) := by
  simp only [forall_restrictionIndexEquiv n, resMat_restrictionIndexEquiv]
  exact ⟨fun h i j => ev_adeleCoordEquiv_eq.1 fun a => by simpa using h i a j 0, fun h i a j b => ev_adeleCoordEquiv_eq.2 (fun w m => by rw [map_mul, map_mul, h i j w m]) a⟩

theorem norm_ev_resMat (good : ¬p ∣ latticeDenominator n) : (∀ i j, ‖ev p (resMat n A i j).2‖ ≤ 1) ↔ ∀ i j w, ↑p ∈ w.asIdeal → ‖evF w (A i j)‖ ≤ 1 := by
  simp only [forall_restrictionIndexEquiv n, resMat_restrictionIndexEquiv]
  exact ⟨fun h i j => (norm_ev_adeleCoordEquiv good).1 fun a => by simpa using h i a j 0, fun h i a j b => (norm_ev_adeleCoordEquiv good).2 (fun w m => by
    rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h i j w m)).trans (norm_fieldBasis good m b)) a⟩

theorem latticeDenominator_resMat (h : ∀ i j, A i j ∈ integral (Fld n)) : ∀ i j, latticeDenominator n ^ 2 * (resMat n A i j).2 ∈ Zhat := by
  simp only [forall_restrictionIndexEquiv n, resMat_restrictionIndexEquiv]
  intro i a j b
  have m : latticeDenominator n * algebraMap (Fld n) (Adele (Fld n)) (fieldBasis n b) ∈ integral (Fld n) := fun w => by
    simpa only [map_mul, map_natCast, GaussianFoundations.Ideles.ev_algebraMap] using Restrict.isIntegral_iff.1 (latticeDenominator_basis n b) w
  have := latticeDenominator_adeleCoordEquiv (mul_mem (h i j) m) a
  rwa [mul_left_comm, adeleCoordEquiv_nat_mul, ← mul_assoc, ← sq] at this

theorem ev_restrictScalarsGL_eq : GeneralLinearGroup.map (ev p) (finiteGL (resGL n g)) = .map (ev p) (finiteGL (resGL n h)) ↔ ∀ w, ↑p ∈ w.asIdeal → comp w g = comp w h := by
  have := ev_resMat_eq (p := p) (A := g.1) (B := h.1)
  simp only [← val_restrictScalarsGL] at this
  simp only [GeneralLinearGroup.ext_iff]
  exact this.trans ⟨fun a w m i j => a i j w m, fun a i j w m => a w m i j⟩

theorem finiteGL_restrictScalarsGL_eq : finiteGL (resGL n g) = finiteGL (resGL n h) ↔ ∀ w, comp w g = comp w h :=
  ⟨fun e w => have ⟨_, m⟩ := exists_prime_mem w; ev_restrictScalarsGL_eq.1 (congrArg _ e) w m,
    fun e => GeneralLinearGroup.ext fun i j => ext_ev fun p _ => congrArg (·.1 i j) ((ev_restrictScalarsGL_eq (p := p)).2 fun w _ => e w)⟩

theorem finiteGL_restrictScalarsGL_eq_one : finiteGL (resGL n g) = 1 ↔ ∀ w, comp w g = 1 := by simpa only [map_one] using finiteGL_restrictScalarsGL_eq (g := g) (h := 1)

end Grand
