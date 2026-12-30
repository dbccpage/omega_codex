import Gln.GaussianModel.Foundations.Ideles.Defs

noncomputable section

namespace Grand
open NumberField Filter Finset Module
open GaussianFoundations.Ideles (Place pnorm)

instance FPrime.factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

structure FPrime (F : Type) [Field F] where
  p : Nat.Primes
  hom : F →+* ℚ_[p]

def SplitsIn (F : Type) [Field F] (p : ℕ) : Prop := ∀ c : 𝓞 F, (p : 𝓞 F) ∣ c ^ p - c

namespace FPrime
variable {F : Type} [Field F] (𝔭 : FPrime F) {a b c : F}

def ring : Subring F := (PadicInt.subring 𝔭.p).comap 𝔭.hom

theorem mem_ring : c ∈ 𝔭.ring ↔ ‖𝔭.hom c‖ ≤ 1 := .rfl

theorem mem_of_isIntegral (h : IsIntegral ℤ c) : c ∈ 𝔭.ring := by
  obtain ⟨y, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ_[𝔭.p])).1 (h.map 𝔭.hom.toIntAlgHom).tower_top
  exact (congrArg norm e).ge.trans y.2

@[simp] theorem coe_mem (c : 𝓞 F) : (c : F) ∈ 𝔭.ring := 𝔭.mem_of_isIntegral c.2

def toInt : 𝔭.ring →+* ℤ_[𝔭.p] := 𝔭.hom.restrict _ (PadicInt.subring 𝔭.p) fun _ => id

@[simp] theorem coe_toInt (c) : (𝔭.toInt c : ℚ_[𝔭.p]) = 𝔭.hom c := rfl

open Classical in
def residue (c : F) : ZMod 𝔭.p := if h : c ∈ 𝔭.ring then PadicInt.toZMod (𝔭.toInt ⟨c, h⟩) else 0

def resHom : 𝔭.ring →+* ZMod 𝔭.p := PadicInt.toZMod.comp 𝔭.toInt

def res : 𝓞 F →+* ZMod 𝔭.p := 𝔭.resHom.comp ((algebraMap (𝓞 F) F).codRestrict _ 𝔭.coe_mem)

theorem resHom_eq (c : 𝔭.ring) : 𝔭.resHom c = 𝔭.residue c := by simp [residue, resHom]
theorem res_eq (c : 𝓞 F) : 𝔭.res c = 𝔭.residue c := 𝔭.resHom_eq _

@[simp] theorem residue_intCast (m : ℤ) : 𝔭.residue m = m := by simpa using (𝔭.resHom_eq m).symm
@[simp] theorem residue_natCast (m : ℕ) : 𝔭.residue m = m := by simpa using 𝔭.residue_intCast m
@[simp] theorem residue_zero : 𝔭.residue 0 = 0 := by simpa using 𝔭.residue_intCast 0
@[simp] theorem residue_one : 𝔭.residue 1 = 1 := by simpa using 𝔭.residue_intCast 1

section
variable {𝔭} (ha : a ∈ 𝔭.ring) (hb : b ∈ 𝔭.ring)
include ha

theorem residue_neg : 𝔭.residue (-a) = -𝔭.residue a := by simpa only [resHom_eq] using! map_neg 𝔭.resHom ⟨a, ha⟩
theorem residue_pow (k : ℕ) : 𝔭.residue (a ^ k) = 𝔭.residue a ^ k := by simpa only [resHom_eq] using! map_pow 𝔭.resHom ⟨a, ha⟩ k

theorem residue_eq_zero : 𝔭.residue a = 0 ↔ ‖𝔭.hom a‖ < 1 := by
  rw [← 𝔭.resHom_eq ⟨a, ha⟩, resHom, RingHom.comp_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod]
  exact PadicInt.mem_nonunits

include hb
theorem residue_add : 𝔭.residue (a + b) = 𝔭.residue a + 𝔭.residue b := by simpa only [resHom_eq] using! map_add 𝔭.resHom ⟨a, ha⟩ ⟨b, hb⟩
theorem residue_sub : 𝔭.residue (a - b) = 𝔭.residue a - 𝔭.residue b := by simpa only [resHom_eq] using! map_sub 𝔭.resHom ⟨a, ha⟩ ⟨b, hb⟩
theorem residue_mul : 𝔭.residue (a * b) = 𝔭.residue a * 𝔭.residue b := by simpa only [resHom_eq] using! map_mul 𝔭.resHom ⟨a, ha⟩ ⟨b, hb⟩

end

variable {𝔭} in
theorem residue_sum {I : Type*} {S : Finset I} {f : I → F} (h : ∀ i ∈ S, f i ∈ 𝔭.ring) : 𝔭.residue (∑ i ∈ S, f i) = ∑ i ∈ S, 𝔭.residue (f i) := by
  induction S using cons_induction with
  | empty => simp
  | cons i S _ k => rw [forall_mem_cons] at h; rw [sum_cons, sum_cons, residue_add h.1 (sum_mem h.2), k h.2]

theorem residue_ne_zero : 𝔭.residue c ≠ 0 ↔ ‖𝔭.hom c‖ = 1 := by
  by_cases h : c ∈ 𝔭.ring
  · rw [Ne, residue_eq_zero h, not_lt]; exact (𝔭.mem_ring.1 h).ge_iff_eq
  · exact iff_of_false (by simp [residue, h]) fun e => h e.le

@[simp] theorem residue_inv (c : F) : 𝔭.residue c⁻¹ = (𝔭.residue c)⁻¹ := by
  by_cases h : ‖𝔭.hom c‖ = 1
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← residue_mul (by simp [mem_ring, h]) (𝔭.mem_ring.2 h.le), inv_mul_cancel₀ (by rintro rfl; simp at h), residue_one]
  · rw [not_not.1 (mt 𝔭.residue_ne_zero.1 h), inv_zero]; exact not_not.1 (mt 𝔭.residue_ne_zero.1 (by simpa))

theorem res_eq_zero {c : 𝓞 F} : 𝔭.res c = 0 ↔ ‖𝔭.hom c‖ < 1 := by rw [res_eq, residue_eq_zero (𝔭.coe_mem c)]

variable [NumberField F]

variable {𝔭} in
theorem exists_nat (h : c ∈ 𝔭.ring) (k : ℕ) : ∃ m < (𝔭.p : ℕ) ^ k, ∃ a ∈ 𝔭.ring, c = m + ((𝔭.p : ℕ) : F) ^ k * a := by
  obtain ⟨u, e⟩ := Ideal.mem_span_singleton.1 ((𝔭.toInt ⟨c, h⟩).appr_spec k)
  have z := 𝔭.p.2.ne_zero
  refine ⟨_, (𝔭.toInt ⟨c, h⟩).appr_lt k, (c - (𝔭.toInt ⟨c, h⟩).appr k) / (𝔭.p : ℕ) ^ k, ?_, by field_simp; ring⟩
  replace e := congrArg ((↑) : ℤ_[𝔭.p] → ℚ_[𝔭.p]) e
  push_cast [coe_toInt] at e
  rw [mem_ring, map_div₀, map_sub, map_pow, map_natCast, map_natCast, e, mul_div_cancel_left₀ _ (by simp [z])]; exact u.2

variable {𝔭} in
theorem residue_eq_iff (ha : a ∈ 𝔭.ring) (hb : b ∈ 𝔭.ring) : 𝔭.residue a = 𝔭.residue b ↔ ∃ c ∈ 𝔭.ring, a = b + (𝔭.p : ℕ) * c := by
  have z := 𝔭.p.2.pos
  refine ⟨fun e => ⟨(a - b) / (𝔭.p : ℕ), ?_, by have := z.ne'; field_simp; ring⟩, ?_⟩
  · rw [← sub_eq_zero, ← residue_sub ha hb, residue_eq_zero (sub_mem ha hb)] at e
    rw [mem_ring, map_div₀, map_natCast, norm_div, Padic.norm_p, div_le_one (by positivity)]
    simpa only [zpow_neg_one] using (Padic.norm_le_pow_iff_norm_lt_pow_add_one (𝔭.hom (a - b)) (-1)).2 (by simpa using e)
  · rintro ⟨c, h, rfl⟩
    simp [residue_add hb (mul_mem (natCast_mem ..) h), residue_mul (natCast_mem ..) h]

theorem tendsto_cofinite : Tendsto (p (F := F)) cofinite cofinite := .cofinite_of_finite_preimage_singleton fun q =>
  ((Set.finite_range (mk (F := F) q)).subset (by rintro ⟨_, f⟩ rfl; exact ⟨f, rfl⟩))

theorem tendsto_p : Tendsto (fun 𝔭 : FPrime F => (𝔭.p : ℕ)) cofinite atTop :=
  (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).comp tendsto_cofinite

theorem tendsto_real : Tendsto (fun 𝔭 : FPrime F => ((𝔭.p : ℕ) : ℝ)) cofinite atTop := tendsto_natCast_atTop_atTop.comp tendsto_p
theorem tendsto_log : Tendsto (fun 𝔭 : FPrime F => Real.log (𝔭.p : ℕ)) cofinite atTop := Real.tendsto_log_atTop.comp tendsto_real

theorem eventually_iff {P : FPrime F → Prop} : (∀ᶠ 𝔭 in cofinite, P 𝔭) ↔ ∀ᶠ B : ℝ in atTop, ∀ 𝔭 : FPrime F, B ≤ (𝔭.p : ℕ) → P 𝔭 :=
  ⟨fun h => ((eventually_cofinite.1 h).eventually_all.2 fun 𝔭 _ => eventually_gt_atTop ((𝔭.p : ℕ) : ℝ)).mono fun _ h 𝔭 l => by_contra fun n => (h 𝔭 n).not_ge l,
    fun h => h.exists.elim fun B => (tendsto_real.eventually_ge_atTop B).mono⟩

theorem eventually_over {P : FPrime F → Prop} (h : ∀ᶠ 𝔭 in cofinite, P 𝔭) : ∀ᶠ q in cofinite, ∀ f, P ⟨q, f⟩ :=
  ((eventually_cofinite.1 h).image p).eventually_cofinite_notMem.mono fun _ h _ => by_contra fun n => h ⟨_, n, rfl⟩

theorem eventually_mem (c : F) : ∀ᶠ 𝔭 : FPrime F in cofinite, c ∈ 𝔭.ring := by
  obtain ⟨d, z, int⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ _).2 (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
  filter_upwards [tendsto_p.eventually_gt_atTop d.natAbs] with 𝔭 l
  have u : 1 ≤ ‖(d : ℚ_[𝔭.p])‖ := not_lt.1 fun h => Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 z) l (Int.natCast_dvd.1 (Padic.norm_intCast_lt_one_iff.1 h))
  exact (le_mul_of_one_le_left (norm_nonneg _) u).trans (by simpa [mem_ring] using 𝔭.mem_of_isIntegral int)

theorem eventually_norm (z : c ≠ 0) : ∀ᶠ 𝔭 : FPrime F in cofinite, ‖𝔭.hom c‖ = 1 := by
  filter_upwards [eventually_mem c, eventually_mem c⁻¹] with 𝔭 a b
  rw [mem_ring, map_inv₀, norm_inv, inv_le_one₀ (by simpa)] at b; exact le_antisymm a b

theorem eventually_residue (z : c ≠ 0) : ∀ᶠ 𝔭 : FPrime F in cofinite, 𝔭.residue c ≠ 0 := (eventually_norm z).mono fun 𝔭 => 𝔭.residue_ne_zero.2

theorem eventually_res {c : 𝓞 F} (z : c ≠ 0) : ∀ᶠ 𝔭 : FPrime F in cofinite, 𝔭.res c ≠ 0 := by
  simpa only [res_eq] using eventually_residue (c := (c : F)) (by simpa)

variable (F)

def upTo (x : ℝ) : Finset (FPrime F) := (eventually_cofinite.1 (tendsto_real.eventually_gt_atTop x)).toFinset

def window (θ s : ℝ) : Finset (FPrime F) := {𝔭 ∈ upTo F (Real.exp (s + θ)) | Real.log (𝔭.p : ℕ) ∈ Set.Ico s (s + θ)}

variable {F 𝔭}

@[simp] theorem mem_upTo {x} : 𝔭 ∈ upTo F x ↔ (𝔭.p : ℕ) ≤ x := (Set.Finite.mem_toFinset _).trans not_lt

theorem mem_window {θ s} : 𝔭 ∈ window F θ s ↔ Real.log (𝔭.p : ℕ) ∈ Set.Ico s (s + θ) :=
  mem_filter.trans (and_iff_right_of_imp fun h => mem_upTo.2 (Real.le_exp_of_log_le h.2.le))

theorem sum_le_rat {S : Finset (FPrime F)} {T : Finset ℕ} {f : ℕ → ℝ} (h : ∀ 𝔭 ∈ S, (𝔭.p : ℕ) ∈ T) (z : ∀ q ∈ T, 0 ≤ f q) :
    ∑ 𝔭 ∈ S, f 𝔭.p ≤ finrank ℚ F * ∑ q ∈ T, f q := by
  classical
  rw [← sum_fiberwise_of_maps_to' h, mul_sum]
  refine sum_le_sum fun q m => ?_
  rw [sum_const, nsmul_eq_mul]; refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (z q m)
  obtain e | ⟨⟨r, _⟩, e⟩ := (S.filter fun 𝔭 => (𝔭.p : ℕ) = q).eq_empty_or_nonempty
  · simp [e]
  refine (card_le_card_of_surjOn (s := univ) (fun f : F →ₐ[ℚ] ℚ_[r] => mk r f.toRingHom) ?_).trans (by simpa using card_algHom_le_finrank ℚ F ℚ_[r])
  rintro ⟨r', f⟩ m
  obtain rfl : r' = r := Subtype.ext ((mem_filter.1 (mem_coe.1 m)).2.trans (mem_filter.1 e).2.symm)
  exact ⟨f.toRatAlgHom, by simp, rfl⟩

variable (𝔭 : FPrime F)

def place : Place F := ⟨RingHom.ker 𝔭.res, RingHom.ker_isPrime _, fun e => 𝔭.p.2.ne_zero (by simpa using e.le (x := ((𝔭.p : ℕ) : 𝓞 F)) (by simp))⟩

theorem mem_place {c} : c ∈ 𝔭.place.asIdeal ↔ 𝔭.res c = 0 := .rfl

@[simp] theorem pnorm_place : pnorm 𝔭.place = 𝔭.p :=
  (Nat.card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective 𝔭.res)).toEquiv).trans (Nat.card_zmod _)

theorem dvd_norm {c} (h : 𝔭.res c = 0) : ((𝔭.p : ℕ) : ℤ) ∣ Algebra.norm ℤ c := 𝔭.pnorm_place ▸ Ideal.absNorm_dvd_norm_of_mem (𝔭.mem_place.2 h)

end FPrime
end Grand
