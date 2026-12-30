import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_adj
open ArtinGalois.Pair
section one
variable {F : Type} [Field F] [NumberField F]

theorem one_lt_residueCard₁₈ (v : RamanujanSelberg.Pl F) : 1 < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
theorem qpos (v : RamanujanSelberg.Pl F) : 0 < RamanujanSelberg.q v := one_pos.trans (one_lt_residueCard₁₈ v)

def wt (a : Dat F) (x : ℝ) (p : RamanujanSelberg.Pl F × ℕ) : ℝ :=
  ‖a p.1 (p.2 + 1)‖ ^ 2 / ((p.2 + 1 : ℝ) * RamanujanSelberg.q p.1 ^ ((p.2 + 1 : ℝ) * (1 + x)))

theorem wt_nn (a : Dat F) (x : ℝ) (p : RamanujanSelberg.Pl F × ℕ) : 0 ≤ wt a x p := by
  have := qpos p.1
  unfold wt; positivity

theorem norm_term (a a' : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) : ‖term a a' z p‖ =
    ‖a p.1 (p.2 + 1)‖ * ‖a' p.1 (p.2 + 1)‖ / ((p.2 + 1 : ℝ) * RamanujanSelberg.q p.1 ^ ((p.2 + 1 : ℝ) * (1 + z.re))) := by
  rw [term, norm_div, norm_mul, norm_mul, norm_star, Complex.norm_cpow_eq_rpow_re_of_pos (qpos p.1)]
  have h : ‖(p.2 + 1 : ℂ)‖ = (p.2 + 1 : ℝ) := by
    exact_mod_cast RCLike.norm_natCast (K := ℂ) (p.2 + 1)
  rw [h]
  simp [Complex.mul_re]

theorem term_self (a : Dat F) (x : ℝ) (p : RamanujanSelberg.Pl F × ℕ) : term a a x p = (wt a x p : ℂ) := by
  have h := qpos p.1
  unfold term wt
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast [Complex.ofReal_cpow h.le]
  rfl

theorem norm_self (a : Dat F) (x : ℝ) (p : RamanujanSelberg.Pl F × ℕ) : ‖term a a x p‖ = wt a x p := by
  rw [term_self, Complex.norm_real, Real.norm_of_nonneg (wt_nn a x p)]

theorem conv_iff (a : Dat F) : Conv a ↔ ∀ x : ℝ, 0 < x → Summable (wt a x) := by
  simp only [Conv, norm_self]

theorem Z_self (a : Dat F) (x : ℝ) : (Z a a x).re = ∑' p, wt a x p := by
  simp only [Z, term_self, ← Complex.ofReal_tsum, Complex.ofReal_re]

theorem norm_term_le (a a' : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) : ‖term a a' z p‖ ≤ wt a z.re p + wt a' z.re p := by
  have := qpos p.1
  rw [norm_term, wt, wt, ← add_div]
  gcongr
  nlinarith [norm_nonneg (a p.1 (p.2 + 1)), norm_nonneg (a' p.1 (p.2 + 1))]

theorem summable_term {a a' : Dat F} (ha : Conv a) (ha' : Conv a') {z : ℂ} (hz : 0 < z.re) : Summable (term a a' z) :=
  Summable.of_norm_bounded (((conv_iff a).1 ha _ hz).add ((conv_iff a').1 ha' _ hz)) (norm_term_le a a' z)

end one

section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

variable (F) in
def fd (w : RamanujanSelberg.Pl K) : ℕ := w.asIdeal.inertiaDeg (𝓞 F)

theorem fd_pos (w : RamanujanSelberg.Pl K) : 0 < fd F w := Ideal.inertiaDeg_pos _ _

open RamanujanSelberg.CuspFormVectorClauses in
theorem sum_ramificationIdx_mul_inertiaDeg_over (v : RamanujanSelberg.Pl F) : ∑ w ∈ (finite_setOf_under_eq₂ (K := K) v).toFinset,
    w.asIdeal.ramificationIdx (𝓞 F) * fd F w = Module.finrank F K := by
  have := v.isMaximal
  let _ : Fintype (v.asIdeal.primesOver (𝓞 K)) := (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).fintype
  let _ := (finite_setOf_under_eq₂ (K := K) v).fintype
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal,
    Finset.sum_subtype (p := (· ∈ {w : P K | w.under (𝓞 F) = v})) _ (fun _ => Set.Finite.mem_toFinset _)]
  refine Fintype.sum_equiv (ovE v) _ _ fun w => ?_
  rfl

variable (F) in
def Φ (x : RamanujanSelberg.Pl K × ℕ) : RamanujanSelberg.Pl F × ℕ := (x.1.under (𝓞 F), fd F x.1 * (x.2 + 1) - 1)

theorem Φ_succ (x : RamanujanSelberg.Pl K × ℕ) : (Φ F x).2 + 1 = fd F x.1 * (x.2 + 1) := by
  have : 0 < fd F x.1 * (x.2 + 1) := Nat.mul_pos (fd_pos x.1) (Nat.succ_pos _)
  unfold Φ; dsimp only; omega

variable (K) in
def placesOverDegreeDvd (v : RamanujanSelberg.Pl F) (m : ℕ) : Finset (RamanujanSelberg.Pl K) :=
  (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset.filter fun w => fd F w ∣ m

variable (K) in
def fib (p : RamanujanSelberg.Pl F × ℕ) : Finset (RamanujanSelberg.Pl K × ℕ) :=
  (placesOverDegreeDvd K p.1 (p.2 + 1)).image fun w => (w, (p.2 + 1) / fd F w - 1)

theorem mem_fib {p : RamanujanSelberg.Pl F × ℕ} {x : RamanujanSelberg.Pl K × ℕ} : x ∈ fib K p ↔ Φ F x = p := by
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨hv, hd⟩ := Finset.mem_filter.1 hw
    obtain ⟨k, hk⟩ := hd
    have hv' : w.under (𝓞 F) = p.1 := by simpa using hv
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at hk
      · exact h
    refine Prod.ext hv' ?_
    simp only [Φ, hk, Nat.mul_div_cancel_left _ (fd_pos (F := F) w)]
    rw [Nat.sub_add_cancel hk0, ← hk]
    omega
  · rintro rfl
    refine Finset.mem_image.2 ⟨x.1, Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
    · simp [Φ]
    · rw [Φ_succ]; exact dvd_mul_right _ _
    · rw [Φ_succ, Nat.mul_div_cancel_left _ (fd_pos (F := F) x.1)]
      simp

theorem sum_fib {M : Type} [AddCommMonoid M] (p : RamanujanSelberg.Pl F × ℕ) (g : RamanujanSelberg.Pl K × ℕ → M) :
    ∑ x ∈ fib K p, g x = ∑ w ∈ placesOverDegreeDvd K p.1 (p.2 + 1), g (w, (p.2 + 1) / fd F w - 1) :=
  Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).1

theorem fib_fd (p : RamanujanSelberg.Pl F × ℕ) : ∑ x ∈ fib K p, (fd F x.1 : ℝ) ≤ Module.finrank F K := by
  rw [sum_fib, ← sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) p.1, Nat.cast_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun w => fd F w ∣ p.2 + 1) _) fun _ _ _ => Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun w _ => ?_
  exact_mod_cast Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)

variable (F K) in
def eqv : (Σ p : RamanujanSelberg.Pl F × ℕ, {x // x ∈ fib K p}) ≃ RamanujanSelberg.Pl K × ℕ :=
  (Equiv.sigmaCongrRight fun p => Equiv.subtypeEquivRight fun _ => mem_fib (K := K) (p := p)).trans (Equiv.sigmaFiberEquiv (Φ F))

theorem tsum_fib {g : RamanujanSelberg.Pl K × ℕ → ℂ} (hg : Summable g) : ∑' p : RamanujanSelberg.Pl F × ℕ, ∑ x ∈ fib K p, g x = ∑' x, g x :=
  (((eqv F K).hasSum_iff.2 hg.hasSum).sigma fun p => (fib K p).hasSum g).tsum_eq

theorem push_le {g : RamanujanSelberg.Pl K × ℕ → ℝ} {h : RamanujanSelberg.Pl F × ℕ → ℝ} {C : ℝ} (hg : ∀ x, 0 ≤ g x) (hh : Summable h)
    (hb : ∀ p, ∑ x ∈ fib K p, g x ≤ C * h p) : Summable g ∧ ∑' x, g x ≤ C * ∑' p, h p := by
  have e : ∀ p : RamanujanSelberg.Pl F × ℕ, ∑' x : {x // x ∈ fib K p}, g x = ∑ x ∈ fib K p, g x := fun p => Finset.tsum_subtype _ g
  have hs : Summable fun p => ∑ x ∈ fib K p, g x :=
    Summable.of_nonneg_of_le (fun p => Finset.sum_nonneg fun x _ => hg x) hb (hh.mul_left C)
  have h1 : Summable g := (eqv F K).summable_iff.1 ((summable_sigma_of_nonneg fun _ => hg _).2
    ⟨fun p => ((fib K p).hasSum g).summable, hs.congr fun p => (e p).symm⟩)
  refine ⟨h1, ?_⟩
  rw [← (((eqv F K).hasSum_iff.2 h1.hasSum).sigma fun p => (fib K p).hasSum g).tsum_eq, ← tsum_mul_left]
  exact hs.tsum_le_tsum hb (hh.mul_left C)

theorem q_under (w : RamanujanSelberg.Pl K) : RamanujanSelberg.q w = RamanujanSelberg.q (w.under (𝓞 F)) ^ fd F w := by
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have e := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 F) (w.under (𝓞 F)).asIdeal w.asIdeal
  unfold RamanujanSelberg.q
  rw [← e]; push_cast; rfl

theorem den_c (z : ℂ) (x : RamanujanSelberg.Pl K × ℕ) :
    ((Φ F x).2 + 1 : ℂ) * ((RamanujanSelberg.q (Φ F x).1 : ℝ) : ℂ) ^ (((Φ F x).2 + 1 : ℂ) * (1 + z)) =
      (fd F x.1 : ℂ) * ((x.2 + 1 : ℂ) * ((RamanujanSelberg.q x.1 : ℝ) : ℂ) ^ ((x.2 + 1 : ℂ) * (1 + z))) := by
  have h : ((Φ F x).2 + 1 : ℂ) = (fd F x.1 : ℂ) * (x.2 + 1) := by exact_mod_cast Φ_succ (F := F) x
  have hq := qpos (x.1.under (𝓞 F))
  have h1 : (((RamanujanSelberg.q (x.1.under (𝓞 F)) ^ fd F x.1 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hq _).ne'
  rw [h, q_under (F := F) x.1, mul_assoc]
  congr 2
  show ((RamanujanSelberg.q (x.1.under (𝓞 F)) : ℝ) : ℂ) ^ _ = _
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'),
    ← Complex.ofReal_log hq.le, ← Complex.ofReal_log (pow_pos hq _).le, Real.log_pow]
  push_cast
  ring_nf

theorem den_r (y : ℝ) (x : RamanujanSelberg.Pl K × ℕ) :
    ((Φ F x).2 + 1 : ℝ) * RamanujanSelberg.q (Φ F x).1 ^ (((Φ F x).2 + 1 : ℝ) * y) =
      (fd F x.1 : ℝ) * ((x.2 + 1 : ℝ) * RamanujanSelberg.q x.1 ^ ((x.2 + 1 : ℝ) * y)) := by
  have h : ((Φ F x).2 + 1 : ℝ) = (fd F x.1 : ℝ) * (x.2 + 1) := by exact_mod_cast Φ_succ (F := F) x
  rw [h, q_under (F := F) x.1, mul_assoc, ← Real.rpow_natCast _ (fd F x.1), ← Real.rpow_mul (qpos _).le, ← mul_assoc (fd F x.1 : ℝ) _ y]
  rfl

theorem res_fib (a : Dat F) {p : RamanujanSelberg.Pl F × ℕ} {x : RamanujanSelberg.Pl K × ℕ} (h : x ∈ fib K p) :
    res K a x.1 (x.2 + 1) = a p.1 (p.2 + 1) := by
  obtain rfl := mem_fib.1 h
  rw [Φ_succ]; rfl

theorem ind_eq (b : Dat K) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    ind F b v m = ∑ w ∈ placesOverDegreeDvd K v m, (fd F w : ℂ) * b w (m / fd F w) := by
  rw [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v), placesOverDegreeDvd, Finset.sum_filter]
  rfl

theorem ind_fib (b : Dat K) (p : RamanujanSelberg.Pl F × ℕ) :
    ind F b p.1 (p.2 + 1) = ∑ x ∈ fib K p, (fd F x.1 : ℂ) * b x.1 (x.2 + 1) := by
  rw [ind_eq, sum_fib]
  refine Finset.sum_congr rfl fun w hw => ?_
  have h : 0 < (p.2 + 1) / fd F w :=
    Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (Finset.mem_filter.1 hw).2) (fd_pos w)
  rw [show (w, (p.2 + 1) / fd F w - 1).2 + 1 = (p.2 + 1) / fd F w by dsimp only; omega]

theorem term_ind (b : Dat K) (a : Dat F) (z : ℂ) (p : RamanujanSelberg.Pl F × ℕ) :
    term (ind F b) a z p = ∑ x ∈ fib K p, term b (res K a) z x := by
  rw [term, ind_fib, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [term, res_fib a hx]
  obtain rfl := mem_fib.1 hx
  rw [den_c, mul_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (fd_pos x.1).ne')]

theorem wt_res (a : Dat F) (y : ℝ) {p : RamanujanSelberg.Pl F × ℕ} {x : RamanujanSelberg.Pl K × ℕ} (h : x ∈ fib K p) :
    wt (res K a) y x = (fd F x.1 : ℝ) * wt a y p := by
  rw [wt, wt, res_fib a h]
  obtain rfl := mem_fib.1 h
  rw [den_r, ← mul_div_assoc, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (fd_pos x.1).ne')]

theorem wt_ind (b : Dat K) (y : ℝ) (p : RamanujanSelberg.Pl F × ℕ) :
    wt (ind F b) y p ≤ Module.finrank F K * ∑ x ∈ fib K p, wt b y x := by
  have hq := qpos p.1
  have e : ∑ x ∈ fib K p, wt b y x = (∑ x ∈ fib K p, (fd F x.1 : ℝ) * ‖b x.1 (x.2 + 1)‖ ^ 2) /
      ((p.2 + 1 : ℝ) * RamanujanSelberg.q p.1 ^ ((p.2 + 1 : ℝ) * (1 + y))) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain rfl := mem_fib.1 hx
    rw [den_r, mul_div_mul_left _ _ (Nat.cast_ne_zero.2 (fd_pos x.1).ne')]
    rfl
  rw [e, ← mul_div_assoc, wt, ind_fib]
  gcongr
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fib_fd p) (Finset.sum_nonneg fun x _ => by positivity))
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => by positivity) (fun x _ => by positivity) fun x _ => ?_
  rw [norm_mul, RCLike.norm_natCast]
  exact le_of_eq (by ring)

theorem res_bd {a : Dat F} (ha : Conv a) {y : ℝ} (hy : 0 < y) :
    Summable (wt (res K a) y) ∧ ∑' x, wt (res K a) y x ≤ Module.finrank F K * ∑' p, wt a y p := by
  refine push_le (wt_nn _ y) ((conv_iff a).1 ha y hy) fun p => ?_
  rw [Finset.sum_congr rfl fun x hx => wt_res a y hx, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (fib_fd p) (wt_nn a y p)

theorem res_conv {a : Dat F} (ha : Conv a) : Conv (res K a) :=
  (conv_iff _).2 fun _ hy => (res_bd ha hy).1

theorem ind_bd {b : Dat K} (hb : Conv b) {y : ℝ} (hy : 0 < y) :
    Summable (wt (ind F b) y) ∧ ∑' p, wt (ind F b) y p ≤ Module.finrank F K * ∑' x, wt b y x := by
  have h1 := (conv_iff b).1 hb y hy
  have h2 := ((eqv F K).hasSum_iff.2 h1.hasSum).sigma fun p => (fib K p).hasSum (wt b y)
  have h3 := h2.summable.mul_left (Module.finrank F K : ℝ)
  have h4 : Summable (wt (ind F b) y) := Summable.of_nonneg_of_le (wt_nn _ y) (wt_ind b y) h3
  refine ⟨h4, (h4.tsum_le_tsum (wt_ind b y) h3).trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, h2.tsum_eq]

theorem ind_Z {b : Dat K} {a : Dat F} {z : ℂ} (hb : Conv b) (ha : Conv a) (hz : 0 < z.re) :
    Z (ind F b) a z = Z b (res K a) z := by
  rw [Z, Z, tsum_congr (term_ind b a z), tsum_fib (summable_term hb (res_conv ha) hz)]

theorem ind_mul (b : Dat K) (a : Dat F) (v : RamanujanSelberg.Pl F) (m : ℕ) :
    ind F (b * res K a) v m = ind F b v m * a v m := by
  rw [ind_eq, ind_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  obtain ⟨hv, hd⟩ := Finset.mem_filter.1 hw
  have hv' : w.under (𝓞 F) = v := by simpa using hv
  have e : res K a w (m / fd F w) = a v m := by
    show a (w.under (𝓞 F)) (fd F w * (m / fd F w)) = a v m
    rw [hv', Nat.mul_div_cancel' hd]
  simp only [Pi.mul_apply, e, mul_assoc]

end two
end ArtinGaloisProofs.e_adj
