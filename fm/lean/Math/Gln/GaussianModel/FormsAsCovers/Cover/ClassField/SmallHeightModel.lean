import Gln.GaussianModel.AllRanks.Heights.ShortVectors.IntegralJets
import Gln.GaussianModel.AllRanks.DegreeOnePrimes.PrimeDivisor

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations Maass RankTwoForms.Planes Filter Polynomial Finset Topology NumberField Grand Grand.Pencil
open GaussianFoundations.Motives (Qbar)

variable {K : Type} [Field K] [NumberField K] {B : Finset (𝓞 K)} {c : K} {Λ : ℕ} {A R : ℝ}

theorem exists_far (𝔭 : FPrime K) {β : Type} (S : Finset β) (a : β → K) (int : ∀ t ∈ S, a t ∈ 𝔭.ring) : ∃ s : ℕ, 1 ≤ 2 ^ #S * ∏ t ∈ S, ‖𝔭.hom (s - a t)‖ := by
  induction' e : #S using Nat.strong_induction_on with k ih generalizing S a
  subst e
  obtain rfl | ne := S.eq_empty_or_nonempty
  · simp
  have two := 𝔭.p.2.two_le
  obtain ⟨j, -, few⟩ := exists_le_of_sum_le (f := fun j => 𝔭.p * #{t ∈ S | 𝔭.residue (a t) = j}) (g := fun _ => #S) univ_nonempty
    (by rw [← mul_sum, ← card_eq_sum_card_fiberwise (by simp)]; simp)
  choose! b mem eq using fun t (m : t ∈ {t ∈ S | 𝔭.residue (a t) = j}) =>
    (FPrime.residue_eq_iff (int t (mem_filter.1 m).1) (natCast_mem _ j.val)).1 (by rw [FPrime.residue_natCast, (mem_filter.1 m).2]; simp)
  obtain ⟨s, h⟩ := ih _ (by nlinarith [ne.card_pos]) _ b mem rfl
  refine ⟨j.val + 𝔭.p * s, ?_⟩
  rw [← prod_filter_of_ne (p := fun t => 𝔭.residue (a t) = j) fun t m => not_imp_comm.1 fun n => 𝔭.residue_ne_zero.1 (by
      rw [FPrime.residue_sub (natCast_mem ..) (int t m), FPrime.residue_natCast]; simpa [sub_eq_zero] using Ne.symm n),
    prod_congr rfl (g := fun t => ((𝔭.p : ℕ) : ℝ)⁻¹ * ‖𝔭.hom (s - b t)‖) fun t m => by
      rw [eq t m, Nat.cast_add, add_sub_add_left_eq_sub, Nat.cast_mul, ← mul_sub, map_mul, norm_mul]; simp,
    prod_mul_distrib, prod_const, ← mul_assoc]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [inv_pow, le_mul_inv_iff₀ (by positivity), ← mul_pow]; norm_cast
  grw [← few, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_pow (by simp) _) _

structure Jets (B : Finset (𝓞 K)) (c : K) (Λ : ℕ) (A R : ℝ) : Prop where
  pos : 0 < #B
  depth_pos : 0 < Λ
  one_le : 1 ≤ A
  roots : ∀ a ∈ B, house (a : K) + 1 ≤ R
  house_le : house c ≤ (A / R) ^ #B
  jets (s : 𝓞 K) : ∃ g : (𝓞 K)[X], g.map (algebraMap _ K) = C c * ∏ a ∈ B, (C (Λ : K) * X + C (s : K) - C (a : K))

theorem Jets.one_le_radius (h : Jets B c Λ A R) : 1 ≤ R := let ⟨a, m⟩ := card_pos.1 h.pos; by linarith [h.roots a m, house_nonneg (a : K)]

theorem Jets.exists_jet (h : Jets B c Λ A R) (e : K →+* Qbar) (s : 𝓞 K) (k l : ℕ) :
    ∃ y : K, (taylor (e s) (Roots.rebase B (fun a => e a) (e c) (X ^ k))).coeff l * Λ ^ l = e y ∧ IsIntegral ℤ y ∧
      house y ≤ R ^ #B * (A * (1 + house (s : K) / R)) ^ k * Λ ^ l := by
  let P : K[X] := (C (Λ : K) * X + C (s : K)) ^ (k % #B) * (∏ a ∈ B, (C (Λ : K) * X + C (s : K) - C (a : K))) ^ (k / #B)
  refine ⟨c ^ (k / #B) * P.coeff l, ?_, ?_, house_le_iff.2 fun σ => ?_⟩
  · rw [← comp_C_mul_X_coeff, ← coeff_C_mul, ← coeff_map]
    congr 1; simp [P, Roots.rebase_pow, Roots.numer, Roots.poly, taylor_apply, Polynomial.prod_comp, Polynomial.map_prod]
  · obtain ⟨g, eq⟩ := h.jets s
    convert (((C (Λ : 𝓞 K) * X + C s) ^ (k % #B) * g ^ (k / #B)).coeff l).isIntegral_coe
    rw [← coeff_C_mul, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, eq]
    congr 1; simp [P, mul_pow, mul_left_comm]
  have ⟨R1, A1, s0⟩ := And.intro h.one_le_radius (And.intro h.one_le (house_nonneg (s : K)))
  have b := norm_coeff_prod_le (P := Λ) (E := house (s : K) + R) (.replicate (k % #B) (σ s) + (k / #B) • B.1.map fun a : 𝓞 K => σ s - σ a) (fun c m => by
    have := norm_embedding_le_house (s : K) σ
    obtain m | m := Multiset.mem_add.1 m
    · rw [Multiset.eq_of_mem_replicate m]; linarith
    · obtain ⟨a, n, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul m)
      linarith [h.roots a n, norm_embedding_le_house (a : K) σ, norm_sub_le (σ s) (σ a)]) l
  rw [show Multiset.prod _ = P.map σ by
    simp only [P, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod]
    simp [Multiset.map_nsmul, Multiset.prod_nsmul, add_sub_assoc], coeff_map] at b
  replace b : ‖σ (P.coeff l)‖ ≤ (house (s : K) + R) ^ k * Λ ^ l := by simpa [Nat.mod_add_div'] using b
  have : ((A / R) ^ #B) ^ (k / #B) * R ^ k ≤ R ^ #B * A ^ k := calc
    _ = R ^ (k % #B) * A ^ (#B * (k / #B)) := by
      rw [← pow_mul, div_pow, show R ^ k = R ^ (k % #B) * R ^ (#B * (k / #B)) by rw [← pow_add, Nat.mod_add_div]]; field_simp
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ R1 (k.mod_lt h.pos).le) (pow_le_pow_right₀ A1 (k.mul_div_le _)) (by positivity) (by positivity)
  grw [map_mul, norm_mul, map_pow, norm_pow, house_le_iff.1 h.house_le σ, b, mul_pow A, ← mul_assoc (R ^ #B), ← this,
    show house (s : K) + R = R * (1 + house (s : K) / R) by field_simp; ring, mul_pow]
  exact le_of_eq (by ring)

variable (K) in
theorem exists_round : ∃ E : ℝ, 2 ≤ E ∧ ∀ x : K, ∃ m : 𝓞 K, house (x - m) ≤ E := by
  refine ⟨max 2 (∑ i, house (integralBasis K i)), le_max_left .., fun x => ⟨∑ i, ⌊(integralBasis K).repr x i⌋ • RingOfIntegers.basis K i, le_max_of_le_right ?_⟩⟩
  nth_rw 1 [← (integralBasis K).sum_repr x]
  rw [RingOfIntegers.coe_eq_algebraMap, map_sum, ← sum_sub_distrib]
  refine (house_sum_le_sum_house ..).trans (sum_le_sum fun i _ => house_le_iff.2 fun σ => ?_)
  rw [map_zsmul, ← integralBasis_apply, ← Int.cast_smul_eq_zsmul ℚ, ← sub_smul, Int.self_sub_floor, Rat.smul_def, map_mul, norm_mul, map_ratCast, Complex.norm_ratCast]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_embedding_le_house _ σ)
  exact_mod_cast Int.abs_fract.trans_le (Int.fract_lt_one _).le

variable (K) in
theorem exists_unit : ∃ E : ℝ, ∀ {B : Finset (𝓞 K)} {c Λ A R}, Binomial B c Λ A R → ∀ 𝔭 : FPrime K, ∃ c', Jets B c' Λ (E * A) R ∧ ‖𝔭.hom c'‖ = 1 := by
  obtain ⟨E, two, round⟩ := exists_round K
  refine ⟨E, fun {B c Λ A R} h 𝔭 => ?_⟩
  suffices ∃ (u v : 𝓞 K) (x : K), u * c + v = x * c ∧ house x ≤ E ^ #B ∧ ‖𝔭.hom (x * c)‖ = 1 by
    obtain ⟨u, v, x, e, small, unit⟩ := this
    refine ⟨_, ⟨h.pos, h.depth_pos, by nlinarith [h.one_le], h.roots, ?_, fun s => ?_⟩, unit⟩
    · rw [mul_div_assoc, mul_pow]; exact (house_mul_le ..).trans (mul_le_mul small h.house_le (house_nonneg _) (by positivity))
    obtain ⟨g, eq⟩ := h.jets s
    refine ⟨C u * g + C v * ∏ a ∈ B, (C (Λ : 𝓞 K) * X + C s - C a), ?_⟩
    rw [← e]; simp [eq, Polynomial.map_prod]; ring
  obtain lt | le := lt_or_ge ‖𝔭.hom c‖ 1
  · obtain ⟨m, near⟩ := round c⁻¹
    have e : (-m : 𝓞 K) * c + (1 : 𝓞 K) = (c⁻¹ - m) * c := by simp [sub_mul, h.ne_zero]; ring
    have : ‖𝔭.hom ((-m : 𝓞 K) * c)‖ < 1 := by rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (𝔭.mem_ring.1 (𝔭.coe_mem _))).trans_lt lt
    refine ⟨_, _, _, e, near.trans (le_self_pow₀ (by linarith) h.pos.ne'), ?_⟩
    rw [← e, map_add, Padic.add_eq_max_of_ne (by simpa using this.ne)]; simpa using this.le
  obtain ⟨m, e⟩ : ∃ m : ℕ, ‖𝔭.hom c‖ = ((𝔭.p : ℕ) : ℝ) ^ m := by
    rw [Padic.norm_eq_zpow_neg_valuation (by simpa using h.ne_zero)] at le ⊢
    obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le ((one_le_zpow_iff_right₀ (mod_cast 𝔭.p.2.one_lt)).1 le)
    exact ⟨m, by rw [e, zpow_natCast]⟩
  refine ⟨((𝔭.p : ℕ) ^ m : ℕ), 0, ((𝔭.p : ℕ) ^ m : ℕ), by simp, house_le_iff.2 fun σ => ?_, by simp [e, 𝔭.p.2.ne_zero]⟩
  obtain ⟨s, far⟩ := exists_far 𝔭 B (↑) fun _ _ => 𝔭.coe_mem _
  obtain ⟨g, eq⟩ := h.jets s
  have : ‖𝔭.hom c‖ * ∏ t ∈ B, ‖𝔭.hom (s - t)‖ ≤ 1 := by
    rw [← norm_prod, ← norm_mul, ← map_prod, ← map_mul, ← 𝔭.mem_ring]
    convert 𝔭.coe_mem (g.coeff 0)
    rw [RingOfIntegers.coe_eq_algebraMap, ← coeff_map, eq, coeff_zero_eq_eval_zero]; simp [eval_prod]
  rw [map_natCast, norm_natCast, Nat.cast_pow, ← e]
  refine le_trans ?_ (pow_le_pow_left₀ zero_le_two two _)
  nlinarith [show (0 : ℝ) < 2 ^ #B by positivity]

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear]

def KeepsAt (W : AllFields τ L) (e : K →+* Qbar) (𝔭 : FPrime K) (u : L.Map Unit Unit) : Prop :=
  ∀ {V : L.Div} {r : ℝ}, PosDiv V → V ≤ r • 𝔭.div W e → ∀ Z Z', distAt V (u.image Z) (u.image Z') ≤ distAt V Z Z'

open Roots in
theorem exists_inverse (F : RankTwoForms.Planes.Frame W Q) (e : K →+* Qbar) {𝔭 : FPrime K} (pos : 0 < #B) (unit : ‖𝔭.hom c‖ = 1) :
    letI v := F.oper Unit Unit fun _ => rebase B (fun a : 𝓞 K => e a) (e c)
    Function.Injective v ∧ ∃ u : L.Map Unit Unit, Function.Bijective u ∧ On F.sites u.graph ∧ (∀ Y, u.image Y = v.preimage Y) ∧ KeepsAt W e 𝔭 u := by
  have ab := digits_mul (Q := Q) (r := fun a : 𝓞 K => e a) (c := e c) pos (by simp; rintro rfl; simp at unit)
  have ba (i) := mul_eq_one_comm.1 (ab i)
  have inv {a b} (p : Entries Adm a) (q : Entries Adm b) (e : ∀ i, a i * b i = 1) (x) : F.act a (F.act b x) = x := by
    simpa [e, F.act_one] using (DFunLike.congr_fun (F.act_mul p q) x).symm
  have a : Entries Adm (digits B (fun a : 𝓞 K => e a) (e c) Q) := entries_digits (fun _ => .adm _) (.adm _)
  have b := (adm_rebase (B := B) (r := fun a : 𝓞 K => e a) (c := e c)).entries (k := Q) (n := Q) Width.Linear.short
  have l : Function.LeftInverse _ _ := inv a b ab
  have k : Function.LeftInverse _ _ := inv b a ba
  rw [F.oper_eq_act]
  refine ⟨l.injective, _, ⟨k.injective, l.surjective⟩, F.on_act a, fun Y => ?_, fun {V r} v d => ?_⟩
  · ext x; rw [Lin.Map.mem_image, Lin.Map.mem_preimage]
    exact ⟨fun ⟨y, m, e⟩ => by rwa [← e, k], fun m => ⟨_, m, l x⟩⟩
  have := FPrime.fact_infty v.nonneg d
  have P {x : K} (i : ‖𝔭.hom x‖ ≤ 1) : Powers (W.Integral V) (e x) := FPrime.powers v.nonneg d i
  exact distAt_image_le v (F.reduces_act (entries_digits (fun a => P (𝔭.coe_mem a)) (by simpa using P (x := c⁻¹) (by simp [unit]))))
    (F.reduces_act ((isOper_rebase (fun a => P (𝔭.coe_mem a)) (P unit.le)).entries Width.Linear.short)) k

variable (K) in
theorem exists_small_at : ∃ C : ℝ, 1 ≤ C ∧ ∀ {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} [Q.Linear]
    (F : RankTwoForms.Planes.Frame W Q) (e : K →+* Qbar) (𝔭 : FPrime K) {M : ℝ}, 1 ≤ M → ∃ u : L.Map Unit Unit, Function.Bijective u ∧ On F.sites u.graph ∧ KeepsAt W e 𝔭 u ∧
      ∀ {α : Type} (w) (S : Finset α) (s : α → 𝓞 K) (ψ : α → ℝ), Set.InjOn s S → (∀ t ∈ S, 0 ≤ ψ t) →
        Bdl (u.image (F.model w S (fun t => e (s t)) ψ)) ∧ ht (u.image (F.model w S (fun t => e (s t)) ψ)) ≤
          C * Q.scale * ∑ t ∈ S, ψ t * (M * ψ t + Real.log (2 + house (s t : K) ^ Module.finrank ℚ K / M)) := by
  obtain ⟨D, A, binomial⟩ := exists_binomial K
  obtain ⟨E, unit⟩ := exists_unit K
  have d0 : Module.finrank ℚ K ≠ 0 := Module.finrank_pos.ne'
  generalize Module.finrank ℚ K = d at *
  obtain ⟨C, c₁, c₂, c₃⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (10 * (D * 2 : ℝ) ^ d)).and (eventually_ge_atTop (2 * (E * A).log + 1)))).exists
  refine ⟨C, c₁, fun {τ L _ W Q _} F e 𝔭 M one => ?_⟩
  obtain ⟨x, x1, rfl⟩ : ∃ x ≥ (1 : ℝ), x ^ d = M := ⟨_, Real.one_le_rpow one (by positivity), Real.rpow_inv_natCast_pow (by positivity) d0⟩
  obtain ⟨B, c, R, large, h⟩ := binomial ⌈x⌉₊ (by positivity)
  obtain ⟨c, h, unit⟩ := unit h 𝔭
  have top : 10 * ((D * ⌈x⌉₊) ^ d : ℕ) ≤ C * x ^ d := by
    push_cast; grw [← c₂, Nat.ceil_le_two_mul (by linarith), ← mul_assoc, mul_pow _ x, mul_assoc]
  generalize (D * ⌈x⌉₊) ^ d = Y at h top
  generalize E * A = A at h c₃
  have ⟨R1, A1⟩ := And.intro h.one_le_radius h.one_le
  obtain ⟨inj, u, bij, on, eq, keeps⟩ := exists_inverse F e h.pos unit
  refine ⟨u, bij, on, keeps, fun w S s ψ distinct z => ?_⟩
  rw [eq, mul_sum]
  refine ⟨Roots.bundle_preimage₂ F F.bdl_monomialModel, (Roots.ht_preimage_model F inj w S ψ ((e.injective.comp RingOfIntegers.coe_injective).comp_injOn distinct)).trans
    (sum_le_sum fun t m => ?_)⟩
  have ⟨s0, ψ0, Q0⟩ := And.intro (house_nonneg (s t : K)) (And.intro (z t m) Q.scale_nonneg)
  refine (Roots.ht_preimage_kernel F e _ h.depth_pos (by positivity) (one_le_mul_of_one_le_of_one_le A1 (le_add_of_nonneg_right (by positivity))) ψ0
    (h.exists_jet e (s t))).trans ?_
  generalize house (s t : K) = y at s0
  have l₁ : Real.log Y.lcmUpto ≤ C * x ^ d := by
    grw [← top, ← Chebyshev.psi_eq_log_lcmUpto, Chebyshev.psi_le_const_mul_self (by positivity)]; gcongr; linarith [Real.log_le_self zero_le_four]
  have l₂ : Real.log 2 ≤ Real.log (2 + y ^ d / x ^ d) := by gcongr; simp; positivity
  have l₃ : Real.log (1 + y / R) ≤ Real.log (2 + y ^ d / x ^ d) := Real.log_le_log (by positivity) (by
    grw [← (Nat.le_ceil x).trans large, ← div_pow]
    obtain l | l := le_total (y / x) 1
    · linarith [show 0 ≤ (y / x) ^ d by positivity]
    · linarith [le_self_pow₀ l d0])
  have l₄ : Real.log (A * (1 + y / R)) ≤ C * Real.log (2 + y ^ d / x ^ d) := by
    rw [Real.log_mul (by positivity) (by positivity)]; nlinarith [Real.log_two_gt_d9, Real.log_nonneg A1]
  grw [l₁, l₄]; exact le_of_eq (by ring)

end FormsAsCovers.Cover.ClassField
