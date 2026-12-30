import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.KummerClasses
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LevelTwoTraces
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PrimeDegreeInertia
open PadicHodge IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime]

theorem deg_one : Deg (1 : PadicHodge.Γ p) 0 0 := fun x _ => by simp

theorem deg_mul {g h : PadicHodge.Γ p} {a b c d : ℕ} (hg : Deg g a b) (hh : Deg h c d) :
    Deg (g * h) (a + c) (b + d) := fun x hx => by
  have powd : ∀ (y z : PadicHodge.Qp p) (k : ℕ), ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → ‖y - z‖ < 1 → ‖y ^ k - z ^ k‖ < 1 := by
    intro y z k hy hz hyz
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show y ^ (k + 1) - z ^ (k + 1) = y * (y ^ k - z ^ k) + (y - z) * z ^ k by ring]
      refine TotallyRealModularity.FontaineLaffaille.h.norm_add_lt_of_lt₃ ?_ ?_
      · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hy).trans_lt ih
      · rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans_lt hyz
  have n1 : ∀ k, ‖x ^ k‖ ≤ 1 := fun k => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have hk : ∀ k, ‖h x ^ k‖ ≤ 1 := fun k => by rw [norm_pow, norm_gal]; exact pow_le_one₀ (norm_nonneg _) hx
  have a1 : ‖g (h x ^ p ^ d - x ^ p ^ c)‖ < 1 := by rw [norm_gal]; exact hh x hx
  rw [map_sub, map_pow, map_pow] at a1
  have a2 := powd (g (h x) ^ p ^ d) (g x ^ p ^ c) (p ^ b) (by rw [← map_pow, norm_gal]; exact hk _)
    (by rw [← map_pow, norm_gal]; exact n1 _) a1
  have a3 := powd (g x ^ p ^ b) (x ^ p ^ a) (p ^ c) (by rw [← map_pow, norm_gal]; exact n1 _) (n1 _) (hg x hx)
  simp only [← pow_mul, ← pow_add] at a2 a3
  rw [AlgEquiv.mul_apply]
  rw [add_comm b c] at a3
  have := TotallyRealModularity.FontaineLaffaille.h.norm_add_lt_of_lt₃ a2 a3
  rw [sub_add_sub_cancel, add_comm d b] at this
  exact this

theorem deg_inv {g : PadicHodge.Γ p} {a b : ℕ} (hg : Deg g a b) : Deg g⁻¹ b a := fun x hx => by
  have := hg (g⁻¹ x) (by rwa [norm_gal])
  rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, ← norm_neg, neg_sub] at this
  exact this

theorem deg0_mul {g h : PadicHodge.Γ p} (hg : Deg g 0 0) (hh : Deg h 0 0) : Deg (g * h) 0 0 := by
  have := deg_mul hg hh
  rwa [Nat.add_zero] at this

theorem deg0_inv {g : PadicHodge.Γ p} (hg : Deg g 0 0) : Deg g⁻¹ 0 0 := deg_inv hg

theorem root_comm {z : PadicHodge.Qp p} {m : ℕ} (m0 : m ≠ 0) (hz : z ^ m = 1) (g h : PadicHodge.Γ p) : g (h z) = h (g z) := by
  have : NeZero m := ⟨m0⟩
  obtain ⟨ζ, hζ⟩ := TotallyRealModularity.FontaineLaffaille.h.prim (p := p) m0
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  obtain ⟨a, -, ha⟩ := hζ.eq_pow_of_pow_eq_one (show (g ζ) ^ m = 1 by rw [← map_pow, hζ.pow_eq_one, map_one])
  obtain ⟨b, -, hb⟩ := hζ.eq_pow_of_pow_eq_one (show (h ζ) ^ m = 1 by rw [← map_pow, hζ.pow_eq_one, map_one])
  simp only [map_pow, ← ha, ← hb, ← pow_mul]
  simp only [mul_comm, mul_left_comm]

theorem comm_fix {z : PadicHodge.Qp p} {m : ℕ} (m0 : m ≠ 0) (hz : z ^ m = 1) (g h : PadicHodge.Γ p) :
    (g * h * g⁻¹ * h⁻¹) z = z := by
  simp only [AlgEquiv.mul_apply]
  rw [root_comm (z := g⁻¹ (h⁻¹ z)) m0 (by rw [← map_pow, ← map_pow, hz, map_one, map_one]) g h]
  rw [← AlgEquiv.mul_apply g, mul_inv_cancel, AlgEquiv.one_apply, ← AlgEquiv.mul_apply, mul_inv_cancel,
    AlgEquiv.one_apply]

theorem comm_deg (g h : PadicHodge.Γ p) : Deg (g * h * g⁻¹ * h⁻¹) 0 0 :=
  TotallyRealModularity.FontaineLaffaille.h.deg_of' fun _ ⟨_, hn, hw⟩ => comm_fix (TotallyRealModularity.FontaineLaffaille.h.n0 hn) hw g h

theorem fix_q {g : PadicHodge.Γ p} (hg : Deg g 0 0) {z : PadicHodge.Qp p} {q : ℕ} (q1 : 1 ≤ q) (hq : (q - 1).Coprime p)
    (hz : z ^ q = z) : g z = z := by
  rcases eq_or_ne z 0 with rfl | z0
  · exact map_zero g
  have e : z ^ (q - 1) = 1 := mul_right_cancel₀ z0 (by rw [← pow_succ, Nat.sub_add_cancel q1, hz, one_mul])
  have t : TotallyRealModularity.FontaineLaffaille.h.Tm z := ⟨_, hq, e⟩
  refine TotallyRealModularity.FontaineLaffaille.h.sep (t.g g) t ?_
  simpa using hg z t.n.le

theorem mover {x ζ : PadicHodge.Qp p} {e : ℕ} (he : p ≤ e) (hx : ‖x‖ ^ e = ‖(p : PadicHodge.Qp p)‖) (hζ : IsPrimitiveRoot ζ p) :
    ∃ g : PadicHodge.Γ p, Deg g 0 0 ∧ g ζ = ζ ∧ g x ≠ x := by
  classical
  by_contra hc
  push Not at hc
  have q0 : 0 < ‖(p : PadicHodge.Qp p)‖ := TotallyRealModularity.FontaineLaffaille.h.np0
  have q1 : ‖(p : PadicHodge.Qp p)‖ < 1 := TotallyRealModularity.FontaineLaffaille.h.np1
  have p0 := hp.out.pos
  let O : Set (PadicHodge.Qp p) := {y | ∃ g : PadicHodge.Γ p, Deg g 0 0 ∧ g x = y}
  choose gy ga gb using fun y : O => y.2
  have hm : ∀ y, gy y ζ ∈ primitiveRoots p (PadicHodge.Qp p) := fun y =>
    (mem_primitiveRoots p0).2 (hζ.map_of_injective (gy y).injective)
  obtain ⟨c, hcv⟩ : ∃ c : O → {z // z ∈ primitiveRoots p (PadicHodge.Qp p)}, ∀ y, (c y : PadicHodge.Qp p) = gy y ζ :=
    ⟨fun y => ⟨_, hm y⟩, fun _ => rfl⟩
  have ci : Function.Injective c := fun y z e => by
    have e' : gy y ζ = gy z ζ := by rw [← hcv y, ← hcv z, e]
    have f := hc ((gy z)⁻¹ * gy y) (deg0_mul (deg0_inv (ga z)) (ga y)) (by
      rw [AlgEquiv.mul_apply, e']; exact (gy z).symm_apply_apply ζ)
    rw [AlgEquiv.mul_apply, gb y] at f
    refine Subtype.ext ?_
    rw [← gb z]
    have := congrArg (gy z) f
    exact ((gy z).apply_symm_apply y.1).symm.trans this
  have : Finite O := Finite.of_injective c ci
  let _ := Fintype.ofFinite O
  have m1 : 0 < Fintype.card O := Fintype.card_pos_iff.2 ⟨⟨x, 1, deg_one, rfl⟩⟩
  have m2 : Fintype.card O < e := by
    have := Fintype.card_le_of_injective c ci
    rw [Fintype.card_coe, IsPrimitiveRoot.card_primitiveRoots hζ, Nat.totient_prime hp.out] at this
    omega
  have no : ∀ y : O, ‖(y : PadicHodge.Qp p)‖ = ‖x‖ := fun y => by rw [← gb y, norm_gal]
  have x0 : x ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega)] at hx
    exact q0.ne hx
  have y0 : ∏ y : O, (y : PadicHodge.Qp p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun y _ => norm_pos_iff.1 (by
    rw [no]; exact norm_pos_iff.2 x0)
  obtain ⟨k, hk⟩ := TotallyRealModularity.FontaineLaffaille.w.fix_norm y0 fun g hg => by
    rw [map_prod]
    let f : O → O := fun y => ⟨g y, by obtain ⟨h, a, b⟩ := y.2; exact ⟨g * h, deg0_mul hg a, by rw [AlgEquiv.mul_apply, b]⟩⟩
    have fb : Function.Bijective f := Finite.injective_iff_bijective.1 fun a b e =>
      Subtype.ext (g.injective (congrArg Subtype.val e))
    exact Fintype.prod_bijective f fb _ _ fun _ => rfl
  rw [norm_prod, Finset.prod_congr rfl fun y _ => no y, Finset.prod_const, Finset.card_univ] at hk
  have h2 : ‖(p : PadicHodge.Qp p)‖ ^ ((Fintype.card O : ℕ) : ℤ) = ‖(p : PadicHodge.Qp p)‖ ^ (k * (e : ℤ)) := by
    rw [zpow_natCast, zpow_mul, zpow_natCast, ← hk, ← hx, ← pow_mul, ← pow_mul, mul_comm]
  have h3 : ((Fintype.card O : ℕ) : ℤ) = k * (e : ℤ) := zpow_right_injective₀ q0 q1.ne h2
  have : (e : ℤ) ∣ (Fintype.card O : ℕ) := ⟨k, by rw [h3, mul_comm]⟩
  exact absurd (Nat.le_of_dvd m1 (Int.natCast_dvd_natCast.1 this)) (by omega)

theorem moves_zeta (h2 : 2 < p) {ζ : PadicHodge.Qp p} (hζ : IsPrimitiveRoot ζ p) : ∃ g : PadicHodge.Γ p, g ζ ≠ ζ := by
  by_contra hc
  push Not at hc
  have n0 : ζ - 1 ≠ 0 := sub_ne_zero.2 (hζ.ne_one hp.out.one_lt)
  obtain ⟨k, hk⟩ := TotallyRealModularity.FontaineLaffaille.w.fix_norm n0 fun g _ => by rw [map_sub, map_one, hc]
  have := TotallyRealModularity.FontaineLaffaille.v.zeta_norm hζ
  rw [hk, ← zpow_natCast, ← zpow_mul] at this
  conv_rhs at this => rw [← zpow_one ‖(p : PadicHodge.Qp p)‖]
  have h3 := zpow_right_injective₀ TotallyRealModularity.FontaineLaffaille.h.np0 (TotallyRealModularity.FontaineLaffaille.h.np1 (p := p)).ne this
  have := Int.eq_one_or_neg_one_of_mul_eq_one' h3
  omega

theorem zeta_sq {u : PadicHodge.Qp p} (h2 : 2 < p) (hu : IsPrimitiveRoot u (p ^ 2)) :
    ‖u - 1‖ ^ (p * (p - 1)) = ‖(p : PadicHodge.Qp p)‖ := by
  have hζ : IsPrimitiveRoot (u ^ p) p := hu.pow (by positivity) (by ring)
  have z := TotallyRealModularity.FontaineLaffaille.v.zeta_norm hζ
  have u1 : ‖u‖ = 1 := TotallyRealModularity.FontaineLaffaille.h.norm_eq_one_of_pow_eq_one_padic (by positivity) hu.pow_eq_one
  have hx : ‖u - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [u1])
  obtain ⟨r, rn, hr'⟩ : ∃ r : PadicHodge.Qp p, ‖r‖ ≤ 1 ∧ u ^ p = (u - 1) ^ p + 1 + (p : PadicHodge.Qp p) * (u - 1) * r := by
    refine ⟨_, ?_, by simpa using add_pow_prime_eq hp.out (u - 1) 1⟩
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  have small : ‖(p : PadicHodge.Qp p) * (u - 1) * r‖ < ‖u ^ p - 1‖ := by
    have a : ‖(p : PadicHodge.Qp p) * (u - 1) * r‖ ≤ ‖(p : PadicHodge.Qp p)‖ := by
      rw [norm_mul, norm_mul]
      exact (mul_le_of_le_one_right (by positivity) rn).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
    refine a.trans_lt ?_
    rw [← z]
    have l1 : ‖u ^ p - 1‖ < 1 := by
      refine lt_of_not_ge fun c => ?_
      have := one_le_pow₀ (n := p - 1) c
      rw [z] at this
      exact this.not_gt TotallyRealModularity.FontaineLaffaille.h.np1
    exact pow_lt_self_of_lt_one₀ (norm_pos_iff.2 (sub_ne_zero.2 (hζ.ne_one hp.out.one_lt))) l1 (by omega)
  have e : (u - 1) ^ p = (u ^ p - 1) + -((p : PadicHodge.Qp p) * (u - 1) * r) := by linear_combination -hr'
  have : ‖(u - 1) ^ p‖ = ‖u ^ p - 1‖ := by
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact small.ne'), norm_neg,
      max_eq_left small.le]
  rw [pow_mul, ← norm_pow, this, z]

theorem exists_delta (h2 : 2 < p) (α : ℕ → PadicHodge.Qp p) (h0 : α 0 = p) (hα : ∀ n, α (n + 1) ^ p = α n) (n : ℕ) :
    ∃ δ : PadicHodge.Γ p, Deg δ 0 0 ∧ (∀ z : PadicHodge.Qp p, z ^ p = 1 → δ z = z) ∧ δ (α n) = α n ∧
      ∃ u : PadicHodge.Qp p, u ^ p ^ 2 = 1 ∧ δ u ≠ u := by
  have p0 := hp.out.ne_zero
  have : NeZero p := ⟨p0⟩
  obtain ⟨u, hu⟩ := TotallyRealModularity.FontaineLaffaille.h.prim (p := p) (pow_ne_zero 2 p0)
  have hζ : IsPrimitiveRoot (u ^ p) p := hu.pow (by positivity) (by ring)
  have fz : ∀ g : PadicHodge.Γ p, g (u ^ p) = u ^ p → ∀ z : PadicHodge.Qp p, z ^ p = 1 → g z = z := fun g hg z hz => by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, hg]
  obtain ⟨d, d1, d2, d3⟩ := mover (x := u - 1) (by nlinarith [Nat.sub_add_cancel hp.out.one_le]) (zeta_sq h2 hu) hζ
  have d4 : d u ≠ u := fun e => d3 (by rw [map_sub, map_one, e])
  have apow : ∀ m k, α (m + k) ^ p ^ k = α m := fun m k => by
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, pow_succ', pow_mul, hα, ih]
  have an : ∀ m, α m ≠ 0 := fun m e => by
    have := apow 0 m
    rw [zero_add, e, zero_pow (pow_ne_zero _ p0), h0] at this
    exact Nat.cast_ne_zero.2 p0 this.symm
  rcases n with _ | n
  · exact ⟨d, d1, fz d d2, by rw [h0, map_natCast], u, hu.pow_eq_one, d4⟩
  obtain ⟨σ, s1, s2, s3⟩ := mover (x := α 1) le_rfl (by rw [← norm_pow, hα 0, h0]) hζ
  have hzr : ∀ (g : PadicHodge.Γ p) (m : ℕ), (g (α m) / α m) ^ p ^ m = 1 := fun g m => by
    have := apow 0 m
    rw [zero_add] at this
    rw [div_pow, ← map_pow, this, h0, map_natCast, div_self (Nat.cast_ne_zero.2 p0)]
  set z := σ (α 1) / α 1 with hzdef
  have zp : z ^ p = 1 := by simpa using hzr σ 1
  have zprim : IsPrimitiveRoot z p := by
    rw [IsPrimitiveRoot.iff_orderOf]
    exact orderOf_eq_prime zp fun e => s3 ((div_eq_one_iff_eq (an 1)).1 e)
  obtain ⟨τ, hτ⟩ := moves_zeta h2 zprim
  set κ := τ * σ * τ⁻¹ * σ⁻¹ with hκ
  have k1 : κ (α 1) ≠ α 1 := fun e => by
    have e2 : τ (σ (α 1)) = σ (τ (α 1)) := by
      have fx : κ (σ (τ (α 1))) = σ (τ (α 1)) := by
        have t1 : (τ (α 1) / α 1) ^ p = 1 := by simpa using hzr τ 1
        have hh : σ (τ (α 1)) = (τ (α 1) / α 1) * z * α 1 := by
          conv_lhs => rw [← div_mul_cancel₀ (τ (α 1)) (an 1)]
          rw [map_mul, fz σ s2 _ t1, mul_assoc, hzdef, div_mul_cancel₀ _ (an 1)]
        rw [hh, map_mul, map_mul, comm_fix p0 t1, comm_fix p0 zp, e]
      have : κ (σ (τ (α 1))) = τ (σ (α 1)) := by
        rw [hκ]
        change τ (σ (τ.symm (σ.symm (σ (τ (α 1)))))) = _
        rw [σ.symm_apply_apply, τ.symm_apply_apply]
      exact this.symm.trans fx
    have t1 : (τ (α 1) / α 1) ^ p = 1 := by simpa using hzr τ 1
    have ea : σ (α 1) = z * α 1 := (div_mul_cancel₀ _ (an 1)).symm
    have eb : τ (α 1) = τ (α 1) / α 1 * α 1 := (div_mul_cancel₀ _ (an 1)).symm
    rw [ea, map_mul, eb, map_mul, fz σ s2 _ t1, ea] at e2
    refine hτ (mul_right_cancel₀ (mul_ne_zero (div_ne_zero ((map_ne_zero τ).2 (an 1)) (an 1)) (an 1)) ?_)
    rw [e2]; ring
  set w := κ (α (n + 1)) / α (n + 1) with hwdef
  have wprim : IsPrimitiveRoot w (p ^ (n + 1)) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    refine orderOf_eq_prime_pow (fun e => k1 ?_) (hzr κ (n + 1))
    rw [div_pow, ← map_pow, show n + 1 = 1 + n from add_comm _ _, apow 1 n,
      div_eq_one_iff_eq (an 1)] at e
    exact e
  have kw : κ w = w := comm_fix (pow_ne_zero _ p0) wprim.pow_eq_one τ σ
  have kk : ∀ k : ℕ, (κ ^ k) (α (n + 1)) = w ^ k * α (n + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, kw, pow_succ, mul_assoc, hwdef,
        div_mul_cancel₀ _ (an _)]
  have kr : ∀ (k : ℕ) (m : ℕ) (y : PadicHodge.Qp p), m ≠ 0 → y ^ m = 1 → (κ ^ k) y = y := fun k m y m0 hy => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, comm_fix m0 hy]
  obtain ⟨i, hi, ei⟩ := wprim.eq_pow_of_pow_eq_one (hzr d (n + 1))
  refine ⟨κ ^ (p ^ (n + 1) - i) * d, TotallyRealModularity.FontaineLaffaille.h.deg_of' fun y hy => ?_, fun y hy => ?_, ?_, u, hu.pow_eq_one, ?_⟩
  · obtain ⟨m, hm, em⟩ := hy
    have t : TotallyRealModularity.FontaineLaffaille.h.Tm y := ⟨m, hm, em⟩
    have dy : d y = y := TotallyRealModularity.FontaineLaffaille.h.sep (t.g d) t (by simpa using d1 y t.n.le)
    rw [AlgEquiv.mul_apply, dy, kr _ m y (TotallyRealModularity.FontaineLaffaille.h.n0 hm) em]
  · rw [AlgEquiv.mul_apply, fz d d2 y hy, kr _ p y p0 hy]
  · rw [AlgEquiv.mul_apply, ← div_mul_cancel₀ (d (α (n + 1))) (an (n + 1)), ← ei, map_mul, map_pow,
      kr _ _ w (pow_ne_zero _ p0) wprim.pow_eq_one, kk, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.le,
      wprim.pow_eq_one, one_mul]
  · intro e
    rw [AlgEquiv.mul_apply, kr _ (p ^ 2) (d u) (pow_ne_zero _ p0) (by rw [← map_pow, hu.pow_eq_one, map_one])] at e
    exact d4 e

theorem eps_iff (s : PadicHodge.Γ p) (k : ℕ) : (p : ℤ_[p]) ^ k ∣ ArtinAllFields.EF.EveryFieldAutomorphy.epsL s - 1 ↔
    ∀ u : PadicHodge.Qp p, u ^ p ^ k = 1 → s u = u := by
  have p0 := hp.out.ne_zero
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  have sp : ∀ u : PadicHodge.Qp p, u ^ p ^ k = 1 → s u = u ^ (PadicInt.toZModPow k (ArtinAllFields.EF.EveryFieldAutomorphy.epsL s : ℤ_[p])).val :=
    fun u hu => cyclotomicCharacter.spec p s.toRingEquiv u hu
  constructor
  · intro e u hu
    rw [sp u hu, e]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, pow_one] at hu; simp [hu]
    · have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.out.one_lt⟩
      rw [ZMod.val_one, pow_one]
  · intro h
    have : NeZero (p ^ k) := ⟨pow_ne_zero k p0⟩
    obtain ⟨u, hu⟩ := TotallyRealModularity.FontaineLaffaille.h.prim (p := p) (pow_ne_zero k p0)
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Subsingleton.elim (α := ZMod 1) _ _
    have e := (sp u hu.pow_eq_one).symm.trans (h u hu.pow_eq_one)
    have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' hp.out.one_lt⟩
    have := hu.pow_inj (ZMod.val_lt _) (Fact.out : 1 < p ^ k) (e.trans (pow_one u).symm)
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow k (ArtinAllFields.EF.EveryFieldAutomorphy.epsL s : ℤ_[p])), this, Nat.cast_one]

theorem alpha_exists : ∃ α : ℕ → PadicHodge.Qp p, α 0 = p ∧ (∀ n, α (n + 1) ^ p = α n) ∧
    ∀ g : PadicHodge.Γ p, (∀ n, g (α n) = α n) → σF g (pb p) = pb p := by
  let fr := _root_.frobeniusEquiv (Fl p) p
  let y : ℕ → Fl p := fun n => fr.symm^[n] (pb p)
  have ys : ∀ n, y (n + 1) ^ p = y n := fun n => by
    simp only [y, Function.iterate_succ_apply']
    exact fr.apply_symm_apply _
  have yp : ∀ n, ((y (n + 1)).untilt : ℂ_[p]) ^ p = ((y n).untilt : ℂ_[p]) := fun n => by
    rw [← ys n, map_pow]; push_cast; rfl
  have e0 : ((y 0).untilt : ℂ_[p]) = (p : ℂ_[p]) := by
    rw [show y 0 = pb p from rfl, PadicHodge.untilt_pb_eq_p]; rfl
  have al : ∀ n, ∃ a : PadicHodge.Qp p, (a : ℂ_[p]) = ((y n).untilt : ℂ_[p]) := fun n => by
    have : ((y n).untilt : ℂ_[p]) ^ p ^ n = (p : ℂ_[p]) := by
      induction n with
      | zero => simpa using e0
      | succ n ih => rw [pow_succ', pow_mul, yp, ih]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicHodge.Qp p) (pow_pos hp.out.pos n)
    obtain ⟨ζ, hζ⟩ := TotallyRealModularity.FontaineLaffaille.h.prim (p := p) (pow_ne_zero n hp.out.ne_zero)
    let f := algebraMap (PadicHodge.Qp p) ℂ_[p]
    have hr' : f r ^ p ^ n = (p : ℂ_[p]) := by rw [← map_pow, hr, map_natCast]
    have r0 : f r ≠ 0 := by
      intro e; rw [e, zero_pow (pow_ne_zero _ hp.out.ne_zero)] at hr'; exact PadicHodge.p_ne_zero hr'.symm
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective f.injective).eq_pow_of_pow_eq_one
      (ξ := ((y n).untilt : ℂ_[p]) / f r) (by rw [div_pow, this, hr', div_self PadicHodge.p_ne_zero])
    refine ⟨ζ ^ i * r, ?_⟩
    change f (ζ ^ i * r) = _
    rw [map_mul, map_pow, hi, div_mul_cancel₀ _ r0]
  choose α hα using al
  have inj : Function.Injective (fun a : PadicHodge.Qp p => (a : ℂ_[p])) := (algebraMap (PadicHodge.Qp p) ℂ_[p]).injective
  refine ⟨α, inj ?_, fun n => inj ?_, fun g hg => Perfection.ext fun n => ?_⟩
  · exact (hα 0).trans (e0.trans (map_natCast (algebraMap (PadicHodge.Qp p) ℂ_[p]) p).symm)
  · exact (map_pow (algebraMap (PadicHodge.Qp p) ℂ_[p]) _ p).trans ((congrArg (· ^ p) (hα (n + 1))).trans ((yp n).trans (hα n).symm))
  · have yn : (frobenius (Fl p) p)^[n] (y n) = pb p := (Function.LeftInverse.iterate fr.apply_symm_apply n) (pb p)
    have c : Perfection.coeff (ModP (PadicComplexIntegers₃ p) p) p n (pb p) = Ideal.Quotient.mk _ (y n).untilt := by
      rw [← yn]
      refine Eq.trans ?_ (PreTilt.mk_untilt_eq_coeff_zero (y n)).symm
      exact Perfection.coeff_iterate_frobenius' (y n) n n le_rfl |>.trans (by rw [Nat.sub_self]; rfl)
    change Perfection.coeff (ModP (PadicComplexIntegers₃ p) p) p n (Perfection.map p (σP g) (pb p)) = _
    refine (Perfection.coeff_map p (σP g) (pb p) n).trans ?_
    refine (congrArg (σP g) c).trans ((Ideal.quotientMap_mk (H := _)).trans ?_)
    refine Eq.trans ?_ c.symm
    congr 1
    refine Subtype.ext ?_
    change σC g ((y n).untilt : ℂ_[p]) = _
    rw [← hα n, σC_coe, hg]

end ArtinAllFieldsProofs.PrimeDegreeInertia
