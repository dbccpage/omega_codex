import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicLocalResidues
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [hp : Fact p.Prime] (B : ArtinSoluble.L.Base p)

def chi (p : ℕ) [Fact p.Prime] : PadicAbsoluteGaloisGroup₂ p →* (ZMod p)ˣ := (Units.map (PadicInt.toZMod (p := p)).toMonoidHom).comp epsL

theorem dvd_iff {s : PadicAbsoluteGaloisGroup₂ p} : (p : ℤ_[p]) ∣ epsL s - 1 ↔ chi p s = 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩

def rt : PadicAlgCl p := B.j B.root

def Fix (s : PadicAbsoluteGaloisGroup₂ p) : Prop := s (rt B) = rt B ∧ chi p s = 1

theorem norm_gal (s : PadicAbsoluteGaloisGroup₂ p) (x : PadicAlgCl p) : ‖s x‖ = ‖x‖ := (spectralNorm_eq_of_equiv s x).symm

include B in
theorem norm_two : ‖(2 : PadicAlgCl p)‖ = 1 := by
  rw [← map_ofNat (algebraMap ℚ_[p] (PadicAlgCl p)) 2, norm_algebraMap']
  have h : ((2 : ℕ) : ℚ_[p]) = 2 := Nat.cast_ofNat
  rw [← h]
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 B.odd)

theorem sqrtNeg_sq : rt B ^ 2 = -(B.d₀ : PadicAlgCl p) := by
  rw [rt, ← map_pow, B.root_sq]; simp

theorem not_dvd : ¬ p ∣ B.d₀ := fun h => B.inert (by rw [(ZMod.natCast_eq_zero_iff _ _).2 h]; simp)

theorem norm_sqrtNeg_eq_one : ‖rt B‖ = 1 := by
  have h : ‖rt B‖ ^ 2 = 1 := by
    rw [← norm_pow, sqrtNeg_sq, norm_neg, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.2 ((hp.out.coprime_iff_not_dvd).2 (not_dvd B))
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem galois_rt_eq_or_eq_neg (s : PadicAbsoluteGaloisGroup₂ p) : s (rt B) = rt B ∨ s (rt B) = -rt B :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, sqrtNeg_sq]; simp)

theorem exists_moves : ∃ s : PadicAbsoluteGaloisGroup₂ p, s (rt B) = -rt B := by
  obtain ⟨s, hs⟩ := BaseAux.exists_moves (c := -B.d₀) (r := B.j B.root) (by simp [← map_pow, B.root_sq]) (by simpa using B.inert)
  exact ⟨s, (galois_rt_eq_or_eq_neg B s).resolve_left hs⟩

include B in
theorem exists_inertial (a : ℤ_[p]ˣ) : ∃ u : PadicAbsoluteGaloisGroup₂ p, HasDeg u 0 ∧ epsL u = a := by
  obtain ⟨g, hg, e⟩ := exists_mem_I_eps_eq (B.place_mem 1) a
  obtain ⟨u, rfl⟩ := B.mem_D.1 (Place.I_le_D _ hg)
  exact ⟨u, B.dec_mem_I.1 hg, B.eps_dec.symm.trans e⟩

theorem sqrtNeg_fixed_of_hasDeg_zero {u : PadicAbsoluteGaloisGroup₂ p} (h : HasDeg u 0) : u (rt B) = rt B := by
  refine (galois_rt_eq_or_eq_neg B u).resolve_right fun e => ?_
  have := h (rt B) (norm_sqrtNeg_eq_one B).le
  rw [pow_zero, pow_one, e, ← neg_add', norm_neg, ← two_mul, norm_mul, norm_two B, norm_sqrtNeg_eq_one] at this
  simp at this

theorem exists_lift (a : (ZMod p)ˣ) : ∃ u : PadicAbsoluteGaloisGroup₂ p, HasDeg u 0 ∧ u (rt B) = rt B ∧ chi p u = a := by
  have e : PadicInt.toZMod ((a.val.val : ℕ) : ℤ_[p]) = a.val := by rw [map_natCast, ZMod.natCast_zmod_val]
  have hu : IsUnit ((a.val.val : ℕ) : ℤ_[p]) := by
    by_contra h
    have : ((a.val.val : ℕ) : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [PadicInt.ker_toZMod]; exact h
    exact a.ne_zero (e.symm.trans this)
  obtain ⟨u, hd, he⟩ := exists_inertial B hu.unit
  refine ⟨u, hd, sqrtNeg_fixed_of_hasDeg_zero B hd, Units.ext ?_⟩
  show PadicInt.toZMod ((epsL u : ℤ_[p]ˣ) : ℤ_[p]) = a.val
  rw [he, IsUnit.unit_spec, e]

theorem exists_deg_one (p : ℕ) [Fact p.Prime] : ∃ t : PadicAbsoluteGaloisGroup₂ p, HasDeg t 1 := by
  let u : (⊥ : PField p)ˣ := Units.mk0 ((p : ℕ) : (⊥ : PField p)) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨_, hasDeg_artinMap (u := u) (n := 1) ?_⟩
  rw [IntermediateField.finrank_bot, pow_one, pow_one]
  show ‖((((p : ℕ) : (⊥ : PField p))) : PadicAlgCl p)‖ = _
  rw [show ((((p : ℕ) : (⊥ : PField p))) : PadicAlgCl p) = ((p : ℕ) : PadicAlgCl p) from map_natCast (⊥ : PField p).val p,
    ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']

theorem pow_congr_aux {a b : PadicAlgCl p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (n : ℕ) : ‖a ^ n - b ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans_lt h
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans_lt ih

theorem trans_lt_one {a b c : PadicAlgCl p} (h : ‖a - b‖ < 1) (h' : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  rw [← sub_add_sub_cancel a b c]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')

theorem residue {y : PadicAlgCl p} (y1 : ‖y‖ ≤ 1) (hy : ∀ s, Fix B s → s y = y) : ‖y ^ p ^ 2 - y‖ < 1 := by
  obtain ⟨t, ht⟩ := exists_deg_one p
  obtain ⟨u, u0, ur, uc⟩ := exists_lift B (chi p (t * t))⁻¹
  have fix : Fix B (t * t * u) := by
    refine ⟨?_, by rw [map_mul, uc, mul_inv_cancel]⟩
    rw [AlgEquiv.mul_apply, ur, AlgEquiv.mul_apply]
    rcases galois_rt_eq_or_eq_neg B t with e | e <;> simp [e]
  have e : t (t (u y)) = y := hy _ fix
  have a1 : ‖y - t (t y)‖ < 1 := by
    nth_rw 1 [← e]
    rw [← map_sub, norm_gal, ← map_sub, norm_gal]
    simpa using u0 y y1
  have ty : ‖t y‖ ≤ 1 := (norm_gal t y).le.trans y1
  have tty : ‖t (t y)‖ ≤ 1 := (norm_gal t _).le.trans ty
  have a2 : ‖t (t y) ^ p - t y‖ < 1 := by simpa using ht _ ty
  have a3 : ‖t y ^ p - y‖ < 1 := by simpa using ht _ y1
  refine trans_lt_one (pow_congr_aux y1 tty a1 (p ^ 2)) (trans_lt_one ?_ a3)
  rw [pow_two, pow_mul]
  exact pow_congr_aux (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) tty) ty a2 p

theorem mem_bot_of_fixed {a : PadicAlgCl p} (h : ∀ s : PadicAbsoluteGaloisGroup₂ p, s a = a) : ∃ q : ℚ_[p], algebraMap ℚ_[p] _ q = a :=
  IntermediateField.mem_bot.1 ((InfiniteGalois.fixedField_fixingSubgroup (⊥ : PField p)).le fun s => h s.1)

theorem small {q : ℚ_[p]} (h : ‖q‖ < 1) : ‖q‖ ≤ ‖(p : ℚ_[p])‖ := by
  rw [Padic.norm_p]
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one q (-1)).2 (by simpa using h)
  simpa [zpow_neg_one] using this

theorem value {y : PadicAlgCl p} (y1 : ‖y‖ < 1) (hy : ∀ s, Fix B s → s y = y) : ‖y‖ ^ (p - 1) ≤ ‖(p : ℚ_[p])‖ := by
  choose u u0 ur uc using exists_lift B
  let z := ∏ a : (ZMod p)ˣ, u a y
  have nz : ‖z‖ = ‖y‖ ^ (p - 1) := by
    rw [norm_prod, Finset.prod_congr rfl fun a _ => norm_gal (u a) y, Finset.prod_const, Finset.card_univ, ZMod.card_units]
  have zf (s : PadicAbsoluteGaloisGroup₂ p) (hs : s (rt B) = rt B) : s z = z := by
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft (chi p s)) _ _ fun a => ?_
    have inv : (u (chi p s * a))⁻¹ (rt B) = rt B := by
      conv_lhs => rw [← ur (chi p s * a)]
      exact (u (chi p s * a)).symm_apply_apply _
    have fix : Fix B ((u (chi p s * a))⁻¹ * (s * u a)) :=
      ⟨by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ur, hs, inv], by simp only [map_mul, map_inv, uc]; group⟩
    calc s (u a y) = u (chi p s * a) (((u (chi p s * a))⁻¹ * (s * u a)) y) := by
            rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
      _ = _ := by rw [hy _ fix]; rfl
  obtain ⟨t, ht⟩ := exists_moves B
  have ti : t⁻¹ (rt B) = -rt B := by
    conv_lhs => rw [show rt B = t (-rt B) by rw [map_neg, ht, neg_neg]]
    exact t.symm_apply_apply _
  have case1 (s : PadicAbsoluteGaloisGroup₂ p) (hs : s (rt B) = rt B) : s (t z) = t z := by
    have := zf (t⁻¹ * (s * t)) (by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ht, map_neg, hs, map_neg, ti, neg_neg])
    calc s (t z) = t ((t⁻¹ * (s * t)) z) := by rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
      _ = t z := by rw [this]
  have case2 (s : PadicAbsoluteGaloisGroup₂ p) (hs : s (rt B) = -rt B) : s z = t z ∧ s (t z) = z := by
    constructor
    · have := zf (t⁻¹ * s) (by rw [AlgEquiv.mul_apply, hs, map_neg, ti, neg_neg])
      calc s z = t ((t⁻¹ * s) z) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
        _ = t z := by rw [this]
    · exact zf (s * t) (by rw [AlgEquiv.mul_apply, ht, map_neg, hs, neg_neg])
  obtain ⟨a, ha⟩ := mem_bot_of_fixed (a := z + t z) fun s => by
    rcases galois_rt_eq_or_eq_neg B s with h | h
    · rw [map_add, zf s h, case1 s h]
    · rw [map_add, (case2 s h).1, (case2 s h).2, add_comm]
  obtain ⟨b, hb⟩ := mem_bot_of_fixed (a := (z - t z) * rt B) fun s => by
    rcases galois_rt_eq_or_eq_neg B s with h | h
    · rw [map_mul, map_sub, zf s h, case1 s h, h]
    · rw [map_mul, map_sub, (case2 s h).1, (case2 s h).2, h]; ring
  have z1 : ‖z‖ < 1 := by
    rw [nz]; exact pow_lt_one₀ (norm_nonneg _) y1 (by have := hp.out.two_le; omega)
  have tz1 : ‖t z‖ < 1 := (norm_gal t z).trans_lt z1
  have a1 : ‖z + t z‖ ≤ ‖(p : ℚ_[p])‖ := by
    rw [← ha, norm_algebraMap']
    exact small (by rw [← norm_algebraMap' (PadicAlgCl p), ha]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt z1 tz1))
  have b1 : ‖(z - t z) * rt B‖ ≤ ‖(p : ℚ_[p])‖ := by
    rw [← hb, norm_algebraMap']
    refine small ?_
    rw [← norm_algebraMap' (PadicAlgCl p), hb, norm_mul, norm_sqrtNeg_eq_one, mul_one, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt z1 (by rwa [norm_neg]))
  rw [norm_mul, norm_sqrtNeg_eq_one, mul_one] at b1
  calc ‖y‖ ^ (p - 1) = ‖2 * z‖ := by rw [norm_mul, norm_two B, one_mul, nz]
    _ = ‖(z + t z) + (z - t z)‖ := by congr 1; ring
    _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a1 b1)

theorem zeta_fix {ζ : PadicAlgCl p} (h : ζ ^ p = 1) {s : PadicAbsoluteGaloisGroup₂ p} (hs : Fix B s) : s ζ = ζ := by
  have e : PadicInt.toZMod ((epsL s : ℤ_[p]ˣ) : ℤ_[p]) = 1 := congrArg Units.val hs.2
  have := cyclotomicCharacter.spec p (n := 1) ((MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p)) s) ζ (by rwa [pow_one])
  rw [show ((cyclotomicCharacter (PadicAlgCl p) p) ((MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) (PadicAlgCl p)) s)) = epsL s from rfl] at this
  refine this.trans ?_
  suffices h1 : (PadicInt.toZModPow 1 ((epsL s : ℤ_[p]ˣ) : ℤ_[p])).val = 1 by rw [h1, pow_one]
  have k : (PadicInt.toZModPow 1 ((epsL s : ℤ_[p]ˣ) : ℤ_[p]) : ZMod (p ^ 1)) = 1 := by
    rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow (p := p) 1), ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one,
      ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, e, sub_self]
  rw [k]
  have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact hp.out.one_lt⟩
  exact ZMod.val_one _

end ArtinAllFieldsProofs.CyclotomicLocalResidues
