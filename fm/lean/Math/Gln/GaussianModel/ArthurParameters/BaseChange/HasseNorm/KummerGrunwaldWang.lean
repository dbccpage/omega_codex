import Gln.GaussianModel.ArthurParameters.BaseChange.Defs
import Gln.GaussianModel.ArthurParameters.Spectrum.FieldExtensions.Cyclotomic
import Gln.GaussianModel.ArthurParameters.Spectrum.FieldExtensions.Kummer

set_option backward.isDefEq.respectTransparency false
namespace ArthurParameters.Change
open NumberField Module Polynomial GaloisExtensionPrimes
open GaussianFoundations.Ideles (Place)
open scoped Pointwise
variable {E K M : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Field M] [NumberField M] [Algebra E K] (v : Place E) {l : ℕ}

def Attains (e f : ℕ) : Prop := ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra E F) (w : Place F),
  Convenient v w ∧ finrank E F = e * f ∧ w.asIdeal.ramificationIdx (𝓞 E) = e ∧ w.asIdeal.inertiaDeg (𝓞 E) = f

namespace Fields
variable [prime : Fact l.Prime]

open scoped IsMulCommutative in
theorem exists_part [Algebra E M] [IsAbelianGalois E M] (odd : 2 < l) (W : Place M) [W.asIdeal.LiesOver v.asIdeal] {m} (deg : finrank E M = m * l) (co : l.Coprime m)
    (dvd : l ∣ W.asIdeal.ramificationIdx (𝓞 E) * W.asIdeal.inertiaDeg (𝓞 E))
    (split : ∀ U : Place M, (l : 𝓞 M) ∈ U.asIdeal → U.asIdeal.ramificationIdx (𝓞 E) * U.asIdeal.inertiaDeg (𝓞 E) ∣ m) :
    ∃ e f, Attains v e f ∧ e * f = l ∧ (l ∣ W.asIdeal.ramificationIdx (𝓞 E) → l ∣ e) ∧ (l ∣ W.asIdeal.inertiaDeg (𝓞 E) → l ∣ f) := by
  have card := (IsGalois.card_aut_eq_finrank E M).trans deg
  obtain ⟨σ, order⟩ := exists_prime_orderOf_dvd_card' (G := Gal(M/E)) l (Dvd.intro_left _ card.symm)
  rw [← Nat.card_zpowers] at order
  have index : (Subgroup.zpowers σ).index = m := Nat.eq_of_mul_eq_mul_right prime.1.pos (by rw [← card, ← order, Subgroup.index_mul_card])
  obtain ⟨H, h⟩ := Subgroup.exists_left_complement'_of_coprime (N := .zpowers σ) (by rwa [order, index])
  obtain ⟨F, top⟩ : ∃ F : IntermediateField E M, finrank F M = m := ⟨_, (IntermediateField.finrank_fixedField_eq_card H).trans (h.index_eq_card ▸ index)⟩
  have bot : finrank E F = l := Nat.eq_of_mul_eq_mul_right (finrank_pos (R := F) (M := M)) (by rw [finrank_mul_finrank, deg, top, mul_comm])
  obtain ⟨w, _⟩ := exists_under F W
  have part {a b} (d : b ∣ finrank F M) : l ∣ a * b → l ∣ a := (co.of_dvd_right (top ▸ d)).dvd_of_dvd_mul_right
  rw [Ideal.inertiaDeg_tower w.asIdeal W.asIdeal, Ideal.ramificationIdx_tower w.asIdeal W.asIdeal] at dvd ⊢
  rw [mul_mul_mul_comm] at dvd
  have all := Nat.dvd_antisymm (bot ▸ mul_dvd E w) (part (mul_dvd F W) dvd)
  refine ⟨_, _, ⟨F, inferInstance, inferInstance, inferInstance, w, ⟨inferInstance, bot ▸ prime.1, bot ▸ odd, .tower_bot W.asIdeal _ _, fun τ => ?_, fun u τ mem e => ?_⟩,
    bot.trans all.symm, rfl, rfl⟩, all, part (dvd_of_mul_right_dvd (mul_dvd F W)), part (dvd_of_mul_left_dvd (mul_dvd F W))⟩
  · exact (Subgroup.eq_top_of_card_eq (MulAction.stabilizer Gal(F/E) w.asIdeal) (by rw [card_stabilizer, all, IsGalois.card_aut_eq_finrank, bot])).ge (Subgroup.mem_top τ)
  obtain ⟨U, _⟩ := exists_over M u
  specialize split U (by simpa [bot] using (Ideal.mem_of_liesOver U.asIdeal _ _).1 mem)
  rw [Ideal.inertiaDeg_tower u.asIdeal U.asIdeal, Ideal.ramificationIdx_tower u.asIdeal U.asIdeal, mul_mul_mul_comm] at split
  exact (Subgroup.card_eq_one.1 ((card_stabilizer E u).trans (Nat.eq_one_of_dvd_coprimes co (bot ▸ mul_dvd E u) (dvd_of_mul_right_dvd split)))).le e

theorem smul_ne [Algebra K M] {σ : Gal(M/K)} {β ζ : 𝓞 M} (z : IsPrimitiveRoot ζ l) (fix : σ • ζ = ζ) (e : σ • β = ζ * β) (near : (l : 𝓞 M) ^ 3 ∣ β ^ l - 1) {U : Place M}
    (mem : (l : 𝓞 M) ∈ U.asIdeal) : σ • U.asIdeal ≠ U.asIdeal := fun same => by
  have l0 : (l : 𝓞 M) ≠ 0 := NeZero.ne _
  set s := ∑ i ∈ .range l, β ^ i with hs
  obtain ⟨t, sq⟩ : (l : 𝓞 M) ^ 3 ∣ s * (s - l) := near.trans (geom_sum_mul β l ▸ mul_dvd_mul_left s (by
    simpa using Finset.dvd_sum (s := .range l) fun i _ => sub_one_dvd_pow_sub_one β i))
  obtain ⟨y, hy⟩ : (l : 𝓞 M) ∣ s := by
    refine ⟨⟨s / l, isIntegral_trans (A := 𝓞 M) _ ⟨X ^ 2 - X - C (l * t), by monicity!, ?_⟩⟩, RingOfIntegers.ext (mul_div_cancel₀ _ (NeZero.ne (l : M))).symm⟩
    have := congrArg (algebraMap _ M) sq
    have := NeZero.ne (l : M)
    clear_value s
    simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C, map_mul (algebraMap _ M), map_sub, map_pow, map_natCast (algebraMap _ M), RingOfIntegers.coe_eq_algebraMap] at *
    field_simp; linear_combination ‹algebraMap _ M s * _ = _›
  obtain ⟨c, m⟩ : ∃ c : ℕ, y - c ∈ U.asIdeal := by
    have : y * (y - 1) = l * t := mul_left_cancel₀ (pow_ne_zero 2 l0) (by rw [hy] at sq; linear_combination sq)
    exact (U.isPrime.mem_or_mem (this ▸ U.asIdeal.mul_mem_right t mem)).elim (fun _ => ⟨0, by simpa⟩) fun _ => ⟨1, by simpa⟩
  have nat (τ : Gal(M/K)) (c : ℕ) : τ • (c : 𝓞 M) = c := map_natCast (MulSemiringAction.toRingHom _ _ τ) c
  have pow (k : ℕ) : σ ^ k • β = ζ ^ k * β := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, smul_mul', smul_pow', fix, e]; ring
  have sum : ∑ k ∈ .range l, σ ^ k • y = 1 := mul_left_cancel₀ l0 (by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => show _ = σ ^ k • s by rw [hy, smul_mul', nat]]
    simp only [hs, Finset.smul_sum, smul_pow', pow, mul_pow]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem 0 (by simp [prime.1.pos]) fun i m ne => ?_]
    · simp
    simp only [← Finset.sum_mul, pow_right_comm ζ _ i]
    rw [(z.pow_of_coprime i (Nat.coprime_of_lt_prime ne (Finset.mem_range.1 m) prime.1).symm).geom_sum_eq_zero prime.1.one_lt, zero_mul])
  have := U.asIdeal.add_mem (U.asIdeal.sum_mem (t := .range l) fun k _ =>
    ((MulAction.stabilizer Gal(M/K) U.asIdeal).pow_mem same k).le (Ideal.smul_mem_pointwise_smul _ _ _ m)) (U.asIdeal.mul_mem_right (c : 𝓞 M) mem)
  simp [smul_sub, nat, sum, U.isPrime.one_notMem] at this

variable [IsCyclotomicExtension {l} E K] {ζ : K} (z : IsPrimitiveRoot ζ l) (u : Place K) [u.asIdeal.LiesOver v.asIdeal]

variable (E) in
include z in
theorem coprime_degree : l.Coprime (finrank E K) := by
  have := IsCyclotomicExtension.isGalois {l} E K
  refine Nat.coprime_of_lt_prime finrank_pos.ne' ?_ prime.1
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_le_card_of_injective _ (z.autToPow_injective E)).trans_lt (by simpa using Nat.totient_lt l prime.1.one_lt)

variable (E) in
noncomputable def resolvent (a : 𝓞 K) : 𝓞 K := ∏ σ : Gal(K/E), (σ • a) ^ (z.autToPow E σ⁻¹ : ZMod l).val

omit [IsCyclotomicExtension {l} E K] in
theorem resolvent_pow (a τ) : ∃ c, resolvent E z a ^ (z.autToPow E τ : ZMod l).val = τ • resolvent E z a * c ^ l := by
  rw [resolvent]
  generalize z.autToPow E = χ
  have : τ • ∏ σ, (σ • a) ^ (χ σ⁻¹ : ZMod l).val = ∏ σ, (σ • a) ^ ((χ σ⁻¹ : ZMod l).val * (χ τ : ZMod l).val % l) := by
    rw [Finset.smul_prod']
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    rw [← ZMod.val_mul, ← Units.val_mul, ← map_mul, smul_pow', Equiv.coe_mulLeft, mul_smul, mul_inv_rev, inv_mul_cancel_right]
  use ∏ σ, (σ • a) ^ ((χ σ⁻¹ : ZMod l).val * (χ τ : ZMod l).val / l)
  rw [this, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp only [← pow_mul, ← pow_add, Nat.mod_add_div']

variable (E) in
omit prime [IsCyclotomicExtension {l} E K] in
open Classical in
theorem exists_near (out : (l : 𝓞 K) ∉ u.asIdeal) (c : 𝓞 K) :
    ∃ a, a - c ∈ u.asIdeal ^ 2 ∧ (l : 𝓞 K) ^ 3 ∣ a - 1 ∧ ∀ σ : Gal(K/E), σ • u.asIdeal ≠ u.asIdeal → Ideal.Quotient.mk u.asIdeal (σ • a) = 1 := by
  have co {I} (h : ¬I ≤ u.asIdeal) : IsCoprime u.asIdeal I := Ideal.isCoprime_iff_codisjoint.2 (u.isMaximal.1.not_le_iff_codisjoint.1 h)
  obtain ⟨x, p, y, q, e⟩ := (((co (I := .span {(l : 𝓞 K) ^ 3}) (by simpa [u.isPrime.pow_mem_iff_mem])).mul_right
    (IsCoprime.prod_right (t := {σ : Gal(K/E) | σ • u.asIdeal ≠ u.asIdeal}) fun σ m => co (I := σ⁻¹ • u.asIdeal) fun le =>
      (Finset.mem_filter.1 m).2 (u.isMaximal.eq_of_le Ideal.IsPrime.ne_top' (Ideal.subset_pointwise_smul_iff.2 le)).symm)).pow_left (m := 2)).exists
  refine ⟨1 + y * (c - 1), by convert Ideal.mul_mem_right (1 - c) _ p using 1; linear_combination (c - 1) * e,
    by simpa using (Ideal.mem_span_singleton.1 (Ideal.mul_le_inf q).1).mul_right _, fun σ ne => Ideal.Quotient.eq.2 ?_⟩
  rw [smul_add, smul_one, add_sub_cancel_left, ← Ideal.mem_inv_pointwise_smul_iff]
  exact Ideal.mul_mem_right _ _ (Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun σ : Gal(K/E) => σ⁻¹ • u.asIdeal) (by simpa)) (Ideal.mul_le_inf q).2)

set_option maxHeartbeats 800000 in
theorem attains_of_resolvent (odd : 2 < l) {a b} (hb : resolvent E z a = b) (near : (l : 𝓞 K) ^ 3 ∣ a - 1) :
    (u.intValuation b = .exp (-1) → Attains v l 1) ∧ ((∀ x, x ^ l ≠ Ideal.Quotient.mk u.asIdeal b) → Attains v 1 l) := by
  have power {x : WithZero (Multiplicative ℤ)} {e : ℕ} (h : WithZero.exp (-1) ^ e = x ^ l) : l ∣ e := by
    have := congrArg WithZero.log h
    simp only [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul] at this
    exact Int.natCast_dvd_natCast.1 ⟨-x.log, by linarith⟩
  by_cases! root : ∃ x : K, x ^ l = b
  · obtain ⟨x, e⟩ := root
    obtain ⟨x, rfl⟩ : ∃ x, x ^ l = b := ⟨⟨x, .of_pow prime.1.pos (e ▸ b.2)⟩, RingOfIntegers.ext e⟩
    exact ⟨fun e => (prime.1.not_dvd_one (power (by rw [← e, pow_one, map_pow]))).elim, fun h => (h _ (map_pow ..).symm).elim⟩
  have irr := X_pow_sub_C_irreducible_of_prime prime.1 root
  have roots : (primitiveRoots l K).Nonempty := ⟨_, (mem_primitiveRoots prime.1.pos).2 z⟩
  let M := SplittingField (X ^ l - C (b : K))
  have : NumberField M := .of_module_finite K M
  have := isAbelianGalois_kummer (E := E) z (b := (b : K)) (fun e => root 0 (by simp [e, prime.1.ne_zero]))
    (fun τ => (hb ▸ resolvent_pow z a τ).elim fun c e => ⟨c, congrArg Subtype.val e⟩) M
  have := IsAbelianGalois.tower_top E K M
  have := IsCyclotomicExtension.isGalois {l} E K
  have deg : finrank K M = l := finrank_of_isSplittingField_X_pow_sub_C roots irr M
  obtain ⟨β, e⟩ : ∃ β : 𝓞 M, β ^ l = algebraMap _ _ b :=
    have e := rootOfSplitsXPowSubC_pow (n := l) (b : K) M
    ⟨⟨_, .of_pow prime.1.pos (e.symm ▸ (algebraMap _ (𝓞 M) b).2)⟩, RingOfIntegers.ext e⟩
  obtain ⟨W, _⟩ := exists_over M u
  have := Ideal.LiesOver.trans W.asIdeal u.asIdeal v.asIdeal
  have ram (val : u.intValuation b = .exp (-1)) : l ∣ W.asIdeal.ramificationIdx (𝓞 E) := by
    rw [Ideal.ramificationIdx_tower u.asIdeal W.asIdeal]
    refine (power (x := W.valuation M β) ?_).mul_left _
    rw [← map_pow, show (β : M) ^ l = algebraMap K M b from congrArg Subtype.val e, ← u.valuation_liesOver M W, (u.valuation_of_algebraMap b).trans val,
      Ideal.ramificationIdx'_eq_ramificationIdx _ _ u.ne_bot]
  have inert (h : ∀ x, x ^ l ≠ Ideal.Quotient.mk u.asIdeal b) : l ∣ W.asIdeal.inertiaDeg (𝓞 E) := by
    rw [Ideal.inertiaDeg_tower u.asIdeal W.asIdeal]
    refine (((Nat.dvd_prime prime.1).1 (dvd_of_mul_left_dvd (deg ▸ mul_dvd K W))).resolve_left fun one => ?_).symm.dvd.mul_left _
    have card := Ideal.absNorm_pow_inertiaDeg u.asIdeal W.asIdeal
    rw [one, pow_one] at card
    let _ := Ideal.Quotient.field u.asIdeal
    have bij := (algebraMap (𝓞 K ⧸ u.asIdeal) (𝓞 M ⧸ W.asIdeal)).injective.bijective_of_nat_card_le card.ge
    obtain ⟨x, f⟩ := bij.2 (Ideal.Quotient.mk _ β)
    exact h x (bij.1 (by rw [map_pow, f, ← map_pow, e]; rfl))
  have key (dvd) := exists_part v odd W ((finrank_mul_finrank E K M).symm.trans (congrArg _ deg)) (coprime_degree E z) dvd fun U mem => by
    obtain ⟨u, _⟩ := exists_under K U
    rw [Ideal.inertiaDeg_tower u.asIdeal U.asIdeal, Ideal.ramificationIdx_tower u.asIdeal U.asIdeal, mul_mul_mul_comm,
      ((Nat.dvd_prime prime.1).1 ((mul_dvd K U).trans deg.dvd)).resolve_right fun all => ?_, mul_one]
    · exact mul_dvd E u
    refine smul_ne (σ := (autEquivZmod irr M z).symm (.ofAdd (1 : ℕ))) (β := β) (z.toInteger_isPrimitiveRoot.map_of_injective (FaithfulSMul.algebraMap_injective _ (𝓞 M)))
      (smul_algebraMap ..) (RingOfIntegers.ext ((autEquivZmod_symm_apply_natCast irr M (congrArg Subtype.val e) z 1).trans (by rw [pow_one, Algebra.smul_def]; rfl))) ?_ mem
      ((Subgroup.eq_top_of_card_eq (MulAction.stabilizer Gal(M/K) U.asIdeal) (by rw [card_stabilizer, all, IsGalois.card_aut_eq_finrank, deg])).ge (Subgroup.mem_top _))
    suffices (l : 𝓞 K) ^ 3 ∣ b - 1 by simpa [e] using _root_.map_dvd (algebraMap _ (𝓞 M)) this
    have one (σ : Gal(K/E)) : Ideal.Quotient.mk (.span {(l : 𝓞 K) ^ 3}) (σ • a) = 1 := Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by
      simpa only [map_pow, map_natCast, map_sub, map_one] using! _root_.map_dvd (MulSemiringAction.toRingHom _ _ σ) near))
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← hb]
    simp only [resolvent, map_prod, map_pow, one, one_pow, Finset.prod_const_one, map_one]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e, f, at', all, p, -⟩ := key ((ram h).mul_right _)
    obtain rfl := Nat.dvd_antisymm (Dvd.intro _ all) (p (ram h))
    rwa [(mul_eq_left₀ prime.1.ne_zero).1 all] at at'
  obtain ⟨e, f, at', all, -, p⟩ := key ((inert h).mul_left _)
  obtain rfl := Nat.dvd_antisymm (Dvd.intro_left _ all) (p (inert h))
  rwa [(mul_eq_right₀ prime.1.ne_zero).1 all] at at'

end Fields
open Fields

theorem exists_ramified (prime : l.Prime) (odd : 2 < l) (one : (v.asIdeal.absNorm : ZMod l) = 1) : Attains v l 1 := by
  have := Fact.mk prime
  obtain ⟨u, _⟩ := exists_over (CyclotomicField l E) v
  obtain ⟨c, val⟩ := u.intValuation_exists_uniformizer
  obtain ⟨a, close, near, others⟩ := exists_near E (l := l) u (mt Ideal.Quotient.eq_zero_iff_mem.2 (cast_ne v u one_ne_zero (by simpa))) c
  have free := Subgroup.card_eq_one.1 (Nat.dvd_one.1 (card_stabilizer_dvd v u (l := l) one_ne_zero (by simpa)))
  refine (attains_of_resolvent v (IsCyclotomicExtension.zeta_spec l E _) u odd rfl near).1 ?_
  rw [Fields.resolvent, map_prod, Fintype.prod_eq_single 1 fun σ ne => ?_]
  · simp only [inv_one, map_one, Units.val_one, ZMod.val_one, pow_one, one_smul]
    exact (u.intValuation.map_eq_of_sub_lt (((u.intValuation_le_pow_iff_mem _ 2).2 close).trans_lt (val ▸ WithZero.exp_lt_exp.2 (by simp)))).trans val
  rw [map_pow, u.intValuation_eq_one_iff.2 (mt Ideal.Quotient.eq_zero_iff_mem.2 ((others σ fun e => ne (free.le e)).trans_ne one_ne_zero)), one_pow]

open Classical in
theorem exists_inert' (prime : l.Prime) (odd : 2 < l) (no : ¬l ∣ v.asIdeal.absNorm) : Attains v 1 l := by
  have := Fact.mk prime
  have one := ZMod.pow_card_sub_one_eq_one ((ZMod.natCast_eq_zero_iff _ l).not.2 no)
  obtain ⟨K, _, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra E K), IsCyclotomicExtension {l} E K := ⟨CyclotomicField l E, _, inferInstance, _, inferInstance⟩
  have := IsCyclotomicExtension.isGalois {l} E K
  have z := IsCyclotomicExtension.zeta_spec l E K
  obtain ⟨u, _⟩ := exists_over K v
  have ne := cast_ne v u (by omega) one
  let _ := Ideal.Quotient.field u.asIdeal
  let π := Ideal.Quotient.mk u.asIdeal
  have top := z.toInteger_isPrimitiveRoot.pow_eq_one
  have order : orderOf (π z.toInteger) = l := orderOf_eq_prime (by rw [← map_pow, top, map_one]) fun e =>
    z.toInteger_isPrimitiveRoot.ne_one prime.one_lt (root_eq π ne top (one_pow _) e)
  obtain ⟨N, card⟩ : l ∣ Nat.card (𝓞 K ⧸ u.asIdeal)ˣ := Nat.card_units (𝓞 K ⧸ u.asIdeal) ▸
    ((ZMod.natCast_eq_natCast_iff ..).1 (Nat.cast_one.trans (norm_eq_one v u (by omega) one).symm)).dvd'
  obtain ⟨g, gen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (𝓞 K ⧸ u.asIdeal)ˣ)
  have prim : IsPrimitiveRoot (g.1 ^ N) l := (IsPrimitiveRoot.coe_units_iff.2 (gen ▸ .orderOf g)).pow Nat.card_pos (card.trans (mul_comm ..))
  obtain ⟨i, -, hi⟩ := (order ▸ IsPrimitiveRoot.orderOf (π z.toInteger) : IsPrimitiveRoot _ l).eq_pow_of_pow_eq_one prim.pow_eq_one
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective g.1
  obtain ⟨a, close, near, others⟩ := exists_near E (l := l) u (mt Ideal.Quotient.eq_zero_iff_mem.2 ne) c
  have val : π (Fields.resolvent E z a) ^ N = ∏ σ, if σ ∈ MulAction.stabilizer Gal(K/E) u.asIdeal then g.1 ^ N else 1 := by
    rw [Fields.resolvent, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun σ _ => ?_
    split_ifs with m
    swap; rw [map_pow, others σ m, one_pow, one_pow]
    have e : π (a ^ N) = π (z.toInteger ^ i) := by rw [map_pow, map_pow, hi, ← hc, Ideal.Quotient.eq.2 (Ideal.pow_le_self two_ne_zero close)]
    replace e := Ideal.Quotient.eq.2 (smul_sub σ _ (z.toInteger ^ i) ▸ m.le (Ideal.smul_mem_pointwise_smul σ _ _ (Ideal.Quotient.eq.1 e)))
    rw [map_pow, pow_right_comm, ← map_pow, ← smul_pow', e, ← hi, ← map_pow, ← map_pow, ← smul_pow', pow_right_comm, smul_pow',
      show z.toInteger ^ (z.autToPow E σ⁻¹ : ZMod l).val = σ⁻¹ • z.toInteger from RingOfIntegers.ext (z.autToPow_spec E σ⁻¹), smul_inv_smul]
  refine (attains_of_resolvent v z u (by omega) rfl near).2 fun x e => ?_
  rw [← e, ← pow_mul, ← card, ← Finset.prod_filter, Finset.prod_const, ← Fintype.card_subtype, Fintype.card_eq_nat_card] at val
  have x0 : x ≠ 0 := ne_zero_pow Nat.card_pos.ne' (val.trans_ne (by simp))
  refine prime.ne_one ((coprime_degree E z).eq_one_of_dvd ((prim.dvd_of_pow_eq_one _ (val.symm.trans congr($(pow_card_eq_one' (x := Units.mk0 x x0)).1))).trans ?_))
  exact card_stabilizer E u ▸ mul_dvd E u

theorem exists_inert (prime : l.Prime) (big : v.asIdeal.absNorm < l) : Attains v 1 l :=
  have two := NumberField.HeightOneSpectrum.one_lt_absNorm v
  exists_inert' v prime (by omega) (Nat.not_dvd_of_pos_of_lt two.pos big)

end ArthurParameters.Change
