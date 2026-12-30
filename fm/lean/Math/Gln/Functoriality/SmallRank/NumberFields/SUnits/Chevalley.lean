import Gln.Functoriality.SmallRank.NumberFields.SUnits.ChevalleyStatement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
section
open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions
namespace WeilDeligneTheory.B
lemma root_fixed_of_approximation₂ {k : Fld} [NumberField k] {P : Ideal Zb} [hP : P.IsMaximal] {r : ℕ}
    (hr : (r : Zb) ∉ P) (u : kˣ) {c : k} (hc : (placeUnderMaximalIdeal₃ k P).valuation k (c ^ r / u - 1) < 1) {y : Qb}
    (hy : y ^ r = ((u : k) : Qb)) {g : G} (hg : g ∈ Gal k) (hD : g ∈ Dec P)
    (hμ : ∀ e : Zb, e ^ r = 1 → g • e = e) : g y = y := by
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨a, b, hab⟩ := (placeUnderMaximalIdeal₃ k P).exists_primeCompl_mul_eq_of_integer (K := k) _ hc.le
  have hb : (b : 𝓞 k) ∉ (placeUnderMaximalIdeal₃ k P).asIdeal := b.2
  have ha : a ∈ (placeUnderMaximalIdeal₃ k P).asIdeal := by
    rw [← (placeUnderMaximalIdeal₃ k P).valuation_lt_one_iff_mem (K := k)]
    have h1 := ((placeUnderMaximalIdeal₃ k P).valuation_eq_one_iff_notMem (K := k)).2 hb
    have h2 := congrArg ((placeUnderMaximalIdeal₃ k P).valuation k) hab
    rw [map_mul] at h2
    change _ * (placeUnderMaximalIdeal₃ k P).valuation k (b : 𝓞 k) = (placeUnderMaximalIdeal₃ k P).valuation k a at h2
    rw [← h2, h1, mul_one]; exact hc
  set A := algebraMap (𝓞 k) Zb a
  set B := algebraMap (𝓞 k) Zb b
  have hA : A ∈ P := ha
  have hB : B ∉ P := hb
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_pow hr0] at hy; exact u.ne_zero (by exact_mod_cast hy.symm)
  have hq : (((c : Qb) / y) ^ r - 1) * (B : Qb) = A := by
    rw [div_pow, hy]
    have := congrArg (fun x : k => (x : Qb)) hab
    push_cast at this
    exact this
  have hY : ((B : Qb) * (c / y)) ^ r = ((B ^ r + B ^ (r - 1) * A : Zb) : Qb) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    change _ = (B : Qb) ^ s.succ + (B : Qb) ^ (s.succ - 1) * (A : Qb)
    rw [← hq, mul_pow]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  have hint : IsIntegral ℤ ((B : Qb) * (c / y)) :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hr0) (hY ▸ (B ^ r + B ^ (r - 1) * A).2)
  let Y : Zb := ⟨_, hint⟩
  have hY' : Y ^ r = B ^ r + B ^ (r - 1) * A := NumberField.RingOfIntegers.ext hY
  have : NeZero r := ⟨hr0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  have hζ' := hζ.toInteger_isPrimitiveRoot
  have hp := hζ'.pow_sub_pow_eq_prod_sub_mul Y B (Nat.pos_of_ne_zero hr0)
  have hm : Y ^ r - B ^ r ∈ P := by rw [hY', add_sub_cancel_left]; exact P.mul_mem_left _ hA
  rw [hp, Ideal.IsPrime.prod_mem_iff] at hm
  obtain ⟨e, he, hm⟩ := hm
  rw [Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hr0)] at he
  have hgB : g • B = B := smul_alg hg _
  have hgA : g • A = A := smul_alg hg _
  have key : g • Y = Y := by
    refine kummer_eq hr (fun hYP => hB (hP.isPrime.mem_of_pow_mem r ?_)) ?_ ?_
    · have := P.sub_mem (P.pow_mem_of_mem hYP r (Nat.pos_of_ne_zero hr0))
        (P.mul_mem_left (B ^ (r - 1)) hA)
      rwa [hY', add_sub_cancel_right] at this
    · rw [← smul_pow', hY', smul_add, smul_mul', smul_pow', smul_pow', hgA, hgB]
    · have := P.sub_mem ((smul_mem_iff_of_Dec hD _).2 hm) hm
      rw [smul_sub, smul_mul', hμ e he, hgB] at this
      simpa using this
  have key' : g ((B : Qb) * (c / y)) = (B : Qb) * (c / y) := congrArg (fun x : Zb => (x : Qb)) key
  have hB0 : (B : Qb) ≠ 0 := fun h => hB (by
    have : B = 0 := NumberField.RingOfIntegers.ext h
    rw [this]; exact P.zero_mem)
  have hc0 : (c : Qb) ≠ 0 := fun h => by
    have : c = 0 := by exact_mod_cast h
    simp [this, hr0] at hc
  have e1 : g (B : Qb) = B := congrArg (fun x : Zb => (x : Qb)) hgB
  rw [map_mul, map_div₀, e1, mem_Gal.1 hg c c.2] at key'
  have hgy : g y ≠ 0 := by simpa using hy0
  field_simp at key'
  exact key'.symm


lemma fix_mu' {m : ℕ} (hm : 0 < m) {ζ : Qb} (hζ : IsPrimitiveRoot ζ m) {h : G} (hh : h ζ = ζ)
    {e : Qb} (he : e ^ m = 1) : h e = e := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one he
  rw [map_pow, hh]

lemma exists_B {k : Fld} [NumberField k] (S : Finset (HeightOneSpectrum (𝓞 k))) {m : ℕ} (hm : m ≠ 0) :
    ∃ B : Finset ℕ, (∀ p ∈ B, p.Prime) ∧ (∀ v ∈ S, ∃ p ∈ B, (p : 𝓞 k) ∈ v.asIdeal) ∧
      ∀ (Q : Ideal Zb) [Q.IsMaximal], (∀ p ∈ B, (p : Zb) ∉ Q) → placeUnderMaximalIdeal₃ k Q ∉ S ∧ (m : Zb) ∉ Q := by
  have : ∀ v : HeightOneSpectrum (𝓞 k), ∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ v.asIdeal := fun v => by
    obtain ⟨P, hP, rfl⟩ := CharactersWithLocalConditions.exists_over v
    obtain ⟨p, h1, h2⟩ := exists_prime_under P
    exact ⟨p, h1, (nat_mem_under k P p).2 h2⟩
  choose f h1 h2 using this
  refine ⟨S.image f ∪ m.primeFactors, fun p hp => ?_,
    fun v hv => ⟨f v, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv), h2 v⟩,
    fun Q _ h => ⟨fun hs => ?_, fun hq => ?_⟩⟩
  · rcases Finset.mem_union.1 hp with h | h
    · obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h; exact h1 v
    · exact Nat.prime_of_mem_primeFactors h
  · exact h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)) ((nat_mem_under k Q _).1 (h2 (placeUnderMaximalIdeal₃ k Q)))
  · obtain ⟨p, a, b⟩ := exists_prime_mem hm hq
    exact h p (Finset.mem_union_right _ a) b

lemma exists_T (hC : Chebotarev) (k : Fld) [NumberField k] (S B : Finset (HeightOneSpectrum (𝓞 k)))
    {m : ℕ} (hm : 0 < m) {ζ : Qb} (hζ : IsPrimitiveRoot ζ m) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T B ∧ ∀ u : kˣ, (∀ v ∉ S, (m : ℤ) ∣ ord v u) →
      (∀ t ∈ T, ∃ c : k, t.valuation k (c ^ m / u - 1) < 1) →
      ∃ y : Qb, y ^ m = ((u : k) : Qb) ∧ ∀ h ∈ Gal k, h ζ = ζ → h y = y := by
  have := fd_adjoin ζ
  obtain ⟨B', hB, -, hB'⟩ := exists_B B hm.ne'
  obtain ⟨U, hU⟩ := vFinite k m hm S
  choose y hy using fun u : kˣ => IsAlgClosed.exists_pow_nat_eq ((u : k) : Qb) hm
  choose Q hQ hQB hQs hQy using fun u : kˣ => exists_t hC
    (le_sup_left : k ≤ k ⊔ IntermediateField.adjoin ℚ {ζ}) B' hB (y u)
  refine ⟨U.image fun u => placeUnderMaximalIdeal₃ k (Q u), Finset.disjoint_left.2 fun v hv => ?_, fun u hu hT => ?_⟩
  · obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hv
    exact (hB' _ (hQB u)).1
  obtain ⟨u₀, hu₀, b, rfl⟩ := hU u hu
  have hyN : y u₀ ∈ k ⊔ IntermediateField.adjoin ℚ {ζ} := by
    by_contra hc
    obtain ⟨φ, hφ, hne⟩ := hQy u₀ hc
    obtain ⟨c, hz⟩ := hT _ (Finset.mem_image_of_mem _ hu₀)
    refine hne (root_fixed_of_approximation₂ (hB' _ (hQB u₀)).2 u₀ (c := c / b) ?_ (hy u₀) hφ.2 hφ.1
      fun e he => NumberField.RingOfIntegers.ext ?_)
    · rw [div_pow, div_div, mul_comm]; simpa using hz
    · exact fix_mu' hm hζ (mem_Gal_adjoin.1 (Gal_anti le_sup_right (hQs u₀ hφ)))
        (congrArg (fun x : Zb => (x : Qb)) he)
  refine ⟨y u₀ * ((b : k) : Qb), by rw [mul_pow, hy]; simp, fun h hh e => ?_⟩
  rw [map_mul, mem_Gal.1 hh _ (b : k).2,
    mem_Gal.1 (show h ∈ Gal _ by rw [Gal_sup]; exact ⟨hh, mem_Gal_adjoin.2 e⟩) _ hyN]

lemma sah_lemma_cyclotomic {k : Fld} {m : ℕ} (hm : 0 < m) {ζ y : Qb} (hζ : IsPrimitiveRoot ζ m) (u : kˣ)
    (hy : y ^ m = ((u : k) : Qb)) (hf : ∀ h ∈ Gal k, h ζ = ζ → h y = y) :
    ∃ d j : ℕ, m = d * j ∧ ζ ^ j ∈ k ∧ ∃ w : kˣ, u ^ d = w ^ m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hu0 : ((u : k) : Qb) ≠ 0 := by simp
  have hy0 : y ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hy; exact hu0 hy.symm
  have hz0 := hζ.ne_zero hm.ne'
  let H : AddSubgroup ℤ :=
    { carrier := {e | ∃ w : kˣ, u ^ e = w ^ m}
      add_mem' := by rintro a b ⟨v, hv⟩ ⟨w, hw⟩; exact ⟨v * w, by rw [zpow_add, hv, hw, mul_pow]⟩
      zero_mem' := ⟨1, by simp⟩
      neg_mem' := by rintro a ⟨v, hv⟩; exact ⟨v⁻¹, by rw [zpow_neg, hv, inv_pow]⟩ }
  have ex : ∀ σ : G, ∃ a : ℕ, σ ζ = ζ ^ a := fun σ => by
    obtain ⟨a, -, h⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
    exact ⟨a, h.symm⟩
  have key : ∀ σ ∈ Gal k, ∀ a : ℕ, σ ζ = ζ ^ a → (a : ℤ) - 1 ∈ H := fun σ hσ a ha => by
    have hs0 : σ y ≠ 0 := by simpa using hy0
    have hz : y ^ a / σ y ∈ k := mem_of_fixed fun τ hτ => by
      obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := τ y / y) (by
        rw [div_pow, ← map_pow, hy, mem_Gal.1 hτ _ (u : k).2, div_self hu0])
      have e1 : τ y = ζ ^ i * y := by rw [hi]; field_simp
      obtain ⟨b, hb⟩ := ex τ
      have e2 : τ (σ y) = σ (τ y) := by
        have := hf ((σ * τ)⁻¹ * (τ * σ)) (mul_mem (inv_mem (mul_mem hσ hτ)) (mul_mem hτ hσ)) (by
          rw [AlgEquiv.mul_apply, show (τ * σ) ζ = (σ * τ) ζ by
            simp only [AlgEquiv.mul_apply, ha, hb, map_pow, ← pow_mul, mul_comm],
            ← AlgEquiv.mul_apply, inv_mul_cancel]; rfl)
        have h2 := congrArg (σ * τ) this
        rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h2
      rw [map_div₀, map_pow, e2, e1, map_mul, map_pow, ha, mul_pow, ← pow_mul, ← pow_mul, mul_comm i]
      field_simp
    have h0 : (⟨_, hz⟩ : k) ≠ 0 := fun h => div_ne_zero (pow_ne_zero a hy0) hs0 (congrArg Subtype.val h)
    refine ⟨Units.mk0 _ h0, Units.ext (Subtype.ext ?_)⟩
    rw [zpow_sub, zpow_natCast, zpow_one]
    push_cast
    simp only [Units.val_mk0]
    rw [div_pow, ← map_pow, hy, mem_Gal.1 hσ _ (u : k).2, ← pow_mul, mul_comm a, pow_mul, hy,
      div_eq_mul_inv]
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic H
  have hH : ∀ e ∈ H, (d.natAbs : ℤ) ∣ e := fun e he => by
    rw [hd, AddSubgroup.mem_closure_singleton] at he
    obtain ⟨n, rfl⟩ := he
    simp
  obtain ⟨j, hj⟩ : d.natAbs ∣ m := by exact_mod_cast hH m ⟨u, by simp⟩
  have hdH : (d.natAbs : ℤ) ∈ H := by
    have : d ∈ H := hd ▸ AddSubgroup.subset_closure rfl
    rcases Int.natAbs_eq d with h | h
    · exact h ▸ this
    · rw [h] at this; simpa using H.neg_mem this
  refine ⟨_, j, hj, mem_of_fixed fun σ hσ => ?_, hdH.imp fun w h => by rw [← h, zpow_natCast]⟩
  obtain ⟨a, ha⟩ := ex σ
  obtain ⟨s, hs⟩ := hH _ (key σ hσ a ha)
  rw [map_pow, ha, ← pow_mul, ← zpow_natCast, ← zpow_natCast ζ j, Nat.cast_mul,
    show (a : ℤ) * j = m * s + j by rw [hj, ← sub_eq_iff_eq_add, ← sub_one_mul, hs]; push_cast; ring,
    zpow_add₀ hz0, zpow_mul, zpow_natCast, hζ.pow_eq_one]
  simp

lemma exists_pow_eq_of_local_pow (hC : Chebotarev) (k : Fld) [NumberField k] (S : Finset (HeightOneSpectrum (𝓞 k)))
    {r : ℕ} (hr : r.Prime) : ∃ T : Finset (HeightOneSpectrum (𝓞 k)), Disjoint T S ∧ ∀ u : kˣ,
      (∀ v ∉ S, (r : ℤ) ∣ ord v u) → (∀ t ∈ T, ∃ z, loc t u = z ^ r) → ∃ w, u = w ^ r := by
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  obtain ⟨T, h1, h2⟩ := exists_T hC k S S hr.pos hζ
  refine ⟨T, h1, fun u hu hT => ?_⟩
  obtain ⟨y, hy, hf⟩ := h2 u hu fun t ht => (hT t ht).elim (approx t u)
  obtain ⟨d, j, e, hj, w, hw⟩ := sah_lemma_cyclotomic hr.pos hζ u hy hf
  rcases (Nat.dvd_prime hr).1 ⟨j, e⟩ with rfl | rfl
  · exact ⟨w, by simpa using hw⟩
  · obtain rfl : j = 1 := (Nat.mul_eq_left hr.ne_zero).1 e.symm
    have : y ∈ k := mem_of_fixed fun g hg => hf g hg (mem_Gal.1 hg _ (by simpa using hj))
    have h0 : (⟨y, this⟩ : k) ≠ 0 := fun h => by
      rw [show y = 0 from congrArg Subtype.val h, zero_pow hr.ne_zero] at hy
      simpa using hy.symm
    exact ⟨Units.mk0 _ h0, Units.ext (Subtype.ext (by simpa using hy.symm))⟩
end WeilDeligneTheory.B
end
section
open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions
namespace WeilDeligneTheory.B
section
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
lemma v_one {x : K} (h : v (x - 1) < 1) : v x = 1 := by simpa using v.map_one_add_of_lt h
lemma v_mul {x y : K} (h : v (x - 1) < 1) (h' : v (y - 1) < 1) : v (x * y - 1) < 1 := by
  rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
  exact v.map_add_lt (by rwa [map_mul, v_one h, one_mul]) h
lemma v_pow {x : K} (h : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact v_mul ih h
lemma v_inv {x : K} (h : v (x - 1) < 1) : v (x⁻¹ - 1) < 1 := by
  have h1 := v_one h
  have : x ≠ 0 := by rintro rfl; simp at h1
  rw [show x⁻¹ - 1 = -(x - 1) * x⁻¹ by field_simp; ring, map_mul, map_inv₀, h1, v.map_neg]
  simpa using h
lemma v_root {x : K} (h : v (x - 1) < 1) {n : ℕ} (hn : v n = 1) (e : x ^ n = 1) : x = 1 := by
  by_contra h1
  have h2 := geom_sum_mul x n
  rw [e, sub_self, mul_eq_zero, or_iff_left (sub_ne_zero.2 h1)] at h2
  have h3 : v (∑ i ∈ Finset.range n, (x ^ i - 1)) < 1 :=
    v.map_sum_lt one_ne_zero fun i _ => v_pow h i
  rw [Finset.sum_sub_distrib, h2] at h3
  simp [hn] at h3
end

attribute [local instance] Ideal.Quotient.field in
lemma unit_pow {k : Fld} [NumberField k] (t : HeightOneSpectrum (𝓞 k)) : ∃ e : ℕ, 0 < e ∧
    ∀ w : k, t.valuation k w = 1 → t.valuation k (w ^ e - 1) < 1 := by
  have := t.isMaximal
  have : Finite (𝓞 k ⧸ t.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ t.ne_bot
  let _ := Fintype.ofFinite (𝓞 k ⧸ t.asIdeal)
  have h : ∀ a : 𝓞 k, t.valuation k (a : k) = 1 →
      t.valuation k ((a : k) ^ (Fintype.card (𝓞 k ⧸ t.asIdeal) - 1) - 1) < 1 := fun a ha => by
    have h1 := (t.valuation_eq_one_iff_notMem (K := k)).1 ha
    have h2 := FiniteField.pow_card_sub_one_eq_one (Ideal.Quotient.mk t.asIdeal a)
      (mt Ideal.Quotient.eq_zero_iff_mem.1 h1)
    rw [← map_pow, ← map_one (Ideal.Quotient.mk t.asIdeal), Ideal.Quotient.eq,
      ← t.valuation_lt_one_iff_mem (K := k)] at h2
    simpa using h2
  refine ⟨_, Nat.sub_pos_of_lt (Fintype.one_lt_card (α := 𝓞 k ⧸ t.asIdeal)), fun w hw => ?_⟩
  obtain ⟨a, b, hab⟩ := t.exists_primeCompl_mul_eq_of_integer (K := k) _ hw.le
  have hb := (t.valuation_eq_one_iff_notMem (K := k)).2 b.2
  change w * ((b : 𝓞 k) : k) = (a : k) at hab
  change t.valuation k ((b : 𝓞 k) : k) = 1 at hb
  have ha : t.valuation k (a : k) = 1 := by rw [← hab, map_mul, hw, hb, mul_one]
  have hb0 : ((b : 𝓞 k) : k) ≠ 0 := fun e => by simp [e] at hb
  rw [(eq_mul_inv_iff_mul_eq₀ hb0).2 hab, mul_pow, inv_pow]
  exact v_mul (h a ha) (v_inv (h b hb))
end WeilDeligneTheory.B

namespace WeilDeligneTheory
open B
theorem chevalley (hC : Chebotarev) : Chevalley := by
  intro k _ S B n hn
  let W := NumberField.Units.torsionOrder k
  have hW : W ≠ 0 := NumberField.Units.torsionOrder_ne_zero k
  obtain ⟨B', hB, -, hB'⟩ := exists_B B hW
  obtain ⟨Q, hQ, hQB, -⟩ := exists_t hC (le_refl k) B' hB 0
  obtain ⟨e, he, hE⟩ := unit_pow (placeUnderMaximalIdeal₃ k Q)
  have hm : 0 < n * e * W := by positivity
  have : NeZero (n * e * W) := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (n * e * W)
  obtain ⟨T, h1, h2⟩ := exists_T hC k S B hm hζ
  refine ⟨insert (placeUnderMaximalIdeal₃ k Q) T, Finset.disjoint_insert_left.2 ⟨(hB' Q hQB).1, h1⟩, fun u hu hT => ?_⟩
  obtain ⟨y, hy, hf⟩ := h2 u (fun v hv => by simp [ord, hu v hv]) fun t ht =>
    ⟨1, by simpa using v_inv (hT t (Finset.mem_insert_of_mem ht))⟩
  obtain ⟨d, j, ej, hj, w, hw⟩ := sah_lemma_cyclotomic hm hζ u hy hf
  have hd : d ≠ 0 := by rintro rfl; omega
  have : NeZero d := ⟨hd⟩
  have hp : IsPrimitiveRoot (⟨ζ ^ j, hj⟩ : k) d :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap k Qb) (hζ.pow hm (by rw [ej, mul_comm]))
      (algebraMap k Qb).injective
  obtain ⟨s, hs⟩ : d ∣ W := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hp
  have h3 : u ^ W = ((w ^ s) ^ (e * n)) ^ W := by
    conv_lhs => rw [hs, pow_mul, hw]
    simp only [← pow_mul]; congr 1; ring
  generalize w ^ s = x at h3
  have h0 := hT _ (Finset.mem_insert_self _ _)
  have hv : ∀ v : HeightOneSpectrum (𝓞 k), v.valuation k (u : k) = 1 → v.valuation k (x : k) = 1 :=
    fun v h => by
      have := congrArg (fun z : kˣ => v.valuation k (z : k)) h3
      simp only [Units.val_pow_eq_pow_val, map_pow, h, one_pow, ← pow_mul] at this
      exact (pow_eq_one_iff_left (by positivity)).1 this.symm
  have h4 : (u : k) * ((x : k) ^ e) ⁻¹ ^ n = 1 :=
    v_root (v_mul h0 (v_pow (v_inv (hE _ (hv _ (v_one h0)))) n)) (n := W)
      (by simpa using ((placeUnderMaximalIdeal₃ k Q).valuation_eq_one_iff_notMem (K := k) (r := (W : 𝓞 k))).2
            fun h => (hB' Q hQB).2 ((nat_mem_under k Q W).1 h))
      (by
        have := congrArg (fun z : kˣ => (z : k)) h3
        simp only [Units.val_pow_eq_pow_val] at this
        rw [mul_pow, this, inv_pow, ← pow_mul (x : k) e n, ← mul_pow, mul_inv_cancel₀ (by simp), one_pow])
  refine ⟨x ^ e, fun v h => by simp [hv v (hu v h)], Units.ext ?_⟩
  rw [inv_pow, mul_inv_eq_one₀ (by simp)] at h4
  simpa using h4
end WeilDeligneTheory
end
