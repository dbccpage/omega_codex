import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Ideal PadicHodge
namespace ArtinGaloisProofs.lvl178
noncomputable section

def Bd (p : ℕ) {C B : Type} [CommRing C] [CommRing B] (ι : C →+* B) (c : ℕ) (b : B) : Prop :=
  ∃ z : C, ι z = (p : B) ^ c * b

section Gen
variable {p : ℕ} {C B : Type} [CommRing C] [CommRing B] (ι : C →+* B)

theorem Bd_of (c : ℕ) (z : C) : Bd p ι c (ι z) := ⟨(p : C) ^ c * z, by simp⟩

theorem Bd_zero (c : ℕ) : Bd p ι c 0 := ⟨0, by simp⟩

theorem Bd_add {c : ℕ} {a b : B} (ha : Bd p ι c a) (hb : Bd p ι c b) : Bd p ι c (a + b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x + y, by rw [map_add, hx, hy, mul_add]⟩

theorem Bd_neg {c : ℕ} {a : B} (ha : Bd p ι c a) : Bd p ι c (-a) := by
  obtain ⟨x, hx⟩ := ha
  exact ⟨-x, by rw [map_neg, hx, mul_neg]⟩

theorem Bd_mul {c d : ℕ} {a b : B} (ha : Bd p ι c a) (hb : Bd p ι d b) : Bd p ι (c + d) (a * b) := by
  obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
  exact ⟨x * y, by rw [map_mul, hx, hy, pow_add]; ring⟩

theorem Bd_mono {c d : ℕ} (h : c ≤ d) {a : B} (ha : Bd p ι c a) : Bd p ι d a := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(p : C) ^ e * x, by rw [map_mul, hx, map_pow, map_natCast, pow_add]; ring⟩

theorem bounded_map_mul {c : ℕ} (z : C) {a : B} (ha : Bd p ι c a) : Bd p ι c (ι z * a) := by
  simpa using Bd_mul ι (Bd_of ι 0 z) ha

theorem Bd_pow {c : ℕ} {a : B} (ha : Bd p ι c a) (n : ℕ) : Bd p ι (c * n) (a ^ n) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Bd_mul ι ih ha

theorem Bd_sum {c : ℕ} {ι' : Type} (s : Finset ι') (f : ι' → B) (h : ∀ i ∈ s, Bd p ι c (f i)) :
    Bd p ι c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd_zero ι c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Bd_add ι (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Bd_nat {c : ℕ} {a : B} (ha : Bd p ι c a) (m : ℕ) : Bd p ι c ((m : B) * a) := by
  have := bounded_map_mul ι (m : C) ha
  rwa [map_natCast] at this

theorem Bd_one_add_pow {c k : ℕ} {η : B} (hη : Bd p ι c η) (hk : η ^ k = 0) (q : ℕ) :
    Bd p ι (c * k) ((1 + η) ^ q) := by
  rw [add_comm, add_pow]
  refine Bd_sum ι _ _ fun j _ => ?_
  rw [show η ^ j * 1 ^ (q - j) * (q.choose j : B) = (q.choose j : B) * η ^ j by ring]
  refine Bd_nat ι ?_ _
  rcases lt_or_ge j k with h | h
  · exact Bd_mono ι (Nat.mul_le_mul_left c h.le) (Bd_pow ι hη j)
  · rw [show j = k + (j - k) by omega, pow_add, hk, zero_mul]; exact Bd_zero ι _

end Gen

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem haus_img {C B : Type} [CommRing C] [CommRing B] [IsAdicComplete (span {(p : C)}) C] (ι : C →+* B)
    (hι : Function.Injective ι) (D : B) (h : ∀ N, ∃ t : C, D = ι ((p : C) ^ N * t)) : D = 0 := by
  obtain ⟨t0, h0⟩ := h 0
  have : t0 = 0 := by
    refine haus_dvd (p : C) fun N => ?_
    obtain ⟨t, ht⟩ := h N
    refine ⟨t, hι ?_⟩
    rw [← ht, h0, pow_zero, one_mul]
  rw [h0, this]; simp

theorem ext_ring {P A C B : Type} [CommRing P] [CommRing A] [CommRing C] [CommRing B]
    [IsAdicComplete (span {(p : C)}) C] (ι : C →+* B) (hι : Function.Injective ι) (hp : IsUnit (p : B))
    (g : P →+* A) (G : P →+* B) (c : ℕ) (hG : ∀ f, Bd p ι c (G f))
    (hd : ∀ N a, ∃ f z, a - g f = (p : A) ^ N * z)
    (hdiv : ∀ N f z, g f = (p : A) ^ N * z → ∃ w, ι ((p : C) ^ N * w) = (p : B) ^ c * G f) :
    ∃ J : A →+* B, (∀ f, J (g f) = G f) ∧ ∀ a, Bd p ι c (J a) := by
  choose G' hG' using hG
  have G'add : ∀ a b, G' (a + b) = G' a + G' b := fun a b => hι (by rw [map_add, hG', hG', hG', map_add, mul_add])
  have G'sub : ∀ a b, G' (a - b) = G' a - G' b := fun a b => by
    have := G'add (a - b) b; rw [sub_add_cancel] at this; rw [this, add_sub_cancel_right]
  have hdiv' : ∀ N f, (p : A) ^ N ∣ g f → (p : C) ^ N ∣ G' f := fun N f hf => by
    obtain ⟨z, hz⟩ := hf
    obtain ⟨w, hw⟩ := hdiv N f z hz
    exact ⟨w, hι (by rw [hw]; exact hG' f)⟩
  choose fN hfN using fun a N => hd N a
  have hs0 : ∀ a, ∃ L : C, ∀ N f, (p : A) ^ N ∣ a - g f → (p : C) ^ N ∣ L - G' f := fun a => by
    obtain ⟨L, hL⟩ := prec_dvd (p : C) (fun N => G' (fN a N)) fun N => by
      rw [← G'sub]
      refine hdiv' N _ ?_
      obtain ⟨z, hz⟩ := hfN a N
      obtain ⟨z', hz'⟩ := hfN a (N + 1)
      exact ⟨z - (p : A) * z', by rw [map_sub]; linear_combination hz - hz'⟩
    refine ⟨L, fun N f hf => ?_⟩
    have e : L - G' f = (L - G' (fN a N)) + G' (fN a N - f) := by rw [G'sub]; ring
    rw [e]
    refine dvd_add (hL N) (hdiv' N _ ?_)
    obtain ⟨z, hz⟩ := hfN a N
    rw [map_sub, show g (fN a N) - g f = (a - g f) - (a - g (fN a N)) by ring, hz]
    exact dvd_sub hf (dvd_mul_right _ _)
  choose s hs using hs0
  have sadd : ∀ a b, s (a + b) = s a + s b := fun a b => by
    refine sub_eq_zero.1 (haus_dvd (p : C) fun N => ?_)
    obtain ⟨z, hz⟩ := hfN a N
    obtain ⟨z', hz'⟩ := hfN b N
    have h1 := hs (a + b) N (fN a N + fN b N) ⟨z + z', by rw [map_add]; linear_combination hz + hz'⟩
    have h2 := hs a N (fN a N) ⟨z, hz⟩
    have h3 := hs b N (fN b N) ⟨z', hz'⟩
    rw [G'add] at h1
    have := dvd_sub h1 (dvd_add h2 h3)
    convert this using 1; ring
  set u := hp.unit
  have hu : ((u⁻¹ : Bˣ) : B) ^ c * (p : B) ^ c = 1 := by
    rw [← mul_pow, show (p : B) = (u : B) from rfl, Units.inv_mul, one_pow]
  let J0 : A → B := fun a => ((u⁻¹ : Bˣ) : B) ^ c * ι (s a)
  have pJ : ∀ a, (p : B) ^ c * J0 a = ι (s a) := fun a => by
    simp only [J0]; rw [← mul_assoc, mul_comm ((p : B) ^ c), hu, one_mul]
  have canc : ∀ x y : B, (p : B) ^ c * x = (p : B) ^ c * y → x = y := fun x y h =>
    (hp.pow c).mul_left_cancel h
  have F : ∀ a N f, (p : A) ^ N ∣ a - g f → ∃ t, ι (s a) = ι (G' f) + ι ((p : C) ^ N * t) := fun a N f h => by
    obtain ⟨t, ht⟩ := hs a N f h
    exact ⟨t, by rw [← map_add, ← ht]; simp⟩
  have Jg : ∀ f, J0 (g f) = G f := fun f => by
    have e : s (g f) = G' f := sub_eq_zero.1 (haus_dvd (p : C) fun k => by
      exact hs (g f) k f (by simp))
    exact canc _ _ (by rw [pJ, e, hG'])
  have Jadd : ∀ a b, J0 (a + b) = J0 a + J0 b := fun a b => by simp only [J0, sadd, map_add, mul_add]
  have Jmul : ∀ a b, J0 (a * b) = J0 a * J0 b := fun a b => by
    have hG'm : ∀ f f', (p : C) ^ c * G' (f * f') = G' f * G' f' := fun f f' => hι (by
      rw [map_mul, map_mul, hG', hG', hG', map_pow, map_natCast, map_mul]; ring)
    refine canc _ _ (canc _ _ ?_)
    have D0 := haus_img ι hι ((p : B) ^ c * ((p : B) ^ c * J0 (a * b)) - ((p : B) ^ c * J0 a) * ((p : B) ^ c * J0 b))
      (fun N => by
        obtain ⟨f, z, hz⟩ := hd N a
        obtain ⟨f', z', hz'⟩ := hd N b
        obtain ⟨t1, ht1⟩ := F a N f ⟨z, hz⟩
        obtain ⟨t2, ht2⟩ := F b N f' ⟨z', hz'⟩
        obtain ⟨t3, ht3⟩ := F (a * b) N (f * f') ⟨z * g f' + g f * z' + (p : A) ^ N * z * z', by
          rw [map_mul]; linear_combination b * hz + (g f + (p : A) ^ N * z) * hz'⟩
        refine ⟨(p : C) ^ c * t3 - t1 * G' f' - G' f * t2 - (p : C) ^ N * t1 * t2, ?_⟩
        rw [pJ, pJ, pJ, ht1, ht2, ht3]
        have e1 : (p : B) ^ c = ι ((p : C) ^ c) := by simp
        rw [e1, ← map_add, ← map_add, ← map_add, ← map_mul, ← map_mul, ← map_sub, mul_add, hG'm]
        congr 1; ring)
    rw [sub_eq_zero.1 D0]; ring
  have J0z : J0 0 = 0 := by
    have := sadd 0 0
    rw [add_zero] at this
    have h0 : s 0 = 0 := by linear_combination -this
    simp only [J0, h0, map_zero, mul_zero]
  have J1 : J0 1 = 1 := by rw [← map_one g, Jg, map_one]
  refine ⟨{ toFun := J0, map_one' := J1, map_mul' := Jmul, map_zero' := J0z, map_add' := Jadd }, Jg, fun a => ⟨s a, (pJ a).symm⟩⟩

theorem uniq {P A C B : Type} [CommRing P] [CommRing A] [CommRing C] [CommRing B]
    [IsAdicComplete (span {(p : C)}) C] (ι : C →+* B) (hι : Function.Injective ι) (hp : IsUnit (p : B))
    (g : P →+* A) (hd : ∀ N a, ∃ f z, a - g f = (p : A) ^ N * z) (J1 J2 : A →+* B) (c1 c2 : ℕ)
    (h1 : ∀ a, Bd p ι c1 (J1 a)) (h2 : ∀ a, Bd p ι c2 (J2 a)) (he : ∀ f, J1 (g f) = J2 (g f)) (a : A) :
    J1 a = J2 a := by
  have D0 := haus_img ι hι ((p : B) ^ (c1 + c2) * (J1 a - J2 a)) fun N => by
    obtain ⟨f, z, hz⟩ := hd N a
    obtain ⟨z1, hz1⟩ := h1 z
    obtain ⟨z2, hz2⟩ := h2 z
    refine ⟨(p : C) ^ c2 * z1 - (p : C) ^ c1 * z2, ?_⟩
    rw [eq_add_of_sub_eq hz]
    simp only [map_add, map_mul, map_sub, map_pow, map_natCast, he, hz1, hz2]
    ring
  exact sub_eq_zero.1 ((hp.pow _).mul_left_cancel (by rw [D0, mul_zero]))

end
end ArtinGaloisProofs.lvl178
