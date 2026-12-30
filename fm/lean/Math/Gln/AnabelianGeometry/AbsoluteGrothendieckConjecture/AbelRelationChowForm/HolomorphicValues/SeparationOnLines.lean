import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.FrobeniusDifference

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Hv
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [Field CC] [CharZero CC] {h N : ℕ}

theorem exists_two_other_indices_of_three_le (hN : 3 ≤ N) (i : Fin N) : ∃ j k : Fin N, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  by_cases h0 : i.val = 0
  · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff, h0], by simp [Fin.ext_iff, h0], by simp⟩
  by_cases h1 : i.val = 1
  · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by simp [Fin.ext_iff, h1], by simp [Fin.ext_iff, h1], by simp⟩
  · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff, h0], by simp [Fin.ext_iff, h1], by simp⟩

omit [CharZero CC] in
theorem additive_of_sum_eq_zero_on_sum_zero (hN : 3 ≤ N) (Δ : Fin N → ℤ_[p] → CC) (h0 : ∀ i, Δ i 0 = 0)
    (hs : ∀ t : Fin N → ℤ_[p], ∑ i, t i = 0 → ∑ i, Δ i (t i) = 0) (i : Fin N) (s t : ℤ_[p]) :
    Δ i (s + t) = Δ i s + Δ i t := by
  obtain ⟨j, k, hij, hik, hjk⟩ := exists_two_other_indices_of_three_le hN i
  have key : ∀ a b c : ℤ_[p], a + b + c = 0 → Δ i a + Δ j b + Δ k c = 0 := fun a b c habc => by
    have h1 := hs (Pi.single i a + Pi.single j b + Pi.single k c) (by simp [Finset.sum_add_distrib, habc])
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, k}), Finset.sum_insert (by simp [hij, hik]),
      Finset.sum_pair hjk] at h1
    · simpa [hij, hik, hjk, hij.symm, hik.symm, hjk.symm, add_assoc] using h1
    · intro e _ he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [he.1, he.2.1, he.2.2, h0]
  have h1 := key (s + t) 0 (-(s + t)) (by ring)
  have h2 := key s t (-(s + t)) (by ring)
  have h3 := key t 0 (-t) (by ring)
  have h4 := key 0 t (-t) (by ring)
  rw [h0] at h1 h3 h4
  linear_combination h1 - h2 - h3 + h4

theorem additive_eq_zero_of_eq_zero_on_multiples (Δ : ℤ_[p] → CC) (h0 : Δ 0 = 0) (ha : ∀ s t, Δ (s + t) = Δ s + Δ t) {u : ℤ_[p]} (hu : u ≠ 0)
    (hk : ∀ t, Δ (u * t) = 0) (t : ℤ_[p]) : Δ t = 0 := by
  have h1 : ∀ n : ℕ, Δ (n * t) = n * Δ t := fun n => by
    induction n with
    | zero => simp [h0]
    | succ n ih => push_cast; rw [add_mul, one_mul, ha, ih]; ring
  have h2 := PadicInt.unitCoeff_spec hu
  have h3 := h1 (p ^ u.valuation)
  have h4 : ((p ^ u.valuation : ℕ) : ℤ_[p]) * t = u * (((PadicInt.unitCoeff hu)⁻¹ : ℤ_[p]ˣ) * t) := by
    generalize PadicInt.unitCoeff hu = v at h2
    generalize u.valuation = n at h2
    subst h2
    push_cast
    rw [mul_comm (v : ℤ_[p]) ((p : ℤ_[p]) ^ _), mul_assoc, Units.mul_inv_cancel_left]
  rw [h4, hk] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left (Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

omit [CharZero CC] in
theorem addChar_padicInt_ext_of_pow_eq_one {e e' : AddChar ℤ_[p] CC} {n : ℕ} (h1 : ∀ t, e t ^ p ^ n = 1) (h2 : ∀ t, e' t ^ p ^ n = 1)
    (h : e 1 = e' 1) (t : ℤ_[p]) : e t = e' t := by
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec n t)
  have ht : t = t.appr n • (1 : ℤ_[p]) + p ^ n • b := by
    rw [nsmul_eq_mul, nsmul_eq_mul]; push_cast; linear_combination -hb
  rw [ht, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow,
    AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow, h1, h2, h]

omit [CharZero CC] in
theorem exists_addChar_padicInt_of_pow_eq_one {ζ : CC} {n : ℕ} (hζ : ζ ^ p ^ n = 1) : ∃ e : AddChar ℤ_[p] CC, (∀ t, e t ^ p ^ n = 1) ∧
    (∀ t, e t = ζ ^ (PadicInt.toZModPow n t).val) ∧ e 1 = ζ := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine ⟨(AddChar.zmodChar (p ^ n) hζ).compAddMonoidHom (PadicInt.toZModPow n).toAddMonoidHom, fun t => ?_,
    fun t => rfl, ?_⟩
  · change (ζ ^ _) ^ _ = 1
    rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  · have := AddChar.zmodChar_apply' hζ 1
    rw [Nat.cast_one, pow_one] at this
    rw [AddChar.compAddMonoidHom_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_one, this]

def addCharCompDotProduct (e : AddChar ℤ_[p] CC) (l : Fin h → ℤ_[p]) : AddChar (Fin h → ℤ_[p]) CC :=
  e.compAddMonoidHom ⟨⟨fun a => l ⬝ᵥ a, dotProduct_zero l⟩, dotProduct_add l⟩

theorem line_functions_eq_zero_of_sum_eq_zero [IsAlgClosed CC] (hN : 3 ≤ N) (x x' : Fin N → Fin h → ℤ_[p]) (u : Fin N → ℤ_[p])
    (hx : ∀ i, x i = u i • x' i) (m : ℕ) (hm : ∀ t : Fin N → ℤ_[p], ∑ i, t i = 0 →
      ∃ l : Fin h → ℤ_[p], ∀ i, l ⬝ᵥ x i = (p : ℤ_[p]) ^ m * t i)
    (δ : Fin N → AddChar (Fin h → ℤ_[p]) CC → CC) (h1 : ∀ i, δ i 1 = 0)
    (hdep : ∀ (i : Fin N) (ψ ψ' : AddChar (Fin h → ℤ_[p]) CC), (∃ n : ℕ, ∀ a, ψ a ^ p ^ n = 1) →
      (∃ n : ℕ, ∀ a, ψ' a ^ p ^ n = 1) → (∀ s : ℤ_[p], ψ (s • x' i) = ψ' (s • x' i)) → δ i ψ = δ i ψ')
    (hs : ∀ ψ : AddChar (Fin h → ℤ_[p]) CC, (∃ n : ℕ, ∀ a, ψ a ^ p ^ n = 1) → ∑ i, δ i ψ = 0)
    (i : Fin N) (ψ : AddChar (Fin h → ℤ_[p]) CC) (hψ : ∃ n : ℕ, ∀ a, ψ a ^ p ^ n = 1) : δ i ψ = 0 := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hl : ∀ (i : Fin N) (t : ℤ_[p]), ∃ l : Fin h → ℤ_[p], l ⬝ᵥ x i = (p : ℤ_[p]) ^ m * t := fun i t => by
    obtain ⟨j, -, hij, -⟩ := exists_two_other_indices_of_three_le hN i
    obtain ⟨l, hl⟩ := hm (Pi.single i t + Pi.single j (-t)) (by simp [Finset.sum_add_distrib])
    exact ⟨l, by simpa [hij] using hl i⟩
  choose L hL using hl
  have hu : ∀ i, u i ≠ 0 := fun i h0 => by
    have := hL i 1
    rw [hx, h0, zero_smul, dotProduct_zero, mul_one] at this
    exact pow_ne_zero _ hp0 this.symm
  obtain ⟨n, hn⟩ := hψ
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (ψ (x' i)) (pow_pos (Fact.out : p.Prime).pos m)
  obtain ⟨e, he, -, he1⟩ := exists_addChar_padicInt_of_pow_eq_one (p := p) (ζ := ζ) (n := m + n) (by rw [pow_add, pow_mul, hζ, hn])
  have tor : ∀ l : Fin h → ℤ_[p], ∃ n : ℕ, ∀ a, addCharCompDotProduct e l a ^ p ^ n = 1 := fun l => ⟨_, fun a => he _⟩
  have app : ∀ (l : Fin h → ℤ_[p]) (s : ℤ_[p]) (a : Fin h → ℤ_[p]), addCharCompDotProduct e l (s • a) = e (s * l ⬝ᵥ a) :=
    fun l s a => by change e (l ⬝ᵥ (s • a)) = _; rw [dotProduct_smul, smul_eq_mul]
  have dx : ∀ (i : Fin N) (l : Fin h → ℤ_[p]), l ⬝ᵥ x i = u i * l ⬝ᵥ x' i := fun i l => by
    rw [hx, dotProduct_smul, smul_eq_mul]
  have same : ∀ (i : Fin N) (t : ℤ_[p]) (l : Fin h → ℤ_[p]), l ⬝ᵥ x i = (p : ℤ_[p]) ^ m * t →
      δ i (addCharCompDotProduct e l) = δ i (addCharCompDotProduct e (L i t)) := fun i t l hl =>
    hdep i _ _ (tor _) (tor _) fun s => by
      rw [app, app, mul_left_cancel₀ (hu i) ((dx i l).symm.trans (hl.trans ((hL i t).symm.trans (dx i _))))]
  have zero : ∀ (i : Fin N) (t : ℤ_[p]), δ i (addCharCompDotProduct e (L i (u i * p ^ n * t))) = 0 := fun i t => by
    rw [← h1 i]
    refine hdep i _ _ (tor _) ⟨0, fun a => by simp⟩ fun s => ?_
    have h2 : L i (u i * p ^ n * t) ⬝ᵥ x' i = p ^ (m + n) * t :=
      mul_left_cancel₀ (hu i) (by rw [← dx, hL]; ring)
    rw [app, h2, AddChar.one_apply, ← he (s * t), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    push_cast; ring_nf
  have h0 : ∀ i, δ i (addCharCompDotProduct e (L i 0)) = 0 := fun i => by simpa using zero i 0
  have all := additive_eq_zero_of_eq_zero_on_multiples (fun t => δ i (addCharCompDotProduct e (L i t))) (h0 i)
    (additive_of_sum_eq_zero_on_sum_zero hN (fun i t => δ i (addCharCompDotProduct e (L i t))) h0 (fun t ht => by
      obtain ⟨l, hl⟩ := hm t ht
      rw [← hs _ (tor l)]
      exact Finset.sum_congr rfl fun i _ => (same i _ l (hl i)).symm) i)
    (mul_ne_zero (hu i) (pow_ne_zero n hp0)) (zero i) (u i)
  rw [← all]
  refine hdep i _ _ ⟨n, hn⟩ (tor _) fun s => ?_
  have h2 : L i (u i) ⬝ᵥ x' i = p ^ m := mul_left_cancel₀ (hu i) (by rw [← dx, hL]; ring)
  rw [app, h2]
  refine addChar_padicInt_ext_of_pow_eq_one (n := m + n)
    (e := ψ.compAddMonoidHom ⟨⟨fun s : ℤ_[p] => s • x' i, zero_smul _ _⟩, fun a b => add_smul a b _⟩)
    (e' := e.compAddMonoidHom ⟨⟨fun s : ℤ_[p] => s * p ^ m, zero_mul _⟩, fun a b => add_mul a b _⟩)
    (fun t => ?_) (fun t => he _) ?_ s
  · change ψ _ ^ _ = 1
    rw [add_comm, pow_add, pow_mul, hn, one_pow]
  · change ψ ((1 : ℤ_[p]) • x' i) = e (1 * p ^ m)
    rw [one_smul, ← hζ, ← he1, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    push_cast; ring_nf
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Hv
