import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.ChaiPart1

open Filter Function

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R]

variable (p) in
def negligible (J : Ideal R) : Submodule R (ℕ → R) where
  carrier := {s | ∃ c ≠ 0, ∀ᶠ k in atTop, c * s k ∈ J ^ p ^ k}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨c, hc, h⟩ ⟨c', hc', h'⟩ => ⟨c * c', mul_ne_zero hc hc', (h.and h').mono fun k hk => by
    convert add_mem (Ideal.mul_mem_left _ c' hk.1) (Ideal.mul_mem_left _ c hk.2) using 1
    rw [Pi.add_apply]
    ring⟩
  smul_mem' := fun r _ ⟨c, hc, h⟩ => ⟨c, hc, h.mono fun k hk => by
    simpa [mul_left_comm] using Ideal.mul_mem_left _ r hk⟩

variable [hp : Fact p.Prime]

theorem exists_notMem_negligible [IsNoetherianRing R] {m : Ideal R} (hm : m ≠ ⊤) {b : R} (hb : b ≠ 0) :
    ∃ n : ℕ, (fun k => b ^ p ^ k) ∉ negligible p (m ^ n) := by
  obtain ⟨n, hn⟩ := m.exists_pow_inf_eq_pow_smul (Ideal.span {b})
  simp only [smul_eq_mul, Ideal.mul_top] at hn
  have key (q j : ℕ) (c : R) (h : c * b ^ q ∈ m ^ (j + n * q)) : c ∈ m ^ j := by
    induction q with
    | zero => simpa using h
    | succ q ih =>
      rw [pow_succ, ← mul_assoc, Nat.mul_succ, ← add_assoc] at h
      obtain ⟨z, hz, he⟩ := Ideal.mem_mul_span_singleton.1 (Ideal.mul_mono_right inf_le_right
        ((hn _ (Nat.le_add_left ..)).le ⟨h, Ideal.mem_span_singleton'.2 ⟨_, rfl⟩⟩))
      exact ih (by simpa [mul_right_cancel₀ hb he] using hz)
  refine ⟨1 + n, fun ⟨c, hc, h⟩ => hc ((m.iInf_pow_eq_bot_of_isDomain hm).le (Ideal.mem_iInf.2 fun j => ?_))⟩
  obtain ⟨k, hk, hj⟩ := (h.and (eventually_ge_atTop j)).exists
  rw [← pow_mul, one_add_mul] at hk
  exact Ideal.pow_le_pow_right (hj.trans (Nat.lt_pow_self hp.out.one_lt).le) (key _ _ _ hk)

variable [CharP R p]

theorem exists_eq_mul_intCast {x y : R} (hy : y ≠ 0) (h : y * x ^ p = y ^ p * x) : ∃ c : ℤ, x = y * c := by
  have hi := IsFractionRing.injective R (FractionRing R)
  have hy' := (map_ne_zero_iff _ hi).2 hy
  obtain ⟨c, hc⟩ := (mem_bot_iff_intCast p (FractionRing R)).1 <|
    (Subfield.mem_bot_iff_pow_eq_self _ p (x := algebraMap R _ x / algebraMap R _ y)).2 <| by
      rw [div_pow, div_eq_div_iff (pow_ne_zero _ hy') hy']
      simpa only [map_mul, map_pow, mul_comm] using congrArg (algebraMap R (FractionRing R)) h
  exact ⟨c, hi (by rw [map_mul, map_intCast, hc, mul_div_cancel₀ _ hy'])⟩

theorem le_of_forall_intCast_mem {ι : Type*} [Finite ι] {V W : Submodule R (ι → R)}
    (hs : ∀ c : R, c ≠ 0 → ∀ a, c • a ∈ V → a ∈ V) (hF : ∀ a ∈ V, a ^ p ∈ V)
    (h : ∀ c : ι → ℤ, (fun i => (c i : R)) ∈ V → (fun i => (c i : R)) ∈ W) : V ≤ W := by
  have wf := InvImage.wf (support (ι := ι) (M := R)) wellFounded_lt
  have key (a : ι → R) (ha : a ∈ V) (h0 : a ≠ 0) : ∃ c ∈ V ⊓ W, support c ⊆ support a ∧ ∃ i, c i = 1 := by
    obtain ⟨b, ⟨hb, h0, hba⟩, hmin⟩ := wf.has_min {b ∈ V | b ≠ 0 ∧ support b ⊆ support a} ⟨a, ha, h0, le_rfl⟩
    obtain ⟨i, hi : b i ≠ 0⟩ := ne_iff.1 h0
    have hlt : support (b i • b ^ p - b i ^ p • b) < support b :=
      ⟨fun j => mt fun hj => by simp [hj, hp.out.ne_zero], fun h => h hi (by simp [mul_comm])⟩
    have he : b i • b ^ p = b i ^ p • b := by_contra fun hne => hmin _
      ⟨sub_mem (V.smul_mem _ (hF b hb)) (V.smul_mem _ hb), sub_ne_zero.2 hne, hlt.le.trans hba⟩ hlt
    choose c hc using fun j => exists_eq_mul_intCast (p := p) (x := b j) hi (congrFun he j)
    have hcV := hs _ hi (fun j => (c j : R)) (by convert hb; exact (funext hc).symm)
    exact ⟨_, ⟨hcV, h c hcV⟩, fun j hj => hba ((hc j).trans_ne (mul_ne_zero hi hj)), i,
      (mul_eq_left₀ hi).1 (hc i).symm⟩
  intro a ha
  induction a using wf.induction with | _ a ih
  obtain rfl | h0 := eq_or_ne a 0
  · exact zero_mem _
  obtain ⟨c, hc, hca, i, hi⟩ := key a ha h0
  refine (W.sub_mem_iff_left (W.smul_mem (a i) hc.2)).1 (ih _ ⟨?_, ?_⟩ (sub_mem ha (V.smul_mem _ hc.1)))
  · exact fun j => mt fun hj => by simp [hj, notMem_support.1 fun h => hca h hj]
  · exact fun h => h (hca (hi.trans_ne one_ne_zero)) (by simp [hi])

variable (p) in
theorem exists_form [IsNoetherianRing R] {m : Ideal R} (hm : m ≠ ⊤) {b₀ : R} (hb : b₀ ≠ 0) :
    ∃ (n : ℕ) (φ : R →+ ZMod p), φ b₀ ≠ 0 ∧ (∀ b ∈ m ^ n, φ b = 0) ∧
      ∀ (ι : Type) [Fintype ι] (a b : ι → R),
        (∀ᶠ k in atTop, ∑ i, a i * b i ^ p ^ k ∈ (m ^ n) ^ p ^ k) → ∑ i, (φ (b i)).val • a i = 0 := by
  let _ := ZMod.algebra R p
  obtain ⟨n, hn⟩ := exists_notMem_negligible (p := p) hm hb
  let F : R →+ ℕ → R := .mk' (fun b k => b ^ p ^ k) fun _ _ => funext fun _ => add_pow_char_pow ..
  obtain ⟨φ, h₀, hφ⟩ := Submodule.exists_le_ker_of_notMem (v := b₀)
    (p := ((negligible p (m ^ n)).toAddSubgroup.comap F).toZModSubmodule p) hn
  replace hφ (b : R) (h : F b ∈ negligible p (m ^ n)) : φ b = 0 := hφ h
  refine ⟨n, φ, h₀, fun b h => hφ b ⟨1, one_ne_zero, .of_forall fun k =>
    Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow h _)⟩, fun ι _ a b h => ?_⟩
  let L := Fintype.linearCombination R fun i => F (b i)
  have hL (a k) : L a k = ∑ i, a i * b i ^ p ^ k := by simp [L, F, Fintype.linearCombination_apply]
  suffices hle : (negligible p (m ^ n)).comap L ≤
      LinearMap.ker (Fintype.linearCombination R fun i => ZMod.castHom dvd_rfl R (φ (b i))) by
    simpa [Fintype.linearCombination_apply, mul_comm] using
      @hle a ⟨1, one_ne_zero, by simpa only [one_mul, hL] using h⟩
  refine le_of_forall_intCast_mem (p := p) ?_ ?_ fun c hc => ?_
  · rintro c hc a ⟨d, hd, h⟩
    exact ⟨d * c, mul_ne_zero hd hc, by simpa [mul_assoc] using h⟩
  · rintro a ⟨d, hd, h⟩
    refine ⟨d ^ p, pow_ne_zero _ hd, ?_⟩
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    refine h.mono fun k hk => ?_
    simpa only [hL, mul_pow, sum_pow_char, pow_succ, pow_mul, Pi.pow_apply] using Ideal.pow_mem_pow hk p
  · have h := congrArg (ZMod.castHom dvd_rfl R) <| hφ (∑ i, c i • b i) <| by
      simpa only [Submodule.mem_comap, L, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul,
        map_sum, map_zsmul] using hc
    simpa only [LinearMap.mem_ker, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul, map_sum,
      map_zsmul, map_zero] using h

end MainClauses.AnabelianReciprocity.Tower.Exact.ChaiPart1
