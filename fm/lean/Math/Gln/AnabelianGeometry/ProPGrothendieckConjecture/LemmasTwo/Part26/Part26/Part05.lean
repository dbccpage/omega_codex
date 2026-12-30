import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part26

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open MulAction
section
variable {F : Type} [Field F] (σ : RingAut F)
theorem pow_apply_eq_self_iff_period_dvd (n : ℕ) (x : F) : (σ ^ n) x = x ↔ period σ x ∣ n := by
  rw [← pow_smul_eq_iff_period_dvd, RingAut.smul_def]
theorem h9_up {m n : ℕ} {x : F} (h : (σ ^ m) x = x) (d : m ∣ n) : (σ ^ n) x = x := (pow_apply_eq_self_iff_period_dvd σ n x).2 (((pow_apply_eq_self_iff_period_dvd σ m x).1 h).trans d)
theorem h9_st (L : Subfield F) (st : ∀ z ∈ L, σ z ∈ L) (n : ℕ) : ∀ z ∈ L, (σ ^ n) z ∈ L := by
  induction n with
  | zero => intro z hz; rwa [pow_zero, RingAut.one_apply]
  | succ n ih => intro z hz; rw [pow_succ', RingAut.mul_apply]; exact st _ (ih z hz)
theorem pow_apply_eq_pow_mul_of_eigenvector (y ζ : F) (h : σ y = ζ * y) (hζ : σ ζ = ζ) (s : ℕ) : (σ ^ s) y = ζ ^ s * y := by
  induction s with
  | zero => rw [pow_zero, pow_zero, RingAut.one_apply, one_mul]
  | succ s ih => rw [pow_succ', RingAut.mul_apply, ih, map_mul, map_pow, hζ, h, pow_succ, mul_assoc]
theorem pow_apply_div_mem_subfield (L : Subfield F) (st : ∀ z ∈ L, σ z ∈ L) (y : F) (y0 : y ≠ 0) (yc : σ y / y ∈ L) (n : ℕ) : (σ ^ n) y / y ∈ L := by
  induction n with
  | zero => rw [pow_zero, RingAut.one_apply, div_self y0]; exact L.one_mem
  | succ n ih =>
    have e : (σ ^ (n + 1)) y / y = σ ((σ ^ n) y / y) * (σ y / y) := by
      have : σ y ≠ 0 := (map_ne_zero σ).2 y0
      rw [pow_succ', RingAut.mul_apply, map_div₀, div_mul_div_cancel₀ this]
    rw [e]
    exact L.mul_mem (st _ ih) yc
theorem h9_tr (d : ℕ) (x : F) (h : (σ ^ d) x = x) : σ (∑ i ∈ Finset.range d, (σ ^ i) x) = ∑ i ∈ Finset.range d, (σ ^ i) x := by
  have t : ∀ i, σ ((σ ^ i) x) = (σ ^ (i + 1)) x := fun i => by rw [pow_succ', RingAut.mul_apply]
  have a := Finset.sum_range_succ (fun i => (σ ^ i) x) d
  have b := Finset.sum_range_succ' (fun i => (σ ^ i) x) d
  rw [a] at b
  simp only [pow_zero, RingAut.one_apply, h] at b
  rw [map_sum]
  simp only [t]
  exact (add_right_cancel b).symm
theorem exists_sum_pow_apply_mul_ne_zero (S : Submonoid F) (d : ℕ) (d0 : 0 < d) (y : F) (y0 : y ≠ 0) (inj : ∀ i i', i ≤ i' → i' < d → (∀ θ ∈ S, (σ ^ i) θ = (σ ^ i') θ) → i = i') :
    ∃ θ ∈ S, ∑ i ∈ Finset.range d, (σ ^ i) (θ * y) ≠ 0 := by
  by_contra! o
  let χ : Fin d → (S →* F) := fun i => ((σ ^ (i : ℕ) : RingAut F).toRingHom : F →* F).comp S.subtype
  have hχ : Function.Injective χ := fun i i' e => by
    have k : ∀ θ ∈ S, (σ ^ (i : ℕ)) θ = (σ ^ (i' : ℕ)) θ := fun θ hθ => DFunLike.congr_fun e ⟨θ, hθ⟩
    rcases le_total (i : ℕ) i' with t | t
    · exact Fin.ext (inj _ _ t i'.2 k)
    · exact Fin.ext (inj _ _ t i.2 fun θ hθ => (k θ hθ).symm).symm
  have li := (linearIndependent_monoidHom S F).comp χ hχ
  have z := Fintype.linearIndependent_iff.1 li (fun i => (σ ^ (i : ℕ)) y) (by
    funext θ
    have := o θ θ.2
    rw [Finset.sum_range] at this
    rw [Finset.sum_apply, Pi.zero_apply, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (σ ^ (i : ℕ)) y * (σ ^ (i : ℕ)) (θ : F) = _
    rw [map_mul, mul_comm]) ⟨0, d0⟩
  exact y0 (by simpa using z)
end
theorem h9_holds : H9 := by
  intro F _ L σ l j y hl fin st y0 ya yc big
  have pos : ∀ x : F, period σ x ≠ 0 := fun x o => by
    obtain ⟨m, m0, e⟩ := fin x
    rw [pow_apply_eq_self_iff_period_dvd, o, zero_dvd_iff] at e
    exact m0 e
  obtain ⟨d₀, d₀0, fa, fc, mn₀⟩ : ∃ d₀ ≠ 0, (σ ^ d₀) (y ^ l ^ j) = y ^ l ^ j ∧ (σ ^ d₀) (σ y / y) = σ y / y ∧ ∀ n, (σ ^ n) (y ^ l ^ j) = y ^ l ^ j → (σ ^ n) (σ y / y) = σ y / y → d₀ ∣ n :=
    ⟨_, Nat.lcm_ne_zero (pos (y ^ l ^ j)) (pos (σ y / y)), (pow_apply_eq_self_iff_period_dvd _ _ _).2 (Nat.dvd_lcm_left _ _), (pow_apply_eq_self_iff_period_dvd _ _ _).2 (Nat.dvd_lcm_right _ _), fun n a b => Nat.lcm_dvd ((pow_apply_eq_self_iff_period_dvd _ _ _).1 a) ((pow_apply_eq_self_iff_period_dvd _ _ _).1 b)⟩
  obtain ⟨t, u, hu, e₀⟩ := Nat.exists_eq_pow_mul_and_not_dvd d₀0 l hl.ne_one
  obtain ⟨z, zL, hz⟩ := big (t + j)
  obtain ⟨d, d0, dd, fz, mn⟩ : ∃ d ≠ 0, d₀ ∣ d ∧ (σ ^ d) z = z ∧ ∀ n, d₀ ∣ n → (σ ^ n) z = z → d ∣ n :=
    ⟨_, Nat.lcm_ne_zero d₀0 (pos z), Nat.dvd_lcm_left _ _, (pow_apply_eq_self_iff_period_dvd _ _ _).2 (Nat.dvd_lcm_right _ _), fun n a b => Nat.lcm_dvd a ((pow_apply_eq_self_iff_period_dvd _ _ _).1 b)⟩
  have dv : d₀ * l ^ j ∣ d := by
    have cp : Nat.Coprime (l ^ (t + j)) u := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hl).2 hu)
    have := cp.mul_dvd_of_dvd_of_dvd (hz d fz) ((Dvd.intro_left _ e₀.symm).trans dd)
    rwa [show d₀ * l ^ j = l ^ (t + j) * u by rw [e₀]; ring]
  have sy : σ y ≠ 0 := (map_ne_zero σ).2 y0
  have e1 : σ ((σ ^ d₀) y) = σ y / y * (σ ^ d₀) y := by
    rw [← RingAut.mul_apply, ← pow_succ', pow_succ, RingAut.mul_apply]
    calc (σ ^ d₀) (σ y) = (σ ^ d₀) (σ y / y * y) := by rw [div_mul_cancel₀ _ y0]
      _ = _ := by rw [map_mul, fc]
  have sζ : (σ ^ 1) ((σ ^ d₀) y / y) = (σ ^ d₀) y / y := by
    rw [pow_one, map_div₀, e1]
    field_simp
  have ζq : ((σ ^ d₀) y / y) ^ l ^ j = 1 := by rw [div_pow, ← map_pow, fa, div_self (pow_ne_zero _ y0)]
  have yd : (σ ^ d) y = y := by
    obtain ⟨s, rfl⟩ := dv
    rw [mul_assoc, pow_mul, pow_apply_eq_pow_mul_of_eigenvector _ y _ (div_mul_cancel₀ _ y0).symm (h9_up σ sζ (one_dvd _)), pow_mul, ζq, one_pow, one_mul]
  let S : Submonoid F := { carrier := {θ | θ ∈ L ∧ (σ ^ d) θ = θ}, one_mem' := ⟨L.one_mem, map_one _⟩, mul_mem' := fun h h' => ⟨L.mul_mem h.1 h'.1, by rw [map_mul, h.2, h'.2]⟩ }
  obtain ⟨θ, hθ, w0⟩ := exists_sum_pow_apply_mul_ne_zero σ S d (Nat.pos_of_ne_zero d0) y y0 fun i i' le lt k => by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le le
    have key : ∀ θ ∈ S, (σ ^ e) θ = θ := fun θ hθ => by
      have := k θ hθ
      rw [pow_add, RingAut.mul_apply] at this
      exact ((σ ^ i).injective this).symm
    have := Nat.eq_zero_of_dvd_of_lt (mn e (mn₀ e (key _ ⟨ya, h9_up σ fa dd⟩) (key _ ⟨yc, h9_up σ fc dd⟩)) (key _ ⟨zL, fz⟩)) (by omega)
    omega
  have gy : (∑ i ∈ Finset.range d, (σ ^ i) y / y * (σ ^ i) θ) * y = ∑ i ∈ Finset.range d, (σ ^ i) (θ * y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ y0, mul_comm]
  refine ⟨∑ i ∈ Finset.range d, (σ ^ i) y / y * (σ ^ i) θ, L.sum_mem fun i _ => L.mul_mem (pow_apply_div_mem_subfield σ L st y y0 yc i) (h9_st σ L st i θ hθ.1), fun o => ?_, ?_⟩
  · rw [o, zero_mul] at gy
    exact w0 gy.symm
  · rw [gy]
    exact h9_tr σ d _ (by rw [map_mul, hθ.2, yd])
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
