import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ} {J : Type} [Fintype J] [DecidableEq J] {T : Type}

theorem symplecticForm_mul_symplecticForm {S : Type} [CommRing S] : StandardAlternatingMatrix₂ S g * StandardAlternatingMatrix₂ S g = -1 := by
  unfold StandardAlternatingMatrix₂
  rw [reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  have h : (fromBlocks (0 * 0 + 1 * -1) (0 * 1 + 1 * 0) (-1 * 0 + 0 * -1) (-1 * 1 + 0 * 0) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) S) = -1 := by
    rw [← fromBlocks_one, fromBlocks_neg]; simp
  rw [h]; ext i k; simp [Matrix.one_apply]

theorem symplecticForm_inl_inr_zero (hg : 0 < g) {S : Type} [CommRing S] :
    StandardAlternatingMatrix₂ S g (finSumFinEquiv (Sum.inl ⟨0, hg⟩)) (finSumFinEquiv (Sum.inr ⟨0, hg⟩)) = 1 := by
  simp only [StandardAlternatingMatrix₂, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₂,
    one_apply_eq]

theorem CRank_ev_ev {S : Type} [CommRing S] {n : ℕ} (w : Ten S J n) (A B : Mat S n) :
    ev (ev w A) B = ev w (A * B) := by
  funext I
  simp only [ev, Matrix.mul_apply]
  rw [show (∑ k : J → Fin n, w k * ∏ s, ∑ m, A (k s) m * B m (I s)) =
      ∑ k : J → Fin n, ∑ x : J → Fin n, w k * ((∏ s, A (k s) (x s)) * ∏ s, B (x s) (I s)) from by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Fintype.prod_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.prod_mul_distrib]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem CRank_ev_one {S : Type} [CommRing S] {n : ℕ} (w : Ten S J n) : ev w (1 : Mat S n) = w := by
  funext I
  simp only [ev, Matrix.one_apply]
  rw [Finset.sum_eq_single I]
  · simp
  · intro k _ hk
    obtain ⟨s, hs⟩ : ∃ s, k s ≠ I s := by
      by_contra h; push_neg at h; exact hk (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), mul_zero]
  · simp

theorem CRank_carries_unique (hg : 0 < g) {R : Type} [CommRing R] {j : ℕ}
    {ψ₀ ψ ψ' : T → Ten R J (g + g)} {α : Mat R (g + g)}
    (h : Carries j ψ₀ ψ α) (h' : Carries j ψ₀ ψ' α) : ψ = ψ' := by
  obtain ⟨c, hc, hE, hev⟩ := h
  obtain ⟨c', hc', hE', hev'⟩ := h'
  have hcc : c = c' := by
    have := congrFun (congrFun (hE.symm.trans hE') (finSumFinEquiv (Sum.inl ⟨0, hg⟩)))
      (finSumFinEquiv (Sum.inr ⟨0, hg⟩))
    rw [Matrix.smul_apply, Matrix.smul_apply, symplecticForm_inl_inr_zero hg, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one] at this
    exact this
  subst hcc
  obtain ⟨u, rfl⟩ := hc
  set β : Mat R (g + g) := -(((u⁻¹ : Rˣ) : R) • (StandardAlternatingMatrix₂ R g * αᵀ * StandardAlternatingMatrix₂ R g)) with hβ
  have hβα : β * α = 1 := by
    have h1 : StandardAlternatingMatrix₂ R g * αᵀ * StandardAlternatingMatrix₂ R g * α = (u : R) • (StandardAlternatingMatrix₂ R g * StandardAlternatingMatrix₂ R g) := by
      calc StandardAlternatingMatrix₂ R g * αᵀ * StandardAlternatingMatrix₂ R g * α = StandardAlternatingMatrix₂ R g * (αᵀ * StandardAlternatingMatrix₂ R g * α) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE, Matrix.mul_smul]
    rw [hβ, Matrix.neg_mul, Matrix.smul_mul, h1, symplecticForm_mul_symplecticForm, smul_smul, Units.inv_mul,
      one_smul, neg_neg]
  have hαβ : α * β = 1 := mul_eq_one_comm.mp hβα
  funext t
  have := congrArg (fun w => ev w β) ((hev t).trans (hev' t).symm)
  simpa [CRank_ev_ev, hαβ, CRank_ev_one] using this

noncomputable def CRank_pt (p ν : ℕ) (q : Fin 5 → ℤ) (α : Mat (ZMod (p ^ ν)) (g + g))
    (s : Fin ν × Fin (g + g) × Fin 5) : Fin (g + g) → ℝ :=
  rr (p ^ ν) fun b => 8 * q s.2.2 * p ^ (s.1 : ℕ) * (α b s.2.1).val

theorem CRank_pt_sub (p ν : ℕ) (q : Fin 5 → ℤ) (hq : q 0 = 1) (α α' : Mat (ZMod (p ^ ν)) (g + g))
    (e : Fin ν) (b : Fin (g + g)) :
    CRank_pt p ν q α (e, b, 0) - CRank_pt p ν q α' (e, b, 0) =
      fun b' => 8 * (p : ℝ) ^ (e : ℕ) * ((((α b' b).val : ℤ) - (α' b' b).val : ℤ) : ℝ) / (p : ℝ) ^ ν := by
  funext b'
  simp only [CRank_pt, rr, Pi.sub_apply, hq]
  push_cast
  ring

theorem CRank_torsion {p ν : ℕ} [hpp : Fact p.Prime] (hp : 2 < p) (q : Fin 5 → ℤ) (hq : q 0 = 1)
    {α α' : Mat (ZMod (p ^ ν)) (g + g)} (h : α ≠ α') :
    ∃ s, (∃ l, (p : ℝ) • (CRank_pt p ν q α s - CRank_pt p ν q α' s) = zr l) ∧
      ¬ ∃ l, CRank_pt p ν q α s - CRank_pt p ν q α' s = zr l := by
  have pp : p.Prime := hpp.out
  haveI : NeZero (p ^ ν) := ⟨pow_ne_zero _ pp.ne_zero⟩
  obtain ⟨b0, b, hb⟩ : ∃ b0 b, α b0 b ≠ α' b0 b := by
    by_contra hc; push_neg at hc; exact h (Matrix.ext hc)
  have hν : ν ≠ 0 := by
    rintro rfl
    haveI : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact hb (Subsingleton.elim _ _)
  set d : Fin (g + g) → ZMod (p ^ ν) := fun b' => α b' b - α' b' b with hd
  have hspec : ∀ b', (p : ZMod (p ^ ν)) ^ (ν - 1 + 1) * d b' = 0 := fun b' => by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hν)]
    have : ((p : ZMod (p ^ ν)) ^ ν) = 0 := by exact_mod_cast ZMod.natCast_self (p ^ ν)
    rw [this, zero_mul]
  have hex : ∃ e, ∀ b', (p : ZMod (p ^ ν)) ^ (e + 1) * d b' = 0 := ⟨ν - 1, hspec⟩
  classical
  obtain ⟨e, he, hmin⟩ : ∃ e, (∀ b', (p : ZMod (p ^ ν)) ^ (e + 1) * d b' = 0) ∧
      ∀ e' < e, ¬ ∀ b', (p : ZMod (p ^ ν)) ^ (e' + 1) * d b' = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min hex h⟩
  have heν : e < ν := by
    by_contra hcon
    exact hmin (ν - 1) (by omega) hspec
  have hne : ∃ b', (p : ZMod (p ^ ν)) ^ e * d b' ≠ 0 := by
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · refine ⟨b0, ?_⟩
      rw [h0, pow_zero, one_mul]
      exact sub_ne_zero.mpr hb
    · have := hmin (e - 1) (Nat.sub_lt hpos one_pos)
      push_neg at this
      obtain ⟨b', hb'⟩ := this
      rw [show e - 1 + 1 = e by omega] at hb'
      exact ⟨b', hb'⟩
  set Δ : Fin (g + g) → ℤ := fun b' => ((α b' b).val : ℤ) - (α' b' b).val with hΔ
  have hcast : ∀ k b', ((((p : ℤ) ^ k * Δ b' : ℤ)) : ZMod (p ^ ν)) = (p : ZMod (p ^ ν)) ^ k * d b' := by
    intro k b'
    simp only [hΔ, hd]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hdiff : CRank_pt p ν q α (⟨e, heν⟩, b, 0) - CRank_pt p ν q α' (⟨e, heν⟩, b, 0) =
      fun b' => 8 * (p : ℝ) ^ e * (Δ b' : ℝ) / (p : ℝ) ^ ν := by
    rw [CRank_pt_sub p ν q hq α α' ⟨e, heν⟩ b]
  refine ⟨(⟨e, heν⟩, b, 0), ?_, ?_⟩
  · have hk : ∀ b', ∃ k : ℤ, (p : ℤ) ^ (e + 1) * Δ b' = (p : ℤ) ^ ν * k := by
      intro b'
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((hcast (e + 1) b').trans (he b'))
      push_cast at this
      exact this
    choose k hk using hk
    refine ⟨fun b' => 8 * k b', ?_⟩
    rw [hdiff]
    funext b'
    have hr : (p : ℝ) ^ (e + 1) * (Δ b' : ℝ) = (p : ℝ) ^ ν * (k b' : ℝ) := by exact_mod_cast hk b'
    have hpν : (p : ℝ) ^ ν ≠ 0 := pow_ne_zero _ (by exact_mod_cast pp.ne_zero)
    have key : (p : ℝ) * (8 * (p : ℝ) ^ e * (Δ b' : ℝ) / (p : ℝ) ^ ν) = 8 * (k b' : ℝ) := by
      rw [show (p : ℝ) * (8 * (p : ℝ) ^ e * (Δ b' : ℝ) / (p : ℝ) ^ ν) =
          8 * ((p : ℝ) ^ (e + 1) * (Δ b' : ℝ)) / (p : ℝ) ^ ν by ring, hr, mul_div_assoc,
        mul_div_cancel_left₀ _ hpν]
    simp only [Pi.smul_apply, smul_eq_mul, zr, Int.cast_mul, Int.cast_ofNat]
    exact key
  · rintro ⟨l, hl⟩
    obtain ⟨b', hb'⟩ := hne
    have h1 := congrFun hl b'
    rw [hdiff] at h1
    simp only [zr] at h1
    have hpν : (p : ℝ) ^ ν ≠ 0 := pow_ne_zero _ (by exact_mod_cast pp.ne_zero)
    have h2 : (8 * ((p : ℤ) ^ e * Δ b') : ℤ) = (p : ℤ) ^ ν * l b' := by
      have : 8 * (p : ℝ) ^ e * (Δ b' : ℝ) = (p : ℝ) ^ ν * (l b' : ℝ) := by
        field_simp at h1; linarith
      have : ((8 * ((p : ℤ) ^ e * Δ b') : ℤ) : ℝ) = (((p : ℤ) ^ ν * l b' : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hcop : IsCoprime ((p ^ ν : ℕ) : ℤ) ((8 : ℕ) : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      have h2 : Nat.Coprime p 2 := (Nat.coprime_primes pp Nat.prime_two).mpr (by omega)
      have := Nat.Coprime.pow ν 3 h2
      simpa using this
    have hdvd : ((p ^ ν : ℕ) : ℤ) ∣ (p : ℤ) ^ e * Δ b' := by
      apply hcop.dvd_of_dvd_mul_left
      refine ⟨l b', ?_⟩
      push_cast
      linarith
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    rw [hcast] at this
    exact hb' this

end MumfordTateTateForms
