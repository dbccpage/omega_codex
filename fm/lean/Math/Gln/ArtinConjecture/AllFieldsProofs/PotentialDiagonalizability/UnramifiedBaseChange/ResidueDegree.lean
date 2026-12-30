import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedBaseChange.Plainness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RootOfUnityAdjunction
open PadicHodge ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem prevComponent_ne_self_of_isPrimitiveRoot (E : PadicCoeffField p) {ζ : Qp p} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (hp : ¬ p ∣ N)
    (hNp : p - 1 < N) (hζE : ζ ∈ E) (ψ : SpecialFibreComponents E) : frobeniusInvComponent ψ ≠ ψ := by
  intro h
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one₇ hN hζ.pow_eq_one
  let z : OE E := ⟨ζ, hζE, hζ1.le⟩
  have h1 : (frobeniusEquiv (Fl p) p).symm (ψ z) = ψ z := congrArg (fun f : SpecialFibreComponents E => f z) h
  have h2 : ψ z ^ p = ψ z := by
    have := congrArg (frobeniusEquiv (Fl p) p) h1
    rw [RingEquiv.apply_symm_apply, frobeniusEquiv_apply, frobenius_def] at this
    exact this.symm
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hne : ζ ^ (p - 1) ≠ 1 := fun e => by
    have := Nat.le_of_dvd hp1 (hζ.pow_eq_one_iff_dvd _ |>.1 e)
    omega
  have hn1 : ‖ζ ^ (p - 1) - 1‖ = 1 :=
    norm_rootOfUnity_sub_one_eq_one hN hp (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) hne
  have hfac : ζ ^ p - ζ = ζ * (ζ ^ (p - 1) - 1) := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le]
  have hu1 : ‖ζ ^ p - ζ‖ = 1 := by rw [hfac, norm_mul, hζ1, hn1, one_mul]
  have hu0 : ζ ^ p - ζ ≠ 0 := fun e => by rw [e, norm_zero] at hu1; exact zero_ne_one hu1
  let v : OE E := ⟨(ζ ^ p - ζ)⁻¹, inv_mem (sub_mem (pow_mem hζE p) hζE),
    by rw [norm_inv, hu1, inv_one]⟩
  have huv : (z ^ p - z) * v = 1 := Subtype.ext (by
    show (ζ ^ p - ζ) * (ζ ^ p - ζ)⁻¹ = 1
    exact mul_inv_cancel₀ hu0)
  have := congrArg ψ huv
  rw [map_mul, map_sub, map_pow, h2, sub_self, zero_mul, map_one] at this
  exact zero_ne_one this

theorem dvd_resDeg (K : PadicCoeffField p) {ζ : Qp p} {N : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (hp : ¬ p ∣ N)
    (hζK : ζ ∈ K) : N ∣ p ^ resDeg K - 1 := by
  unfold resDeg
  set S := {f | 0 < f ∧ ∃ s ∈ K.fixingSubgroup, HasDeg s f}
  rcases S.eq_empty_or_nonempty with h0 | h0
  · rw [h0, Nat.sInf_empty, pow_zero, Nat.sub_self]; exact dvd_zero N
  · obtain ⟨_, s, hs, hdeg⟩ := Nat.sInf_mem h0
    set f := sInf S
    have hsζ : s ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs ζ hζK
    have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one₇ hN hζ.pow_eq_one
    have h1 := hdeg ζ hζ1.le
    rw [hsζ] at h1
    have h2 : ζ ^ p ^ f = ζ := rootOfUnity_eq_of_norm_sub_lt_one hN hp
      (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) hζ.pow_eq_one h1
    have hζ0 : ζ ≠ 0 := fun e => by rw [e, norm_zero] at hζ1; exact zero_ne_one hζ1
    have hpf : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    refine (hζ.pow_eq_one_iff_dvd _).1 ?_
    have : ζ ^ (p ^ f - 1) * ζ = ζ := by rw [← pow_succ, Nat.sub_add_cancel hpf, h2]
    exact (mul_eq_right₀ hζ0).1 this

theorem exN (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (m : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, 0 < N ∧ ¬ p ∣ N ∧ ordCompl[p] m ∣ N ∧ p - 1 < N ∧
      ∀ ζ : Qp p, IsPrimitiveRoot ζ N → ζ ∉ K := by
  have hpp : p.Prime := Fact.out
  set m' := ordCompl[p] m
  have hm'0 : 0 < m' := Nat.ordCompl_pos p hm.ne'
  have hcop : Nat.Coprime p m' := (Nat.coprime_ordCompl hpp hm.ne')
  set t := Nat.totient m'
  have ht : 0 < t := Nat.totient_pos.2 hm'0
  let Nj : ℕ → ℕ := fun j => p ^ (t * (j + 2)) - 1
  have hpow1 : ∀ j, 1 ≤ p ^ (t * (j + 2)) := fun j => Nat.one_le_pow _ _ hpp.pos
  have hNpos : ∀ j, p - 1 < Nj j := fun j => by
    have ha : p ^ 2 ≤ p ^ (t * (j + 2)) := Nat.pow_le_pow_right hpp.pos (by nlinarith)
    have hb : p < p ^ 2 := by nlinarith [hpp.one_lt]
    show p - 1 < p ^ (t * (j + 2)) - 1
    exact Nat.sub_lt_sub_right hpp.one_lt.le (hb.trans_le ha)
  have hN0 : ∀ j, 0 < Nj j := fun j => lt_of_le_of_lt (Nat.zero_le _) (hNpos j)
  have hNp : ∀ j, ¬ p ∣ Nj j := fun j h => by
    have h2 : p ∣ p ^ (t * (j + 2)) := dvd_pow_self p (by positivity)
    have : p ∣ p ^ (t * (j + 2)) - (p ^ (t * (j + 2)) - 1) := Nat.dvd_sub h2 h
    rw [Nat.sub_sub_self (hpow1 j)] at this
    exact hpp.one_lt.ne' (Nat.dvd_one.1 this)
  have hmN : ∀ j, m' ∣ Nj j := fun j => by
    have h1 : p ^ t ≡ 1 [MOD m'] := Nat.ModEq.pow_totient hcop
    have h2 : (p ^ t) ^ (j + 2) ≡ 1 ^ (j + 2) [MOD m'] := h1.pow _
    rw [one_pow, ← pow_mul] at h2
    exact (Nat.modEq_iff_dvd' (hpow1 j)).1 h2.symm
  have hmono : StrictMono Nj := fun a b hab => by
    have : p ^ (t * (a + 2)) < p ^ (t * (b + 2)) :=
      Nat.pow_lt_pow_right hpp.one_lt (by nlinarith)
    show p ^ (t * (a + 2)) - 1 < p ^ (t * (b + 2)) - 1
    exact Nat.sub_lt_sub_right (hpow1 a) this
  by_contra hcon
  push Not at hcon
  have hex : ∀ j, ∃ ζ : Qp p, IsPrimitiveRoot ζ (Nj j) ∧ ζ ∈ K := fun j => by
    obtain ⟨ζ, h1, h2⟩ := hcon (Nj j) (hN0 j) (hNp j) (hmN j) (hNpos j)
    exact ⟨ζ, h1, h2⟩
  choose ζ hζ hζK using hex
  let u : ℕ → OE K := fun j => ⟨ζ j, hζK j, (norm_eq_one_of_pow_eq_one₇ (hN0 j) (hζ j).pow_eq_one).le⟩
  obtain ⟨a, b, hab, hclose⟩ := pigeonE K u zero_lt_one
  have hM0 : 0 < Nj a * Nj b := Nat.mul_pos (hN0 a) (hN0 b)
  have hMp : ¬ p ∣ Nj a * Nj b := fun h => (hpp.dvd_mul.1 h).elim (hNp a) (hNp b)
  have e : ζ a = ζ b := rootOfUnity_eq_of_norm_sub_lt_one hM0 hMp
    (by rw [pow_mul, (hζ a).pow_eq_one, one_pow])
    (by rw [mul_comm, pow_mul, (hζ b).pow_eq_one, one_pow]) hclose
  have := (hζ a).unique (e ▸ hζ b)
  exact (hmono hab).ne this

end ArtinAllFieldsProofs.RootOfUnityAdjunction
