import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.F8c_lim
open DworkFamily.St (Ql)

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_natCast_one {m : ℕ} (hm : ¬ p ∣ m) : ‖(m : Ql p)‖ = 1 := by
  have h := (Padic.norm_natCast_eq_one_iff (p := p) (n := m)).2
    ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hm)
  have e : algebraMap ℚ_[p] (PadicAlgCl p) (m : ℚ_[p]) = (m : Ql p) := map_natCast _ m
  rw [← e, PadicAlgCl.norm_extends]; exact h

theorem norm_eq_one_of_pow {ζ : Ql p} {M : ℕ} (hM : 0 < M) (h : ζ ^ M = 1) : ‖ζ‖ = 1 := by
  have : ‖ζ‖ ^ M = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM.ne').1 this

theorem norm_pow_sub_one_lt {ζ : Ql p} (h1 : ‖ζ‖ = 1) (h : ‖ζ - 1‖ < 1) (k : ℕ) : ‖ζ ^ k - 1‖ < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ζ ^ (k + 1) - 1 = ζ * (ζ ^ k - 1) + (ζ - 1) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ h)
    rw [norm_mul, h1, one_mul]; exact ih

theorem eq_one_of_coprime {η : Ql p} {m : ℕ} (hm0 : 0 < m) (hm : ¬ p ∣ m) (h : η ^ m = 1) (h1 : ‖η - 1‖ < 1) :
    η = 1 := by
  by_contra hne
  have hη : ‖η‖ = 1 := norm_eq_one_of_pow hm0 h
  have hs : ∑ j ∈ Finset.range m, η ^ j = 0 := by
    have := geom_sum_mul η m
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne)
  have hlt : ‖∑ j ∈ Finset.range m, (η ^ j - 1)‖ < 1 := by
    have hne' : (Finset.range m).Nonempty := Finset.nonempty_range_iff.2 hm0.ne'
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty hne' (C := (Finset.range m).sup' hne' fun j => ‖η ^ j - 1‖) fun j hj => Finset.le_sup' (fun j => ‖η ^ j - 1‖) hj) ?_
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne' fun j => ‖η ^ j - 1‖
    rw [hj]; exact norm_pow_sub_one_lt hη h1 j
  rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_range, zero_sub, norm_neg, nsmul_eq_mul, mul_one,
    norm_natCast_one hm] at hlt
  exact lt_irrefl _ hlt

theorem pow_p_eq_one {ζ : Ql p} {M : ℕ} (hM : 0 < M) (h : ζ ^ M = 1) (h1 : ‖ζ - 1‖ < 1) :
    ζ ^ p ^ (M.factorization p) = 1 := by
  have hζ : ‖ζ‖ = 1 := norm_eq_one_of_pow hM h
  set a := M.factorization p
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd M p
  have hmM : M = p ^ a * m := hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at hmM; omega
  have hpm : ¬ p ∣ m := by
    have := Nat.not_dvd_ordCompl hp.out hM.ne'
    rwa [show M / p ^ a = m by rw [hmM, Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]] at this
  refine eq_one_of_coprime hm0 hpm ?_ (norm_pow_sub_one_lt hζ h1 _)
  rw [← pow_mul, ← hmM, h]

end ArtinGaloisProofs.F8c_lim
