import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem h0_norm {η : Qb p} {n : ℕ} (hn : 0 < n) (h : η ^ n = 1) : ‖η‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg η) hn.ne').1 (by rw [← norm_pow, h, norm_one])

theorem h0_pow {η : Qb p} (h : ‖η‖ = 1) (i : ℕ) : ‖1 - η ^ i‖ ≤ ‖1 - η‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 1 - η ^ (i + 1) = (1 - η) + η * (1 - η ^ i) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rwa [norm_mul, h, one_mul]

theorem h0_prime {l : ℕ} (hl : l.Prime) : (p : ℝ)⁻¹ ≤ ‖(l : Qb p)‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
  by_cases h : l = p
  · rw [h, Padic.norm_p]
  · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hl).2 (Ne.symm h))]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)

theorem h0_sep {η : Qb p} {n : ℕ} (hn : 0 < n) (h : η ^ n = 1) (h1 : η ≠ 1) : (p : ℝ)⁻¹ ≤ ‖1 - η‖ := by
  have hf : IsOfFinOrder η := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩
  obtain ⟨l, hl, c, hc⟩ := Nat.exists_prime_and_dvd (n := orderOf η) fun e => h1 (orderOf_eq_one_iff.1 e)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hf.orderOf_pos.ne' (by simpa using hc)
  have e1 : (η ^ c) ^ l = 1 := by rw [← pow_mul, mul_comm, ← hc, pow_orderOf_eq_one]
  have e2 : η ^ c ≠ 1 := pow_ne_one_of_lt_orderOf hc0 (by
    rw [hc]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hc0) hl.one_lt)
  have e3 : ∑ i ∈ Finset.range l, (η ^ c) ^ i = 0 := by
    have := mul_geom_sum (η ^ c) l
    rw [e1, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 e2)
  have e4 : (l : Qb p) = ∑ i ∈ Finset.range l, (1 - (η ^ c) ^ i) := by
    rw [Finset.sum_sub_distrib, e3]; simp
  refine (h0_prime hl).trans ?_
  rw [e4]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => by
    rw [← pow_mul]; exact h0_pow (h0_norm hn h) _

theorem h0_fin (K : IntermediateField ℚ_[p] (Qb p)) [FiniteDimensional ℚ_[p] K] :
    {η : K | ∃ n : ℕ, 0 < n ∧ (η : Qb p) ^ n = 1}.Finite := by
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  have hp : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  obtain ⟨t, ht, hc⟩ := Metric.totallyBounded_iff.1 (isCompact_closedBall (0 : K) 1).totallyBounded _ hp
  refine (ht.biUnion fun y _ => Set.Subsingleton.finite (s := {η : K | (∃ n : ℕ, 0 < n ∧ (η : Qb p) ^ n = 1) ∧
    η ∈ Metric.ball y (p : ℝ)⁻¹}) ?_).subset ?_
  · rintro a ⟨⟨n, hn, ha⟩, ha2⟩ b ⟨⟨m, hm, hb⟩, hb2⟩
    by_contra hne
    have a0 : (a : Qb p) ≠ 0 := by
      intro e; rw [e, zero_pow hn.ne'] at ha; exact zero_ne_one ha
    have e1 := h0_sep (η := (b : Qb p) / (a : Qb p)) (Nat.mul_pos hn hm) (by
      rw [div_pow, pow_mul, pow_mul, ha, ← pow_mul, mul_comm, pow_mul, hb]; simp)
      fun e => hne (Subtype.ext ((div_eq_one_iff_eq a0).1 e).symm)
    rw [one_sub_div a0, norm_div, h0_norm hn ha, div_one] at e1
    have e2 : dist a b < (p : ℝ)⁻¹ := (dist_triangle_max a y b).trans_lt (max_lt ha2 (by rw [dist_comm]; exact hb2))
    rw [dist_eq_norm] at e2
    exact absurd e2 (not_lt.2 e1)
  · rintro a ⟨n, hn, ha⟩
    obtain ⟨y, hy, h⟩ := Set.mem_iUnion₂.1 (hc (mem_closedBall_zero_iff.2 (h0_norm hn ha).le : a ∈ _))
    exact Set.mem_iUnion₂.2 ⟨y, hy, ⟨n, hn, ha⟩, h⟩

theorem h0_main : H0_Cut p := by
  intro Γ m hΓ hm
  let K := IntermediateField.fixedField Γ
  have : FiniteDimensional ℚ_[p] K := (InfiniteGalois.isOpen_iff_finite K).1 (by
    have := InfiniteGalois.fixingSubgroup_fixedField (⟨Γ, Γ.isClosed_of_isOpen hΓ⟩ : ClosedSubgroup (padicAbsGaloisGroup p))
    exact (congrArg (fun A : Subgroup (padicAbsGaloisGroup p) => IsOpen A.carrier) this).mpr hΓ)
  have hfin := h0_fin K
  have := hfin.to_subtype
  choose n hn hn2 using fun a : {η : K | ∃ n : ℕ, 0 < n ∧ (η : Qb p) ^ n = 1} => a.2
  have := Fintype.ofFinite {η : K | ∃ n : ℕ, 0 < n ∧ (η : Qb p) ^ n = 1}
  let N : ℕ+ := ⟨∏ a, n a, Finset.prod_pos fun a _ => hn a⟩
  refine profiniteInt_eq_of_residue_modEq fun M => ?_
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padicAlgClosure p (M * N)
  have h1 : ζ ^ ((M * N : ℕ+) : ℕ) = 1 := hζ.pow_eq_one
  have hK : ζ ^ ex m (M * N) ∈ K := by
    rintro ⟨σ, hσ⟩
    have e : chA p σ * m = m := by have := hm σ hσ; rwa [sub_mul, one_mul, sub_eq_zero] at this
    show σ _ = _
    rw [map_pow, profiniteCyclotomicChar_spec σ _ ζ h1, ← pow_mul, ← pow_eq_pow_of_pow_eq_one_of_modEq h1 (profiniteInt_residue_mul_modEq _ _ _), e]
  have h2 : (ζ ^ ex m (M * N)) ^ (N : ℕ) = 1 := by
    obtain ⟨c, hc⟩ : n ⟨⟨_, hK⟩, _, (M * N).pos, by
      show (ζ ^ ex m (M * N)) ^ _ = 1
      rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]⟩ ∣ (N : ℕ) := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    rw [hc, pow_mul]
    erw [hn2]
    exact one_pow c
  rw [← pow_mul, hζ.pow_eq_one_iff_dvd, PNat.mul_coe] at h2
  have h3 := Nat.dvd_of_mul_dvd_mul_right N.pos h2
  refine ((profiniteInt_residue_modEq_of_dvd m (m' := M * N) (by simp)).symm.trans ((Nat.modEq_zero_iff_dvd).2 h3)).trans ?_
  exact (profiniteInt_residue_modEq_of_toZMod_eq (by simp)).symm

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
