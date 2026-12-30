import Gln.GaussianModel.AllRanks.TestFunctions.Ideles

namespace Grand.Mirror
open Filter Topology 𝔸
noncomputable section

variable {p : Nat.Primes} {N N' : ℕ} {q q' : ℚ} {j j' : ZMod p}

theorem intCast_mem_multiples {a : ℤ} (h : (N : ℤ) ∣ a) : (a : 𝔸f) ∈ multiples N := by
  rw [← map_intCast (algebraMap ℚ 𝔸f), algebraMap_mem_multiples]
  exact h.imp fun _ e => mod_cast e.symm

theorem exists_pole (p : Nat.Primes) :
    ∃ u : 𝔸ˣ, u.1.1 = (p : ℝ)⁻¹ ∧ u.1.2 ∈ Zhat ∧ u⁻¹.1.2 ∈ Zhat ∧ ∀ N : ℕ, ¬(p : ℕ) ∣ N → (p : ℕ) * u.1.2 - 1 ∈ multiples N := by
  obtain ⟨q, m, c⟩ := isCompact_Zhat.exists_mapClusterPt (f := divisible) (u := fun M => ((p : ℕ) : 𝔸f) ^ (M - 1))
    (tendsto_principal.2 (.of_forall fun _ => pow_mem (natCast_mem ..) _))
  have cl {N : ℕ} (n : N ≠ 0) := AddSubgroup.isClosed_of_isOpen _ (isOpen_multiples (Nat.cast_ne_zero.2 n))
  have a (N : ℕ) (d : ¬(p : ℕ) ∣ N) : (p : ℕ) * q - 1 ∈ multiples N := by
    have n : N ≠ 0 := by rintro rfl; simp at d
    refine ((cl n).preimage (f := fun q : 𝔸f => (p : ℕ) * q - 1) (by fun_prop)).mem_of_mapClusterPt c ⟨N.totient, by simpa, ?_⟩
    rintro _ z ⟨k, rfl⟩
    simpa [mul_pow_sub_one z, pow_mul] using intCast_mem_multiples ((Nat.ModEq.pow_totient (p.2.coprime_iff_not_dvd.2 d)).pow k).symm.dvd
  have b k : q ∈ multiples (p ^ k : ℕ) := (cl (pow_ne_zero k p.2.ne_zero)).mem_of_mapClusterPt c ⟨k + 1, by simp, fun M z d => by
    simpa using intCast_mem_multiples (Int.natCast_dvd_natCast.2 (pow_dvd_pow p.1 (Nat.le_sub_one_of_lt (Nat.le_of_dvd z.bot_lt d))))⟩
  have e : q * ((p : ℕ) * q - 1) = 0 := eq_zero_of_multiples fun N n => by
    obtain ⟨k, N, d, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n p p.2.ne_one
    rw [Nat.cast_mul]; exact mul_mem_multiples (b k) (a N d)
  have z := natCast_mem Zhat p
  have o := sub_mem (mul_mem z m) (one_mem _)
  refine ⟨.mkOfMulEqOne ((p : ℝ)⁻¹, q - ((p : ℕ) * q - 1)) ((p : ℕ), (p : ℕ) * ((p : ℕ) * q) - ((p : ℕ) * q - 1))
    (Prod.ext (by simp [p.2.ne_zero]) (by dsimp; linear_combination -((p : ℕ) - 1 : 𝔸f) ^ 2 * e)), rfl, sub_mem m o, sub_mem (mul_mem z (mul_mem z m)) o,
    fun N d => ?_⟩
  convert sub_mem (a N d) (nsmul_mem (a N d) p) using 1
  simp; ring

@[irreducible] def pole (p : Nat.Primes) : 𝔸ˣ := (exists_pole p).choose

@[simp] theorem pole_real : (pole p).1.1 = (p : ℝ)⁻¹ := by rw [pole]; exact (exists_pole p).choose_spec.1

@[simp] theorem pole_inv_real : (pole p)⁻¹.1.1 = p := by
  simpa using eq_inv_of_mul_eq_one_left (congrArg Prod.fst (pole p).inv_mul : (pole p)⁻¹.1.1 * (pole p).1.1 = 1)

theorem pole_mem : (pole p).1.2 ∈ Zhat := by rw [pole]; exact (exists_pole p).choose_spec.2.1

theorem pole_inv_mem : (pole p)⁻¹.1.2 ∈ Zhat := by rw [pole]; exact (exists_pole p).choose_spec.2.2.1

theorem pole_mem_multiples (h : ¬(p : ℕ) ∣ N) : (p : ℕ) * (pole p).1.2 - 1 ∈ multiples N := by rw [pole]; exact (exists_pole p).choose_spec.2.2.2 N h

def HasResidue (N : ℕ) (q : ℚ) (j : ZMod p) : Prop := ∃ a : ℤ, N * q = a ∧ N * j = a

namespace HasResidue

theorem int (N) (a : ℤ) : HasResidue N a (a : ZMod p) := ⟨N * a, by simp⟩

theorem val (N) (j : ZMod p) : HasResidue N j.val j := by
  have := Fact.mk p.2
  simpa [-ZMod.natCast_val, ZMod.natCast_zmod_val] using int (p := p) N j.val

theorem add : HasResidue N q j → HasResidue N q' j' → HasResidue N (q + q') (j + j')
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨a + b, by simp [mul_add, h, k]⟩

theorem mul : HasResidue N q j → HasResidue N' q' j' → HasResidue (N * N') (q * q') (j * j')
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨a * b, by simp only [Nat.cast_mul, Int.cast_mul, ← h.1, ← h.2, ← k.1, ← k.2]; constructor <;> ring⟩

theorem cast_eq [Fact (p : ℕ).Prime] (n : (N : ZMod p) ≠ 0) : HasResidue N q j → q = j
  | ⟨a, h, k⟩ => by
    have z : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 fun e => n (by simp [e])
    rw [show q = Rat.divInt a N by simp [Rat.divInt_eq_div, ← h, z], Rat.cast_divInt_of_ne_zero _ (by simpa), ← k]; simp [n]

end HasResidue

theorem eventually_pole {U : Set 𝔸} (m : U ∈ 𝓝 0) (n : N ≠ 0) : ∀ᶠ B : ℝ in atTop, ∀ p : Nat.Primes, B ≤ p → ∀ q (j : ZMod p), HasResidue N q j →
    ∃ r : ℚ, (q - j.val) • (pole p).1 - algebraMap ℚ 𝔸 r ∈ U := by
  obtain ⟨M, z, l⟩ := hasBasis_multiples.mem_iff.1 ((Continuous.prodMk_right (0 : ℝ)).tendsto 0 m)
  filter_upwards [eventually_gt_atTop ((N * M : ℕ) : ℝ)] with B b p le q j ⟨a, e, e'⟩
  have := Fact.mk p.2
  obtain ⟨k, d⟩ : ((p : ℕ) : ℤ) ∣ a - N * j.val := by simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, e']
  have d : q - j.val = k / N * p := by
    have := congr(($d : ℚ)); simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← e] at this; field_simp; linear_combination this
  have s := l (multiples_le (q := M) k (by push_cast; field_simp) (smul_mem_multiples (k / N)
    (pole_mem_multiples (Nat.not_dvd_of_pos_of_lt (by positivity) (Nat.cast_lt.1 (b.trans_le le))))))
  refine ⟨k / N, ?_⟩
  convert Set.mem_preimage.1 s using 1
  rw [d, mul_smul, Algebra.algebraMap_eq_smul_one, ← smul_sub, Nat.cast_smul_eq_nsmul]
  ext <;> simp [p.2.ne_zero]

end
end Grand.Mirror
