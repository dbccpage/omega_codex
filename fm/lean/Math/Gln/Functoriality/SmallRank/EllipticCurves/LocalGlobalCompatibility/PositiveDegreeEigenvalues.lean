import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statements
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
noncomputable section
namespace ModularityOverCMFields.ManyPrimesSelection
open ModularityOverCMFields.Z

def om (Q n l : ℕ) : ℕ := orderOf ((Q : ℕ) : ZMod (l ^ 2 * n))

def EigenvalueOrderAlternative (q d : ℕ) (t : ℤ) (a : ℂ) (n l : ℕ) [Fact l.Prime] : Prop :=
  ¬ l ∣ q ∧ 0 < om (q ^ d) n l ∧
    (‖a‖ = 1 ∨ (a ^ 2) ^ om (q ^ d) n l = ((q : ℂ) ^ d) ^ om (q ^ d) n l ∨
      (a⁻¹ ^ 2) ^ om (q ^ d) n l = ((q : ℂ) ^ d) ^ om (q ^ d) n l) ∧
    ∀ ι : Ql l ≃+* ℂ, ∃ c₀ : Ol l, (ι (c₀ : Ql l) = (((√q : ℝ) : ℂ) ^ d * a) ^ om (q ^ d) n l ∨
        ι (c₀ : Ql l) = (((√q : ℝ) : ℂ) ^ d * a⁻¹) ^ om (q ^ d) n l) ∧
      ∀ α β : Ol l, α + β = (t : ℤ) → α * β = q →
        ‖(c₀ : Ql l) - (α : Ql l) ^ (d * om (q ^ d) n l)‖ < 1 ∨ ‖(c₀ : Ql l) - (β : Ql l) ^ (d * om (q ^ d) n l)‖ < 1

theorem core (kum : KummerSupportProblemTwoElements) (chb : ChebotarevBoundedPrimePart) (io : PadicComplexIsoExists) {q d : ℕ} {t : ℤ} {a θ : ℂ} (hq : 1 < q) (hd : 0 < d)
    (ha : a ≠ 0) (ha1 : ‖a‖ ≤ 1) (hθ : ‖θ‖ = 1) (hr : ((√q : ℝ) : ℂ) * (θ + θ⁻¹) = t)
    (hM : Many fun n l _ => EigenvalueOrderAlternative q d t a n l) : a = θ ^ d ∨ a = θ⁻¹ ^ d := by
  have θ0 : θ ≠ 0 := norm_ne_zero_iff.1 (by rw [hθ]; exact one_ne_zero)
  set s : ℂ := ((√q : ℝ) : ℂ) with hs
  have s2 : s ^ 2 = q := by
    rw [hs, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; simp
  have s0 : s ≠ 0 := fun e => by
    have : (q : ℂ) = 0 := by rw [← s2, e]; simp
    exact (by omega : q ≠ 0) (by exact_mod_cast this)
  set A : ℂ := s ^ d * a with hA
  set A' : ℂ := s ^ d * a⁻¹ with hA'
  have A0 : A ≠ 0 := mul_ne_zero (pow_ne_zero _ s0) ha
  have hAA : A * A' = (q : ℂ) ^ d := by
    have e : A * A' = (s ^ 2) ^ d * (a * a⁻¹) := by rw [hA, hA']; ring
    rw [e, mul_inv_cancel₀ ha, mul_one, s2]
  set c : ℂ := s * θ with hc
  set c' : ℂ := s * θ⁻¹ with hc'
  have c0 : c ≠ 0 := mul_ne_zero s0 θ0
  have c0' : c' ≠ 0 := mul_ne_zero s0 (inv_ne_zero θ0)
  have cs : c + c' = t := by rw [← hr, hc, hc']; ring
  have cp : c * c' = q := by rw [hc, hc', ← s2]; field_simp
  obtain ⟨n0, l0, i0, hl0, hm0, dich, hι0⟩ := many_ex chb hM
  have hQ : 1 < q ^ d := Nat.one_lt_pow hd.ne' hq
  have alg : IsAlgebraic ℚ A := io.2.1 l0 A A0 fun ι => by
    obtain ⟨c₁, h1, h2⟩ := hι0 ι
    exact (fin1 ι hl0 hm0 cs cp hAA c₁ h1 h2).1
  obtain ⟨j, hj⟩ := io.2.2
  obtain ⟨A₀, eA⟩ := hj A alg
  have algc : IsAlgebraic ℚ c := by
    refine ⟨X ^ 2 - C (t : ℚ) * X + C (q : ℚ), ?_, ?_⟩
    · have mn : (X ^ 2 - C (t : ℚ) * X + C (q : ℚ) : ℚ[X]).Monic := by monicity!
      exact mn.ne_zero
    · simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      have e1 : algebraMap ℚ ℂ (t : ℚ) = t := by simp
      have e2 : algebraMap ℚ ℂ (q : ℚ) = q := by simp
      rw [e1, e2, ← cs, ← cp]; ring
  obtain ⟨α₀, ec⟩ := hj c algc
  have α0 : α₀ ≠ 0 := by
    rintro rfl
    exact c0 (by rw [← ec, map_zero])
  obtain ⟨β₀, hβ⟩ : ∃ β₀ : Qb, β₀ = (q : Qb) / α₀ := ⟨_, rfl⟩
  have ec' : j β₀ = c' := by
    rw [hβ, map_div₀, map_natCast, ec, ← cp]; field_simp
  have β0 : β₀ ≠ 0 := by
    rintro rfl
    exact c0' (by rw [← ec', map_zero])
  have A00 : A₀ ≠ 0 := by
    rintro rfl
    exact A0 (by rw [← eA, map_zero])
  by_contra hne
  obtain ⟨ne1, ne2⟩ := not_or.1 hne
  obtain ⟨x, hxd⟩ : ∃ x : Fin 2 → Qb, x = ![A₀ / α₀ ^ d, A₀ / β₀ ^ d] := ⟨_, rfl⟩
  have x0 : x 0 = A₀ / α₀ ^ d := by rw [hxd]; rfl
  have x1 : x 1 = A₀ / β₀ ^ d := by rw [hxd]; rfl
  have hx0 : j (x 0) = a * θ⁻¹ ^ d := by
    rw [x0, map_div₀, map_pow, eA, ec, hA, hc, mul_pow, inv_pow]; field_simp
  have hx1 : j (x 1) = a * θ ^ d := by
    rw [x1, map_div₀, map_pow, eA, ec', hA, hc', mul_pow, inv_pow]; field_simp
  have hx : ∀ i, x i ≠ 1 := Fin.forall_fin_two.2
    ⟨fun e => ne1 (by
      rw [e, map_one, inv_pow] at hx0
      exact (mul_inv_eq_one₀ (pow_ne_zero _ θ0)).1 hx0.symm),
     fun e => ne2 (by
      rw [e, map_one] at hx1
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_left hx1.symm)⟩
  have dc : ‖a‖ = 1 ∨ (a⁻¹ ^ 2) ^ om (q ^ d) n0 l0 = (((q ^ d : ℕ)) : ℂ) ^ om (q ^ d) n0 l0 := by
    rcases dich with h | h | h
    · exact Or.inl h
    · exfalso
      have h3 : ‖(a ^ 2) ^ om (q ^ d) n0 l0‖ ≤ 1 := by
        rw [norm_pow, norm_pow]; exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) ha1)
      have h4 : (1 : ℝ) < ‖((q : ℂ) ^ d) ^ om (q ^ d) n0 l0‖ := by
        rw [norm_pow, norm_pow, Complex.norm_natCast]
        exact one_lt_pow₀ (one_lt_pow₀ (by exact_mod_cast hq) hd.ne') hm0.ne'
      rw [h] at h3
      linarith
    · right; push_cast; exact h
  have H := hyp j hQ hd hm0 ha hθ dc x hx hx0 hx1
  obtain ⟨N₁, b₀, B, fd₁, gal₁, HM⟩ := hM
  obtain ⟨N, fd, gal, le, mA, mα⟩ := exN N₁ A₀ α₀ fd₁
  have mβ : β₀ ∈ N := by rw [hβ]; exact div_mem (natCast_mem N q) mα
  have hxN : ∀ i, x i ∈ N ∧ x i ≠ 0 := Fin.forall_fin_two.2
    ⟨by rw [x0]; exact ⟨div_mem mA (pow_mem mα d), div_ne_zero A00 (pow_ne_zero _ α0)⟩,
     by rw [x1]; exact ⟨div_mem mA (pow_mem mβ d), div_ne_zero A00 (pow_ne_zero _ β0)⟩⟩
  obtain ⟨n, N', σ, b₁, np, nb, NN, fd', gal', hσ, K⟩ := kum (q ^ d) b₀ N x hQ fd gal hxN H
  obtain ⟨c₂, hc₂⟩ := chb N N' σ B gal NN gal' fd' hσ
  obtain ⟨b, hb⟩ := HM n np nb c₂
  obtain ⟨l, lp, lb, spl, hrr, 𝔓, φ, hmx, hl𝔓, hfr, hφ⟩ := hc₂ (max b b₁)
  have fl : Fact l.Prime := ⟨lp⟩
  obtain ⟨hl, hm, -, hιl⟩ := hb l (lt_of_le_of_lt (le_max_left _ _) lb)
    (fun P hP hp => (spl P hP hp).trans (IntermediateField.fixingSubgroup_antitone le)) hrr
  obtain ⟨ι, e, he, hemb⟩ := io.1 l 𝔓 j hmx hl𝔓
  have hat : At l 𝔓 φ e := ⟨hmx, hl𝔓, hfr, hemb⟩
  have K' := K l 𝔓 φ e (lt_of_le_of_lt (le_max_right _ _) lb) hat hφ
  obtain ⟨c₁, h1, h2⟩ := hιl ι
  obtain ⟨-, -, -, fin⟩ := fin1 ι hl hm cs cp hAA c₁ h1 h2
  have sy : ∀ z, ι.symm (j z) = e z := fun z => by rw [← he, RingEquiv.symm_apply_apply]
  rw [← eA, ← ec, ← ec', sy, sy, sy] at fin
  rcases fin with f | f
  · refine K' 0 ?_
    rw [x0, map_div₀, map_pow]; exact f
  · refine K' 1 ?_
    rw [x1, map_div₀, map_pow]; exact f
end ModularityOverCMFields.ManyPrimesSelection

namespace ModularityOverCMFields.Z
theorem eigenvalueReduction_holds : EigenvalueReduction := by
  intro kum chb io zc K _ _ W _ hB π hW hMt P hP hG θ hs hθ g d a hD hd hE
  have M := zc K W hB π hW hMt P hP hG
  have hq : 1 < GaloisComparison.qq K P := by
    have := hP
    exact WeilDeligneTheory.one_lt_residueCard₁₃ K P
  have θ0 : θ ≠ 0 := norm_ne_zero_iff.1 (by rw [hθ]; exact one_ne_zero)
  have s0 : ((√(GaloisComparison.qq K P) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √(GaloisComparison.qq K P) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < GaloisComparison.qq K P))
    exact_mod_cast this.ne'
  have mem : θ ∈ TotallyRealModularity.sE W (TotallyRealModularity.pl K P hP) := by rw [hs]; simp
  have mem' : θ ∈ (X ^ 2 - C ((TotallyRealModularity.a W (TotallyRealModularity.pl K P hP) : ℂ) / ((√(GaloisComparison.qq K P) : ℝ) : ℂ)) * X + 1 : ℂ[X]).roots := mem
  have hr0 := (Polynomial.mem_roots'.1 mem').2
  simp only [Polynomial.IsRoot.def, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one] at hr0
  have hr : ((√(GaloisComparison.qq K P) : ℝ) : ℂ) * (θ + θ⁻¹) = (TotallyRealModularity.a W (TotallyRealModularity.pl K P hP) : ℤ) := by
    have h1 : θ + θ⁻¹ = (TotallyRealModularity.a W (TotallyRealModularity.pl K P hP) : ℂ) / ((√(GaloisComparison.qq K P) : ℝ) : ℂ) := by
      field_simp
      field_simp at hr0
      linear_combination hr0
    rw [h1]; field_simp
  by_cases ha1 : ‖a‖ ≤ 1
  · exact ModularityOverCMFields.ManyPrimesSelection.core kum chb io hq hd hE.1 ha1 hθ hr (M g d a hD hd hE)
  · have h2 : ‖a⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 ha1).le
    rcases ModularityOverCMFields.ManyPrimesSelection.core kum chb io hq hd (inv_ne_zero hE.1) h2 hθ hr
      (M g d a⁻¹ hD hd ⟨inv_ne_zero hE.1, fun n => by rw [hE.2 n, inv_inv, add_comm]⟩) with e | e
    · right; rw [inv_pow, ← e, inv_inv]
    · left; rw [inv_pow] at e; exact inv_inj.1 e
end ModularityOverCMFields.Z
