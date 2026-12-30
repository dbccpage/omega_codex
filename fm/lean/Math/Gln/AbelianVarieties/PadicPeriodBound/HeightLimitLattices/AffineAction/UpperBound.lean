import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.AffineAction.Stabiliser

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone MumfordTateTateForms Setup Arena
universe u v
namespace Ca

section
variable {R C : Type} [Fintype R] [DecidableEq R]
theorem comm_tr (a : Matrix R R ℤ) (e : a * a = 0) (b : Matrix R C ℤ) :
    Aff.nil a e * Aff.tr b * (Aff.nil a e)⁻¹ * (Aff.tr b)⁻¹ = Aff.tr (a * b) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  refine Units.ext (Aff.ext ?_ ?_) <;> simp [Aff.nil, Aff.tr, Matrix.add_mul]
theorem tr_add (b b' : Matrix R C ℤ) : Aff.tr (b + b') = Aff.tr b * Aff.tr b' :=
  Units.ext (Aff.ext (by simp [Aff.tr]) (by simp [Aff.tr, add_comm]))
theorem tr_zero : Aff.tr (0 : Matrix R C ℤ) = 1 := Units.ext rfl
end

variable {K : IntermediateField ℚ ℂ} {g : ℕ} {Δ : PolarisedTorusThetaData K g} {J : Type} [Fintype J] {j : J → ℕ} {Cr : Carrier (g + g) j}
  {s : ℕ} {gap : ℝ} {E : Big Δ Cr s gap} {A : Arith} {Ar : Arena A E.S}

theorem gen_mem (H : Subgroup E.S.IntegralAffineSequences) (h₁ : ∀ i a, (E.sh i fun n => frequencyVector (E.m n) a) ∈ H)
    (h₂ : ∀ r k a, Cr.lv r = 0 → r ≠ Cr.sp 0 → (∀ n, E.S.M n k ≤ E.D.ν n r) → trc (fun _ => Pi.single r 1) k a ∈ H)
    (k a) (l : ℕ) : ∀ r, Cr.lv r = l → r ≠ Cr.sp 0 → (∀ n, E.S.M n k * E.ϱ n ^ (Cr.lv r + Cr.co r) = E.S.N n) → ∀ c ≤ l,
      trc (fun n => Pi.single r ((E.m n : ℤ) ^ c)) k a ∈ H := by
  induction l with
  | zero =>
    intro r e e₀ hM c hc
    obtain rfl := Nat.le_zero.1 hc
    refine h₂ r k a e e₀ fun n => le_of_eq ?_
    have e₁ := ((E.num n).2.2.2.2 r).1 e₀
    exact mul_right_cancel₀ (right_ne_zero_of_mul (e₁ ▸ NeZero.ne (E.S.N n))) (by rw [e₁, ← hM n, e, zero_add])
  | succ l ih =>
    intro r e e₀ hM c hc
    obtain ⟨i, α, r', hA⟩ := (Cr.gen r).resolve_left (by omega)
    obtain ⟨q, hq⟩ := Cr.supp i
    obtain ⟨-, a₂, a₃, a₄, a₅⟩ := (hq α r r').2 (by
      have := congrFun hA r
      rw [mulVec_single_one, Matrix.col_apply, Pi.single_eq_same] at this
      rw [this]; exact one_ne_zero)
    have t := ih r' (by omega) (fun e => a₂ ⟨0, e.symm⟩) (fun n => by
      rw [← hM n]; congr 2; omega) (c - 1) (by omega)
    have u := h₁ i (α, decide (c ≠ 0))
    convert mul_mem (mul_mem (mul_mem u t) (inv_mem u)) (inv_mem t) using 1
    funext n
    refine Eq.trans ?_ (comm_tr _ _ _).symm
    rw [mul_vecMulVec, Finset.sum_eq_single α (fun b _ hb => by simp [frequencyVector, hb]) (by simp), smul_mulVec]
    have : ∀ z : ℤ, Cr.A i α *ᵥ Pi.single r' z = Pi.single r z := fun z => by
      have := congrArg (z • ·) hA
      simpa only [← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one] using this
    rw [this, ← Pi.single_smul]
    unfold trc
    congr 3
    cases c <;> simp [frequencyVector, pow_succ']

open Classical in
def bb (E : Big Δ Cr s gap) (a : ℕ) : ∀ n, Matrix Cr.R (E.S.C n) ℤ := ∑ r ∈ Finset.univ.erase (Cr.sp 0),
  ∑ c ∈ Finset.range (Cr.lv r + 1), fun n => vecMulVec (Pi.single r ((E.m n : ℤ) ^ c)) (Pi.single (E.S.cl (E.k r c) a n) 1)

theorem translationSequence_mem (H : Subgroup E.S.IntegralAffineSequences) (h₁ : ∀ i a, (E.sh i fun n => frequencyVector (E.m n) a) ∈ H)
    (h₂ : ∀ r k a, Cr.lv r = 0 → r ≠ Cr.sp 0 → (∀ n, E.S.M n k ≤ E.D.ν n r) → trc (fun _ => Pi.single r 1) k a ∈ H) (a) :
    (fun n => Aff.tr (bb E a n)) ∈ H := by
  let p : (∀ n, Matrix Cr.R (E.S.C n) ℤ) → Prop := fun b => (fun n => Aff.tr (b n)) ∈ H
  have add : ∀ b b', p b → p b' → p (b + b') := fun b b' x y => by
    have := mul_mem x y
    rwa [show ((fun n => Aff.tr (b n)) * fun n => Aff.tr (b' n) : E.S.IntegralAffineSequences) = fun n => Aff.tr ((b + b') n) from
      funext fun n => (tr_add _ _).symm] at this
  have zero : p 0 := one_mem H
  refine Finset.sum_induction _ p add zero fun r hr => Finset.sum_induction _ p add zero fun c hc => ?_
  have hc' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
  exact gen_mem H h₁ h₂ _ a _ r rfl (Finset.ne_of_mem_erase hr) (fun n => (((E.num n).2.2.2.2 r).2 c hc').2) c hc'

theorem dotProduct_eq_digit_expansion (a n r) (ξ : E.S.C n → ℤ) : bb E a n r ⬝ᵥ ξ = if r = Cr.sp 0 then 0 else
    ∑ c ∈ Finset.range (Cr.lv r + 1), (E.m n : ℤ) ^ c * ξ (E.S.cl (E.k r c) a n) := by
  classical
  change (bb E a n *ᵥ ξ) r = _
  simp only [bb, Finset.sum_apply, sum_mulVec, vecMulVec_mulVec, single_one_dotProduct, Pi.smul_apply, Pi.single_apply]
  split_ifs with e
  · exact Finset.sum_eq_zero fun r' hr => Finset.sum_eq_zero fun c _ => by
      rw [if_neg (e ▸ (Finset.ne_of_mem_erase hr).symm)]; simp
  · rw [Finset.sum_eq_single r (fun r' _ hr => Finset.sum_eq_zero fun c _ => by rw [if_neg hr.symm]; simp)
      (fun h => absurd (by simpa using e) h)]
    simp

def mu' (E : Big Δ Cr s gap) (n : ℕ) (r : Cr.R) : ℕ := if r = Cr.sp 0 then 1 else E.S.M n (E.k r 0) * E.m n ^ Cr.lv r
theorem mu_dvd₀ (n r) : E.S.M n (E.k r 0) * E.m n ^ Cr.lv r ∣ E.S.N n := by
  rw [← (((E.num n).2.2.2.2 r).2 0 (Nat.zero_le _)).2, pow_add, ← mul_assoc]
  exact (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (E.num n).2.1 _)).mul_right _
theorem mu_dvd (n r) : mu' E n r ∣ E.S.N n := by
  unfold mu'; split_ifs
  exacts [one_dvd _, mu_dvd₀ n r]

theorem gap_nonneg (E : Big Δ Cr s gap) : 0 ≤ gap := by
  obtain ⟨a, ⟨q, b⟩, -, c, -⟩ := E.num 0
  have : (E.m 0 : ℝ) ≠ 0 := by exact_mod_cast (by omega : E.m 0 ≠ 0)
  rw [b, Nat.cast_mul, mul_div_cancel_left₀ _ this] at c
  exact nonneg_of_mul_nonneg_left ((Real.log_natCast_nonneg q).trans c) (zero_lt_one.trans_le (one_le_logScale _ _))

theorem log_mu (n r) : Real.log (E.S.N n / mu' E n r) / E.S.LevelLogScale n ≤ Real.log (E.S.N n / E.D.ν n r) / E.S.LevelLogScale n + Cr.lv r * gap := by
  obtain ⟨a, -, b, c, d⟩ := E.num n
  unfold mu'; split_ifs with e
  · rw [e, b, Cr.level_sp_eq_zero]; simp
  have N0 := NeZero.ne (E.S.N n)
  have e₁ := (d r).1 e
  have e₂ := ((d r).2 0 (Nat.zero_le _)).2
  have e₃ : E.D.ν n r = E.S.M n (E.k r 0) * E.ϱ n ^ Cr.lv r :=
    mul_right_cancel₀ (right_ne_zero_of_mul (e₁ ▸ N0)) (by rw [e₁, ← e₂]; ring)
  have n0 : E.D.ν n r ≠ 0 := left_ne_zero_of_mul (e₁ ▸ N0)
  rw [e₃] at n0
  have x₁ : (E.S.M n (E.k r 0) : ℝ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul n0
  have x₂ : (E.ϱ n : ℝ) ^ Cr.lv r ≠ 0 := by exact_mod_cast right_ne_zero_of_mul n0
  have x₃ : (E.m n : ℝ) ≠ 0 := by exact_mod_cast (by omega : E.m n ≠ 0)
  have x₄ : (E.S.N n : ℝ) ≠ 0 := by exact_mod_cast N0
  have L0 := zero_lt_one.trans_le (one_le_logScale E.S n)
  have : (E.S.N n / (E.S.M n (E.k r 0) * E.m n ^ Cr.lv r : ℕ) : ℝ) =
      E.S.N n / (E.S.M n (E.k r 0) * E.ϱ n ^ Cr.lv r : ℕ) * (E.ϱ n / E.m n) ^ Cr.lv r := by
    push_cast; rw [div_pow]; field_simp
  rw [e₃, this, Real.log_mul (div_ne_zero x₄ (by exact_mod_cast n0)) (by rw [div_pow]; exact div_ne_zero x₂ (pow_ne_zero _ x₃)),
    Real.log_pow, add_div, add_le_add_iff_left, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ L0).2 c) (Nat.cast_nonneg _)

theorem nrm_mu (Kl : KapLaws Ar.Pl) : nrm (Ar.Pl.pt (kap E.D.R₁ (mu' E))) ^ 2 ≤
    nrm (Ar.Pl.pt E.D.κ) ^ 2 + (∑ r, Cr.lv r : ℕ) * gap := by
  refine le_of_tendsto_of_tendsto' (Kl.ip _ _ mu_dvd).2 ((Kl.ip _ _ (nu_dvd E)).2.add_const _) fun n => ?_
  refine (Finset.sum_le_sum fun r _ => (add_le_add_right (log_mu n r.1) 1).trans_eq (add_assoc _ _ _).symm).trans ?_
  rw [Finset.sum_add_distrib, add_le_add_iff_left, ← Finset.sum_mul, ← Nat.cast_sum]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (gap_nonneg E)
  refine (Finset.sum_map _ (Function.Embedding.subtype (· ∈ E.D.R₁)) Cr.lv).ge.trans ?_
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem upper (Kl : KapLaws Ar.Pl) (U : UpperP Ar.Pl) (O : E.Eye) {Lk : Ar.Lk O.V} (Ls : SubLaws Lk) (p : Lk.Y)
    (h₁ : ∀ i a, both Lk (E.sh i fun n => frequencyVector (E.m n) a) p = p)
    (h₂ : ∀ r k a, Cr.lv r = 0 → r ≠ Cr.sp 0 → (∀ n, E.S.M n k ≤ E.D.ν n r) →
      both Lk (trc (fun _ => Pi.single r 1) k a) p = p) :
    ip p (c Lk (kap E.D.R₁ 1)) ≤ nrm p * nrm (Ar.Pl.pt (kap E.D.R₁ (mu' E))) := by
  have hb := translationSequence_mem (St O Ls p) (fun i a => ⟨sh_mem Ls i _ fun n l => by
      have := m_le E n
      have := one_le_N (S := E.S) n
      rw [frequencyVector, Pi.single_apply]
      split_ifs
      · simpa
      · assumption
      · simp, h₁ i a⟩) fun r k a x y z => ⟨tr1_mem E _ _ _, h₂ r k a x y z⟩
  obtain ⟨C, hC⟩ := U E.D.R₁ (Cr.sp 0) Cr.lv E.k E.m (fun a n => Aff.tr (bb E a n))
    (fun r _ r' _ _ _ => E.k_inj r r') (fun n => ⟨(E.num n).1, fun r _ _ => ⟨mu_dvd₀ n r,
      (((E.num n).2.2.2.2 r).2 0 (Nat.zero_le _)).1, fun c hc => by
        have e₁ := (((E.num n).2.2.2.2 r).2 c hc).2
        exact mul_right_cancel₀ (right_ne_zero_of_mul (e₁ ▸ NeZero.ne (E.S.N n)))
          (e₁.trans (((E.num n).2.2.2.2 r).2 0 (Nat.zero_le _)).2.symm)⟩⟩)
    fun a => ⟨(hb a).1, fun n => ⟨rfl, fun r _ ξ => dotProduct_eq_digit_expansion a n r ξ⟩⟩
  have m := (Kl.kap E.D.R₁ 1 one_dvd').2.1
  refine mean_fix (C := C) (nrm_nonneg _) (fun a => both_iso O Ls (hb a).1) (fun a => (hb a).2) fun n => ?_
  obtain ⟨x, y⟩ := Lk.φ.boxSum Ar.Pl.cn (n := n) fun a _ => (both_fam O Ls (hb a).1 m).1
  rw [c, boxSum_congr fun a _ => (both_fam O Ls (hb a).1 m).2, ← y, Lk.φ.nrm_eq Ar.Pl.cn x fun _ => rfl]
  exact hC n

end Ca
end HeightLimitLattices
