import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SplitCentre02
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.Assembly
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F]
theorem IsRat.int (h : IsRat F) (a : 𝓞 F) : ∃ n : ℤ, a = n := by
  obtain ⟨q, hq⟩ := h a
  have h1 : IsIntegral ℤ (algebraMap ℚ F q) := hq ▸ a.isIntegral_coe
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (isIntegral_algebraMap_iff.1 h1)
  refine ⟨n, RingOfIntegers.ext ?_⟩
  rw [← hq, ← hn]; simp
theorem IsRat.int_of (h : IsRat F) (x : F) (hx : ∀ v : Pl F, ‖toV v x‖ ≤ 1) : ∃ n : ℤ, x = n := by
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F x fun v => by
    have := (mem_int_iff _).2 (hx v)
    rw [HeightOneSpectrum.mem_adicCompletionIntegers] at this
    rwa [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  obtain ⟨n, rfl⟩ := h.int a
  exact ⟨n, by simp⟩
theorem IsRat.dvd_of (h : IsRat F) (n : ℤ) (N : ℕ) (hN : N ≠ 0)
    (hn : ∀ v : Pl F, ‖(n : Fv F v)‖ ≤ ‖(N : Fv F v)‖) : (N : ℤ) ∣ n := by
  obtain ⟨k, hk⟩ := h.int_of ((n : F) / N) fun v => by
    rw [map_div₀, map_intCast, map_natCast, norm_div]
    exact div_le_one_of_le₀ (hn v) (norm_nonneg _)
  refine ⟨k, Int.cast_injective (α := F) ?_⟩
  have : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  push_cast; rw [← hk]; field_simp
def IsRat.e (h : IsRat F) : ℤ ≃+* 𝓞 F := RingEquiv.ofBijective (Int.castRingHom _)
  ⟨Int.cast_injective, fun a => let ⟨n, hn⟩ := h.int a; ⟨n, hn.symm⟩⟩
theorem norm_nat_lt (v : Pl F) (N : ℕ) : ‖(N : Fv F v)‖ < 1 ↔ (N : 𝓞 F) ∈ v.asIdeal := by
  rw [← norm_toCompletion_lt_one_iff₂]; simp
theorem norm_nat_le (v : Pl F) (N : ℕ) : ‖(N : Fv F v)‖ ≤ 1 := by
  simpa using norm_toCompletion_integer_le_one (v := v) (N : 𝓞 F)
theorem norm_int_le (v : Pl F) (N : ℤ) : ‖(N : Fv F v)‖ ≤ 1 := by
  simpa using norm_toCompletion_integer_le_one (v := v) (N : 𝓞 F)
theorem IsRat.place (h : IsRat F) (p : ℕ) (hp : p.Prime) : ∃ v v₀ : Pl F, v ≠ v₀ ∧
    ‖(p : Fv F v)‖ = (p : ℝ)⁻¹ ∧ (∀ w : Pl F, w ≠ v → ‖(p : Fv F w)‖ = 1) ∧
    ∀ N : ℕ, ¬ p ∣ N → ‖(N : Fv F v)‖ = 1 := by
  have hP : Prime (p : 𝓞 F) := by
    have := (MulEquiv.prime_iff h.e.toMulEquiv (p := (p : ℤ))).2 (Nat.prime_iff_prime_int.1 hp)
    simpa using this
  let v : Pl F := ⟨Ideal.span {(p : 𝓞 F)}, (Ideal.span_singleton_prime hP.ne_zero).2 hP,
    by simpa using hP.ne_zero⟩
  have hq : qv v = p := by
    have h1 : Module.finrank ℤ (𝓞 F) = 1 := by
      rw [← (h.e.toAddEquiv.toIntLinearEquiv).finrank_eq]; simp
    have h2 : (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    simp only [qv, v, Ideal.absNorm_span_singleton]
    rw [h2, Algebra.norm_algebraMap, h1]; simp
  have := infPl (F := F)
  obtain ⟨v₀, h0⟩ := exists_ne v
  refine ⟨v, v₀, h0.symm, ?_, fun w hw => ?_, fun N hN => ?_⟩
  · have h1 := HeightOneSpectrum.intValuation_singleton v hP.ne_zero rfl
    have h2 : Valued.v (p : Fv F v) = WithZero.exp (-1 : ℤ) := by
      rw [← h1, ← HeightOneSpectrum.valuation_of_algebraMap (K := F),
        ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      congr 1
      exact (map_natCast ((toV v).comp (algebraMap (𝓞 F) F)) p).symm
    rw [norm_of_val v h2, hq]; simp
  · refine (norm_nat_le w p).antisymm (not_lt.1 fun hl => hw ?_)
    rw [norm_nat_lt] at hl
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 hl)).symm
  · refine (norm_nat_le v N).antisymm (not_lt.1 fun hl => hN ?_)
    rw [norm_nat_lt, Ideal.mem_span_singleton] at hl
    have : h.e (p : ℤ) ∣ h.e (N : ℤ) := by simpa using hl
    exact Int.natCast_dvd_natCast.1 ((map_dvd_iff h.e).1 this)
theorem stArith : StArith :=
  ⟨(IntermediateField.botEquiv ℚ SymmetricPowerDeduction.Om).symm.surjective,
    fun _ _ _ h => ⟨h.int_of, h.dvd_of, h.place⟩⟩
end MaassForm
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
section
variable {A : Type} [Field A] [CharZero A] {p : ℕ} {hp : p.Prime}
theorem heckeCosetRepresentative_some (b : Fin p) : (al A p hp (some b)).val = !![(p : A), -((b : ℕ) : A); 0, 1] := rfl
theorem heckeCosetRepresentative_none : (al A p hp none).val = !![1, 0; 0, (p : A)] := rfl
theorem heckeCosetRepresentative_some_inv (b : Fin p) :
    ((al A p hp (some b))⁻¹).val = !![(p : A)⁻¹, ((b : ℕ) : A) / p; 0, 1] := by
  have : (p : A) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [heckeCosetRepresentative_some]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this]
  field_simp; ring
theorem heckeCosetRepresentative_none_inv : ((al A p hp none)⁻¹).val = !![1, 0; 0, (p : A)⁻¹] := by
  have : (p : A) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [heckeCosetRepresentative_none]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, this]
theorem det_heckeCosetRepresentative (i : Option (Fin p)) : (al A p hp i).val.det = p := by
  cases i
  · simp [heckeCosetRepresentative_none]
  · simp [heckeCosetRepresentative_some]
end
variable {F : Type} [Field F] [NumberField F] {p : ℕ} {v : Pl F}
theorem resid (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹) {x : Fv F v}
    (hx : ‖x‖ ≤ 1) : ∃ b : Fin p, ‖x - ((b : ℕ) : Fv F v)‖ ≤ (p : ℝ)⁻¹ := by
  have h0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨a, ha⟩ := exists_int_approx hx (ε := (p : ℝ)⁻¹) (by have := hp.pos; positivity)
  obtain ⟨n, rfl⟩ := h.int a
  have h1 := Int.emod_nonneg n h0.ne'
  have h2 := Int.emod_lt_of_pos n h0
  refine ⟨⟨(n % p).toNat, by omega⟩, ?_⟩
  have e1 : (((n % p).toNat : ℕ) : Fv F v) = ((n % p : ℤ) : Fv F v) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
  have e2 : x - ((n % p : ℤ) : Fv F v) = (x - n) + p * ((n / p : ℤ) : Fv F v) := by
    rw [Int.emod_def]; push_cast; ring
  simp only [e1, e2]
  refine norm_add_le_of_le_local (by simpa using ha.le) ?_
  rw [norm_mul, hv]
  exact mul_le_of_le_one_right (by positivity) (norm_int_le v _)
theorem inv_lt (hp : p.Prime) : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
theorem norm_cop (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹) {d : ℤ} (hd : ¬ (p : ℤ) ∣ d) :
    ‖(d : Fv F v)‖ = 1 := by
  refine (norm_int_le v d).antisymm (not_lt.1 fun hl => ?_)
  obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hd
  have e' : (a : Fv F v) * p + b * d = 1 := by exact_mod_cast congrArg (Int.cast (R := Fv F v)) e
  have : ‖(a : Fv F v) * p + b * d‖ < 1 := by
    refine norm_add_lt_of_lt_local ?_ ?_ <;> rw [norm_mul]
    · exact mul_lt_one_of_nonneg_of_lt_one_right (norm_int_le v a) (norm_nonneg _) (hv ▸ inv_lt hp)
    · exact mul_lt_one_of_nonneg_of_lt_one_right (norm_int_le v b) (norm_nonneg _) hl
  simp [e'] at this
theorem norm_le_inv_prime_or_eq_one (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹) {x : Fv F v}
    (hx : ‖x‖ ≤ 1) : ‖x‖ ≤ (p : ℝ)⁻¹ ∨ ‖x‖ = 1 := by
  obtain ⟨b, hb⟩ := resid h hp hv hx
  by_cases h0 : (b : ℕ) = 0
  · left; simpa [h0] using hb
  · right
    have h1 : ‖(((b : ℕ) : ℤ) : Fv F v)‖ = 1 := norm_cop hp hv fun hd =>
      absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (Int.natCast_dvd_natCast.1 hd)) (not_le.2 b.2)
    refine hx.antisymm (not_lt.1 fun hl => ?_)
    have := norm_add_lt_of_lt_local (x := x) (y := -(x - ((b : ℕ) : Fv F v))) hl
      (by rw [norm_neg]; exact hb.trans_lt (inv_lt hp))
    rw [Int.cast_natCast] at h1
    simp [h1] at this
theorem div_le (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹) {x : Fv F v}
    (hx : ‖x‖ ≤ (p : ℝ)⁻¹) : ‖(p : Fv F v)⁻¹ * x‖ ≤ 1 := by
  have : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [norm_mul, norm_inv, hv, inv_inv]
  calc _ ≤ (p : ℝ) * (p : ℝ)⁻¹ := by gcongr
    _ = 1 := by field_simp
theorem mul_le' {x y : Fv F v} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := by
  rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
theorem coset_ex (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹)
    (m : GL (Fin 2) (Fv F v)) (hm : IsIntegralMatrix₃ v m.val) (hd : ‖m.val.det‖ = (p : ℝ)⁻¹) :
    ∃ i, (al _ p hp i)⁻¹ * m ∈ IntegralGLSubgroup v (Fin 2) := by
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdet : ∀ i, ‖((al _ p hp i)⁻¹ * m).val.det‖ = 1 := fun i => by
    have : (al (Fv F v) p hp i).val.det * ((al _ p hp i)⁻¹ * m).val.det = m.val.det := by
      rw [← det_mul, ← Units.val_mul, mul_inv_cancel_left]
    have := congrArg norm this
    rw [norm_mul, det_heckeCosetRepresentative, hv, hd] at this
    exact mul_left_cancel₀ (inv_ne_zero p0) (this.trans (mul_one _).symm)
  have key : ∀ b : Fin p, ‖m.val 0 0 + (b : ℕ) * m.val 1 0‖ ≤ (p : ℝ)⁻¹ →
      ‖m.val 0 1 + (b : ℕ) * m.val 1 1‖ ≤ (p : ℝ)⁻¹ → ∃ i, (al _ p hp i)⁻¹ * m ∈ IntegralGLSubgroup v (Fin 2) := by
    intro b h0 h1
    refine ⟨some b, mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, hdet _⟩⟩
    rw [Units.val_mul, heckeCosetRepresentative_some_inv]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hm _ _, -Valued.toNormedField.norm_le_one_iff]
    · convert div_le hp hv h0 using 2; ring
    · convert div_le hp hv h1 using 2; ring
  rw [det_fin_two] at hd
  rcases norm_le_inv_prime_or_eq_one h hp hv (hm 1 0) with hc | hc
  · rcases norm_le_inv_prime_or_eq_one h hp hv (hm 1 1) with he | he
    · refine ⟨none, mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, hdet _⟩⟩
      rw [Units.val_mul, heckeCosetRepresentative_none_inv]
      have := div_le hp hv hc
      have := div_le hp hv he
      fin_cases i <;> fin_cases j <;> simp_all [Matrix.mul_apply, Fin.sum_univ_two, hm _ _]
    · have e0 : m.val 1 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [he]; exact one_ne_zero)
      obtain ⟨b, hb⟩ := resid h hp hv (x := -(m.val 0 1 / m.val 1 1))
        (by rw [norm_neg, norm_div, he, div_one]; exact hm 0 1)
      have h1 : ‖m.val 0 1 + (b : ℕ) * m.val 1 1‖ ≤ (p : ℝ)⁻¹ := by
        have := mul_le' (x := -m.val 1 1) (by simp [he]) hb
        convert this using 2; field_simp; ring
      refine key b ?_ h1
      have := norm_add_le_of_le_local hd.le (mul_le' (hm 1 0) h1)
      rw [← mul_one ‖_‖, ← he, ← norm_mul]
      convert this using 2; ring
  · have e0 : m.val 1 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
    obtain ⟨b, hb⟩ := resid h hp hv (x := -(m.val 0 0 / m.val 1 0))
      (by rw [norm_neg, norm_div, hc, div_one]; exact hm 0 0)
    have h1 : ‖m.val 0 0 + (b : ℕ) * m.val 1 0‖ ≤ (p : ℝ)⁻¹ := by
      have := mul_le' (x := -m.val 1 0) (by simp [hc]) hb
      convert this using 2; field_simp; ring
    refine key b h1 ?_
    have := norm_sub_le_of_le_local (mul_le' (hm 1 1) h1) hd.le
    rw [← mul_one ‖_‖, ← hc, ← norm_mul]
    convert this using 2; ring
theorem coset_inj (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹) {i j : Option (Fin p)}
    (h : (al (Fv F v) p hp i)⁻¹ * al _ p hp j ∈ IntegralGLSubgroup v (Fin 2)) : i = j := by
  have h := (mem_integralGLSubgroup.1 h).1
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [Units.val_mul] at h
  rcases i with _ | b <;> rcases j with _ | c
  · rfl
  · have := h 1 1
    rw [heckeCosetRepresentative_none_inv, heckeCosetRepresentative_some] at this
    simp [Matrix.mul_apply, Fin.sum_univ_two, hv, -Valued.toNormedField.norm_le_one_iff] at this
    exact absurd this hp.one_lt.not_ge
  · have := h 0 0
    rw [heckeCosetRepresentative_some_inv, heckeCosetRepresentative_none] at this
    simp [Matrix.mul_apply, Fin.sum_univ_two, hv, -Valued.toNormedField.norm_le_one_iff] at this
    exact absurd this hp.one_lt.not_ge
  · have := h 0 1
    simp only [heckeCosetRepresentative_some_inv, heckeCosetRepresentative_some, Matrix.mul_apply, Fin.sum_univ_two] at this
    have e : ‖(p : Fv F v)⁻¹ * ((((b : ℕ) : ℤ) - ((c : ℕ) : ℤ) : ℤ) : Fv F v)‖ ≤ 1 := by
      convert this using 2; simp; ring
    by_contra hne
    have hd : ¬ (p : ℤ) ∣ ((b : ℕ) : ℤ) - ((c : ℕ) : ℤ) := fun hd => hne (by
      have := Int.eq_zero_of_abs_lt_dvd hd (by have := b.2; have := c.2; rw [abs_lt]; omega)
      congr 1; exact Fin.ext (by omega))
    rw [norm_mul, norm_cop hp hv hd, norm_inv, hv, inv_inv, mul_one] at e
    exact absurd e p1.not_ge
theorem integral_heckeCosetRepresentative (hp : p.Prime) (i : Option (Fin p)) : IsIntegralMatrix₃ v (al (Fv F v) p hp i).val := fun a b => by
  cases i <;> fin_cases a <;> fin_cases b <;> 
    simp [heckeCosetRepresentative_none, heckeCosetRepresentative_some, norm_nat_le, -Valued.toNormedField.norm_le_one_iff]
theorem coset_perm (h : IsRat F) (hp : p.Prime) (hv : ‖(p : Fv F v)‖ = (p : ℝ)⁻¹)
    {k : GL (Fin 2) (Fv F v)} (hk : k ∈ IntegralGLSubgroup v (Fin 2)) : ∃ σ : Equiv.Perm (Option (Fin p)), ∀ i,
    (al _ p hp (σ i))⁻¹ * (k * al _ p hp i) ∈ IntegralGLSubgroup v (Fin 2) := by
  have ex : ∀ i, ∃ j, (al _ p hp j)⁻¹ * (k * al _ p hp i) ∈ IntegralGLSubgroup v (Fin 2) := fun i => by
    refine coset_ex h hp hv _ ?_ ?_
    · rw [Units.val_mul]; exact (mem_integralGLSubgroup.1 hk).1.mul (integral_heckeCosetRepresentative hp i)
    · rw [Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup hk, det_heckeCosetRepresentative, hv, one_mul]
  choose σ hσ using ex
  have inj : Function.Injective σ := fun i j e => by
    have := mul_mem (inv_mem (hσ i)) (hσ j)
    rw [e] at this
    have e2 : ∀ a b c d : GL (Fin 2) (Fv F v), (a⁻¹ * (b * c))⁻¹ * (a⁻¹ * (b * d)) = c⁻¹ * d :=
      fun a b c d => by group
    rw [e2] at this
    exact coset_inj hp hv this
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 inj), hσ⟩
theorem stCoset : StCoset := fun _ _ _ h _ hp _ hv =>
  ⟨coset_ex h hp hv, fun _ hk => coset_perm h hp hv hk⟩
end MaassForm
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
theorem exists_avg {H X Y : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] (K : Subgroup H) [CompactSpace K]
    (A : Submodule ℂ (H → X)) (hA : IsRightInvariantSpace A) (T : (H → X) →ₗ[ℂ] Y) (f : H → X) (hf : f ∈ A)
    (hs : FSmooth f) (hT : ∀ k ∈ K, T (rt k f) = T f) :
    ∃ f0 ∈ A, T f0 = T f ∧ ∀ k ∈ K, rt k f0 = f0 := by
  let J := (stab f).subgroupOf K
  have : Finite (K ⧸ J) := Subgroup.quotient_finite_of_isOpen J
    ((iff_stab.1 hs).preimage continuous_subtype_val)
  have := Fintype.ofFinite (K ⧸ J)
  have n0 : (Fintype.card (K ⧸ J) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have e : ∀ x : K, rt ((QuotientGroup.mk x : K ⧸ J).out : H) f = rt (x : H) f := fun x => by
    obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J x
    rw [hj, Subgroup.coe_mul, rightTranslate_mul₂, show rt (j.1 : H) f = f from j.2]
  refine ⟨(Fintype.card (K ⧸ J) : ℂ)⁻¹ • ∑ c : K ⧸ J, rt (c.out : H) f,
    A.smul_mem _ (A.sum_mem fun c _ => hA _ _ hf), ?_, fun k hk => ?_⟩
  · rw [map_smul, map_sum, Finset.sum_congr rfl fun c _ => hT _ c.out.2, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Finset.card_univ, inv_mul_cancel₀ n0, one_smul]
  · rw [rightTranslate_smul, rightTranslate_sum]
    congr 1
    refine Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : K)) _ _ fun c => ?_
    rw [rightTranslate_rightTranslate, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, e]; rfl
variable {F : Type} [Field F] [NumberField F] {p : ℕ} {v : Pl F}
theorem ind_borel (𝔣 : Fam 2 v) (z : Fin 𝔣.β.r → ℂ) (hb : Function.Injective 𝔣.β.blk)
    (hδ : ∀ i g, (𝔣.δ i).π g = 1) (hz : ∀ i, (z i).re = 0) : ∃ s t : ℂ, s.re = 1 / 2 ∧ t.re = -1 / 2 ∧
    ∀ f ∈ 𝔣.InducedFamilySpace z, ∀ b : GL (Fin 2) (Fv F v), b.val 1 0 = 0 → ∀ g,
      f (b * g) = ((‖b.val 0 0‖ : ℂ) ^ s * (‖b.val 1 1‖ : ℂ) ^ t) • f g := by
  have lt : 𝔣.β.blk 0 < 𝔣.β.blk 1 := (𝔣.β.mono.strictMono_of_injective hb) (by decide)
  have r0 : 𝔣.β.rho (𝔣.β.blk 0) = 1 / 2 := by
    simp only [Blocks.rho, Finset.card_filter, Fin.sum_univ_two, lt, lt.not_gt, lt_irrefl]
    simp
  have r1 : 𝔣.β.rho (𝔣.β.blk 1) = -1 / 2 := by
    simp only [Blocks.rho, Finset.card_filter, Fin.sum_univ_two, lt, lt.not_gt, lt_irrefl]
    simp
  refine ⟨z (𝔣.β.blk 0) + 1 / 2, z (𝔣.β.blk 1) + -1 / 2, by simp [hz], by simp [hz], ?_⟩
  intro f hf b h10 g
  obtain ⟨l, hl⟩ := Blocks.exists_hasLeviComponent (β := 𝔣.β) (p := b) fun a c h => by
    fin_cases a <;> fin_cases c
    · exact absurd h (lt_irrefl _)
    · exact absurd h lt.not_gt
    · exact h10
    · exact absurd h (lt_irrefl _)
  have hd : ∀ a, (l (𝔣.β.blk a)).val.det = b.val a a := fun a => by
    have : Subsingleton (𝔣.β.B (𝔣.β.blk a)) := ⟨fun x y => Subtype.ext (hb (x.2.trans y.2.symm))⟩
    rw [det_eq_elem_of_subsingleton _ ⟨a, rfl⟩, ← hl.2]
  rw [(mem_span_Ind.1 hf).2 l b g hl]
  simp only [hδ]
  have bij : Function.Bijective 𝔣.β.blk := ⟨hb, 𝔣.β.surj⟩
  rw [← (Equiv.ofBijective _ bij).prod_comp, Fin.prod_univ_two]
  simp only [Equiv.ofBijective_apply, r0, r1]
  have e1 : PiTensorProduct.map (fun i => (1 : Module.End ℂ (𝔣.δ i).V)) = 1 := PiTensorProduct.map_one
  erw [hd 0, hd 1, e1]
  rfl
theorem stBound : StBound := by
  intro F _ _ h p hp v hv ρ 𝔣 z y c hb hδ hz ⟨T, hT, hE⟩ hy hK hc
  obtain ⟨s, t, hs, ht, hI⟩ := ind_borel 𝔣 z hb hδ hz
  obtain ⟨f, hf, rfl⟩ : y ∈ (𝔣.InducedFamilySpace z).map T := hT ▸ Submodule.mem_top
  have hR : IsRightInvariantSpace (𝔣.InducedFamilySpace z) := fun g φ hφ => mem_span_Ind.2 (Ind.rt (mem_span_Ind.1 hφ) g)
  obtain ⟨f, hf, e, hk⟩ := exists_avg (IntegralGLSubgroup v (Fin 2)) _ hR T f hf (mem_span_Ind.1 hf).1
    fun k hk => by rw [hE k f hf, hK k hk]
  rw [← e] at hy hc
  have hk' : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin 2), f (g * k) = f g := fun g k h => congrFun (hk k h) g
  set x : ℂ := (((p : ℝ)⁻¹ : ℝ) : ℂ) with hx
  have h1 : ∑ i, f (al _ p hp i) = (x ^ t + p * x ^ s) • f 1 := by
    rw [Fintype.sum_option, add_smul]
    congr 1
    · have := hI f hf (al _ p hp none) rfl 1
      rw [mul_one] at this
      rw [this, heckeCosetRepresentative_none]; simp [hv, hx]
    · have : ∀ b : Fin p, f (al _ p hp (some b)) = x ^ s • f 1 := fun b => by
        have := hI f hf (al _ p hp (some b)) rfl 1
        rw [mul_one] at this
        rw [this, heckeCosetRepresentative_some]; simp [hv, hx]
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have h2 : ∑ i, rt (al _ p hp i) f = (x ^ t + p * x ^ s) • f := by
    funext g
    obtain ⟨u, μ, k, hkK, hu, rfl⟩ := iwasawa_GL g
    have hb0 : (u * tμ 2 v μ).val 1 0 = 0 := by
      have := hu 1 0 (by decide)
      simp [Units.val_mul, tμ, dg, this]
    obtain ⟨σ, hσ⟩ := coset_perm h hp hv hkK
    have h3 : ∀ i, f (k * al _ p hp i) = f (al _ p hp (σ i)) := fun i => by
      rw [← hk' (al _ p hp (σ i)) _ (hσ i), mul_inv_cancel_left]
    have h4 : f k = f 1 := by simpa using hk' 1 k hkK
    simp only [Finset.sum_apply, rightTranslate_apply₂, Pi.smul_apply]
    simp only [mul_assoc (u * tμ 2 v μ), hI f hf _ hb0, h3, h4]
    rw [← Finset.smul_sum, Equiv.sum_comp σ fun i => f (al _ p hp i), h1, smul_comm]
  have h5 : c = x ^ t + p * x ^ s := by
    refine smul_left_injective ℂ hy ?_
    simp only
    rw [← hc, ← map_smul, ← h2, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hE _ f hf).symm
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have n1 : ‖x ^ t‖ = Real.sqrt p := by
    rw [hx, Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.2 p0), ht, Real.inv_rpow p0.le,
      ← Real.rpow_neg p0.le, Real.sqrt_eq_rpow]; norm_num
  have n2 : ‖p * x ^ s‖ = Real.sqrt p := by
    rw [norm_mul, hx, Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.2 p0), hs, Real.inv_rpow p0.le,
      ← Real.sqrt_eq_rpow, Complex.norm_natCast, ← div_eq_mul_inv, Real.div_sqrt]
  rw [h5, two_mul]
  exact (norm_add_le _ _).trans (by rw [n1, n2])
end MaassForm
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.HeckeIntegralRelation
section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
theorem lift_mul {l l' : GL (Fin 2) (Af F S0)} {y y' : AdelicGL2NormOne F S0} (h : IsNormOneLift l y) (h' : IsNormOneLift l' y') :
    IsNormOneLift (l * l') (y * y') := by
  obtain ⟨e, t, ht, a⟩ := h
  obtain ⟨e', t', ht', a'⟩ := h'
  refine ⟨by rw [← e, ← e']; rfl, t * t', mul_pos ht ht', ?_⟩
  rw [Subgroup.coe_mul, Prod.fst_mul, Units.val_mul, a, a', diagonal_mul_diagonal]
  congr 1; funext _; ext <;> simp
theorem lift_unique {l : GL (Fin 2) (Af F S0)} {y y' : AdelicGL2NormOne F S0} (h : IsNormOneLift l y) (h' : IsNormOneLift l y') :
    y = y' := Subtype.ext (Prod.ext ((lift_eq h).trans (lift_eq h').symm) (h.1.trans h'.1.symm))
theorem locallySmooth_of_fixed_by_open (B : URep (AdelicGL2NormOne F S0)) (x : B.E) (J : Subgroup (GL (Fin 2) (Af F S0)))
    (hJ : IsOpen (J : Set (GL (Fin 2) (Af F S0)))) (h : ∀ l ∈ J, ∀ y, IsNormOneLift l y → B.ρ y x = x) :
    IsSmoothVectorGL2 B x := by
  refine isOpen_iff_forall_mem_open.2 fun l hl => ⟨(fun g => l⁻¹ * g) ⁻¹' J, fun g hg y hy => ?_,
    hJ.preimage (by fun_prop), by simp⟩
  obtain ⟨y1, h1⟩ := exists_lift l
  obtain ⟨y2, h2⟩ := exists_lift (l⁻¹ * g)
  have := lift_mul h1 h2
  rw [mul_inv_cancel_left] at this
  rw [lift_unique hy this, map_mul]
  change B.ρ y1 (B.ρ y2 x) = x
  rw [h _ hg y2 h2, hl y1 h1]
theorem bound_gen (hF : IsRat F) (spec : GL2CuspidalSpectrumDiscrete F S0) (flath : FlathGL2 F S0) (sph : SphLang F)
    (RC : ∀ (ρ : CuspFin F S0 (Fin 2)) (v : Pf F S0) (c : LocComp ρ v) (𝔣 : Fam 2 v.1)
      (z : Fin 𝔣.β.r → ℂ), (Antitone fun i => (z i).re) → AutomorphicComparison.Quo (𝔣.InducedFamilySpace z) (AutomorphicComparison.localComponentRep c) →
      ∀ i, (z i).re = 0) {p : ℕ} (hp : p.Prime)
    (v : Pf F S0) (hv : ‖(p : Fv F v.1)‖ = (p : ℝ)⁻¹) {φ : AdelicGL2NormOne F S0 → ℂ} (hφ : IsBoundedCuspFormGL2 φ)
    (ne : φ ≠ 0) (J : Subgroup (GL (Fin 2) (Af F S0)))
    (hJ : IsOpen (J : Set (GL (Fin 2) (Af F S0))))
    (sm : ∀ l ∈ J, ∀ y, IsNormOneLift l y → rt y φ = φ) (hK : ∀ k ∈ IntegralGLSubgroup v.1 (Fin 2), localToFiniteAdelicGL₂ v k ∈ J) (c : ℂ)
    (hT : ∀ y : Option (Fin p) → AdelicGL2NormOne F S0, (∀ i, IsNormOneLift (localToFiniteAdelicGL₂ v (al _ p hp i)) (y i)) →
      ∑ i, rt (y i) φ = c • φ) : ‖c‖ ≤ 2 * Real.sqrt p := by
  obtain ⟨ρ, R, hx⟩ := spec φ hφ ne
  have fx : ∀ l ∈ J, ∀ y, IsNormOneLift l y → R.B.ρ y (R.pr φ) = R.pr φ := fun l hl y hy => by
    rw [← R.eqv φ y hφ, sm l hl y hy]
  have ls := locallySmooth_of_fixed_by_open R.B _ J hJ fx
  obtain ⟨q, hq, e1⟩ := R.fin _ hx ls
  obtain ⟨cc, hc⟩ := flath ρ v
  obtain ⟨q', hq', e2⟩ := hc _ hq
  have act : ∀ g y, IsNormOneLift (localToFiniteAdelicGL₂ v g) y → cc.π g (q' (q (R.pr φ))) = q' (q (R.pr (rt y φ))) :=
    fun g y hy => ((congrArg (fun x => q' (q x)) (R.eqv φ y hφ)).trans
      ((congrArg q' (e1 _ _ y ls hy)).trans (e2 g _ _ (finitePlaceEmbeddingGL_spec v g)))).symm
  have hk : ∀ k ∈ IntegralGLSubgroup v.1 (Fin 2), cc.π k (q' (q (R.pr φ))) = q' (q (R.pr φ)) := fun k hk => by
    obtain ⟨y, hy⟩ := exists_lift (localToFiniteAdelicGL₂ v k)
    rw [act k y hy, sm _ (hK k hk) y hy]
  obtain ⟨𝔣, z, hb, hδ, hz, hQ⟩ := sph v.1 (AutomorphicComparison.localComponentRep cc) ⟨cc.smooth, cc.irr⟩ ⟨_, hq', hk⟩
  refine stBound F hF p hp v.1 hv (AutomorphicComparison.localComponentRep cc) 𝔣 z _ c hb hδ (RC ρ v cc 𝔣 z hz hQ) hQ hq' hk ?_
  choose y hy using fun i => exists_lift (localToFiniteAdelicGL₂ v (al (Fv F v.1) p hp i))
  have := congrArg (fun f => q' (q (R.pr f))) (hT y hy)
  simp only [map_sum, map_smul] at this
  exact (Finset.sum_congr rfl fun i _ => act _ _ (hy i)).trans this
end
theorem bound_of_adelic (G : GL2RationalHypotheses) (RC : AutomorphicComparison.RamanujanBoundLowRank) {p : ℕ} (hp : p.Prime) {v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace RatAsTotallyRealField}
    (v : Pf RatAsTotallyRealField.K {v₀}) (hv : ‖(p : Fv RatAsTotallyRealField.K v.1)‖ = (p : ℝ)⁻¹) {φ : AdelicGL2NormOne RatAsTotallyRealField.K {v₀} → ℂ} (hφ : IsBoundedCuspFormGL2 φ)
    (ne : φ ≠ 0) (J : Subgroup (GL (Fin 2) (Af RatAsTotallyRealField.K {v₀})))
    (hJ : IsOpen (J : Set (GL (Fin 2) (Af RatAsTotallyRealField.K {v₀}))))
    (sm : ∀ l ∈ J, ∀ y, IsNormOneLift l y → rt y φ = φ) (hK : ∀ k ∈ IntegralGLSubgroup v.1 (Fin 2), localToFiniteAdelicGL₂ v k ∈ J) (c : ℂ)
    (hT : ∀ y : Option (Fin p) → AdelicGL2NormOne RatAsTotallyRealField.K {v₀}, (∀ i, IsNormOneLift (localToFiniteAdelicGL₂ v (al _ p hp i)) (y i)) →
      ∑ i, rt (y i) φ = c • φ) : ‖c‖ ≤ 2 * Real.sqrt p :=
  bound_gen stArith.1 (G.spec v₀) (G.flath v₀) G.sph
    (fun ρ v c 𝔣 z => RC RatAsTotallyRealField v₀ 2 ρ v c 𝔣 z (by norm_num)) hp v hv hφ ne J hJ sm hK c hT
end MaassForm
end
end
