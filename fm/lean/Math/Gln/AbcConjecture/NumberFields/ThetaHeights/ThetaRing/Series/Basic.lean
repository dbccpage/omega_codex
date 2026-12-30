module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def diagIndex (j : Fin g) : SiegelIndex g := ⟨(j, j), le_rfl⟩

def IsAdmissibleExponent (m : SiegelIndex g → ℤ) : Prop :=
  ∀ p : SiegelIndex g, 2 * |m p| ≤ m (diagIndex p.1.1) + m (diagIndex p.1.2)

def exponentTrace (m : SiegelIndex g → ℤ) : ℤ := ∑ j, m (diagIndex j)

def seriesTerm (M d : ℕ) (m : SiegelIndex g → ℤ) (x : BaseIndex g → ℂ) : ℂ :=
  x none ^ d * exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * x (some p) / (M : ℂ) ^ 2)

def levelField (M : ℕ) : Subfield ℂ := (IntermediateField.adjoin ℚ {levelRoot M}).toSubfield

def IsThetaSeries (L : Subfield ℂ) (M : ℕ) (F : BaseRing g) : Prop :=
  ∃ (I : Type) (d : I → ℕ) (m : I → SiegelIndex g → ℤ) (a : I → ℂ),
    (∀ i, a i ∈ L) ∧ (∀ i, IsAdmissibleExponent (m i)) ∧
    (∀ D B : ℕ, {i | d i ≤ D ∧ exponentTrace (m i) ≤ B}.Finite) ∧
    ∀ x : baseOpen g, HasSum (fun i => a i * seriesTerm M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * seriesTerm M (d i) (m i) x.1‖

theorem exponentTrace_nonneg {m : SiegelIndex g → ℤ} (h : IsAdmissibleExponent m) : 0 ≤ exponentTrace m := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h1 : 2 * |m (diagIndex j)| ≤ m (diagIndex j) + m (diagIndex j) := h (diagIndex j)
  have h2 := abs_nonneg (m (diagIndex j))
  linarith

theorem IsAdmissibleExponent.add {m m' : SiegelIndex g → ℤ} (h : IsAdmissibleExponent m)
    (h' : IsAdmissibleExponent m') : IsAdmissibleExponent (m + m') := by
  intro p
  have h1 := h p
  have h2 := h' p
  have h3 := abs_add_le (m p) (m' p)
  simp only [Pi.add_apply]
  linarith

theorem IsThetaSeries.mono {L L' : Subfield ℂ} {M : ℕ} {F : BaseRing g} (h : L ≤ L') (hF : IsThetaSeries L M F) :
    IsThetaSeries L' M F := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  exact ⟨I, d, m, a, fun i => h (ha i), hm, hfin, hs⟩

private theorem isAdmissibleExponent_zero : IsAdmissibleExponent (0 : SiegelIndex g → ℤ) := by
  intro p
  simp

private theorem seriesTerm_zero (M d : ℕ) (x : BaseIndex g → ℂ) :
    seriesTerm M d (0 : SiegelIndex g → ℤ) x = x none ^ d := by
  simp [seriesTerm]

theorem isThetaSeries_algebraMap {L : Subfield ℂ} (M : ℕ) {a : ℂ} (ha : a ∈ L) :
    IsThetaSeries L M (algebraMap ℂ (BaseRing g) a) := by
  refine ⟨Unit, fun _ => 0, fun _ => 0, fun _ => a, fun _ => ha, fun _ => isAdmissibleExponent_zero,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have hv : (algebraMap ℂ (BaseRing g) a).1 x = a := rfl
  rw [hv]
  convert hasSum_fintype (fun _ : Unit => a * seriesTerm M 0 (0 : SiegelIndex g → ℤ) x.1) using 1
  simp [seriesTerm_zero]

theorem isThetaSeries_baseScale (L : Subfield ℂ) (M : ℕ) : IsThetaSeries L M (baseScale g) := by
  refine ⟨Unit, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => L.one_mem, fun _ => isAdmissibleExponent_zero,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have hv : (baseScale g).1 x = x.1 none := rfl
  rw [hv]
  convert hasSum_fintype (fun _ : Unit => 1 * seriesTerm M 1 (0 : SiegelIndex g → ℤ) x.1) using 1
  simp [seriesTerm_zero]

theorem IsThetaSeries.add {L : Subfield ℂ} {M : ℕ} {F G : BaseRing g} (hF : IsThetaSeries L M F)
    (hG : IsThetaSeries L M G) : IsThetaSeries L M (F + G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  obtain ⟨J, d', m', a', ha', hm', hfin', hs'⟩ := hG
  refine ⟨I ⊕ J, Sum.elim d d', Sum.elim m m', Sum.elim a a', ?_, ?_, ?_, fun x => ?_⟩
  · rintro (i | j)
    exacts [ha i, ha' j]
  · rintro (i | j)
    exacts [hm i, hm' j]
  · intro D B
    refine (((hfin D B).image Sum.inl).union ((hfin' D B).image Sum.inr)).subset ?_
    rintro (i | j) hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hi, rfl⟩
  · have hv : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [hv]
    exact ⟨HasSum.sum (hs x).1 (hs' x).1, Summable.sum _ (hs x).2 (hs' x).2⟩

theorem IsThetaSeries.smul {L : Subfield ℂ} {M : ℕ} {F : BaseRing g} (hF : IsThetaSeries L M F) {a : ℂ}
    (ha : a ∈ L) : IsThetaSeries L M (a • F) := by
  obtain ⟨I, d, m, b, hb, hm, hfin, hs⟩ := hF
  refine ⟨I, d, m, fun i => a * b i, fun i => L.mul_mem ha (hb i), hm, hfin, fun x => ?_⟩
  have hv : (a • F).1 x = a * F.1 x := rfl
  rw [hv]
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using (hs x).1.mul_left a
  · simpa only [mul_assoc, norm_mul] using (hs x).2.mul_left ‖a‖

private theorem seriesTerm_add_period {M : ℕ} (hM : M ≠ 0) (d : ℕ) (m : SiegelIndex g → ℤ)
    (x : BaseIndex g → ℂ) (p : SiegelIndex g) :
    seriesTerm M d m (x + ((M : ℂ) ^ 2) • Pi.single (some p) 1) = seriesTerm M d m x := by
  set y : BaseIndex g → ℂ := x + ((M : ℂ) ^ 2) • Pi.single (some p) 1 with hy
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hM)
  have hterm : ∀ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + if p = q then (m p : ℂ) else 0 := by
    intro q
    by_cases hq : p = q
    · subst hq
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true]
      field_simp
    · have hq' : (some q : BaseIndex g) ≠ some p := fun e => hq (Option.some.inj e).symm
      simp [hy, hq, hq']
  have hsum : ∑ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      ∑ q, (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + (m p : ℂ) := by
    rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have hnone : y none = x none := by
    simp [hy]
  have hexp : exp (2 * Real.pi * I * (m p : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (m p : ℂ) = (m p : ℂ) * (2 * Real.pi * I) by ring]
    exact exp_int_mul_two_pi_mul_I (m p)
  unfold seriesTerm
  rw [hnone, hsum, mul_add, exp_add, hexp, mul_one]

theorem IsThetaSeries.periodic {L : Subfield ℂ} {M : ℕ} {F : BaseRing g} (hF : IsThetaSeries L M F)
    (x : baseOpen g) (p : SiegelIndex g) (hx : x.1 + ((M : ℂ) ^ 2) • Pi.single (some p) 1 ∈ baseOpen g) :
    F.1 ⟨_, hx⟩ = F.1 x := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hxx : (⟨_, hx⟩ : baseOpen g) = x := Subtype.ext (by simp)
    rw [hxx]
  obtain ⟨I, d, m, a, -, -, -, hs⟩ := hF
  have h1 := (hs ⟨_, hx⟩).1
  have h2 := (hs x).1
  simp only [seriesTerm_add_period hM] at h1
  exact h1.unique h2

end AbcNumberFields.ThetaHeights
