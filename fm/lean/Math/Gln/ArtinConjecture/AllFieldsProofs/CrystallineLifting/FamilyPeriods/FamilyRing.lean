import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.CoboundaryLattice
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.CrystallinePath
namespace ArtinAllFieldsProofs.TwistedFamilyCongruence
variable {p : ℕ} [Fact p.Prime]

section
variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem krull (J : Ideal R) (x : R) (h : ∀ k, x ∈ J ⊔ maximalIdeal R ^ k) : x ∈ J := by
  have hH : IsHausdorff (maximalIdeal R) (R ⧸ J) := inferInstance
  refine Ideal.Quotient.eq_zero_iff_mem.1 (hH.haus' _ fun k => ?_)
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h k)
  rw [SModEq.sub_mem, sub_zero, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add,
    show Ideal.Quotient.mk J b = b • (1 : R ⧸ J) by rw [Algebra.smul_def, mul_one]; rfl]
  exact Submodule.smul_mem_smul hb trivial

omit [IsLocalRing R] [IsNoetherianRing R] in
theorem smod_iff (J : Ideal R) (n : ℕ) (a b : R) : a ≡ b [SMOD (J ^ n • (⊤ : Submodule R R))] ↔ a - b ∈ J ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem complete_span [IsAdicComplete (maximalIdeal R) R] (c : R) (hc : c ∈ maximalIdeal R) :
    IsAdicComplete (Ideal.span {c}) R := by
  have hne : Ideal.span {c} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
    (Ideal.span_le.2 (by simpa using hc))
  refine { toIsHausdorff := IsHausdorff.of_isLocalRing _ _ hne, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  have hd : ∀ n, ∃ a, f (n + 1) = f n + c ^ n * a := fun n => by
    have h := (smod_iff _ _ _ _).1 (hf (Nat.le_succ n)).symm
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨a, by rw [← ha]; ring⟩
  choose a ha using hd
  let s : ℕ → ℕ → R := fun n m => ∑ i ∈ Finset.range m, c ^ i * a (n + i)
  have hs : ∀ n {m k}, m ≤ k → s n m ≡ s n k [SMOD (maximalIdeal R ^ m • (⊤ : Submodule R R))] := by
    intro n m k hmk
    rw [smod_iff, ← neg_sub, Ideal.neg_mem_iff]
    simp only [s]
    rw [← Finset.sum_range_add_sum_Ico _ hmk, add_sub_cancel_left]
    exact Ideal.sum_mem _ fun i hi =>
      Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (Finset.mem_Ico.1 hi).1 (Ideal.pow_mem_pow hc i))
  choose L hL using fun n => IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal R) R) (hs n)
  have hrec : ∀ n, L n = a n + c * L (n + 1) := fun n => by
    rw [← sub_eq_zero]
    refine IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal R) R) _ fun k => ?_
    rw [smod_iff, sub_zero]
    have h1 := Ideal.pow_le_pow_right (Nat.le_succ k) ((smod_iff _ _ _ _).1 (hL n (k + 1)))
    have h2 := Ideal.mul_mem_left _ c ((smod_iff _ _ _ _).1 (hL (n + 1) k))
    have h3 : s n (k + 1) = a n + c * s (n + 1) k := by
      simp only [s, Finset.sum_range_succ', Finset.mul_sum, pow_succ', mul_assoc, add_comm (∑ i ∈ _, _), pow_zero,
        one_mul, add_zero]
      exact congrArg (a n + ·) (Finset.sum_congr rfl fun i _ => by rw [add_right_comm n 1 i, add_assoc n i 1])
    have : L n - (a n + c * L (n + 1)) = (c * (s (n + 1) k - L (n + 1))) - (s n (k + 1) - L n) := by
      rw [h3]; ring
    rw [this]
    exact sub_mem h2 h1
  refine ⟨f 0 + L 0, fun n => ?_⟩
  have hn : f 0 + L 0 = f n + c ^ n * L n := by
    induction n with
    | zero => simp
    | succ n ih => rw [ih, hrec n, ha n, pow_succ]; ring
  rw [smod_iff, hn, sub_add_cancel_left, Ideal.neg_mem_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _
end

section
variable {E : PField p} (B : Dom E)

def integersOfPadicInt : ℤ_[p] →+* IntegerSubring₂ E :=
  ((algebraMap ℚ_[p] (PadicAlgCl p)).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict _ fun a =>
    ⟨IntermediateField.algebraMap_mem E _, by
      simp only [RingHom.comp_apply]; rw [PadicAlgCl.norm_extends]; exact a.2⟩

@[reducible] def familyRingPadicIntAlgebra : Algebra ℤ_[p] B.R := ((algebraMap (IntegerSubring₂ E) B.R).comp integersOfPadicInt).toAlgebra

attribute [local instance] familyRingPadicIntAlgebra

def oB : PadicHodge.OE E →ₐ[ℤ_[p]] B.R where
  toFun a := algebraMap (IntegerSubring₂ E) B.R ⟨a.1, a.2⟩
  map_one' := map_one (algebraMap (IntegerSubring₂ E) B.R)
  map_mul' a b := map_mul (algebraMap (IntegerSubring₂ E) B.R) ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
  map_zero' := map_zero (algebraMap (IntegerSubring₂ E) B.R)
  map_add' a b := map_add (algebraMap (IntegerSubring₂ E) B.R) ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
  commutes' _ := rfl

theorem norm_p : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem natCast_prime_mem_maximalIdeal_familyRing : (p : B.R) ∈ maximalIdeal B.R := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← map_natCast (algebraMap (IntegerSubring₂ E) B.R)]
  intro h
  obtain ⟨u, hu⟩ := (isUnit_map_iff (algebraMap (IntegerSubring₂ E) B.R) (p : IntegerSubring₂ E)).1 h
  have h1 : ((u : IntegerSubring₂ E) : PadicAlgCl p) * ((u⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]; rfl
  have h2 : ((u : IntegerSubring₂ E) : PadicAlgCl p) = (p : PadicAlgCl p) := by rw [hu]; simp
  have h3 := congrArg norm h1
  rw [norm_mul, h2, norm_one] at h3
  have h4 : ‖(((u⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) : PadicAlgCl p)‖ ≤ 1 := ((u⁻¹ : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E).2.2
  nlinarith [norm_p (p := p), norm_nonneg (p : PadicAlgCl p)]

theorem coef : PadicHodge.Coef p B.R :=
  ⟨fun a h => (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero),
    complete_span _ (natCast_prime_mem_maximalIdeal_familyRing B)⟩

theorem pow_dvd {ϖ : IntegerSubring₂ E} (h : IsUniformiserCubeDvd ϖ) (k : ℕ) : ∃ m, (p : IntegerSubring₂ E) ^ k ∣ ϖ ^ m := by
  have hp : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp0 : (0 : ℝ) < ‖(p : PadicAlgCl p)‖ ^ k := pow_pos (norm_pos_iff.2 hp) k
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hp0 h.1
  refine ⟨m, ⟨⟨(ϖ : PadicAlgCl p) ^ m / (p : PadicAlgCl p) ^ k,
    div_mem (pow_mem ϖ.2.1 m) (pow_mem (natCast_mem E p) k), ?_⟩, Subtype.ext ?_⟩⟩
  · rw [norm_div, norm_pow, norm_pow, div_le_one hp0]
    exact hm.le
  · simp [mul_div_cancel₀ _ (pow_ne_zero k hp)]

theorem rp {ϖ : IntegerSubring₂ E} (hϖ : IsUniformiserCubeDvd ϖ) {ι : Type} [Fintype ι] [DecidableEq ι] {H : Subgroup (PadicHodge.Γ p)}
    (hH : IsOpen (H : Set (PadicHodge.Γ p))) (V : PadicHodge.Γ p → Matrix ι ι B.R) (h1 : V 1 = 1)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, V (a * b) = V a * V b)
    (hct : ∀ K : ℕ, ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ ∀ h ∈ H, h ∈ U → ∀ a b,
      (V h - 1) a b ∈ maximalIdeal B.R ^ K)
    (hV : ∀ h ∈ H, ∀ a b, algebraMap (IntegerSubring₂ E) B.R ϖ ∣ (V h - 1) a b) : PeriodModule.Rp H V := by
  have hwp : algebraMap (IntegerSubring₂ E) B.R ϖ ∣ (p : B.R) := by
    rw [← map_natCast (algebraMap (IntegerSubring₂ E) B.R)]
    exact map_dvd _ ((dvd_pow_self ϖ three_ne_zero).trans hϖ.2.2)
  have hind : ∀ n, ∃ W : Subgroup (PadicHodge.Γ p), IsOpen (W : Set (PadicHodge.Γ p)) ∧
      ∀ g ∈ H, g ∈ W → ∀ a b, algebraMap (IntegerSubring₂ E) B.R ϖ ^ (1 + n) ∣ (V g - 1) a b := by
    intro n
    induction n with
    | zero => exact ⟨⊤, by simp, fun g hg _ a b => by simpa using hV g hg a b⟩
    | succ n ih =>
      obtain ⟨W, hW, hWV⟩ := ih
      exact PeriodModule.HomFiltrationStep.step H W V _ (1 + n) (by omega) hwp hmul hct hW
        (PeriodModule.ContinuousHomFiniteness.finite_continuousHomZMod (PhiModuleTheory.X.tateS p) (PhiModuleTheory.X.untAll p) (by rw [Subgroup.coe_inf]; exact hH.inter hW)) hWV
  refine ⟨hH, h1, hmul, fun k => ?_⟩
  obtain ⟨m, hm⟩ := pow_dvd hϖ k
  obtain ⟨W, hW, hWV⟩ := hind m
  refine ⟨W, hW, fun g hgW hgH a b => ?_⟩
  have h3 : (p : B.R) ^ k ∣ algebraMap (IntegerSubring₂ E) B.R ϖ ^ m := by simpa using map_dvd (algebraMap (IntegerSubring₂ E) B.R) hm
  exact h3.trans ((pow_dvd_pow _ (Nat.le_add_left m 1)).trans (hWV g hgH hgW a b))
end
end ArtinAllFieldsProofs.TwistedFamilyCongruence
