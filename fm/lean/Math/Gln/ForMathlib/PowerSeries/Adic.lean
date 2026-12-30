import Gln.ForMathlib.PowerSeries.Basic
import Gln.ForMathlib.Compatibility.MemLp
later_mathlib

open IsLocalRing

namespace MvPowerSeries

variable {σ A : Type*} [CommRing A] {n : ℕ}

variable (σ A) in
noncomputable abbrev idealOfVars : Ideal (MvPowerSeries σ A) := .span (.range X)

theorem exists_eq_C_add_sum_mul_X [Fintype σ] (f : MvPowerSeries σ A) :
    ∃ g : σ → MvPowerSeries σ A, f = C (constantCoeff f) + ∑ s, g s * X s ∧
      ∀ s β, coeff β (g s) = coeff (β + .single s 1) f ∨ coeff β (g s) = 0 := by
  classical
  choose v hv using fun (α : σ →₀ ℕ) (ne : α ≠ 0) ↦ Finsupp.ne_iff.1 ne
  obtain ⟨part, coeff_part⟩ : ∃ part : σ → MvPowerSeries σ A,
    ∀ s α, coeff α (part s) = if ∃ ne, v α ne = s then coeff α f else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have divisible (s) : ∃ g, part s = g * X s :=
    exists_eq_mul_left_of_dvd <| X_dvd_iff.2 fun α zero ↦ by grind [Finsupp.coe_zero]
  choose g hg using divisible
  refine ⟨g, ext fun α ↦ ?_, fun s β ↦ ?_⟩
  · obtain rfl | ne := eq_or_ne α 0
    · simp
    · simp [← hg, coeff_part, coeff_C, ne]
  · have shift : coeff β (g s) = coeff (β + .single s 1) (part s) := by
      rw [hg, X, coeff_add_mul_monomial, mul_one]
    rw [shift, coeff_part]
    split_ifs <;> simp

theorem mem_comap_constantCoeff_pow_iff [Finite σ] {P : Ideal A} {f : MvPowerSeries σ A} :
    f ∈ P.comap constantCoeff ^ n ↔ ∀ α : σ →₀ ℕ, coeff α f ∈ P ^ (n - α.degree) := by
  cases nonempty_fintype σ
  set Q := P.comap (constantCoeff (σ := σ))
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
  refine ⟨fun mem α ↦ ?_, fun small ↦ ?_⟩
  ·
    refine Submodule.mul_induction_on mem (fun g hg h hh ↦ ?_) fun _ _ ↦ by simpa using add_mem
    classical
    rw [coeff_mul]
    refine sum_mem fun (β, γ) sum_eq ↦ ?_
    obtain rfl : β + γ = α := by simpa using sum_eq
    have last : coeff γ h ∈ P ^ (1 - γ.degree) := by
      obtain zero | pos := γ.degree.eq_zero_or_pos
      · simpa [Q, γ.degree_eq_zero_iff.1 zero] using hh
      · simp [Nat.sub_eq_zero_of_le pos]
    have product : coeff β g * coeff γ h ∈ P ^ (n - β.degree + (1 - γ.degree)) :=
      pow_add P .. ▸ Ideal.mul_mem_mul (ih.1 hg β) last
    exact Ideal.pow_le_pow_right (by grind) product
  ·
    obtain ⟨g, eq, shift⟩ := f.exists_eq_C_add_sum_mul_X
    have constant : C (constantCoeff f) ∈ Q ^ (n + 1) :=
      Q.le_comap_pow C _ (by simpa [Q, Ideal.comap_comap] using small 0)
    have quotient (s) : g s ∈ Q ^ n := ih.2 fun β ↦ by
      obtain same | zero := shift s β
      · simpa [same] using small (β + .single s 1)
      · simp [zero]
    rw [eq]
    exact add_mem constant (sum_mem fun s _ ↦ Ideal.mul_mem_mul (quotient s) (by simp [Q]))

theorem ker_constantCoeff [Finite σ] :
    RingHom.ker (constantCoeff (σ := σ) (R := A)) = idealOfVars σ A := by
  cases nonempty_fintype σ
  refine le_antisymm (fun f (zero : constantCoeff f = 0) ↦ ?_)
    (by simp [Ideal.span_le, Set.range_subset_iff])
  obtain ⟨g, eq, -⟩ := f.exists_eq_C_add_sum_mul_X
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨g, by simpa [zero] using eq.symm⟩

theorem mem_idealOfVars_iff [Finite σ] {f : MvPowerSeries σ A} :
    f ∈ idealOfVars σ A ↔ constantCoeff f = 0 := by
  rw [← ker_constantCoeff, RingHom.mem_ker]

theorem mem_idealOfVars_pow_iff [Finite σ] {f : MvPowerSeries σ A} :
    f ∈ idealOfVars σ A ^ n ↔ ∀ α : σ →₀ ℕ, α.degree < n → coeff α f = 0 := by
  rw [← ker_constantCoeff, RingHom.ker, mem_comap_constantCoeff_pow_iff]
  refine forall_congr' fun α ↦ ?_
  obtain lt | ge := lt_or_ge α.degree n
  · simp [lt, Ideal.bot_pow (Nat.sub_ne_zero_of_lt lt)]
  · simp [ge]

theorem mem_idealOfVars_pow_iff_le_order [Finite σ] {f : MvPowerSeries σ A} :
    f ∈ idealOfVars σ A ^ n ↔ n ≤ f.order :=
  mem_idealOfVars_pow_iff.trans
    ⟨nat_le_order, fun le _ lt ↦ coeff_of_lt_order ((Nat.cast_lt.2 lt).trans_le le)⟩

instance isAdicComplete_ker_constantCoeff [Finite σ] :
    IsAdicComplete (RingHom.ker (constantCoeff (σ := σ) (R := A))) (MvPowerSeries σ A) := by
  rw [ker_constantCoeff]
  infer_instance

theorem sub_truncTotal_mem_idealOfVars_pow [Finite σ] (f : MvPowerSeries σ A) (n : ℕ) :
    f - truncTotal n f ∈ idealOfVars σ A ^ n :=
  mem_idealOfVars_pow_iff.2 fun α lt ↦ by simp [coeff_truncTotal _ lt]

theorem addMonoidHom_eq_zero_of_map_C_of_map_mul_X [Finite σ] {B : Type*} [CommRing B] {I : Ideal B}
    [IsHausdorff I B]
    (E : MvPowerSeries σ A →+ B) {b : σ → B} (mem : ∀ s, b s ∈ I) (map_C : ∀ c, E (C c) = 0)
    (map_mul_X : ∀ g s, E (g * X s) = E g * b s) (f : MvPowerSeries σ A) : E f = 0 := by
  cases nonempty_fintype σ
  refine IsHausdorff.haus' (I := I) _ fun n ↦ ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    obtain ⟨g, eq, -⟩ := f.exists_eq_C_add_sum_mul_X
    have expand : E f = ∑ s, E (g s) * b s := by simpa [map_C, map_mul_X] using congr(E $eq)
    rw [expand, pow_succ]
    exact sum_mem fun s _ ↦ Ideal.mul_mem_mul (ih (g s)) (mem s)

theorem ringHom_ext_of_isHausdorff [Finite σ] {B : Type*} [CommRing B] {I : Ideal B}
    [IsHausdorff I B] {f g : MvPowerSeries σ A →+* B} (map_C : f.comp C = g.comp C)
    (map_X : ∀ i, f (X i) = g (X i)) (mem : ∀ i, f (X i) ∈ I) : f = g :=
  RingHom.ext fun x ↦ sub_eq_zero.1 <|
    addMonoidHom_eq_zero_of_map_C_of_map_mul_X (f.toAddMonoidHom - g.toAddMonoidHom) mem
      (fun c ↦ sub_eq_zero.2 congr($map_C c)) (by simp [map_X, sub_mul]) x

theorem derivation_map_eq_sum_pderiv [Fintype σ] {K B : Type*} [CommRing K] [CommRing B]
    [Algebra K B] {I : Ideal B} [IsHausdorff I B] (ψ : MvPowerSeries σ A →+* B)
    (mem : ∀ s, ψ (X s) ∈ I) (d : Derivation K B B) (hd : ∀ c, d (ψ (C c)) = 0)
    (f : MvPowerSeries σ A) : d (ψ f) = ∑ s, d (ψ (X s)) * ψ (CompatibilityTheory.MvPowerSeries.pderiv _ s f) := by
  classical
  let E : MvPowerSeries σ A →+ B :=
    .mk' (fun f ↦ d (ψ f) - ∑ s, d (ψ (X s)) * ψ (CompatibilityTheory.MvPowerSeries.pderiv _ s f)) fun f g ↦ by
      simp [mul_add, Finset.sum_add_distrib, add_sub_add_comm]
  refine sub_eq_zero.1
    (addMonoidHom_eq_zero_of_map_C_of_map_mul_X E mem (fun c ↦ by simp [E, hd]) (fun g s ↦ ?_) f)
  simp [E, pderiv_X, Pi.single_apply, apply_ite ψ, mul_add, Finset.sum_add_distrib,
    mul_left_comm (d _), ← Finset.mul_sum]
  ring

theorem mem_idealOfVars_pow_succ_iff_pderiv_mem [Finite σ] [IsAddTorsionFree A]
    {f : MvPowerSeries σ A} :
    f ∈ idealOfVars σ A ^ (n + 1) ↔
      constantCoeff f = 0 ∧ ∀ i, CompatibilityTheory.MvPowerSeries.pderiv _ i f ∈ idealOfVars σ A ^ n := by
  simp only [mem_idealOfVars_pow_iff]
  refine ⟨fun vanishes ↦ ⟨vanishes 0 (by simp), fun i β lt ↦ ?_⟩, fun ⟨zero, vanishes⟩ α lt ↦ ?_⟩
  · rw [coeff_pderiv, vanishes _ (by simpa using lt), zero_mul]
  obtain rfl | ne := eq_or_ne α 0
  · exact zero
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 ne
  obtain ⟨β, rfl⟩ : ∃ β, α = β + Finsupp.single i 1 :=
    le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
  have multiple : (β i + 1) • coeff (β + Finsupp.single i 1) f = 0 := by
    simpa [coeff_pderiv, mul_comm] using vanishes i β (by simpa using lt)
  exact (nsmul_eq_zero_iff_right (β i).succ_ne_zero).1 multiple

theorem eq_zero_of_pderiv_mem_span [Finite σ] [IsAddTorsionFree A] {ι : Type*}
    {F : ι → MvPowerSeries σ A} (initial : ∀ j, constantCoeff (F j) = 0)
    (stable : ∀ i j, CompatibilityTheory.MvPowerSeries.pderiv _ i (F j) ∈ Ideal.span (Set.range F)) (j : ι) : F j = 0 := by
  have order (m : ℕ) : Ideal.span (Set.range F) ≤ idealOfVars σ A ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      exact Ideal.span_le.2 <| Set.range_subset_iff.2 fun j ↦
        mem_idealOfVars_pow_succ_iff_pderiv_mem.2 ⟨initial j, fun i ↦ ih (stable i j)⟩
  ext α
  exact mem_idealOfVars_pow_iff.1 (order _ Ideal.mem_span_range_self) α α.degree.lt_add_one

instance isAdicComplete_comap_constantCoeff [Finite σ] (P : Ideal A) [IsAdicComplete P A] :
    IsAdicComplete (P.comap (constantCoeff (σ := σ))) (MvPowerSeries σ A) where
  haus' f small := by
    simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top, mem_comap_constantCoeff_pow_iff] at small
    ext α
    exact IsHausdorff.haus' (I := P) _ fun n ↦ by simpa [SModEq.zero] using small (n + α.degree) α
  prec' f cauchy := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_comap_constantCoeff_pow_iff]
      at cauchy ⊢
    have limit (α : σ →₀ ℕ) : ∃ c : A, ∀ n : ℕ, coeff α (f (n + α.degree)) - c ∈ P ^ n := by
      simpa [SModEq.sub_mem] using IsPrecomplete.prec' (I := P) (fun n ↦ coeff α (f (n + α.degree)))
        fun le ↦ by simpa [SModEq.sub_mem] using cauchy (Nat.add_le_add_right le α.degree) α
    obtain ⟨c : MvPowerSeries σ A, hc⟩ := Classical.skolem.1 limit
    refine ⟨c, fun n α ↦ ?_⟩
    obtain le | ge := le_total n α.degree
    · simp [le]
    · simpa [ge] using! hc α (n - α.degree)

instance isLocalHom_constantCoeff : IsLocalHom (constantCoeff (σ := σ) (R := A)) :=
  ⟨fun _ ↦ isUnit_iff_constantCoeff.2⟩

instance isAdicComplete_maximalIdeal [Finite σ] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (MvPowerSeries σ A)) (MvPowerSeries σ A) := by
  rw [← maximalIdeal_comap constantCoeff]
  infer_instance

end MvPowerSeries
