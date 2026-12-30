import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.PeriodRingAxioms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.StepStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CommutatorCochain

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

section rel

variable {CC : Type*} [Field CC] {A : Type*} [CommRing A]

def XiDifferenceRel (θ : A →+* CC) (ξ b : A) (α : A →+* A) (x : A) (Λ : CC) : Prop :=
  ∃ B, α x - x = ξ * B ∧ θ B = θ b * Λ

variable (θ : A →+* CC) (ξ b : A) (α : A →+* A)

theorem xiDifferenceRel_add {x y : A} {Λ M : CC} (hx : XiDifferenceRel θ ξ b α x Λ)
    (hy : XiDifferenceRel θ ξ b α y M) : XiDifferenceRel θ ξ b α (x + y) (Λ + M) := by
  obtain ⟨B, hB, hB'⟩ := hx
  obtain ⟨B', hC, hC'⟩ := hy
  refine ⟨B + B', ?_, ?_⟩
  · rw [map_add]; linear_combination hB + hC
  · rw [map_add, hB', hC']; ring

theorem xiDifferenceRel_mul (hξ : ξ * ξ = 0) {x y : A} {Λ M : CC} (hx : XiDifferenceRel θ ξ b α x Λ)
    (hy : XiDifferenceRel θ ξ b α y M) :
    XiDifferenceRel θ ξ b α (x * y) (Λ * θ y + θ x * M) := by
  obtain ⟨B, hB, hB'⟩ := hx
  obtain ⟨B', hC, hC'⟩ := hy
  refine ⟨B * y + x * B', ?_, ?_⟩
  · have e1 : α x = x + ξ * B := by linear_combination hB
    have e2 : α y = y + ξ * B' := by linear_combination hC
    rw [map_mul, e1, e2]
    linear_combination B * B' * hξ
  · rw [map_add, map_mul, map_mul, hB', hC']; ring

theorem xiDifferenceRel_sum (hξ : ξ * ξ = 0) {ι : Type*} (s : Finset ι) (x : ι → A) (Λ : ι → CC)
    (h : ∀ i ∈ s, XiDifferenceRel θ ξ b α (x i) (Λ i)) :
    XiDifferenceRel θ ξ b α (∑ i ∈ s, x i) (∑ i ∈ s, Λ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact xiDifferenceRel_add θ ξ b α (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def XiLogDifferenceRel (x : A) (L : CC) : Prop := XiDifferenceRel θ ξ b α x (L * θ x)

theorem xiLogDifferenceRel_mul (hξ : ξ * ξ = 0) {x y : A} {L M : CC} (hx : XiLogDifferenceRel θ ξ b α x L)
    (hy : XiLogDifferenceRel θ ξ b α y M) : XiLogDifferenceRel θ ξ b α (x * y) (L + M) := by
  have h := xiDifferenceRel_mul θ ξ b α hξ hx hy
  unfold XiLogDifferenceRel
  rw [map_mul]
  convert h using 1
  ring

theorem xiLogDifferenceRel_one : XiLogDifferenceRel θ ξ b α 1 0 := ⟨0, by simp, by simp⟩

theorem xiLogDifferenceRel_pow (hξ : ξ * ξ = 0) {x : A} {L : CC} (hx : XiLogDifferenceRel θ ξ b α x L) (n : ℕ) :
    XiLogDifferenceRel θ ξ b α (x ^ n) (n * L) := by
  induction n with
  | zero => simpa using xiLogDifferenceRel_one θ ξ b α
  | succ n ih =>
    rw [pow_succ]
    have := xiLogDifferenceRel_mul θ ξ b α hξ ih hx
    convert this using 1
    push_cast; ring

theorem xiLogDifferenceRel_prod (hξ : ξ * ξ = 0) {ι : Type*} (s : Finset ι) (x : ι → A) (L : ι → CC)
    (h : ∀ i ∈ s, XiLogDifferenceRel θ ξ b α (x i) (L i)) :
    XiLogDifferenceRel θ ξ b α (∏ i ∈ s, x i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using xiLogDifferenceRel_one θ ξ b α
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact xiLogDifferenceRel_mul θ ξ b α hξ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end rel


section step1

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem exists_isCompatiblePowRoots_mem_constants (S : gaussFieldSetting p CC) (c : CC) (hc : c ∈ S.C') :
    ∃ rc : ℕ → CC, isCompatiblePowRoots p c rc ∧ ∀ n, rc n ∈ S.C' := by
  have := S.C'_algClosed
  have step : ∀ a : S.C', ∃ b : S.C', b ^ p = a := fun a =>
    IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos
  choose g hg using step
  let rc' : ℕ → S.C' := fun n => Nat.rec ⟨c, hc⟩ (fun _ a => g a) n
  refine ⟨fun n => (rc' n).1, ⟨rfl, fun n => ?_⟩, fun n => (rc' n).2⟩
  show (g (rc' n)).1 ^ p = (rc' n).1
  have := congrArg Subtype.val (hg (rc' n))
  simpa using this

theorem isKummerMap_zero_of_mem_constants (S : gaussFieldSetting p CC) (ε rc : ℕ → CC) (hrc : ∀ n, rc n ∈ S.C') :
    isKummerMap S.FF ε rc (fun _ => (0 : ℤ_[p])) := by
  intro σ n
  rw [map_zero, ZMod.val_zero, pow_zero, one_mul]
  exact isometricAutFixing_fix σ (constants_mem_FF S _ (hrc n))

theorem norm_gaussVariable_eq_one (S : gaussFieldSetting p CC) (i : Fin S.g) : ‖S.y i‖ = 1 := by
  have h := S.gauss (MvPolynomial.X i)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]
  unfold mvPolynomialGaussNorm
  rw [MvPolynomial.support_X, Finset.sup_singleton, MvPolynomial.coeff_X]
  simp

theorem hyodoLogDeriv_step1c (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ) {f : CC} {rf : ℕ → CC}
    {κf : isometricAutFixing S.FF → ℤ_[p]} (hf1 : ‖f‖ = 1) (hrf : isCompatiblePowRoots p f rf)
    (hκf : isKummerMap S.FF ε rf κf) (hpkg : hasAinfModXiSqData S ε)
    {ι : Type*} (s : Finset ι) (c : ι → CC) (I : ι → Fin S.g → ℕ) (j : ι → ℕ) (hs : ∀ m ∈ s, c m ∈ S.C' ∧ ‖c m‖ ≤ 1)
    (hQ : ∑ m ∈ s, c m * (∏ i, S.y i ^ I m i) * f ^ j m = 0) :
    ∃ v w : CC, w ≠ 0 ∧ (∀ σ : isometricAutFixing S.FF, σ.1 w = w) ∧ ∀ σ : isometricAutFixing S.FF,
      σ.1 v - v = w * ∑ m ∈ s, ((∑ i, (I m i : CC) * S.zp (κ i σ)) + (j m : CC) * S.zp (κf σ)) *
        (c m * (∏ i, S.y i ^ I m i) * f ^ j m) := by
  obtain ⟨A, instA, θ, ξ, b, α, hθξ, hθb, hP1, hP2, hP4, hαξ, hαt, hT⟩ := hpkg
  have hξ2 : ξ * ξ = 0 := by
    have := (hP1 ξ 0).2 (by rw [hθξ, map_zero])
    simpa using this
  have hTy : ∀ i, ∃ T : A, θ T = S.y i ∧ ∀ σ, XiLogDifferenceRel θ ξ b (α σ) T (S.zp (κ i σ)) := by
    intro i
    obtain ⟨T, hT1, hT2⟩ := hT (S.y i) (r i) (κ i) (norm_gaussVariable_eq_one S i).le (hK.2 i).1 (hK.2 i).2
    refine ⟨T, hT1, fun σ => ?_⟩
    obtain ⟨B, hB, hB'⟩ := hT2 σ
    exact ⟨B, hB, by rw [hB', hT1]; ring⟩
  choose Ty hTy1 hTy2 using hTy
  obtain ⟨Tf, hTf1, hTf2⟩ := hT f rf κf hf1.le hrf hκf
  have hTfL : ∀ σ, XiLogDifferenceRel θ ξ b (α σ) Tf (S.zp (κf σ)) := by
    intro σ
    obtain ⟨B, hB, hB'⟩ := hTf2 σ
    exact ⟨B, hB, by rw [hB', hTf1]; ring⟩
  have hTc : ∀ c : CC, c ∈ S.C' ∧ ‖c‖ ≤ 1 →
      ∃ T : A, θ T = c ∧ ∀ σ, XiLogDifferenceRel θ ξ b (α σ) T 0 := by
    intro c hc
    obtain ⟨rc, hrc, hrcC⟩ := exists_isCompatiblePowRoots_mem_constants S c hc.1
    obtain ⟨T, hT1, hT2⟩ := hT c rc (fun _ => (0 : ℤ_[p])) hc.2 hrc (isKummerMap_zero_of_mem_constants S ε rc hrcC)
    refine ⟨T, hT1, fun σ => ?_⟩
    obtain ⟨B, hB, hB'⟩ := hT2 σ
    exact ⟨B, hB, by rw [hB', map_zero]; ring⟩
  choose! Tc hTc1 hTc2 using hTc
  let x : ι → A := fun m => Tc (c m) * (∏ i, Ty i ^ I m i) * Tf ^ j m
  have hθx : ∀ m ∈ s, θ (x m) = c m * (∏ i, S.y i ^ I m i) * f ^ j m := by
    intro m hm
    simp only [x, map_mul, map_prod, map_pow, hTc1 (c m) (hs m hm), hTy1, hTf1]
  have hsum0 : θ (∑ m ∈ s, x m) = 0 := by
    rw [map_sum, Finset.sum_congr rfl hθx, hQ]
  obtain ⟨a, ha⟩ := hP2 _ hsum0
  refine ⟨θ a, θ b, hθb, fun σ => ?_, fun σ => ?_⟩
  · have h1 : ξ * α σ b = ξ * b := by rw [← hαξ σ, ← map_mul, hαt σ, hαξ σ]
    rw [← hP4]
    exact (hP1 _ _).1 h1
  · have hrel : ∀ m ∈ s, XiDifferenceRel θ ξ b (α σ) (x m)
        (((∑ i, (I m i : CC) * S.zp (κ i σ)) + (j m : CC) * S.zp (κf σ)) *
          (c m * (∏ i, S.y i ^ I m i) * f ^ j m)) := by
      intro m hm
      have h1 := xiLogDifferenceRel_mul θ ξ b (α σ) hξ2 (hTc2 (c m) (hs m hm) σ)
        (xiLogDifferenceRel_prod θ ξ b (α σ) hξ2 Finset.univ (fun i => Ty i ^ I m i)
          (fun i => (I m i : CC) * S.zp (κ i σ))
          (fun i _ => xiLogDifferenceRel_pow θ ξ b (α σ) hξ2 (hTy2 i σ) (I m i)))
      have h2 := xiLogDifferenceRel_mul θ ξ b (α σ) hξ2 h1
        (xiLogDifferenceRel_pow θ ξ b (α σ) hξ2 (hTfL σ) (j m))
      unfold XiLogDifferenceRel at h2
      rw [show Tc (c m) * (∏ i, Ty i ^ I m i) * Tf ^ j m = x m from rfl, hθx m hm] at h2
      convert h2 using 2
      ring
    obtain ⟨B, hB, hB'⟩ := xiDifferenceRel_sum θ ξ b (α σ) hξ2 s x _ hrel
    rw [ha, map_mul, hαξ σ] at hB
    have h3 : ξ * (α σ a - a) = ξ * B := by rw [mul_sub]; exact hB
    have h4 := (hP1 _ _).1 h3
    rw [map_sub, hP4, hB'] at h4
    exact h4

end step1

section deriv

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]
variable {S : gaussFieldSetting p CC} {D : Fin S.g → CC → CC}

theorem isLogDerivations_map_zero (hD : isLogDerivations S D) (i : Fin S.g) : D i 0 = 0 := by
  have h := (hD i).2.1 0 S.FF.zero_mem 0 S.FF.zero_mem
  rw [add_zero] at h
  linear_combination -h

theorem isLogDerivations_map_sum (hD : isLogDerivations S D) (i : Fin S.g) {ι : Type*} (s : Finset ι) (a : ι → CC)
    (ha : ∀ k ∈ s, a k ∈ S.FF) : D i (∑ k ∈ s, a k) = ∑ k ∈ s, D i (a k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLogDerivations_map_zero hD i
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      (hD i).2.1 _ (ha b (Finset.mem_insert_self b s)) _
        (sum_mem fun k hk => ha k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => ha k (Finset.mem_insert_of_mem hk)]

theorem isLogDerivations_map_pow (hD : isLogDerivations S D) (i : Fin S.g) {a : CC} (ha : a ∈ S.FF) (n : ℕ) :
    D i (a ^ n) = (n : CC) * a ^ (n - 1) * D i a := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    have h := (hD i).2.2.1 1 S.FF.one_mem 1 S.FF.one_mem
    rw [mul_one] at h
    linear_combination -h
  | succ n ih =>
    rw [pow_succ, (hD i).2.2.1 _ (pow_mem ha n) _ ha, ih]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

theorem D_monomial (hD : isLogDerivations S D) (l : Fin S.g) (I : Fin S.g → ℕ) (s : Finset (Fin S.g)) :
    D l (∏ i ∈ s, S.y i ^ I i) = (if l ∈ s then (I l : CC) else 0) * ∏ i ∈ s, S.y i ^ I i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, if_false, zero_mul]
    have h := (hD l).2.2.1 1 S.FF.one_mem 1 S.FF.one_mem
    rw [mul_one] at h
    linear_combination -h
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,
      (hD l).2.2.1 _ (pow_mem (gaussVariable_mem_FF S a) _) _
        (prod_mem fun i _ => pow_mem (gaussVariable_mem_FF S i) _),
      ih, isLogDerivations_map_pow hD l (gaussVariable_mem_FF S a), (hD l).2.2.2.2.1 a]
    by_cases hla : l = a
    · subst hla
      simp only [if_true, Finset.mem_insert_self, ha, if_false]
      rcases h0 : I l with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        push_cast
        ring
    · have h1 : (l ∈ insert a s) ↔ l ∈ s := by simp [hla]
      simp only [hla, if_false, mul_zero, zero_mul, add_zero]
      by_cases hls : l ∈ s
      · simp only [hls, if_true, Finset.mem_insert, true_or, or_true]; ring
      · simp only [hls, if_false, Finset.mem_insert, hla, false_or]; ring

theorem logDerivation_monomial_relation (hD : isLogDerivations S D) {f : CC} (hf : f ∈ S.FF)
    {ι : Type*} (s : Finset ι) (c : ι → CC) (I : ι → Fin S.g → ℕ) (j : ι → ℕ) (hs : ∀ m ∈ s, c m ∈ S.C')
    (hQ : ∑ m ∈ s, c m * (∏ i, S.y i ^ I m i) * f ^ j m = 0) (l : Fin S.g) :
    ∑ m ∈ s, (I m l : CC) * (c m * (∏ i, S.y i ^ I m i) * f ^ j m) =
      -(∑ m ∈ s, (j m : CC) * c m * (∏ i, S.y i ^ I m i) * f ^ (j m - 1)) * D l f := by
  have hyI : ∀ I : Fin S.g → ℕ, (∏ i, S.y i ^ I i) ∈ S.FF :=
    fun I => prod_mem fun i _ => pow_mem (gaussVariable_mem_FF S i) _
  have hc : ∀ m ∈ s, c m ∈ S.FF := fun m hm => constants_mem_FF S _ (hs m hm)
  have hmem : ∀ m ∈ s, c m * (∏ i, S.y i ^ I m i) * f ^ j m ∈ S.FF :=
    fun m hm => mul_mem (mul_mem (hc m hm) (hyI _)) (pow_mem hf _)
  have h0 := congrArg (D l) hQ
  rw [isLogDerivations_map_sum hD l s _ hmem, isLogDerivations_map_zero hD l] at h0
  have hterm : ∀ m ∈ s, D l (c m * (∏ i, S.y i ^ I m i) * f ^ j m) =
      (I m l : CC) * (c m * (∏ i, S.y i ^ I m i) * f ^ j m) +
      (j m : CC) * c m * (∏ i, S.y i ^ I m i) * f ^ (j m - 1) * D l f := by
    intro m hm
    rw [(hD l).2.2.1 _ (mul_mem (hc m hm) (hyI _)) _ (pow_mem hf _),
      (hD l).2.2.1 _ (hc m hm) _ (hyI _), (hD l).2.2.2.1 _ (hs m hm),
      D_monomial hD l (I m) Finset.univ, isLogDerivations_map_pow hD l hf]
    simp only [Finset.mem_univ, if_true]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at h0
  rw [neg_mul, Finset.sum_mul]
  linear_combination h0

end deriv

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
