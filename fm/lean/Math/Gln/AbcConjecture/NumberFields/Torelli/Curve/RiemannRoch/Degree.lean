import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli

namespace FunctionFieldDegree

open Module (finrank)

variable {F X : Type} [Field F] [Algebra ℂ F] (V : Places F X)

private lemma transcendental {x : F} (hx : V.dv x ≠ 0) : Transcendental ℂ x := by
  intro ha
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one ℂ x
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible ha.isIntegral))
  exact hx (by rw [← hr]; exact V.const r)

private lemma linearIndependent_pow_fin {x : F} (hx : Transcendental ℂ x) (m : ℕ) :
    LinearIndependent ℂ fun i : Fin (m + 1) => x ^ (i : ℕ) := by
  have h₁ : LinearIndependent ℂ fun i : ℕ => (Polynomial.X : Polynomial ℂ) ^ i := by
    have := (Polynomial.basisMonomials ℂ).linearIndependent
    convert this using 1
    ext1 i
    simp [Polynomial.coe_basisMonomials, Polynomial.X_pow_eq_monomial]
  have h₂ := (h₁.comp (Fin.val : Fin (m + 1) → ℕ) Fin.val_injective).map' (Polynomial.aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr ((transcendental_iff_injective).mp hx))
  convert h₂ using 1
  ext1 i
  simp

private lemma mem_L_sup [UptoRoch] (f : F) : f ∈ V.L ((-V.dv f) ⊔ 0) := by
  rw [Places.mem_L]
  refine Or.inr fun P => ?_
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply, Finsupp.sup_apply,
    Finsupp.coe_neg, Pi.neg_apply]
  omega

private lemma pow_mem_L [UptoRoch] [Nonempty X] (f : F) (i : ℕ) :
    f ^ i ∈ V.L (i • ((-V.dv f) ⊔ 0)) := by
  induction i with
  | zero => simpa using (Places.L_zero V).mpr ⟨1, (map_one _).symm⟩
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact Places.mul_mem_L V ih (mem_L_sup V f)

variable [UptoRoch]

private lemma order_sum_of_lt {ι : Type} (s : Finset ι) (f : ι → F) (P : X) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (h₀ : f i₀ ≠ 0) (h : ∀ i ∈ s, i ≠ i₀ → f i = 0 ∨ V.dv (f i₀) P < V.dv (f i) P) :
    ∑ i ∈ s, f i ≠ 0 ∧ V.dv (∑ i ∈ s, f i) P = V.dv (f i₀) P := by
  classical
  have hrest : ∑ i ∈ s.erase i₀, f i = 0 ∨ V.dv (f i₀) P < V.dv (∑ i ∈ s.erase i₀, f i) P := by
    refine Finset.sum_induction _ (fun y => y = 0 ∨ V.dv (f i₀) P < V.dv y P) ?_ (Or.inl rfl) ?_
    · intro y z hy hz
      by_cases hy0 : y = 0
      · simpa [hy0] using hz
      by_cases hz0 : z = 0
      · simpa [hz0] using hy
      by_cases hyz : y + z = 0
      · exact Or.inl hyz
      exact Or.inr (lt_of_lt_of_le (lt_min (hy.resolve_left hy0) (hz.resolve_left hz0))
        (V.add y z P hy0 hz0 hyz))
    · intro i hi
      exact h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
  rw [← Finset.add_sum_erase s f hi₀]
  by_cases hr0 : ∑ i ∈ s.erase i₀, f i = 0
  · simp [hr0, h₀]
  exact V.places_divisor_add_of_lt h₀ hr0 (hrest.resolve_left hr0)

private lemma divisor_aeval_at_pole {x : F} (hx : Transcendental ℂ x) {p : Polynomial ℂ} (hp : p ≠ 0) {P : X}
    (hP : V.dv x P < 0) :
    Polynomial.aeval x p ≠ 0 ∧ V.dv (Polynomial.aeval x p) P = p.natDegree * V.dv x P := by
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ isAlgebraic_zero)
  have hpow : ∀ n : ℕ, V.dv (x ^ n) P = n * V.dv x P := fun n => by
    have := congrArg (fun D => D P) (V.places_divisor_zpow x n)
    simpa [zpow_natCast] using this
  have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlead : p.coeff p.natDegree • x ^ p.natDegree ≠ 0 := smul_ne_zero hlc (pow_ne_zero _ hx0)
  have key := order_sum_of_lt V (Finset.range (p.natDegree + 1)) (fun i => p.coeff i • x ^ i) P
    (Finset.self_mem_range_succ _) hlead (fun i hi hne => by
      by_cases hc : p.coeff i = 0
      · exact Or.inl (by simp [hc])
      refine Or.inr ?_
      have hi' : i < p.natDegree := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      rw [V.places_divisor_smul _ hc, V.places_divisor_smul _ hlc, hpow, hpow]
      have : (i : ℤ) < p.natDegree := by exact_mod_cast hi'
      nlinarith)
  rw [Polynomial.aeval_eq_sum_range]
  refine ⟨key.1, ?_⟩
  rw [key.2, V.places_divisor_smul _ hlc, hpow]

private lemma order_of_mem_adjoin {x : F} (hx : Transcendental ℂ x) {φ : F}
    (hφ : φ ∈ IntermediateField.adjoin ℂ {x}) (h0 : φ ≠ 0) :
    ∃ m : ℤ, ∀ P, V.dv x P < 0 → V.dv φ P = m * V.dv x P := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff ℂ φ).mp hφ
  have hr : r ≠ 0 := by rintro rfl; simp at h0
  have hs : s ≠ 0 := by rintro rfl; simp at h0
  refine ⟨r.natDegree - s.natDegree, fun P hP => ?_⟩
  obtain ⟨hr0, hrP⟩ := divisor_aeval_at_pole V hx hr hP
  obtain ⟨hs0, hsP⟩ := divisor_aeval_at_pole V hx hs hP
  rw [div_eq_mul_inv, V.mul _ _ hr0 (inv_ne_zero hs0), V.places_divisor_inv]
  simp only [Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply, hrP, hsP]
  ring

private lemma card_le_of_linearIndependent {x : F} (hx : V.dv x ≠ 0) [Nonempty X] (s : Finset F)
    (hs : LinearIndependent (IntermediateField.adjoin ℂ {x}) fun i : s => (i : F)) :
    (s.card : ℤ) ≤ ((-V.dv x) ⊔ 0).degree := by
  set K := IntermediateField.adjoin ℂ {x}
  set B := (-V.dv x) ⊔ 0
  set C := ∑ y ∈ s, ((-V.dv y) ⊔ 0)
  have hB0 : 0 ≤ B := le_sup_right
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun y _ => le_sup_right
  have hBd : 0 ≤ B.degree := by
    rw [Finsupp.degree_apply]; exact Finset.sum_nonneg fun P _ => hB0 P
  let xK : K := ⟨x, IntermediateField.mem_adjoin_simple_self ℂ x⟩
  have key : ∀ m : ℕ, ((m + 1) * s.card : ℤ) ≤ 1 + m * B.degree + C.degree := by
    intro m
    have hb : LinearIndependent ℂ fun i : Fin (m + 1) => xK ^ (i : ℕ) := by
      apply LinearIndependent.of_comp K.val.toLinearMap
      convert linearIndependent_pow_fin (transcendental V hx) m using 1
      funext i
      simp [xK]
    have hbc := linearIndependent_smul hb hs
    set W := V.L (m • B + C)
    have hmem : ∀ p : Fin (m + 1) × s, xK ^ (p.1 : ℕ) • (p.2 : F) ∈ W := by
      rintro ⟨i, y, hy⟩
      have h1 : x ^ (i : ℕ) ∈ V.L (m • B) :=
        Places.L_mono V (nsmul_le_nsmul_left hB0 (Nat.lt_succ_iff.mp i.2)) (pow_mem_L V x i)
      have h2 : y ∈ V.L C :=
        Places.L_mono V (Finset.single_le_sum (f := fun y => (-V.dv y) ⊔ 0)
          (fun y _ => le_sup_right) hy) (mem_L_sup V y)
      simpa [Algebra.smul_def] using Places.mul_mem_L V h1 h2
    have hW : LinearIndependent ℂ fun p : Fin (m + 1) × s => (⟨_, hmem p⟩ : W) :=
      LinearIndependent.of_comp W.subtype hbc
    have := Places.finite_L V (m • B + C)
    have h3 := hW.fintype_card_le_finrank
    have h4 := Places.l_le_add V (show (0 : X →₀ ℤ) ≤ m • B + C from
      add_nonneg (nsmul_nonneg hB0 m) hC0)
    rw [Places.l_zero, sub_zero, map_add, map_nsmul, nsmul_eq_mul] at h4
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at h3
    change (m + 1) * s.card ≤ V.l (m • B + C) at h3
    push_cast at h4 ⊢
    have : ((m + 1) * s.card : ℤ) ≤ V.l (m • B + C) := by exact_mod_cast h3
    linarith
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hk := key (C.degree.toNat + 1)
  have h5 : ((C.degree.toNat + 1 + 1 : ℕ) : ℤ) * (B.degree + 1) ≤ ((C.degree.toNat + 1 + 1 : ℕ) : ℤ) * s.card :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have h6 : C.degree ≤ C.degree.toNat := Int.self_le_toNat _
  push_cast at hk h5
  nlinarith

omit [UptoRoch] in
private lemma exists_not_mem_support_poles {x : F} (hx : V.dv x ≠ 0) :
    ∃ R, R ∉ ((-V.dv x) ⊔ 0).support := by
  by_contra hall
  rw [not_exists_not] at hall
  have hneg : ∀ P, V.dv x P < 0 := by
    intro P
    have := Finsupp.mem_support_iff.mp (hall P)
    rw [Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    by_contra hc
    exact this (sup_eq_right.mpr (by omega))
  have hdeg := V.deg x
  rw [Finsupp.degree_apply] at hdeg
  obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr hx
  have : ∑ i ∈ (V.dv x).support, V.dv x i < 0 :=
    Finset.sum_neg (fun i _ => hneg i) ⟨P, hP⟩
  omega

omit [UptoRoch] in
private lemma poles_apply_of_mem {x : F} {P : X} (hP : P ∈ ((-V.dv x) ⊔ 0).support) :
    ((-V.dv x) ⊔ 0) P = -V.dv x P ∧ V.dv x P < 0 := by
  have := Finsupp.mem_support_iff.mp hP
  rw [Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
  rcases le_total (-V.dv x P) 0 with hc | hc
  · exact absurd (sup_eq_right.mpr hc) this
  · refine ⟨sup_eq_left.mpr hc, ?_⟩
    by_contra hc'
    exact this (sup_eq_right.mpr (by omega))

private lemma exists_divisor_eq_of_mem_poles [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) {x : F}
    {R : X} (hR : R ∉ ((-V.dv x) ⊔ 0).support) {P : X} (hP : P ∈ ((-V.dv x) ⊔ 0).support)
    (s : ℤ) :
    ∃ z ≠ 0, V.dv z P = s ∧ ∀ Q ∈ ((-V.dv x) ⊔ 0).support, Q ≠ P →
      V.dv z Q = ((-V.dv x) ⊔ 0) Q := by
  classical
  obtain ⟨z, hz, hT, -⟩ := Places.PlacesRiemannRoch.approx V h
    (((-V.dv x) ⊔ 0) + Finsupp.single P (s - ((-V.dv x) ⊔ 0) P)) ((-V.dv x) ⊔ 0).support R hR
  refine ⟨z, hz, ?_, fun Q hQ hQP => ?_⟩
  · rw [hT P hP, Finsupp.add_apply, Finsupp.single_eq_same]
    ring
  · rw [hT Q hQ, Finsupp.add_apply, Finsupp.single_apply]
    simp [hQP.symm]

private lemma exists_linearIndependent [Nonempty X] {g : ℕ} {K : X →₀ ℤ} (h : V.PlacesRiemannRoch g K) {x : F}
    (hx : V.dv x ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → F),
      LinearIndependent (IntermediateField.adjoin ℂ {x}) z ∧
        (Fintype.card ι : ℤ) = ((-V.dv x) ⊔ 0).degree := by
  classical
  have ht := transcendental V hx
  set B := (-V.dv x) ⊔ 0 with hB
  obtain ⟨R, hR⟩ := exists_not_mem_support_poles V hx
  have hBP : ∀ P ∈ B.support, B P = -V.dv x P ∧ V.dv x P < 0 := fun P hP =>
    poles_apply_of_mem V hP
  choose z hz0 hzP hzQ using fun i : Σ P : B.support, Fin (B P).toNat =>
    exists_divisor_eq_of_mem_poles V h hR i.1.2 (i.2 : ℤ)
  refine ⟨Σ P : B.support, Fin (B P).toNat, inferInstance, z, ?_, ?_⟩
  swap
  · rw [Fintype.card_sigma, Finsupp.degree_apply, ← Finset.sum_coe_sort B.support]
    push_cast
    refine Finset.sum_congr rfl fun P _ => ?_
    have := hBP P.1 P.2
    simp only [Fintype.card_fin]
    omega
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  rw [not_forall] at hne
  have hsum' : ∑ i, (c i : F) * z i = 0 := by
    simpa [Algebra.smul_def] using hsum
  have hcoe : ∀ i, c i ≠ 0 → (c i : F) ≠ 0 := fun i hi h0 => hi (by exact_mod_cast h0)
  have hm : ∀ i, ∃ m : ℤ, c i ≠ 0 → ∀ P, V.dv x P < 0 → V.dv (c i : F) P = m * V.dv x P := by
    intro i
    by_cases hi : c i = 0
    · exact ⟨0, fun h' => absurd hi h'⟩
    · obtain ⟨m, hm⟩ := order_of_mem_adjoin V ht (c i).2 (hcoe i hi)
      exact ⟨m, fun _ => hm⟩
  choose m hm using hm
  set S := Finset.univ.filter fun i => c i ≠ 0 with hS
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, by simp [hS, hi]⟩
  obtain ⟨i₁, hi₁S, hi₁⟩ := Finset.exists_mem_eq_sup' hSne m
  set M := S.sup' hSne m
  have hle : ∀ i ∈ S, m i ≤ M := fun i hi => Finset.le_sup' m hi
  set S' := S.filter fun i => i.1 = i₁.1 ∧ m i = M with hS'
  have hS'ne : S'.Nonempty := ⟨i₁, by simp [hS', hi₁S, hi₁]⟩
  obtain ⟨i₀, hi₀S', hmin⟩ := Finset.exists_min_image S' (fun i => (i.2 : ℕ)) hS'ne
  simp only [hS', Finset.mem_filter] at hi₀S'
  obtain ⟨hi₀S, hi₀1, hi₀m⟩ := hi₀S'
  have hc₀ : c i₀ ≠ 0 := by simpa [hS] using hi₀S
  set p := i₀.1.1
  obtain ⟨hBp, hxp⟩ := hBP p i₀.1.2
  have hs₀ : ((i₀.2 : ℕ) : ℤ) < B p := Int.lt_toNat.mp i₀.2.isLt
  have hxB : V.dv x p = -B p := by omega
  have hval : ∀ i, c i ≠ 0 → V.dv ((c i : F) * z i) p = m i * V.dv x p + V.dv (z i) p := by
    intro i hi
    rw [V.mul _ _ (hcoe i hi) (hz0 i), Finsupp.add_apply, hm i hi p hxp]
  have h₀ : V.dv ((c i₀ : F) * z i₀) p = -(M * B p) + ((i₀.2 : ℕ) : ℤ) := by
    rw [hval i₀ hc₀, hzP i₀, hi₀m, hxB]
    ring
  have key := (order_sum_of_lt V Finset.univ (fun i => (c i : F) * z i) p (Finset.mem_univ i₀)
    (mul_ne_zero (hcoe i₀ hc₀) (hz0 i₀)) (fun i _ hii₀ => by
      by_cases hi : c i = 0
      · left
        simp [hi]
      right
      have hiS : i ∈ S := by simp [hS, hi]
      have hmi := hle i hiS
      rw [h₀, hval i hi, hxB]
      by_cases h1 : i.1 = i₀.1
      · have hzi : V.dv (z i) p = ((i.2 : ℕ) : ℤ) := by
          rw [← hzP i]
          simp only [p, h1]
        rw [hzi]
        have his : ((i.2 : ℕ) : ℤ) < B p := by
          have := Int.lt_toNat.mp i.2.isLt
          simpa only [p, h1] using this
        by_cases h2 : m i = M
        · have hiS' : i ∈ S' := by simp [hS', hiS, h1, hi₀1, h2]
          have hle2 := hmin i hiS'
          have hne2 : (i.2 : ℕ) ≠ (i₀.2 : ℕ) := by
            intro heq
            apply hii₀
            obtain ⟨a, b⟩ := i
            obtain ⟨a₀, b₀⟩ := i₀
            simp only at h1 heq
            subst h1
            simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
            exact Fin.ext heq
          rw [h2, mul_neg]
          omega
        · have hlt : m i + 1 ≤ M := by omega
          have hBpos : 0 < B p := by omega
          nlinarith
      · have hzi : V.dv (z i) p = B p := hzQ i p i₀.1.2 (fun h' => h1 (Subtype.ext h'.symm))
        rw [hzi]
        have hBpos : 0 < B p := by omega
        nlinarith)).1
  exact key hsum'

end FunctionFieldDegree

open FunctionFieldDegree in
theorem divisorDegreeLemmas_holds : DivisorDegreeLemmasOf := by
  intro _
  refine ⟨?_⟩
  intro F X _ _ V _ g K h x hx
  have ht := transcendental V hx
  have hup := card_le_of_linearIndependent V hx
  have hB : 0 ≤ ((-V.dv x) ⊔ 0).degree :=
    Finset.sum_nonneg fun P _ => le_sup_right
  have hrank : Module.rank (IntermediateField.adjoin ℂ {x}) F ≤ (((-V.dv x) ⊔ 0).degree.toNat : ℕ) :=
    rank_le fun s hs => by have := hup s hs; omega
  have hfin : FiniteDimensional (IntermediateField.adjoin ℂ {x}) F :=
    Module.rank_lt_aleph0_iff.mp (hrank.trans_lt (Cardinal.natCast_lt_aleph0))
  obtain ⟨ι, _, z, hz, hcard⟩ := exists_linearIndependent V h hx
  refine ⟨ht, hfin, le_antisymm ?_ ?_⟩
  · have := Module.finrank_le_of_rank_le hrank
    omega
  · have := hz.fintype_card_le_finrank
    omega

end AbcNumberFields.Torelli
