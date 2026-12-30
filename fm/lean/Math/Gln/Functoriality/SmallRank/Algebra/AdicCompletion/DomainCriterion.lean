import Mathlib
import Gln.Functoriality.SmallRank.Algebra.AdicCompletion.Statement
section

namespace FontaineMazurTheory

def Crit {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  ∀ i j : ℕ, ∃ N : ℕ, ∀ a b : R, a * b ∈ I ^ N → a ∈ I ^ i ∨ b ∈ I ^ j

theorem isDomain_adicCompletion {R : Type*} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤)
    (h : Crit I) : IsDomain (AdicCompletion I R) := by
  have key : ∀ (x : AdicCompletion.AdicCauchySequence I R) (i N : ℕ), i ≤ N → x N ∈ I ^ i →
      AdicCompletion.evalₐ I i (AdicCompletion.mkₐ I x) = 0 := by
    intro x i N hN hx
    rw [AdicCompletion.evalₐ_mkₐ, ← AdicCompletion.Ideal.mk_eq_mk I hN x]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  have hnt : Nontrivial (AdicCompletion I R) := by
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
    exact (AdicCompletion.evalOneₐ I).toRingHom.domain_nontrivial
  have hnz : NoZeroDivisors (AdicCompletion I R) := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨hx, hy⟩ := hne
    obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I R x
    obtain ⟨y, rfl⟩ := AdicCompletion.mk_surjective I R y
    have hx' : ∃ i, AdicCompletion.evalₐ I i (AdicCompletion.mkₐ I x) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (AdicCompletion.ext_evalₐ fun n => by rw [map_zero]; exact hc n)
    have hy' : ∃ i, AdicCompletion.evalₐ I i (AdicCompletion.mkₐ I y) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hy (AdicCompletion.ext_evalₐ fun n => by rw [map_zero]; exact hc n)
    obtain ⟨i, hi⟩ := hx'
    obtain ⟨j, hj⟩ := hy'
    obtain ⟨N, hN⟩ := h i j
    have h0 : AdicCompletion.evalₐ I (N + i + j) (AdicCompletion.mkₐ I (x * y)) = 0 := by
      rw [map_mul]
      change AdicCompletion.evalₐ I (N + i + j)
        (AdicCompletion.mk I R x * AdicCompletion.mk I R y) = 0
      rw [hxy, map_zero]
    rw [AdicCompletion.evalₐ_mkₐ, AdicCompletion.mul_apply] at h0
    have h1 : x (N + i + j) * y (N + i + j) ∈ I ^ N :=
      Ideal.pow_le_pow_right (by omega) (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    rcases hN _ _ h1 with h2 | h2
    · exact hi (key x i _ (by omega) h2)
    · exact hj (key y j _ (by omega) h2)
  exact NoZeroDivisors.to_isDomain _

theorem Crit.localization {R : Type*} [CommRing R] {I : Ideal R} [I.IsMaximal] (h : Crit I)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S I] [IsLocalRing S] :
    Crit (IsLocalRing.maximalIdeal S) := by
  intro i j
  obtain ⟨N, hN⟩ := h i j
  refine ⟨N, fun a b hab => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective I.primeCompl a
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective I.primeCompl b
  simp only at hab ⊢
  rw [← IsLocalization.mk'_mul] at hab
  simp only [IsLocalization.mk'_mem_iff, ← Ideal.mem_under,
    IsLocalization.AtPrime.under_maximalIdeal_pow I] at hab ⊢
  exact hN a b hab

theorem dvd_of_pow_dvd_mul {R : Type*} [CommRing R] {p x : R} (hp : p ∈ nonZeroDivisors R)
    (hx : ∀ a, p ∣ x * a → p ∣ a) (n : ℕ) (a : R) (h : p ^ n ∣ x * a) : p ^ n ∣ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    obtain ⟨b, rfl⟩ := hx a ((dvd_pow_self p n.succ_ne_zero).trans h)
    obtain ⟨c, hc⟩ := h
    have : x * b = p ^ n * c := by
      refine (mul_cancel_left_mem_nonZeroDivisors hp).1 ?_
      linear_combination hc
    rw [pow_succ']
    exact mul_dvd_mul_left p (ih b ⟨c, this⟩)

theorem pow_dvd_or {R : Type*} [CommRing R] {p : R} (hp : p ∈ nonZeroDivisors R)
    (hpr : ∀ a b, p ∣ a * b → p ∣ a ∨ p ∣ b) (i j : ℕ) (a b : R) (h : p ^ (i + j) ∣ a * b) :
    p ^ i ∣ a ∨ p ^ j ∣ b := by
  induction i generalizing a with
  | zero => simp
  | succ i ih =>
    by_cases ha : p ∣ a
    · obtain ⟨a', rfl⟩ := ha
      obtain ⟨c, hc⟩ := h
      have : a' * b = p ^ (i + j) * c := by
        refine (mul_cancel_left_mem_nonZeroDivisors hp).1 ?_
        linear_combination hc
      rcases ih a' ⟨c, this⟩ with h1 | h1
      · left; rw [pow_succ']; exact mul_dvd_mul_left p h1
      · right; exact h1
    · right
      exact dvd_of_pow_dvd_mul hp (fun y hy => (hpr a y hy).resolve_left ha) j b
        ((pow_dvd_pow p (by omega)).trans h)

end FontaineMazurTheory
end
section

namespace FontaineMazurTheory

open DirectSum

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
  (𝒜 : ℕ → Submodule O A) [GradedAlgebra 𝒜]

noncomputable abbrev pr (d : ℕ) : A →ₗ[O] A := GradedAlgebra.proj 𝒜 d

theorem proj_eq_decompose (d : ℕ) (a : A) : pr 𝒜 d a = (decompose 𝒜 a d : A) := rfl

theorem proj_mem₂ (d : ℕ) (a : A) : pr 𝒜 d a ∈ 𝒜 d := (decompose 𝒜 a d).2

theorem gradedProj_of_mem {d : ℕ} {a : A} (h : a ∈ 𝒜 d) : pr 𝒜 d a = a := decompose_of_mem_same 𝒜 h

theorem gradedProj_of_mem_ne {d d' : ℕ} {a : A} (h : a ∈ 𝒜 d) (hd : d ≠ d') : pr 𝒜 d' a = 0 :=
  decompose_of_mem_ne 𝒜 h hd

theorem gradedProj_algebraMap_mul (d : ℕ) (r : O) (a : A) :
    pr 𝒜 d (algebraMap O A r * a) = algebraMap O A r * pr 𝒜 d a := by
  rw [← Algebra.smul_def, map_smul, Algebra.smul_def]

theorem algebraMap_dvd_gradedProj (d : ℕ) {r : O} {a : A} (h : algebraMap O A r ∣ a) :
    algebraMap O A r ∣ pr 𝒜 d a := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨_, gradedProj_algebraMap_mul 𝒜 d r b⟩

theorem induction_on_gradedProj {P : A → Prop} (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b)) {g : A}
    (h : ∀ d, P (pr 𝒜 d g)) : P g := by
  classical
  rw [← sum_support_decompose 𝒜 g]
  exact Finset.sum_induction _ P hadd h0 (fun d _ => h d)

theorem gradedProj_eventually_eq_zero (g : A) : ∃ D, ∀ d, D ≤ d → pr 𝒜 d g = 0 := by
  classical
  obtain ⟨D, hD⟩ := (decompose 𝒜 g).support.bddAbove
  refine ⟨D + 1, fun d hd => ?_⟩
  have : d ∉ (decompose 𝒜 g).support := fun h => by
    have := hD (Finset.mem_coe.2 h)
    omega
  rw [DFinsupp.notMem_support_iff] at this
  rw [proj_eq_decompose, this]; rfl

theorem down_ind {P : ℕ → Prop} {m D : ℕ} (hm : 1 ≤ m) (hD : ∀ d, D ≤ d → P d)
    (hs : ∀ d, P (d + m) → P d) (d : ℕ) : P d := by
  have : ∀ k d, D ≤ d + k → P d := by
    intro k
    induction k with
    | zero => intro d hd; exact hD d hd
    | succ k ih => intro d hd; exact hs d (ih _ (by omega))
  exact this D d (by omega)

theorem gradedProj_sub_one_mul {T : A} {m : ℕ} (hT : T ∈ 𝒜 m) (d : ℕ) (g : A) :
    pr 𝒜 (d + m) ((T - 1) * g) = T * pr 𝒜 d g - pr 𝒜 (d + m) g := by
  rw [sub_mul, one_mul, map_sub, add_comm d m]
  congr 1
  exact coe_decompose_mul_add_of_left_mem 𝒜 hT

theorem dvd_gradedProj_of_sub_one_mul {T : A} {m : ℕ} (hT : T ∈ 𝒜 m) (hm : 1 ≤ m) (q : ℕ → A)
    (hq : ∀ d, q d ∣ q (d + m)) (hreg : ∀ d a, q d ∣ T * a → q d ∣ a) (g : A)
    (h : ∀ d, q d ∣ pr 𝒜 (d + m) ((T - 1) * g)) (d : ℕ) : q d ∣ pr 𝒜 d g := by
  obtain ⟨D, hD⟩ := gradedProj_eventually_eq_zero 𝒜 g
  refine down_ind (D := D) (P := fun d => q d ∣ pr 𝒜 d g) hm (fun d hd => by simp [hD d hd]) ?_ d
  intro d hd
  refine hreg d _ ?_
  have h1 := h d
  rw [gradedProj_sub_one_mul 𝒜 hT] at h1
  simpa using dvd_add h1 ((hq d).trans hd)

noncomputable def gradedContraction (π : O) : A →ₗ[O] A :=
  (DirectSum.toModule O ℕ A fun d => π ^ d • (𝒜 d).subtype) ∘ₗ
    (decomposeLinearEquiv 𝒜).toLinearMap

theorem gradedContraction_of_mem (π : O) {d : ℕ} {a : A} (h : a ∈ 𝒜 d) : gradedContraction 𝒜 π a = π ^ d • a := by
  lift a to 𝒜 d using h
  simp [gradedContraction]

theorem gradedContraction_mul (π : O) (a b : A) : gradedContraction 𝒜 π (a * b) = gradedContraction 𝒜 π a * gradedContraction 𝒜 π b := by
  refine induction_on_gradedProj 𝒜 (P := fun a => gradedContraction 𝒜 π (a * b) = gradedContraction 𝒜 π a * gradedContraction 𝒜 π b) (by simp)
    (fun x y hx hy => by simp only [add_mul, map_add, hx, hy]) (fun i => ?_)
  refine induction_on_gradedProj 𝒜 (P := fun b => gradedContraction 𝒜 π (pr 𝒜 i a * b) = gradedContraction 𝒜 π (pr 𝒜 i a) * gradedContraction 𝒜 π b)
    (by simp) (fun x y hx hy => by simp only [mul_add, map_add, hx, hy]) (fun j => ?_)
  rw [gradedContraction_of_mem 𝒜 π (proj_mem₂ 𝒜 i a), gradedContraction_of_mem 𝒜 π (proj_mem₂ 𝒜 j b),
    gradedContraction_of_mem 𝒜 π (SetLike.mul_mem_graded (proj_mem₂ 𝒜 i a) (proj_mem₂ 𝒜 j b)), pow_add,
    smul_mul_smul_comm]

noncomputable def phi (π : O) : A →ₐ[O] A :=
  AlgHom.ofLinearMap (gradedContraction 𝒜 π)
    (by rw [gradedContraction_of_mem 𝒜 π (SetLike.one_mem_graded 𝒜)]; simp) (gradedContraction_mul 𝒜 π)

theorem phi_mem (π : O) {d : ℕ} {a : A} (h : a ∈ 𝒜 d) :
    phi 𝒜 π a = algebraMap O A (π ^ d) * a := by
  rw [← Algebra.smul_def]; exact gradedContraction_of_mem 𝒜 π h

theorem gradedProj_phi_eq_pow_mul (π : O) (d : ℕ) (a : A) :
    pr 𝒜 d (phi 𝒜 π a) = algebraMap O A (π ^ d) * pr 𝒜 d a := by
  refine induction_on_gradedProj 𝒜 (P := fun a => pr 𝒜 d (phi 𝒜 π a) = algebraMap O A (π ^ d) * pr 𝒜 d a)
    (by simp) (fun x y hx hy => by simp only [mul_add, map_add, hx, hy]) (fun i => ?_)
  rw [phi_mem 𝒜 π (proj_mem₂ 𝒜 i a), gradedProj_algebraMap_mul]
  by_cases h : i = d
  · rw [h]
  · rw [gradedProj_of_mem_ne 𝒜 (proj_mem₂ 𝒜 i a) h]; simp

omit [GradedAlgebra 𝒜] in
theorem exists_add_span {s : Set A} (hs : Algebra.adjoin O s = ⊤) (a : A) :
    ∃ r : O, a - algebraMap O A r ∈ Ideal.span s := by
  have ha : a ∈ Algebra.adjoin O s := hs ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, by simpa using Ideal.subset_span hx⟩
  | algebraMap r => exact ⟨r, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨r + t, ?_⟩
    convert Ideal.add_mem _ hr ht using 1
    rw [map_add]; ring
  | mul x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨r * t, ?_⟩
    convert Ideal.add_mem _ (Ideal.mul_mem_right y _ hr)
      (Ideal.mul_mem_left _ (algebraMap O A r) ht) using 1
    rw [map_mul]; ring

theorem gradedProj_mem_ideal_pow {s : Set A} (hs : Algebra.adjoin O s = ⊤) {w : ℕ} (hw : 1 ≤ w)
    (hdeg : ∀ g ∈ s, ∃ d, d ≤ w ∧ g ∈ 𝒜 d) {I : Ideal A} (hI : s ⊆ I) (n : ℕ) :
    ∀ d, w * n ≤ d → ∀ a, pr 𝒜 d a ∈ I ^ n := by
  induction n with
  | zero => intro d _ a; simp
  | succ n ih =>
    intro d hd a
    have key : ∀ x ∈ Ideal.span s, ∀ c, pr 𝒜 d (c * x) ∈ I ^ (n + 1) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem g hg =>
        intro c
        obtain ⟨k, hk, hgk⟩ := hdeg g hg
        have hk' : k ≤ d := by nlinarith
        rw [proj_eq_decompose, coe_decompose_mul_of_right_mem_of_le 𝒜 hgk hk', pow_succ]
        refine Ideal.mul_mem_mul (ih (d - k) ?_ c) (hI hg)
        have : w * (n + 1) = w * n + w := by ring
        omega
      | zero => intro c; simp
      | add x y _ _ hx hy => intro c; rw [mul_add, map_add]; exact Ideal.add_mem _ (hx c) (hy c)
      | smul r x _ hx => intro c; rw [smul_eq_mul, ← mul_assoc]; exact hx _
    obtain ⟨r, hr⟩ := exists_add_span hs a
    have h1 := key _ hr 1
    have hd0 : (0 : ℕ) ≠ d := by
      have : w * (n + 1) = w * n + w := by ring
      omega
    rwa [one_mul, map_sub, gradedProj_of_mem_ne 𝒜 (SetLike.algebraMap_mem_graded 𝒜 r) hd0, sub_zero] at h1

end FontaineMazurTheory
end
section

namespace FontaineMazurTheory

open DirectSum

variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
  {𝒜 : ℕ → Submodule O A} [GradedAlgebra 𝒜] {ϖ : O} {T : A} {m : ℕ} {c : Oˣ} {e : ℕ}

omit [GradedAlgebra 𝒜] in
theorem Hyp.T_dvd (H : Hyp 𝒜 ϖ T m c e) (a : A) (h : algebraMap O A ϖ ∣ T * a) :
    algebraMap O A ϖ ∣ a := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem] at h ⊢
  rw [map_mul] at h
  exact (mem_nonZeroDivisors_iff.1 H.T_reg).1 _ h

theorem Hyp.sub_one_dvd (H : Hyp 𝒜 ϖ T m c e) (g : A)
    (h : ∀ d, algebraMap O A ϖ ∣ pr 𝒜 (d + m) ((T - 1) * g)) : algebraMap O A ϖ ∣ g :=
  induction_on_gradedProj 𝒜 (P := fun a => algebraMap O A ϖ ∣ a) (dvd_zero _) (fun _ _ => dvd_add)
    (dvd_gradedProj_of_sub_one_mul 𝒜 H.T_mem H.m_pos (fun _ => algebraMap O A ϖ) (fun _ => dvd_rfl)
      (fun _ => H.T_dvd) g h)

theorem Hyp.fib_nontrivial (H : Hyp 𝒜 ϖ T m c e) : Nontrivial (Fib ϖ T) := by
  rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.eq_top_iff_one, Ideal.mem_span_pair]
  rintro ⟨a, g, h⟩
  have h1 : (T - 1) * g = 1 - algebraMap O A ϖ * a := by linear_combination h
  have h2 : algebraMap O A ϖ ∣ g := by
    refine H.sub_one_dvd g fun d => ?_
    have hm := H.m_pos
    rw [h1, map_sub, gradedProj_of_mem_ne 𝒜 (SetLike.one_mem_graded 𝒜) (by omega), zero_sub, dvd_neg]
    exact algebraMap_dvd_gradedProj 𝒜 _ (dvd_mul_right _ _)
  have h3 : algebraMap O A ϖ ∣ 1 := by
    rw [← h]
    exact dvd_add (dvd_mul_left _ _) (h2.mul_right _)
  have h4 := algebraMap_dvd_gradedProj 𝒜 0 h3
  obtain ⟨b, hb⟩ := h3
  have h5 := congrArg (pr 𝒜 0) hb
  rw [gradedProj_algebraMap_mul, gradedProj_of_mem 𝒜 (SetLike.one_mem_graded 𝒜)] at h5
  obtain ⟨r, hr⟩ := H.zero_surj _ (proj_mem₂ 𝒜 0 b)
  rw [← hr, ← map_mul, ← map_one (algebraMap O A)] at h5
  exact H.unif.not_isUnit (IsUnit.of_mul_eq_one r (H.zero_inj h5).symm)

theorem pi_pow (c : Oˣ) (ϖ : O) (e k : ℕ) :
    algebraMap O A (((c : O) * ϖ ^ e) ^ k) =
      algebraMap O A ((c : O) ^ k) * algebraMap O A ϖ ^ (e * k) := by
  rw [mul_pow, ← pow_mul, map_mul, map_pow (algebraMap O A) ϖ]

theorem pi_pow_dvd (c : Oˣ) (ϖ : O) (e k : ℕ) :
    algebraMap O A (((c : O) * ϖ ^ e) ^ k) ∣ algebraMap O A ϖ ^ (e * k) := by
  rw [pi_pow]
  exact ((c.isUnit.pow k).map (algebraMap O A)).mul_left_dvd.2 dvd_rfl

theorem Hyp.mem_pow_of_dvd_phi (H : Hyp 𝒜 ϖ T m c e) (n : ℕ) : ∃ j, ∀ a : A,
    algebraMap O A ϖ ^ j ∣ phi 𝒜 ((c : O) * ϖ ^ e) a → a ∈ mA 𝒜 ϖ ^ n := by
  obtain ⟨s, hs, hgen⟩ := H.gen
  choose! deg hdeg using hs
  obtain ⟨w, hw⟩ := (s.finite_toSet.image deg).bddAbove
  have hI : (s : Set A) ⊆ mA 𝒜 ϖ := fun g hg =>
    Ideal.subset_span (Or.inr ⟨deg g, hdeg g hg⟩)
  have hpow := gradedProj_mem_ideal_pow 𝒜 hgen (w := w + 1) (by omega)
    (fun g hg => ⟨deg g, (hw ⟨g, hg, rfl⟩).trans (by omega), (hdeg g hg).2⟩) hI n
  refine ⟨e * ((w + 1) * n) + n, fun a ha => ?_⟩
  refine induction_on_gradedProj 𝒜 (P := fun a => a ∈ mA 𝒜 ϖ ^ n) (zero_mem _) (fun _ _ => add_mem) fun d => ?_
  by_cases hd : (w + 1) * n ≤ d
  · exact hpow d hd a
  · rw [← map_pow] at ha
    have h1 := algebraMap_dvd_gradedProj 𝒜 d ha
    rw [gradedProj_phi_eq_pow_mul, pi_pow, map_pow, mul_assoc,
      ((c.isUnit.pow d).map (algebraMap O A)).dvd_mul_left] at h1
    have h2 : algebraMap O A ϖ ^ (e * d + n) ∣ algebraMap O A ϖ ^ (e * d) * pr 𝒜 d a :=
      (pow_dvd_pow _ (by have := Nat.mul_le_mul_left e (not_le.1 hd).le; omega)).trans h1
    obtain ⟨y, hy⟩ := h2
    rw [pow_add, mul_assoc, mul_cancel_left_mem_nonZeroDivisors (pow_mem H.reg _)] at hy
    rw [hy]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_pow (I := mA 𝒜 ϖ) (Ideal.subset_span (Or.inl rfl)) n)

theorem Hyp.exists_correction (H : Hyp 𝒜 ϖ T m c e) (j : ℕ) (a b g : A)
    (h : phi 𝒜 ((c : O) * ϖ ^ e) a = algebraMap O A ϖ ^ j * b + (T - 1) * g) :
    ∃ y : A, algebraMap O A ϖ ^ j ∣ phi 𝒜 ((c : O) * ϖ ^ e)
      (a - (T - algebraMap O A (((c : O) * ϖ ^ e) ^ m)) * y) := by
  set π : O := (c : O) * ϖ ^ e with hπ
  set P := algebraMap O A ϖ with hP
  have h1 : ∀ d, P ^ min j (e * (d + m)) ∣ pr 𝒜 d g := by
    refine dvd_gradedProj_of_sub_one_mul 𝒜 H.T_mem H.m_pos (fun d => P ^ min j (e * (d + m)))
      (fun d => pow_dvd_pow _ (min_le_min_left _ (Nat.mul_le_mul_left _ (by omega))))
      (fun d => dvd_of_pow_dvd_mul H.reg H.T_dvd _) g fun d => ?_
    have : (T - 1) * g = phi 𝒜 π a - algebraMap O A (ϖ ^ j) * b := by
      rw [h, map_pow]; ring
    rw [this, map_sub, gradedProj_phi_eq_pow_mul, gradedProj_algebraMap_mul, hπ, pi_pow,
      map_pow (algebraMap O A) ϖ]
    exact dvd_sub (((pow_dvd_pow _ (min_le_right _ _)).mul_left _).mul_right _)
      ((pow_dvd_pow _ (min_le_left _ _)).mul_right _)
  have h2 : ∃ y, P ^ j ∣ g - algebraMap O A (π ^ m) * phi 𝒜 π y := by
    refine induction_on_gradedProj 𝒜 (P := fun g => ∃ y, P ^ j ∣ g - algebraMap O A (π ^ m) * phi 𝒜 π y)
      ⟨0, by simp⟩ ?_ fun d => ?_
    · rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
      refine ⟨y + y', ?_⟩
      convert dvd_add hy hy' using 1
      rw [map_add]; ring
    · rcases le_total j (e * (d + m)) with hj | hj
      · refine ⟨0, ?_⟩
        simpa [min_eq_left hj] using h1 d
      · have h3 := h1 d
        rw [min_eq_right hj] at h3
        obtain ⟨y, hy⟩ := (pi_pow_dvd c ϖ e (d + m)).trans h3
        refine ⟨pr 𝒜 d y, ?_⟩
        have h4 := congrArg (pr 𝒜 d) hy
        rw [gradedProj_of_mem 𝒜 (proj_mem₂ 𝒜 d g), gradedProj_algebraMap_mul, ← hπ] at h4
        rw [phi_mem 𝒜 π (proj_mem₂ 𝒜 d y), h4, pow_add, map_mul]
        convert dvd_zero _ using 1
        ring
  obtain ⟨y, z, hz⟩ := h2
  refine ⟨y, b + (T - 1) * z, ?_⟩
  rw [map_sub, map_mul, map_sub, AlgHom.commutes, phi_mem 𝒜 π H.T_mem, h]
  linear_combination (T - 1) * hz

end FontaineMazurTheory
end
section

namespace FontaineMazurTheory

section
variable {O A : Type*} [CommRing O] [CommRing A] [Algebra O A]
  {𝒜 : ℕ → Submodule O A} [GradedAlgebra 𝒜] {ϖ : O} {T : A} {m : ℕ} {c : Oˣ} {e : ℕ}

theorem mk_dvd_mk {R : Type*} [CommRing R] (t p a : R) :
    Ideal.Quotient.mk (Ideal.span {t}) p ∣ Ideal.Quotient.mk (Ideal.span {t}) a ↔
      ∃ b g, a = p * b + t * g := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hb
    obtain ⟨g, hg⟩ := hb
    exact ⟨b, g, by linear_combination hg⟩
  · rintro ⟨b, g, rfl⟩
    have : Ideal.Quotient.mk (Ideal.span {t}) t = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    simp [this]

theorem Hyp.reg_quot (H : Hyp 𝒜 ϖ T m c e) :
    Ideal.Quotient.mk (Ideal.span {T - 1}) (algebraMap O A ϖ) ∈
      nonZeroDivisors (A ⧸ Ideal.span {T - 1}) := by
  rw [mem_nonZeroDivisors_iff_left]
  intro a ha
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
  obtain ⟨g, hg⟩ := ha
  obtain ⟨g', rfl⟩ := H.sub_one_dvd g fun d => algebraMap_dvd_gradedProj 𝒜 _ ⟨a, hg.symm⟩
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨g', (mul_cancel_left_mem_nonZeroDivisors H.reg).1 ?_⟩
  linear_combination hg

theorem dvd_iff_fib (ϖ : O) (T a : A) :
    Ideal.Quotient.mk (Ideal.span {T - 1}) (algebraMap O A ϖ) ∣
        Ideal.Quotient.mk (Ideal.span {T - 1}) a ↔
      Ideal.Quotient.mk (Ideal.span {algebraMap O A ϖ, T - 1}) a = 0 := by
  rw [mk_dvd_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
  constructor
  · rintro ⟨b, g, h⟩; exact ⟨b, g, by linear_combination -h⟩
  · rintro ⟨b, g, h⟩; exact ⟨b, g, by linear_combination -h⟩

noncomputable def psi (𝒜 : ℕ → Submodule O A) [GradedAlgebra 𝒜] {T : A} {m : ℕ}
    (hT : T ∈ 𝒜 m) (π : O) : B T π m →+* A ⧸ Ideal.span {T - 1} :=
  Ideal.Quotient.lift (specializationIdeal T π m)
    ((Ideal.Quotient.mk (Ideal.span {T - 1})).comp (phi 𝒜 π : A →+* A)) (by
      intro a ha
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 ha
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
        RingHom.coe_coe, map_mul, map_sub, AlgHom.commutes, phi_mem 𝒜 π hT]
      exact ⟨algebraMap O A (π ^ m) * phi 𝒜 π y, by ring⟩)

theorem Hyp.psi_dvd (H : Hyp 𝒜 ϖ T m c e) (n : ℕ) (b : B T ((c : O) * ϖ ^ e) m)
    (hb : b ∈ uniformizerIrrelevantIdealImage 𝒜 ϖ T ((c : O) * ϖ ^ e) m ^ n) :
    Ideal.Quotient.mk (Ideal.span {T - 1}) (algebraMap O A ϖ) ^ n ∣ psi 𝒜 H.T_mem _ b := by
  have h : uniformizerIrrelevantIdealImage 𝒜 ϖ T ((c : O) * ϖ ^ e) m ≤ Ideal.comap (psi 𝒜 H.T_mem _)
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {T - 1}) (algebraMap O A ϖ)}) := by
    rw [uniformizerIrrelevantIdealImage, Ideal.map_le_iff_le_comap, mA, Ideal.span_le]
    intro a ha
    simp only [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    refine map_dvd (Ideal.Quotient.mk (Ideal.span {T - 1}))
      (show algebraMap O A ϖ ∣ phi 𝒜 ((c : O) * ϖ ^ e) a from ?_)
    rcases ha with rfl | ⟨d, hd, ha⟩
    · rw [AlgHom.commutes]
    · rw [phi_mem 𝒜 _ ha, pi_pow]
      have := H.e_pos
      exact ((dvd_pow_self _ (by positivity)).mul_left _).mul_right _
  have h2 := Ideal.le_comap_pow _ n (Ideal.pow_right_mono h n hb)
  rwa [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2

theorem Hyp.mem_of_psi_dvd (H : Hyp 𝒜 ϖ T m c e) (n : ℕ) : ∃ j, ∀ b : B T ((c : O) * ϖ ^ e) m,
    Ideal.Quotient.mk (Ideal.span {T - 1}) (algebraMap O A ϖ) ^ j ∣ psi 𝒜 H.T_mem _ b →
      b ∈ uniformizerIrrelevantIdealImage 𝒜 ϖ T ((c : O) * ϖ ^ e) m ^ n := by
  obtain ⟨j, hj⟩ := H.mem_pow_of_dvd_phi n
  refine ⟨j, fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_pow] at ha
  obtain ⟨b, g, h⟩ := (mk_dvd_mk (T - 1) _ (phi 𝒜 ((c : O) * ϖ ^ e) a)).1 ha
  obtain ⟨y, hy⟩ := H.exists_correction j a b g h
  have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (specializationIdeal T ((c : O) * ϖ ^ e) m)) (hj _ hy)
  rw [Ideal.map_pow] at h1
  have h2 : Ideal.Quotient.mk (specializationIdeal T ((c : O) * ϖ ^ e) m) a =
      Ideal.Quotient.mk _ (a - (T - algebraMap O A (((c : O) * ϖ ^ e) ^ m)) * y) := by
    rw [Ideal.Quotient.eq, sub_sub_cancel]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  rw [h2]
  exact h1

theorem Hyp.mB_ne_top_of_hyp (H : Hyp 𝒜 ϖ T m c e) : uniformizerIrrelevantIdealImage 𝒜 ϖ T ((c : O) * ϖ ^ e) m ≠ ⊤ := by
  intro h
  have := H.fib_nontrivial
  have h1 := H.psi_dvd 1 1 (by rw [pow_one, h]; trivial)
  rw [pow_one, map_one, ← map_one (Ideal.Quotient.mk (Ideal.span {T - 1})), dvd_iff_fib,
    map_one] at h1
  exact one_ne_zero h1

theorem Hyp.crit (H : Hyp 𝒜 ϖ T m c e) [IsDomain (Fib ϖ T)] :
    Crit (uniformizerIrrelevantIdealImage 𝒜 ϖ T ((c : O) * ϖ ^ e) m) := by
  intro i j
  obtain ⟨i', hi⟩ := H.mem_of_psi_dvd i
  obtain ⟨j', hj⟩ := H.mem_of_psi_dvd j
  refine ⟨i' + j', fun a b hab => ?_⟩
  have h := H.psi_dvd _ _ hab
  rw [map_mul] at h
  refine (pow_dvd_or H.reg_quot ?_ i' j' _ _ h).imp (hi a) (hj b)
  intro x y hxy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, dvd_iff_fib, map_mul] at hxy
  rw [dvd_iff_fib, dvd_iff_fib]
  exact mul_eq_zero.1 hxy

theorem Hyp.mB_isMaximal_of_isDiscreteValuationRing [IsDomain O] [IsDiscreteValuationRing O] (H : Hyp 𝒜 ϖ T m c e) :
    (uniformizerIrrelevantIdealImage 𝒜 ϖ T ((c : O) * ϖ ^ e) m).IsMaximal := by
  have hA : (mA 𝒜 ϖ).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => H.mB_ne_top_of_hyp ?_, fun J x hJ hx hxJ => ?_⟩
    · rw [uniformizerIrrelevantIdealImage, (Ideal.eq_top_iff_one _).2 h, Ideal.map_top]
    · obtain ⟨s, hs, hgen⟩ := H.gen
      obtain ⟨r, hr⟩ := exists_add_span hgen x
      have hr' : x - algebraMap O A r ∈ mA 𝒜 ϖ :=
        Ideal.span_mono (fun g hg => Or.inr (hs g hg)) hr
      have hu : IsUnit r := by
        by_contra hu
        have h1 : r ∈ IsLocalRing.maximalIdeal O := hu
        rw [H.unif.maximalIdeal_eq, Ideal.mem_span_singleton] at h1
        obtain ⟨t, rfl⟩ := h1
        have h2 : algebraMap O A (ϖ * t) ∈ mA 𝒜 ϖ := by
          rw [map_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inl rfl))
        exact hx (by simpa only [sub_add_cancel] using Ideal.add_mem _ hr' h2)
      have h3 : algebraMap O A r ∈ J := by
        simpa only [sub_sub_cancel] using J.sub_mem hxJ (hJ hr')
      exact (Ideal.eq_top_iff_one J).1 (J.eq_top_of_isUnit_mem h3 (hu.map _))
  exact (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    hA).resolve_left H.mB_ne_top_of_hyp

end

universe u v

theorem lemmaG : AdicCompletionOfGradedFibre.{u, v} := by
  intro O A _ _ _ _ _ 𝒜 _ ϖ T m c e H hF
  have hmax := H.mB_isMaximal_of_isDiscreteValuationRing
  exact ⟨isDomain_adicCompletion _ H.mB_ne_top_of_hyp H.crit, hmax,
    isDomain_adicCompletion _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (H.crit.localization _)⟩

theorem fibNonzero : FibNonzero.{u, v} := by
  intro O A _ _ _ _ _ 𝒜 _ ϖ T m c e H
  exact H.fib_nontrivial

theorem lemmaG' : LemmaG'.{u, v} := by
  intro O A _ _ _ _ _ 𝒜 _ ϖ T m c e H hF
  have := H.fib_nontrivial
  exact lemmaG O A 𝒜 ϖ T m c e H (hF.resolve_right (not_subsingleton _))

end FontaineMazurTheory

end
