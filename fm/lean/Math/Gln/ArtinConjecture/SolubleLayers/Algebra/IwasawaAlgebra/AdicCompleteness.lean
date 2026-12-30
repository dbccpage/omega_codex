import Mathlib

noncomputable section
namespace ArtinSoluble.Iwasawa.Adic

variable {ι A B C M : Type} [CommRing A] [CommRing B] [CommRing C] [AddCommGroup M] [Module A M]

theorem eq_zero (J : Ideal A) [IsHausdorff J A] {x : A} (h : ∀ n : ℕ, x ∈ J ^ n) : x = 0 :=
  IsHausdorff.haus ‹_› x (by simpa [SModEq.zero] using h)

theorem exists_lim (J : Ideal A) [IsPrecomplete J A] (f : ℕ → A) (h : ∀ m n, m ≤ n → f m - f n ∈ J ^ m) :
    ∃ L, ∀ n, f n - L ∈ J ^ n := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := J) inferInstance (f := f) fun {m n} hmn => by
    simpa [SModEq.sub_mem] using h m n hmn
  exact ⟨L, fun n => (Ideal.mul_top _).le (SModEq.sub_mem.1 (hL n))⟩

theorem isAdicComplete_of {J : Ideal A} (h : ∀ x, (∀ n : ℕ, x ∈ J ^ n) → x = 0)
    (h' : ∀ f : ℕ → A, (∀ m n, m ≤ n → f m - f n ∈ J ^ m) → ∃ L, ∀ n, f n - L ∈ J ^ n) : IsAdicComplete J A where
  haus' x hx := h x (by simpa [SModEq.zero] using hx)
  prec' f hf := by simpa [SModEq.sub_mem] using h' f fun m n hmn => by simpa [SModEq.sub_mem] using hf hmn

theorem exists_sum (I : Ideal A) [IsPrecomplete I M] (a : ℕ → M) (h : ∀ n, a n ∈ I ^ n • (⊤ : Submodule A M)) :
    ∃ L, ∀ n, ∑ i ∈ Finset.range n, a i - L ∈ I ^ n • (⊤ : Submodule A M) := by
  simp only [← SModEq.sub_mem]
  refine IsPrecomplete.prec ‹_› fun {m n} hmn => SModEq.symm ?_
  rw [SModEq.sub_mem, ← Finset.sum_Ico_eq_sub _ hmn]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mono_left (Ideal.pow_le_pow_right (Finset.mem_Ico.1 hi).1) (h i)

theorem isPrecomplete_of_sum {I : Ideal A} (k : ℕ)
    (h : ∀ a : ℕ → M, (∀ n, a n ∈ I ^ ((k + 1) * n) • (⊤ : Submodule A M)) →
      ∃ L, ∀ n, ∑ i ∈ Finset.range n, a i - L ∈ I ^ n • (⊤ : Submodule A M)) : IsPrecomplete I M := ⟨fun f hf => by
  obtain ⟨L, hL⟩ := h (fun n => f ((k + 1) * (n + 1)) - f ((k + 1) * n)) fun n => SModEq.sub_mem.1 (hf (by nlinarith)).symm
  refine ⟨f 0 + L, fun n => (hf (n := (k + 1) * n) (Nat.le_mul_of_pos_left _ k.succ_pos)).trans (SModEq.sub_mem.2 ?_)⟩
  have := hL n
  rwa [Finset.sum_range_sub fun n => f ((k + 1) * n), sub_sub] at this⟩

theorem isPrecomplete_sup (I J : Ideal A) [IsPrecomplete I M] [IsPrecomplete J M] : IsPrecomplete (I ⊔ J) M := by
  refine isPrecomplete_of_sum 1 fun c hc => ?_
  have : ∀ n, c n ∈ I ^ n • (⊤ : Submodule A M) ⊔ J ^ n • ⊤ := fun n => by
    rw [← Submodule.sup_smul]
    exact Submodule.smul_mono_left Ideal.sup_pow_add_le_pow_sup_pow (by simpa [two_mul] using hc n)
  choose a ha b hb e using fun n => Submodule.mem_sup.1 (this n)
  obtain ⟨La, hLa⟩ := exists_sum I a ha
  obtain ⟨Lb, hLb⟩ := exists_sum J b hb
  refine ⟨La + Lb, fun n => ?_⟩
  simp only [← e, Finset.sum_add_distrib, add_sub_add_comm]
  exact add_mem (Submodule.smul_mono_left (Ideal.pow_right_mono le_sup_left n) (hLa n))
    (Submodule.smul_mono_left (Ideal.pow_right_mono le_sup_right n) (hLb n))

theorem isPrecomplete_span (I : Ideal A) [IsAdicComplete I M] {y : A} (hy : y ∈ I.radical) :
    IsPrecomplete (Ideal.span {y}) M := by
  obtain ⟨k, hk⟩ := hy
  have hx : y ^ (k + 1) ∈ I := pow_succ y k ▸ I.mul_mem_right _ hk
  have hxy : y ^ (k + 1) ∈ Ideal.span {y} := Ideal.mem_span_singleton.2 (dvd_pow_self _ k.succ_ne_zero)
  refine isPrecomplete_of_sum k fun a ha => ?_
  simp only [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, pow_mul] at ha
  generalize y ^ (k + 1) = x at ha hx hxy
  choose b _ hb using ha
  choose L hL using fun j => exists_sum I (fun i => x ^ i • b (j + i)) fun i =>
    Submodule.smul_mem_smul (Ideal.pow_mem_pow hx i) trivial
  have h1 : ∀ j, L j = b j + x • L (j + 1) := fun j => (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n => by
    rw [SModEq.sub_mem]
    convert sub_mem (Submodule.smul_mem _ x (hL (j + 1) n))
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ) (hL j (n + 1))) using 1
    simp only [Finset.sum_range_succ', smul_sub, Finset.smul_sum, pow_succ', mul_smul, add_assoc, add_comm 1, pow_zero,
      one_smul, add_zero]
    abel
  have h2 : ∀ n, L 0 = ∑ i ∈ Finset.range n, a i + x ^ n • L n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [ih, h1 n, Finset.sum_range_succ, ← hb n, pow_succ, mul_smul, smul_add, add_assoc]
  refine ⟨L 0, fun n => ?_⟩
  rw [h2 n, sub_add_cancel_left]
  exact neg_mem (Submodule.smul_mem_smul (Ideal.pow_mem_pow hxy n) trivial)

theorem isAdicComplete_of_le_radical {I J : Ideal A} [IsAdicComplete I M] (h : J ≤ I.radical) (hJ : J.FG) :
    IsAdicComplete J M := by
  classical
  refine (isAdicComplete_iff _ _).2 ⟨?_, ?_⟩
  · obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h hJ
    exact ⟨fun x hx => IsHausdorff.haus (I := I) inferInstance x fun n =>
      (hx (k * n)).mono (Submodule.smul_mono_left (pow_mul J k n ▸ Ideal.pow_right_mono hk n))⟩
  obtain ⟨s, rfl⟩ := hJ
  induction s using Finset.induction with
  | empty => simpa using IsPrecomplete.bot M
  | insert a s _ ih =>
    rw [Finset.coe_insert, Ideal.span_insert] at h ⊢
    have := ih (le_sup_right.trans h)
    have := isPrecomplete_span (M := M) I (h (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a)))
    exact isPrecomplete_sup _ _

theorem ext_of_span (J : Ideal C) [IsHausdorff J C] {F F' : B →+* C} (x : ι → B)
    (h : ∀ b, ∃ a, F a = F' a ∧ b - a ∈ Ideal.span (Set.range x)) (hJ : ∀ i, F (x i) ∈ J) (hx : ∀ i, F (x i) = F' (x i)) :
    F = F' := RingHom.ext fun b => sub_eq_zero.1 (eq_zero J fun n => by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, ha, hb⟩ := h b
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hb
    rw [show F b - F' b = F (b - a) - F' (b - a) by simp [ha], ← hc, Finsupp.sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [smul_eq_mul, map_mul, map_mul, ← hx, ← sub_mul, pow_succ]
    exact Ideal.mul_mem_mul (ih _) (hJ i))

open MvPowerSeries hiding C

theorem exists_decomp [Fintype ι] (f : MvPowerSeries ι A) : ∃ g : ι → MvPowerSeries ι A,
    f = MvPowerSeries.C (constantCoeff f) + ∑ i, g i * X i ∧
      ∀ i d, coeff d (g i) = 0 ∨ coeff d (g i) = coeff (d + Finsupp.single i 1) f := by
  classical
  choose j hj using fun (d : ι →₀ ℕ) (h : d ≠ 0) => Finsupp.ne_iff.1 h
  obtain ⟨g, hg⟩ : ∃ g : ι → MvPowerSeries ι A, ∀ i d, coeff d (g i) =
      if ∀ h, j (d + Finsupp.single i 1) h = i then coeff (d + Finsupp.single i 1) f else 0 :=
    ⟨fun i d => if ∀ h, j (d + Finsupp.single i 1) h = i then coeff (d + Finsupp.single i 1) f else 0, fun _ _ => rfl⟩
  refine ⟨g, ?_, fun i d => by rw [hg]; split_ifs <;> simp⟩
  ext d
  by_cases hd : d = 0
  · simp [hd]
  have h1 : Finsupp.single (j d hd) 1 ≤ d := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (hj d hd))
  rw [map_add, coeff_C, if_neg hd, zero_add, map_sum, Finset.sum_eq_single (j d hd)]
  · rw [X, coeff_mul_monomial, if_pos h1, hg, tsub_add_cancel_of_le h1]; simp
  · intro i _ hi
    rw [X, coeff_mul_monomial]
    split_ifs with h
    · rw [hg, tsub_add_cancel_of_le h, if_neg fun e => hi (e hd).symm, zero_mul]
    · rfl
  · simp

theorem sub_C_mem [Finite ι] (f : MvPowerSeries ι A) :
    f - MvPowerSeries.C (constantCoeff f) ∈ Ideal.span (Set.range (X : ι → MvPowerSeries ι A)) := by
  have := Fintype.ofFinite ι
  obtain ⟨g, hg, -⟩ := exists_decomp f
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨g, eq_sub_of_add_eq' hg.symm⟩

theorem series_ext [Finite ι] (J : Ideal B) [IsHausdorff J B] {F F' : MvPowerSeries ι A →+* B} (hJ : ∀ i, F (X i) ∈ J)
    (hC : ∀ a, F (algebraMap A _ a) = F' (algebraMap A _ a)) (hX : ∀ i, F (X i) = F' (X i)) : F = F' :=
  ext_of_span J X (fun f => ⟨_, hC (constantCoeff f), sub_C_mem f⟩) hJ hX

theorem mem_pow_iff [Finite ι] (J : Ideal A) (n : ℕ) (f : MvPowerSeries ι A) :
    f ∈ J.comap (constantCoeff (σ := ι)) ^ n ↔ ∀ d, coeff d f ∈ J ^ (n - d.degree) := by
  classical
  have := Fintype.ofFinite ι
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    refine ⟨fun h d => ?_, fun h => ?_⟩
    · rw [pow_succ] at h
      refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
      rw [coeff_mul]
      refine Ideal.sum_mem _ fun e he => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 he, map_add]
      have h2 : coeff e.2 b ∈ J ^ (1 - e.2.degree) := by
        by_cases h0 : e.2.degree = 0
        · simpa [(Finsupp.degree_eq_zero_iff _).1 h0] using hb
        · simp [show 1 - e.2.degree = 0 by omega]
      exact Ideal.pow_le_pow_right (by omega) ((pow_add J _ _).ge (Ideal.mul_mem_mul ((ih a).1 ha e.1) h2))
    · obtain ⟨g, hf, hg⟩ := exists_decomp f
      rw [hf]
      refine add_mem ?_ (Ideal.sum_mem _ fun i _ => ?_)
      · refine Ideal.le_comap_pow (MvPowerSeries.C (σ := ι)) (K := J.comap (constantCoeff (σ := ι))) (n + 1)
          (Ideal.pow_right_mono (I := J) (fun a ha => by simpa) _ ?_)
        simpa using h 0
      · rw [pow_succ]
        refine Ideal.mul_mem_mul ((ih _).2 fun d => ?_) (by simp)
        rcases hg i d with e | e <;> rw [e]
        · exact zero_mem _
        · have := h (d + Finsupp.single i 1)
          rwa [AddMonoidHom.map_add Finsupp.degree, Finsupp.degree_single, Nat.add_sub_add_right] at this

instance isAdicComplete_series [Finite ι] (J : Ideal A) [IsAdicComplete J A] :
    IsAdicComplete (J.comap (constantCoeff (σ := ι))) (MvPowerSeries ι A) := by
  refine isAdicComplete_of (fun x hx => MvPowerSeries.ext fun d => eq_zero J fun n => ?_) fun f hf => ?_
  · simpa using (mem_pow_iff J _ x).1 (hx (n + d.degree)) d
  simp only [mem_pow_iff, map_sub] at hf ⊢
  choose L hL using fun d : ι →₀ ℕ => exists_lim J (fun n => coeff d (f (n + d.degree))) fun m n h => by
    simpa using hf (m + d.degree) (n + d.degree) (by omega) d
  refine ⟨L, fun n d => ?_⟩
  have := add_mem (hf n (n - d.degree + d.degree) (by omega) d) (hL d (n - d.degree))
  rwa [sub_add_sub_cancel] at this

theorem exists_eval [Finite ι] [Algebra A B] (I : Ideal B) [IsAdicComplete I B] (x : ι → B) (hx : ∀ i, x i ∈ I) :
    ∃ f : MvPowerSeries ι A →ₐ[A] B, ∀ i, f (X i) = x i := by
  let _ : UniformSpace A := ⊥
  let _ : WithIdeal B := ⟨I⟩
  obtain ⟨_, _⟩ := (IsAdic.isAdicComplete_iff (I := I) rfl).1 ‹_›
  have : ContinuousSMul A B := DiscreteTopology.instContinuousSMul A B
  have h : HasEval x := ⟨fun i => WithIdeal.isTopologicallyNilpotent_of_mem (hx i), by simp⟩
  exact ⟨aeval h, fun i => by rw [coe_aeval, eval₂_X]⟩

end ArtinSoluble.Iwasawa.Adic
