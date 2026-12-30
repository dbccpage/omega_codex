import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Module Finset IsDedekindDomain

namespace NumberField

variable {F : Type*} [Field F] [NumberField F] {l : ℕ}

theorem exists_label_injOn_primesOver (hl : finrank ℚ F ≤ 2 ^ l) (p : Ideal ℤ)
    (prime : p.IsPrime) :
    ∃ label : Ideal (𝓞 F) → Finset (Fin l), Set.InjOn label (p.primesOver (𝓞 F)) := by
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) p).fintype
  have card_le := calc Fintype.card (p.primesOver (𝓞 F))
    _ ≤ ∑ q : p.primesOver (𝓞 F), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
        rw [Fintype.card_eq_sum_ones]
        exact sum_le_sum fun q _ => mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)
    _ ≤ 2 ^ l := by rwa [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]
  obtain ⟨f⟩ : Nonempty (p.primesOver (𝓞 F) ↪ Finset (Fin l)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_finset, Fintype.card_fin])
  exact Set.exists_injOn_iff_injective.2 ⟨f, f.injective⟩

variable (hl : finrank ℚ F ≤ 2 ^ l) {I : Ideal (𝓞 F)} (hI : I ≠ 0)
include hl hI

theorem exists_generators_mod_radical : ∃ g : Option (Fin l) → 𝓞 F,
    ∀ x, ∃ r ∈ Algebra.adjoin ℤ (Set.range g), x - r ∈ I.radical := by
  let S := {v : HeightOneSpectrum (𝓞 F) | v.asIdeal ∣ I}
  have : Finite S := Ideal.finite_factors hI
  let _ (v : S) := Ideal.Quotient.field v.1.asIdeal
  choose θ primitive using fun v : S => IsCyclic.exists_monoid_generator (α := (𝓞 F ⧸ v.1.asIdeal)ˣ)
  choose! labels injective using exists_label_injOn_primesOver hl
  let label (v : S) := labels (v.1.asIdeal.under ℤ) v.1.asIdeal
  choose g hg using fun j : Option (Fin l) => Ideal.pi_quotient_surjective
    (fun v w ne => v.1.isCoprime_of_ne w.1 (Subtype.coe_ne_coe.2 ne))
    fun v : S => j.elim (θ v) fun j => if j ∈ label v then 1 else 0
  have bit_iff (v : S) (j : Fin l) : j ∈ label v ↔ g j - 1 ∈ v.1.asIdeal := by
    simp [← Ideal.Quotient.eq, hg]
  let R := Algebra.adjoin ℤ (Set.range g)
  have g_mem (j) : g j ∈ R := Algebra.subset_adjoin (by simp)
  have : Algebra.IsIntegral R (𝓞 F) := .tower_top ℤ
  have coprime (v w : S) (ne : v ≠ w) : IsCoprime (v.1.asIdeal.under R) (w.1.asIdeal.under R) := by
    refine Ideal.isCoprime_of_isMaximal fun eq => ne ?_
    have mem_iff {r : 𝓞 F} (hr : r ∈ R) : r ∈ v.1.asIdeal ↔ r ∈ w.1.asIdeal :=
      SetLike.ext_iff.1 eq ⟨r, hr⟩
    have under_eq : v.1.asIdeal.under ℤ = w.1.asIdeal.under ℤ := by
      simpa only [Ideal.under_under] using congr(Ideal.under ℤ $eq)
    have label_eq : label v = label w := Finset.ext fun j => by
      rw [bit_iff, bit_iff, mem_iff (sub_mem (g_mem _) (one_mem R))]
    ext : 2
    exact injective _ (w.1.isPrime.under ℤ _) ⟨v.1.isPrime, ⟨under_eq.symm⟩⟩ ⟨w.1.isPrime, ⟨rfl⟩⟩
      (by simpa only [label, under_eq] using label_eq)
  refine ⟨g, fun x => ?_⟩
  have onto (v : S) : ∃ r : R, x - r ∈ v.1.asIdeal := by
    by_cases hx : x ∈ v.1.asIdeal
    · exact ⟨0, by simpa⟩
    obtain ⟨n, hn⟩ := primitive v (.mk0 _ (mt Ideal.Quotient.eq_zero_iff_mem.1 hx))
    refine ⟨⟨g none ^ n, pow_mem (g_mem none) n⟩, Ideal.Quotient.eq.1 ?_⟩
    simpa [hg] using congrArg Units.val hn.symm
  choose r hr using onto
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : R, ∀ v, r₀ - r v ∈ v.1.asIdeal.under R :=
    Ideal.exists_forall_sub_mem_ideal coprime r
  refine ⟨r₀, r₀.2, I.radical_eq_sInf.ge (Ideal.mem_sInf.2 fun {v} ⟨le, prime⟩ => ?_)⟩
  let w : S := ⟨⟨v, prime, ne_bot_of_le_ne_bot hI le⟩, Ideal.dvd_iff_le.2 le⟩
  simpa using sub_mem (hr w) (hr₀ w)

theorem exists_card_le_generators_mod_ideal :
    ∃ s : Finset (𝓞 F), #s ≤ l + 2 ∧ ∀ x, ∃ r ∈ Algebra.adjoin ℤ (s : Set (𝓞 F)), x - r ∈ I := by
  classical
  obtain ⟨g, onto⟩ := exists_generators_mod_radical hl hI
  obtain ⟨ϖ, radical_eq⟩ : ∃ ϖ, I ⊔ Ideal.span {ϖ} = I.radical :=
    exists_sup_span_eq Ideal.le_radical hI
  let s := insert ϖ (univ.image g)
  let R := Algebra.adjoin ℤ (s : Set (𝓞 F))
  have ϖ_mem : ϖ ∈ R := Algebra.subset_adjoin (by simp [s])
  have expand (n x) : ∃ r ∈ R, ∃ y, x - r - y * ϖ ^ n ∈ I := by
    induction n with
    | zero => exact ⟨0, zero_mem R, x, by simp⟩
    | succ n ih =>
      obtain ⟨r, hr, y, mem⟩ := ih
      obtain ⟨r', hr', digit⟩ := onto y
      obtain ⟨y', z, hz, eq⟩ : ∃ y', ∃ z ∈ I, y' * ϖ + z = y - r' := by
        rwa [← Ideal.mem_span_singleton_sup, sup_comm, radical_eq]
      replace hr' : r' ∈ R := Algebra.adjoin_mono (by simp [s]) hr'
      refine ⟨r + r' * ϖ ^ n, add_mem hr (mul_mem hr' (pow_mem ϖ_mem n)), y', ?_⟩
      convert add_mem mem (I.mul_mem_right (ϖ ^ n) hz) using 1
      linear_combination -ϖ ^ n * eq
  obtain ⟨n, hn⟩ : ϖ ∈ I.radical :=
    radical_eq.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self ϖ))
  refine ⟨s, by grw [card_insert_le, card_image_le]; simp, fun x => ?_⟩
  obtain ⟨r, hr, y, mem⟩ := expand n x
  exact ⟨r, hr, by simpa using add_mem mem (I.mul_mem_left y hn)⟩

omit hI in
theorem adjoin_le_of_pow_mem {V : ℕ → Submodule ℤ (𝓞 F)} [SetLike.GradedMonoid V]
    {s : Finset (𝓞 F)} (powers : ∀ g ∈ s, ∀ i < 2 ^ l, g ^ i ∈ V l) :
    (Algebra.adjoin ℤ s).toSubmodule ≤ V (#s * l) := by
  classical
  induction s using Finset.induction with
  | empty => simpa [Algebra.toSubmodule_bot] using SetLike.one_mem_graded V
  | insert g s notMem ih =>
    rw [forall_mem_insert] at powers
    have degree_le : (minpoly ℤ g).natDegree ≤ 2 ^ l :=
      (minpoly.natDegree_le g).trans ((RingOfIntegers.rank F).trans_le hl)
    have single : (Algebra.adjoin ℤ {g}).toSubmodule ≤ V l := by
      rw [← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic g.isIntegral)
        (minpoly.aeval ℤ g)]
      simpa [Submodule.span_le] using! fun i hi => powers.1 i (hi.trans_le degree_le)
    rw [coe_insert, ← Set.union_singleton, Algebra.adjoin_union_coe_submodule,
      card_insert_of_notMem notMem, add_one_mul]
    exact Submodule.mul_le.2 fun _ hx _ hy => SetLike.mul_mem_graded (ih powers.2 hx) (single hy)

end NumberField
