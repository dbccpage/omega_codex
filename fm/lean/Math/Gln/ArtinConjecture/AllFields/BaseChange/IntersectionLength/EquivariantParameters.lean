import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.LocalRing
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.LinearSystem
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]

namespace CutAux
variable {κ σ : Type} [CommRing κ] [PComplete p κ] {t : σ → Γ} (ht : Dense (Subgroup.closure (Set.range t) : Set Γ))

theorem of_div_mem (I : Ideal (Iwasawa κ Γ)) (x y : Γ) :
    of κ (x / y) - 1 ∈ I ↔ Ideal.Quotient.mk I (of κ x) = Ideal.Quotient.mk I (of κ y) := by
  rw [← Ideal.mul_unit_mem_iff_mem I ((Group.isUnit y).map (of κ)), sub_one_mul, ← map_mul, div_mul_cancel, Ideal.Quotient.eq]

include p ht
theorem mem_of_dense (φ : Γ →* Γ) {I : Ideal (Iwasawa κ Γ)} (h : ∀ i, of κ (φ (t i)) - 1 ∈ I) (x : Γ) : of κ (φ x) - 1 ∈ I := by
  have : augIdeal κ (φ '' Set.range t) ≤ I := augIdeal_le.2 (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact h i)
  rw [← augIdeal_topologicalClosure, ← MonoidHom.map_closure] at this
  exact this (of_sub_one_mem_augIdeal (map_mem_closure (IsFiniteZpModule.continuous φ) (ht x) fun y hy => ⟨y, hy, rfl⟩))

theorem exists_poly_approx [Finite σ] {I : Ideal (Iwasawa κ Γ)} (h : ∀ i, of κ (t i) - 1 ∈ I) (M : ℕ) (x : Iwasawa κ Γ) :
    ∃ f : MvPolynomial σ κ, MvPolynomial.aeval (fun i => of κ (t i) - 1) f - x ∈ I ^ M := by
  have := Fintype.ofFinite σ
  induction M generalizing x with
  | zero => simp
  | succ M ih =>
    choose f hf using ih
    have : RingHom.ker (aug κ Γ) ≤ Ideal.span (Set.range fun i => of κ (t i) - 1) := by
      rw [ker_aug, augIdeal_le]
      exact fun g _ => mem_of_dense ht (MonoidHom.id Γ) (fun i => Ideal.subset_span (Set.mem_range_self i)) g
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 (this (x := x - algebraMap κ _ (aug κ Γ x)) (by simp))
    refine ⟨.C (aug κ Γ x) + ∑ i, f (c i) * .X i, ?_⟩
    rw [pow_succ]
    convert sum_mem (t := Finset.univ) fun i _ => Ideal.mul_mem_mul (hf (c i)) (h i) using 1
    simp only [sub_mul, Finset.sum_sub_distrib, hc, map_add, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    ring
end CutAux
open CutAux

theorem exists_equivariant_params {κ σ : Type} [Field κ] [Infinite κ] [CharP κ p] [Finite σ] {n D : ℕ} (g : Γ →ₜ* Γ)
    (hg : ∀ x, (⇑g)^[p ^ n] x = x) {t : σ → Γ} (ht : Dense (Subgroup.closure (Set.range t) : Set Γ)) {J : Ideal (Iwasawa κ Γ)}
    (h : ∀ k ≤ n, ∃ R, Cuts (J ⊔ augIdeal κ (Set.range fun x => (⇑g)^[p ^ k] x / x)) (p ^ k * D) R)
    (h₀ : Fin D → Iwasawa κ Γ) (M : ℕ) :
    ∃ f : Fin D → MvPolynomial σ κ, (∀ j, MvPolynomial.aeval (fun i => of κ (t i)) (f j) - h₀ j ∈ maximalIdeal _ ^ M) ∧
      maximalIdeal _ ≤ (J ⊔ Ideal.span (Set.range fun x : ℕ × Fin D =>
        MvPolynomial.aeval (fun i => of κ ((⇑g)^[x.1] (t i))) (f x.2))).radical := by
  have hp : p.Prime := Fact.out
  have hm (x : Γ) : of κ x - 1 ∈ maximalIdeal _ := by rw [maximalIdeal_eq]; exact of_sub_one_mem_adicIdeal _ _
  let G (a : ℕ) : Γ →* Γ := MonoidHom.mk' (⇑g)^[a] (iterate_map_mul g a)
  choose f₀ hf₀ using fun j => exists_poly_approx ht (fun i => hm _) M (h₀ j)
  obtain ⟨f, hf, hr⟩ := exists_common_params (I := J) (D := D) (fun (a : Fin (p ^ n)) i => of κ ((⇑g)^[a] (t i)) - 1) (fun _ _ => hm _) (fun 𝔭 h𝔭 hJ => by
    rw [← exists_cuts_iff]
    by_cases hmax : maximalIdeal _ ≤ 𝔭
    · exact ⟨1, (cuts_zero_one.2 hmax).mono le_rfl (Nat.zero_le _) le_rfl⟩
    let χ (x : Γ) := Ideal.Quotient.mk 𝔭 (of κ x)
    let T (ψ : Γ → Iwasawa κ Γ ⧸ 𝔭) := ψ ∘ g
    have hT (a : ℕ) : T^[a] χ = fun x => χ ((⇑g)^[a] x) := by
      induction a with
      | zero => rfl
      | succ a ih => rw [Function.iterate_succ_apply', ih]; rfl
    have hper : Function.IsPeriodicPt T (p ^ n) χ := (hT _).trans (by simp only [hg])
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).1 hper.minimalPeriod_dvd
    have hkn := Nat.pow_le_pow_right hp.pos hk
    refine (h k hk).imp fun R hR => hR.mono (sup_le hJ (augIdeal_le.2 ?_)) ?_ le_rfl
    · rintro _ ⟨x, rfl⟩
      have := Function.iterate_minimalPeriod (f := T) (x := χ)
      rw [e, hT] at this
      exact (of_div_mem _ _ _).2 (congrFun this x)
    rw [mul_comm]
    refine Nat.mul_le_mul_left _ ((Set.ncard_Iio_nat (p ^ k)).ge.trans (Set.ncard_le_ncard_of_injOn
      (fun a i => Ideal.Quotient.mk 𝔭 (of κ ((⇑g)^[a] (t i)) - 1)) (fun a ha => ?_) (fun a ha b hb hab => ?_) (Set.finite_range _).diff))
    · have ha : a < p ^ n := lt_of_lt_of_le ha hkn
      refine ⟨⟨⟨a, ha⟩, rfl⟩, fun h0 => hmax ?_⟩
      rw [maximalIdeal_eq, adicIdeal, maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq, augIdeal_le]
      intro x _
      rw [← hg x, ← Nat.add_sub_cancel' ha.le, Function.iterate_add_apply]
      exact mem_of_dense ht (G a) (fun i => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun h0 i)) _
    · rw [← e] at ha hb
      refine Function.iterate_injOn_Iio_minimalPeriod ha hb ?_
      simp only [hT]
      funext x
      refine (of_div_mem _ _ _).1 (mem_of_dense ht (G a / G b) (fun i => (of_div_mem _ _ _).2 ?_) x)
      simpa [G] using congrFun hab i) f₀ M
  have e (y : σ → Iwasawa κ Γ) (F : MvPolynomial σ κ) :
      MvPolynomial.aeval y (MvPolynomial.bind₁ (fun i => .X i - 1) F) = MvPolynomial.aeval (fun i => y i - 1) F := by
    simp [MvPolynomial.aeval_bind₁]
  refine ⟨fun j => MvPolynomial.bind₁ (fun i => .X i - 1) (f j), fun j => ?_,
    hr.trans (Ideal.radical_mono (sup_le_sup_left (Ideal.span_mono ?_) _))⟩
  · have := pow_le_comap (J' := maximalIdeal _) (f := (MvPolynomial.aeval (R := κ) fun i => of κ (t i) - 1).toRingHom)
      (by rw [CA.map_span_range, CA.span_range_le]; intro i; simpa using hm (t i)) M (hf j)
    simpa [e] using add_mem (Ideal.mem_comap.1 this) (hf₀ j)
  · rintro _ ⟨x, rfl⟩
    exact ⟨(x.1, x.2), e _ _⟩

end ArtinAllFields.BaseChange₃
