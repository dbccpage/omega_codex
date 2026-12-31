import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Laurent
namespace ArtinAllFields.EF.MC.BoundaryRing₂
open IsLocalRing Function ArtinSoluble.CA
variable (R : Type) [CommRing R]

theorem dominate [IsDomain R] [IsLocalRing R] : ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (φ : R →+* V), Injective φ ∧ IsLocalHom φ :=
  let ⟨V, _, l⟩ := exists_factor_valuationRing (algebraMap R (FractionRing R))
  ⟨V, inferInstance, inferInstance, inferInstance, _, .symm ⟨l, fun _ _ e => IsFractionRing.injective R (FractionRing R) (congrArg Subtype.val e)⟩⟩

variable {R} in
theorem least [IsNoetherianRing R] {V ι : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Nonempty ι] (φ : R →+* V) (c : ι → R) : ∃ i, ∀ j, φ (c i) ∣ φ (c j) := by
  obtain ⟨_, ⟨i, rfl⟩, m⟩ := wellFounded_gt.has_min _ (Set.range_nonempty fun i => (Ideal.span {φ (c i)}).comap φ)
  exact ⟨i, fun j => (ValuationRing.dvd_total _ _).elim id fun d => Ideal.mem_span_singleton.1
    (((Ideal.comap_mono (Ideal.span_singleton_le_span_singleton.2 d)).eq_of_not_lt (m _ ⟨j, rfl⟩)).ge (x := c j) (Ideal.mem_span_singleton_self _))⟩

theorem archimedean [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] : ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (φ : R →+* V), Injective φ ∧
    ∀ b ≠ 0, maximalIdeal R ≤ ((Ideal.span {φ b} * maximalIdeal V).comap φ).radical := by
  obtain ⟨S, _, _, _, f, inj, a, ne, le⟩ : ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsNoetherianRing S) (f : R →+* S), Injective f ∧
      ∃ a : S, ¬ IsUnit a ∧ maximalIdeal R ≤ (Ideal.span {a}).comap f := by
    obtain ⟨V, _, _, _, φ, inj, l⟩ := dominate R
    obtain ⟨a, h⟩ := least φ (Subtype.val : maximalIdeal R → R)
    obtain ⟨n, x, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (maximalIdeal R))
    choose y hy using fun i => h ⟨x i, e.le (Submodule.subset_span ⟨i, rfl⟩)⟩
    let _ := φ.toAlgebra
    exact ⟨Algebra.adjoin R (.range y), inferInstance, inferInstance, isNoetherianRing_of_fg (Subalgebra.fg_def.2 ⟨_, Set.finite_range y, rfl⟩), algebraMap R _,
      fun _ _ e => inj (congrArg Subtype.val e), algebraMap R _ a, fun u => a.2 (l.1 _ (u.map (Subalgebra.val _))),
      e.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.mem_span_singleton.2 ⟨⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, Subtype.ext (hy i)⟩))⟩
  obtain ⟨P, m⟩ := Ideal.nonempty_minimalPrimes (Ideal.span_singleton_ne_top ne)
  have := m.1.1
  obtain ⟨V, _, _, _, φ, i, rfl⟩ : ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (φ : S →+* V), Injective φ ∧ (maximalIdeal V).comap φ = P := by
    obtain ⟨V, _, _, _, φ, i, l⟩ := dominate (Localization.AtPrime P)
    exact ⟨V, ‹_›, ‹_›, ‹_›, φ.comp (algebraMap S _), i.comp (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors), by
      rw [← Ideal.comap_comap, maximalIdeal_comap]; exact Localization.AtPrime.under_maximalIdeal⟩
  refine ⟨V, ‹_›, ‹_›, ‹_›, φ.comp f, i.comp inj, fun b n x k => ?_⟩
  rw [← Ideal.comap_radical, Ideal.radical_mul, Ideal.radical_eq_sInf]
  refine ⟨Ideal.mem_sInf.2 fun Q ⟨l, q⟩ => ((Ideal.comap_mono (f := φ) (le_maximalIdeal q.ne_top)).eq_of_not_lt fun lt => n (inj ?_)).ge (m.1.2 (le k)), Ideal.le_radical (m.1.2 (le k))⟩
  have := (Ideal.height_le_iff (n := 1)).1 (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ m) _ (q.comap φ) lt
  rw [Nat.cast_one, Order.lt_one_iff, Ideal.height_eq_zero_iff_eq_bot] at this
  exact (this.le (x := f b) (l (Ideal.mem_span_singleton_self _))).trans f.map_zero.symm

open 𝕆 in
theorem domain [IsDomain R] [IsCNL R] : IsDomain (𝕆 R) := by
  obtain ⟨V, _, _, _, φ, inj, h⟩ := archimedean R
  let J (b) := (Ideal.span {φ b} * maximalIdeal V).comap φ
  have mem {b r} : r ∈ J b ↔ ∃ z ∈ maximalIdeal V, φ b * z = φ r := Ideal.mem_span_singleton_mul
  have self {b} (n : b ≠ 0) : b ∉ J b := fun m => let ⟨z, m, e⟩ := mem.1 m; m ((mul_eq_left₀ ((map_ne_zero_iff φ inj).2 n)).1 e ▸ isUnit_one)
  have td {b} (n : b ≠ 0) (x : 𝕆 R) : ∃ a, ∀ k < a, coeff k x ∈ J b :=
    let ⟨e, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (h b n) (IsNoetherian.noetherian _); (tends x e).imp fun _ h k m => l (h k m)
  have top {x : 𝕆 R} (n : x ≠ 0) : ∃ i, coeff i x ≠ 0 ∧ (∀ k, φ (coeff i x) ∣ φ (coeff k x)) ∧ ∀ k < i, coeff k x ∈ J (coeff i x) := by
    have nz {i} (d : ∀ k, φ (coeff i x) ∣ φ (coeff k x)) : coeff i x ≠ 0 := fun z => n (ext_coeff₂ fun k => inj (by simpa [z, (lin k).map_zero] using d k))
    obtain ⟨j, d⟩ := least φ (coeff · x)
    obtain ⟨i, a, b⟩ := Int.exists_least_of_bdd (P := fun i => ∀ k, φ (coeff i x) ∣ φ (coeff k x))
      ((td (nz d) x).imp fun a t i e => not_lt.1 fun l => self (nz d) (Ideal.mem_of_dvd (Ideal.span _ * _) (e j) (t i l))) ⟨j, d⟩
    exact ⟨i, nz a, a, fun k l => let ⟨z, e⟩ := a k; mem.2 ⟨z, fun u => l.not_ge (b k fun m => e ▸ u.mul_right_dvd.2 (a m)), e.symm⟩⟩
  have mul {a b r s} (m : r ∈ J a) (d : φ b ∣ φ s) : r * s ∈ J (a * b) :=
    let ⟨z, m, e⟩ := mem.1 m; let ⟨w, f⟩ := d; mem.2 ⟨z * w, Ideal.mul_mem_right _ _ m, by simp only [map_mul, ← e, f]; ring⟩
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} z => ?_⟩
  by_contra! n
  obtain ⟨i, i0, i1, i2⟩ := top n.1
  obtain ⟨j, j0, j1, j2⟩ := top n.2
  have n := mul_ne_zero i0 j0
  obtain ⟨a, ha⟩ := td n x
  obtain ⟨b, hb⟩ := td n y
  have := coeffMul (a := min a i) (b := min b j) (fun k l => ha k (by omega)) (fun k l => hb k (by omega)) (i + j)
  rw [z, (lin _).map_zero, zero_sub, neg_mem_iff, ← Finset.add_sum_erase _ _ (a := i) (Finset.mem_Icc.2 (by omega)), add_sub_cancel_left] at this
  refine self n ((Ideal.add_mem_iff_left _ (sum_mem fun k m => ?_)).1 this)
  obtain l | l := (Finset.ne_of_mem_erase m).lt_or_gt
  · exact mul (i2 k l) (j1 _)
  · rw [mul_comm, mul_comm (coeff k x)]; exact mul (j2 _ (by omega)) (i1 _)

end ArtinAllFields.EF.MC.BoundaryRing₂
