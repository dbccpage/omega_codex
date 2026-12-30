import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.Unmixed
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.DimensionCount
namespace ArtinSoluble.R.Divides
open IsLocalRing Iwasawa
variable {A B G Γ : Type} [CommRing A] [CommRing B] [CommGroup G] [TopologicalSpace G]
  [CommGroup Γ] [TopologicalSpace Γ] {p : ℕ} [hp : Fact p.Prime]

theorem sub_one_mem_of_isOfFinOrder [IsLocalRing A] {P : Ideal A} [hP : P.IsPrime] (hpP : (p : A) ∈ P)
    {x : A} (hx : x - 1 ∈ maximalIdeal A) (h : IsOfFinOrder x) : x - 1 ∈ P := by
  obtain ⟨k, hk, h⟩ := h.exists_pow_eq_one
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.ne' p hp.out.ne_one
  have : CharP (A ⧸ P) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (Ideal.Quotient.eq_zero_iff_mem.2 hpP)
  have : CharP (ResidueField A) p := (CharP.charP_iff_prime_eq_zero hp.out).2
    ((residue_eq_zero_iff _).2 (le_maximalIdeal_of_isPrime P hpP))
  have h1 : x ^ m - 1 ∈ P := hP.mem_of_pow_mem (p ^ a) (by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, sub_pow_char_pow, ← map_pow, ← pow_mul', h]
    simp)
  rw [← geom_sum_mul] at h1
  refine (hP.mem_or_mem h1).resolve_left fun h2 => hm ((CharP.cast_eq_zero_iff (ResidueField A) p m).1 ?_)
  have h3 := (residue_eq_zero_iff _).2 (le_maximalIdeal_of_isPrime P h2)
  have h4 : residue A x = 1 := Ideal.Quotient.eq.2 hx
  rw [map_sum] at h3
  simpa [h4] using h3

variable [IsFiniteZpModule p G] [IsFiniteZpModule p Γ] [IsMulTorsionFree Γ]
  [IsNoetherianRing A] [IsLocalRing A] [PComplete p A] [IsDomain A]
  [IsNoetherianRing B] [IsLocalRing B] [CharP B p] [IsDomain B]
  {r : A →+* B} (hr : Function.Surjective r) {u : A} (hu : RingHom.ker r = Ideal.span {u}) (hu0 : u ≠ 0)
  {π : G →ₜ* Γ} (hπ : Function.Surjective π)
include p hr hu hu0 hπ

theorem exists_cut : ∃ s : Finset (Iwasawa A G), (∀ a ∈ s, push B π (mapCoeff G r a) = 0) ∧
    (∀ P : Ideal (Iwasawa A G), P.IsPrime → (∀ a ∈ s, a ∈ P) → ∀ a, push B π (mapCoeff G r a) = 0 → a ∈ P) ∧
    ringKrullDim (Iwasawa B Γ) + s.card ≤ ringKrullDim (Iwasawa A G) := by
  classical
  have hru : r u = 0 := hu.ge (Ideal.mem_span_singleton_self u)
  obtain ⟨n, ⟨b⟩⟩ := IsFiniteZpModule.exists_basis (p := p) Γ
  choose g hg using fun i : Fin n => (b.surjective.comp hπ) (.ofAdd (Pi.single i 1))
  obtain ⟨N, _, e, -, hN⟩ := exists_split ((b : Γ →ₜ* Multiplicative (Fin n → ℤ_[p])).comp π) g hg
  replace hN : ∀ x, x ∈ N ↔ π x = 1 := fun x => (hN x).trans (map_eq_one_iff b b.injective)
  obtain ⟨k, e', he'⟩ := IsFiniteZpModule.exists_equiv (p := p) N
  obtain ⟨j, hj⟩ : ∃ j : Multiplicative (Fin k → ℤ_[p]) →ₜ* G, ∀ v, j v = e'.symm (1, v) :=
    ⟨⟨N.subtype.comp (e'.symm.toMonoidHom.comp (.inr _ _)),
      continuous_subtype_val.comp (e'.symm.continuous.comp (.prodMk_right _))⟩, fun _ => rfl⟩
  refine ⟨insert (algebraMap A _ u) (Finset.univ.image fun i => of A (j (.ofAdd (Pi.single i 1))) - 1),
    ?_, fun P _ hP a ha => ?_, ?_⟩
  · simp [hru, hj, (hN _).1 (Subtype.prop _)]
  · simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at hP
    have hpP : (p : Iwasawa A G) ∈ P := by
      rw [← map_natCast (algebraMap A _)]
      exact P.mem_of_dvd (map_dvd _ (Ideal.mem_span_singleton.1 (hu.le (by simp)))) hP.1
    have h1 : augIdeal A Set.univ ≤ P.comap (push A j) := by
      rw [← (dense_basis p (Fin k)).closure_eq, ← Subgroup.topologicalClosure_coe,
        augIdeal_topologicalClosure (p := p), augIdeal, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      simpa using hP.2 (Finset.mem_univ i)
    have h2 : RingHom.ker (push A π) ≤ P := by
      rw [ker_push (p := p), augIdeal, Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨⟨t, v⟩, h⟩ := e'.symm.surjective ⟨x, (hN x).2 hx⟩
      have : x = t.1.1 * j v := by
        rw [hj, ← he', ← Subgroup.coe_mul, ← map_mul]; simp [h]
      have h3 : of A (j v) - 1 ∈ P := by simpa using h1 (Ideal.subset_span ⟨v, trivial, rfl⟩)
      have h4 : of A t.1.1 - 1 ∈ P := sub_one_mem_of_isOfFinOrder hpP (of_sub_one_mem _)
        (((of A).comp N.subtype).isOfFinOrder t.2)
      simpa [this] using P.mul_sub_mul_mem h4 h3
    rw [push_mapCoeff, ← RingHom.mem_ker, ker_mapCoeff r (IsNoetherian.noetherian _), hu, Ideal.map_span,
      Set.image_singleton, Ideal.mem_span_singleton] at ha
    obtain ⟨c, hc⟩ := ha
    obtain ⟨c, rfl⟩ := push_surjective (p := p) hπ c
    exact (P.sub_mem_iff_left (P.mul_mem_right c hP.1)).1 (h2 (by simp [hc]))
  · have h1 := ringKrullDim_succ_le_of_surjective r hr (mem_nonZeroDivisors_of_ne_zero hu0) hru
    rw [ringKrullDim_eq_of_ringEquiv (coords B b).toRingEquiv, ringKrullDim_eq_of_ringEquiv
      (((pushEquiv A e).trans (prodEquiv A _ _)).toRingEquiv.trans
        (coords (Iwasawa A N) (.refl (Multiplicative (Fin n → ℤ_[p])))).toRingEquiv),
      CA.ringKrullDim_mvPowerSeries, CA.ringKrullDim_mvPowerSeries, (unmixed_iwasawa A e').2]
    grw [Finset.card_insert_le, Finset.card_image_le, ← h1]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_succ]
    exact le_of_eq (by abel)

variable [IsAdicComplete (maximalIdeal A) A] [IsAdicComplete (maximalIdeal B) B]

theorem exists_points {θ z : Iwasawa A G} (hθ : IsPrimitive θ) {q : Ideal (Iwasawa A G)} [hq' : q.IsPrime]
    (hq : ∀ a, a ∈ q ↔ θ ∣ a * z) :
    ∃ (y : Ideal (Iwasawa B Γ)) (x : Ideal (Iwasawa B G)), y.IsPrime ∧ x.IsPrime ∧ y.height ≤ 1 ∧
      x.height ≤ 1 ∧ q ≤ x.comap (mapCoeff G r) ∧ x ≤ y.comap (push B π) := by
  have : IsLocalHom r := .of_surjective r hr
  have hθ' : IsPrimitive (mapCoeff G r θ) := (isPrimitive_mapCoeff r).2 hθ
  have hθq : θ ∈ q := (hq θ).2 (dvd_mul_right _ _)
  have hs := mapCoeff_surjective (G := G) hr
  have hk : RingHom.ker (mapCoeff G r) = Ideal.span {algebraMap A _ u} := by
    rw [ker_mapCoeff r (IsNoetherian.noetherian _), hu, Ideal.map_span, Set.image_singleton]
  have hru : r u = 0 := hu.ge (Ideal.mem_span_singleton_self u)
  obtain ⟨s, h1, h2, h3⟩ := exists_cut hr hu hu0 hπ
  obtain ⟨y, hy, hqy, hy1⟩ := exists_specialises ((push B π).toRingHom.comp (mapCoeff G r))
    ((push_surjective (p := p) hπ).comp hs) s h1 h2 hq'.ne_top (h3.trans (dim_of_kills hθ hθq
      ⟨z, fun h => hq'.one_notMem ((hq 1).2 (by simpa)), fun a => (hq a).1⟩).le)
  obtain ⟨x, hx, hqx, hxy, w, hw⟩ := exists_between (θ := θ) (u := algebraMap A _ u) (z := z) (q := q)
    (y := y.comap ((push B π).toRingHom.comp (mapCoeff G r)))
    (by
      rintro a ⟨b, hb⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 (hk.le (hθ'.mem_nonZeroDivisors.1 (mapCoeff G r b)
        (by rw [← map_mul, ← hb]; simp [hru])))
      exact ⟨c, (mul_cancel_left_mem_nonZeroDivisors (algebraMap_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero hu0))).1 (by rw [hb]; ring)⟩)
    (by simp [hru]) (fun a => (hq a).1) (fun h => by
      obtain ⟨t, ht, h⟩ := mem_sat.1 h
      exact ht (hqy ((hq t).2 (Ideal.mem_span_singleton.1 h))))
  replace hw : ∀ a, a ∈ x ↔ mapCoeff G r θ ∣ mapCoeff G r a * mapCoeff G r w := fun a => by
    rw [hw, ← hk, ← Ideal.comap_map_of_surjective' _ hs, Ideal.map_span]
    simp [Ideal.mem_span_singleton]
  have hx' : (x.map (mapCoeff G r)).IsPrime :=
    Ideal.map_isPrime_of_surjective hs fun a ha => (hw a).2 (by simp [RingHom.mem_ker.1 ha])
  refine ⟨y, _, hy, hx', hy1, ?_, hqx.trans Ideal.le_comap_map, Ideal.map_le_iff_le_comap.2 hxy⟩
  obtain ⟨x', _, h4, h5⟩ := exists_height_le_one hx'.ne_top (dim_of_kills hθ'
    (Ideal.mem_map_of_mem _ (hqx hθq)) ⟨mapCoeff G r w, fun h => hx.one_notMem ((hw 1).2 (by simpa)),
      fun a ha => by
        obtain ⟨a, ha', rfl⟩ := (Ideal.mem_map_iff_of_surjective _ hs).1 ha
        exact (hw a).1 ha'⟩).le
  exact (Ideal.height_mono h4).trans h5

end ArtinSoluble.R.Divides
