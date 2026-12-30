import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.GeneratorOrder
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

theorem ord_gen {L : Type} [Field L] [NumberField L] {R : Type} [CommRing R] [IsDedekindDomain R] (f : R →+* 𝓞 L)
    (hf : Function.Injective f) (q : HeightOneSpectrum (𝓞 L)) (hq : ¬ q.asIdeal ∣ differentIdeal ℤ (𝓞 L))
    (α : R) (h : ℕ) (P : Ideal R) (hP : P.IsMaximal) (hα : Ideal.span {α} = P ^ h) :
    -(WithZero.log (q.valuation L ((f α : 𝓞 L) : L))) = if P = q.asIdeal.comap f then (h : ℤ) else 0 := by
  have key : ∀ n : ℕ, f α ∈ q.asIdeal ^ n → f α ∉ q.asIdeal ^ (n + 1) →
      -(WithZero.log (q.valuation L ((f α : 𝓞 L) : L))) = (n : ℤ) := by
    intro n h1 h2
    have h0 : f α ≠ 0 := fun e => h2 (e ▸ zero_mem _)
    rw [show ((f α : 𝓞 L) : L) = algebraMap (𝓞 L) L (f α) from rfl, HeightOneSpectrum.valuation_of_algebraMap]
    rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem] at h1 h2
    have hne := q.intValuation_ne_zero (f α) h0
    obtain ⟨m, hm⟩ : ∃ m : ℤ, q.intValuation (f α) = WithZero.exp m := ⟨_, (WithZero.exp_log hne).symm⟩
    rw [hm, WithZero.exp_le_exp] at h1 h2
    rw [hm, WithZero.log_exp]
    push_cast at h2
    omega
  have hspan : Ideal.span {f α} = P.map f ^ h := by
    rw [← Ideal.map_pow, ← hα, Ideal.map_span, Set.image_singleton]
  split_ifs with hc
  · have hle : P.map f ≤ q.asIdeal := Ideal.map_le_iff_le_comap.2 hc.le
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hle
    have hnJ : ¬ q.asIdeal ∣ J := by
      rintro ⟨J', rfl⟩
      haveI : q.asIdeal.IsMaximal := q.isMaximal
      haveI : (q.asIdeal.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ q.asIdeal
      have hmap : (q.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 L)) ≤ P.map f := by
        refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
        rw [Ideal.mem_comap, show algebraMap ℤ (𝓞 L) x = f (x : R) by simp]
        refine Ideal.mem_map_of_mem f ?_
        rw [hc, Ideal.mem_comap]
        simpa using hx
      have h2 : q.asIdeal ^ 2 ∣ (q.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 L)) :=
        Dvd.dvd.trans ⟨J', by rw [hJ]; ring⟩ (Ideal.dvd_iff_le.2 hmap)
      have h3 := pow_sub_one_dvd_differentIdeal ℤ q.asIdeal 2 (p := q.asIdeal.under ℤ)
        (fun e => q.ne_bot (Ideal.eq_bot_of_comap_eq_bot e)) h2
      exact hq (by simpa using h3)
    refine key h ?_ ?_
    · rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, hspan, hJ, mul_pow]
      exact dvd_mul_right _ _
    · rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le, hspan, hJ, mul_pow, pow_succ]
      intro hd
      exact hnJ (q.prime.dvd_of_dvd_pow (Dvd.dvd.trans (dvd_refl _) ((mul_dvd_mul_iff_left (pow_ne_zero _ q.ne_bot)).1 hd)))
  · have hn : f α ∉ q.asIdeal := by
      intro hm
      haveI := q.isPrime
      have h1 : P ^ h ≤ q.asIdeal.comap f := by rw [← hα, Ideal.span_singleton_le_iff_mem]; exact hm
      exact hc (hP.eq_of_le (Ideal.IsPrime.ne_top inferInstance) (Ideal.IsPrime.le_of_pow_le h1))
    exact_mod_cast key 0 (by simp) (by simpa using hn)

theorem mem_range_sigma {p : ℕ} [Fact p.Prime] (σ : Qb →+* Ql p) {x : Ql p} (hx : IsIntegral ℚ x) : x ∈ Set.range σ := by
  have h1 : x ∈ (minpoly ℚ x).rootSet (Ql p) := by
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hx, minpoly.aeval ℚ x⟩
  rw [← Polynomial.Splits.image_rootSet (IsAlgClosed.splits _) σ.toRatAlgHom] at h1
  obtain ⟨y, _, rfl⟩ := h1
  exact ⟨y, rfl⟩

end ArtinGaloisProofs.GeneratorOrder

namespace ArtinGalois.Fam.FrobeniusPowerValuation
open ArtinGaloisProofs.GeneratorOrder DworkFamily.St

theorem ordAt2_holds : ArtinGalois.Fam.FrobeniusPowerValuation.OrdAt2 := by
  unfold ArtinGalois.Fam.FrobeniusPowerValuation.OrdAt2
  intro p _ σ E hE k hk c
  let σ' : Qb →ₐ[ℚ] Ql p := σ.toRatAlgHom
  let E' : IntermediateField ℚ Qb := (E.comap σ).toIntermediateField fun r => by simp
  let g : E' →ₗ[ℚ] E :=
    { toFun := fun x => ⟨σ x, x.2⟩
      map_add' := fun x y => Subtype.ext (map_add σ _ _)
      map_smul' := fun r x => Subtype.ext (by simp [Algebra.smul_def]) }
  haveI : FiniteDimensional ℚ E' := FiniteDimensional.of_injective g fun x y e => Subtype.ext (σ.injective (congrArg Subtype.val e))
  let ck : IntermediateField ℚ Qb := k.map (c : Qb →ₐ[ℚ] Qb)
  let L' : IntermediateField ℚ Qb := E' ⊔ k ⊔ ck
  haveI : FiniteDimensional ℚ L' := inferInstance
  haveI : NumberField L' := ⟨⟩
  haveI : NumberField k := ⟨⟩
  let DD := differentIdeal ℤ (𝓞 L')
  have hD : DD ≠ ⊥ := differentIdeal_ne_bot
  refine ⟨{Ideal.absNorm DD}, ?_, fun Q hQ hS => ?_⟩
  · rw [Finset.mem_singleton]
    exact fun e => hD (Ideal.absNorm_eq_zero_iff.1 e.symm)
  haveI := hQ
  haveI : (Q.under (𝓞 L')).IsMaximal := Ideal.IsMaximal.under _ Q
  let q : HeightOneSpectrum (𝓞 L') := ⟨Q.under (𝓞 L'), inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField L')⟩
  have hq : ¬ q.asIdeal ∣ DD := fun hd => by
    refine hS _ (Finset.mem_singleton_self _) ?_
    have h1 : ((Ideal.absNorm DD : ℕ) : 𝓞 L') ∈ Q.under (𝓞 L') := Ideal.dvd_iff_le.1 hd (Ideal.absNorm_mem DD)
    simpa [Ideal.mem_comap] using h1
  let i : L' →+* Ql p := σ.comp (algebraMap L' Qb)
  let v : Ql p → ℤ := fun x => -(WithZero.log (q.valuation L' (Function.invFun i x)))
  have hv : ∀ y : L', v (i y) = -(WithZero.log (q.valuation L' y)) := fun y => by
    simp only [v, Function.leftInverse_invFun i.injective y]
  refine ⟨i.fieldRange, v, ?_, ?_, ?_, ?_⟩
  · intro x hx
    haveI := hE
    have hxi : IsIntegral ℚ x := by
      simpa using (IsIntegral.of_finite ℚ (⟨x, hx⟩ : E)).map (E.subtype.toRatAlgHom)
    obtain ⟨y, rfl⟩ := mem_range_sigma σ hxi
    exact ⟨⟨y, le_sup_left (a := E' ⊔ k) (b := ck) (le_sup_left (a := E') (b := k) hx)⟩, rfl⟩
  · intro x
    exact ⟨⟨⟨x, le_sup_left (a := E' ⊔ k) (b := ck) (le_sup_right (a := E') (b := k) x.2)⟩, rfl⟩,
      ⟨⟨c x, le_sup_right (a := E' ⊔ k) (b := ck) ⟨x, x.2, rfl⟩⟩, rfl⟩⟩
  · rintro a ⟨a, rfl⟩ b ⟨b, rfl⟩ ha hb
    rw [← map_mul, hv, hv, hv, map_mul, WithZero.log_mul]
    · ring
    · exact (Valuation.ne_zero_iff _).2 fun e => ha (by rw [e, map_zero])
    · exact (Valuation.ne_zero_iff _).2 fun e => hb (by rw [e, map_zero])
  · intro α h Q' hQ' hα
    haveI := hQ'
    let f1 : k →+* L' := (IntermediateField.inclusion (le_sup_right.trans le_sup_left : k ≤ L')).toRingHom
    let f2 : k →+* L' := ((c : Qb →ₐ[ℚ] Qb).toRingHom.comp (algebraMap k Qb)).codRestrict L'
      fun x => le_sup_right (a := E' ⊔ k) (b := ck) ⟨x, x.2, rfl⟩
    have inj : ∀ f : k →+* L', Function.Injective (RingOfIntegers.mapRingHom f) := fun f x y e =>
      RingOfIntegers.ext (f.injective (congrArg (fun z : 𝓞 L' => (z : L')) e))
    have hPm : (Q'.under (𝓞 k)).IsMaximal := Ideal.IsMaximal.under _ Q'
    have c1 : q.asIdeal.comap (RingOfIntegers.mapRingHom f1) = Q.under (𝓞 k) := rfl
    have c2 : q.asIdeal.comap (RingOfIntegers.mapRingHom f2) = (c⁻¹ • Q).under (𝓞 k) := by
      ext x
      exact (Ideal.mem_inv_pointwise_smul_iff (a := c) (S := Q) (x := algebraMap (𝓞 k) Zb x)).symm
    constructor
    · rw [← c1, ← ord_gen (RingOfIntegers.mapRingHom f1) (inj f1) q hq α h _ hPm hα, ← hv]
      rfl
    · rw [← c2, ← ord_gen (RingOfIntegers.mapRingHom f2) (inj f2) q hq α h _ hPm hα, ← hv]
      rfl

end ArtinGalois.Fam.FrobeniusPowerValuation
