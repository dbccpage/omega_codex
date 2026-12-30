import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.CommonPrime

namespace CellEstimates.HeckeCongruences
open Cardinal

lemma exists_iota (p : ℕ) [Fact p.Prime] : Nonempty (PadicAlgCl p ≃+* ℂ) := by
  have h1 : #ℚ_[p] ≤ 𝔠 := by
    refine le_trans (mk_quotient_le (s := CauSeq.equiv)) (le_trans (mk_subtype_le _) ?_)
    simp
  have h2 : 𝔠 ≤ #(PadicAlgCl p) := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
    (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)
  have h3 : #(PadicAlgCl p) ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le h1 aleph0_le_continuum)
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_le h2) ?_
  rw [← Cardinal.eq, le_antisymm h3 h2, Cardinal.mk_complex]

lemma common_field (p : ℕ) (hp : p.Prime) (K₁ K₂ : Type) [Field K₁] [Field K₂]
    (h1 : (p : K₁) = 0) (h2 : (p : K₂) = 0) (hint : (Int.castRingHom K₂).IsIntegral) :
    Nonempty (K₂ →+* AlgebraicClosure K₁) := by
  haveI := Fact.mk hp
  haveI : CharP K₁ p := (CharP.charP_iff_prime_eq_zero hp).mpr h1
  haveI : CharP K₂ p := (CharP.charP_iff_prime_eq_zero hp).mpr h2
  letI := ZMod.algebra (AlgebraicClosure K₁) p
  letI := ZMod.algebra K₂ p
  haveI : Algebra.IsIntegral (ZMod p) K₂ := ⟨fun z =>
    RingHom.IsIntegralElem.of_comp (f := Int.castRingHom (ZMod p)) (g := algebraMap _ K₂) (by
      rw [RingHom.ext_int (RingHom.comp _ _) (Int.castRingHom K₂)]; exact hint z)⟩
  exact ⟨(IsAlgClosed.lift : K₂ →ₐ[ZMod p] AlgebraicClosure K₁).toRingHom⟩

abbrev AlgebraicIntegers₆ : Type := integralClosure ℤ ℂ

lemma isIntegral_intCast_algebraicIntegers : (Int.castRingHom AlgebraicIntegers₆).IsIntegral := fun z => by
  rw [RingHom.ext_int (Int.castRingHom AlgebraicIntegers₆) (algebraMap ℤ _)]
  exact integralClosure.isIntegral z

lemma iff_of_le {l L : Ideal AlgebraicIntegers₆} (hl : l.IsMaximal) (hL : L.IsMaximal) (χ : AlgebraicIntegers₆ →+* ℂ)
    (h : ∀ a ∈ l, ∃ z ∈ L, (z : ℂ) = χ a) (a : AlgebraicIntegers₆) : a ∈ l ↔ ∃ z ∈ L, (z : ℂ) = χ a := by
  let χ₀ : AlgebraicIntegers₆ →+* AlgebraicIntegers₆ := χ.codRestrict _ fun x => int_map χ (isIntegral_intCast_algebraicIntegers x)
  have key : ∀ a, a ∈ L.comap χ₀ ↔ ∃ z ∈ L, (z : ℂ) = χ a := fun a =>
    ⟨fun h => ⟨_, h, rfl⟩, fun ⟨z, hz, e⟩ => by
      have : z = χ₀ a := Subtype.ext e
      rwa [this] at hz⟩
  rw [← key, hl.eq_of_le (Ideal.comap_ne_top χ₀ hL.ne_top) fun a ha => (key a).mpr (h a ha)]

theorem iotaInduces : IotaInduces := by
  intro l hl
  have hP : (l.comap (algebraMap ℤ AlgebraicIntegers₆)).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal l
  have hP0 : l.comap (algebraMap ℤ AlgebraicIntegers₆) ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hP
    Int.not_isField
  have hg := Submodule.IsPrincipal.prime_generator_of_isPrime _ hP0
  have hgm := Submodule.IsPrincipal.generator_mem (l.comap (algebraMap ℤ AlgebraicIntegers₆))
  generalize Submodule.IsPrincipal.generator (l.comap (algebraMap ℤ AlgebraicIntegers₆)) = g at hg hgm
  have hp : g.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hg
  have hpl : ((g.natAbs : ℕ) : AlgebraicIntegers₆) ∈ l := by
    have h1 : ((g.natAbs : ℕ) : ℤ) ∈ l.comap (algebraMap ℤ AlgebraicIntegers₆) :=
      Ideal.mem_of_dvd _ (Int.dvd_natAbs.mpr dvd_rfl) hgm
    simpa only [Ideal.mem_comap, map_natCast] using h1
  generalize g.natAbs = p at hp hpl
  haveI := Fact.mk hp
  obtain ⟨ι₀⟩ := exists_iota p
  let v : Valuation (PadicAlgCl p) NNReal := Valued.v
  have hv : ∀ z : AlgebraicIntegers₆, v (ι₀.symm z) ≤ 1 := fun z => by
    have h1 : IsIntegral ℤ (ι₀.symm z) := map_isIntegral_int ι₀.symm z.2
    exact (Valuation.integer.integers v).mem_of_integral h1.tower_top
  let l₀ : Ideal AlgebraicIntegers₆ :=
    { carrier := {z | v (ι₀.symm z) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, map_add] at *
        exact v.map_add_lt ha hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at *
        exact mul_lt_one_of_nonneg_of_lt_one_right (hv c) bot_le ha }
  have hm : ∀ z, z ∈ l₀ ↔ v (ι₀.symm z) < 1 := fun z => Iff.rfl
  have hpl₀ : (p : AlgebraicIntegers₆) ∈ l₀ := by
    rw [hm, SubringClass.coe_natCast, map_natCast, PadicAlgCl.valuation_p, one_div]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hprime : l₀.IsPrime := by
    refine ⟨fun h => ?_, fun {a b} h => ?_⟩
    · have : (1 : AlgebraicIntegers₆) ∈ l₀ := h ▸ Submodule.mem_top
      simp [hm] at this
    · by_contra hc
      rw [not_or, hm, hm, not_lt, not_lt] at hc
      rw [hm, Subalgebra.coe_mul, map_mul, map_mul, le_antisymm (hv a) hc.1,
        le_antisymm (hv b) hc.2] at h
      simp at h
  haveI := Ring.DimensionLEOne.of_isIntegral ℤ AlgebraicIntegers₆
  haveI hl₀ : l₀.IsMaximal := hprime.isMaximal fun h => by
    rw [h, Ideal.mem_bot] at hpl₀
    exact hp.ne_zero (by exact_mod_cast hpl₀)
  letI := Ideal.Quotient.field l
  letI := Ideal.Quotient.field l₀
  obtain ⟨f⟩ := common_field p hp (AlgebraicIntegers₆ ⧸ l) (AlgebraicIntegers₆ ⧸ l₀)
    (by rw [← map_natCast (Ideal.Quotient.mk l)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpl)
    (by rw [← map_natCast (Ideal.Quotient.mk l₀)]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hpl₀)
    (fun x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact int_map _ (isIntegral_intCast_algebraicIntegers y))
  obtain ⟨χ, χ', L, hL, H⟩ := glue (O := ℤ) (k := AlgebraicClosure (AlgebraicIntegers₆ ⧸ l)) isIntegral_intCast_algebraicIntegers isIntegral_intCast_algebraicIntegers
    ((algebraMap (AlgebraicIntegers₆ ⧸ l) _).comp (Ideal.Quotient.mk l)).toIntAlgHom
    (f.comp (Ideal.Quotient.mk l₀)).toIntAlgHom
  have e1 := iff_of_le hl hL χ.toRingHom fun a ha => by
    simpa using H a 0 (by simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha])
  have e2 := iff_of_le hl₀ hL χ'.toRingHom fun a ha => by
    obtain ⟨z, hz, e⟩ := H 0 a (by simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha])
    exact ⟨-z, neg_mem hz, by simp [e]⟩
  obtain ⟨σ, hσ⟩ := exists_aut (integralClosure ℤ ℂ).val.toRingHom χ.toRingHom
  obtain ⟨σ', hσ'⟩ := exists_aut (integralClosure ℤ ℂ).val.toRingHom χ'.toRingHom
  refine ⟨p, inferInstance, (ι₀.trans σ').trans σ.symm, fun z => ?_⟩
  let z' : AlgebraicIntegers₆ := ⟨σ'.symm (σ z), map_isIntegral_int σ'.symm (map_isIntegral_int σ z.2)⟩
  have e3 : χ'.toRingHom z' = χ.toRingHom z := by
    rw [← hσ', ← hσ]; exact σ'.apply_symm_apply _
  rw [e1, ← e3, ← e2, hm]
  exact Iff.rfl

end CellEstimates.HeckeCongruences
