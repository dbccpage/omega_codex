import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.Nagata
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.CompleteLocalDomainArc
open ArtinSoluble ArtinSoluble.CA IsLocalRing

theorem isMaximal_of_forall_mem {D : Type} [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsLocalRing D] {t : D}
    (ht0 : t ≠ 0) (h : ∀ Q : Ideal D, Q.IsPrime → Q ≠ ⊥ → t ∈ Q)
    (Q : Ideal D) [Q.IsPrime] (hQ : Q ≠ ⊥) : Q.IsMaximal := by
  obtain ⟨Q1, hQ1, hyp258⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem Q).2 (h Q ‹_› hQ))
  have := hQ1.1.1
  have key : (maximalIdeal D : Set D) ⊆ ⋃ S ∈ (Ideal.span {t}).minimalPrimes, (S : Set D) := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact Set.mem_biUnion hQ1 (Q1.zero_mem)
    obtain ⟨R, hR, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem (maximalIdeal D)).2 hy)
    have := hR.1.1
    have hyR : y ∈ R := hR.1.2 (Ideal.mem_span_singleton_self y)
    have hR0 : R ≠ ⊥ := fun e => hy0 (by simpa [e] using hyR)
    obtain ⟨S, hS, hSR⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem R).2 (h R ‹_› hR0))
    have := hS.1.1
    rcases hSR.eq_or_lt with e | hlt
    · exact Set.mem_biUnion hS (e ▸ hyR)
    · exfalso
      have h1 : R.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {y}) R hR
      have hS0 : ⊥ < S := bot_lt_iff_ne_bot.2 fun e => ht0 (by simpa [e] using hS.1.2 (Ideal.mem_span_singleton_self t))
      have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hS0
      have h3 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      have h4 : (1 : ℕ∞) + 1 ≤ 1 := le_trans (le_trans (by gcongr; exact le_trans le_add_self h2) h3) h1
      exact absurd h4 (by norm_num)
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing D (Ideal.span {t})
  obtain ⟨S, hS, hle⟩ := (Ideal.subset_union_prime_finite hfin (f := fun S => S) ⊥ ⊥
    (fun S hS _ _ => hS.1.1)).1 key
  have := hS.1.1
  have hSm : S = maximalIdeal D := ((maximalIdeal.isMaximal D).eq_of_le this.ne_top hle).symm
  have hQ1m : Q1 = maximalIdeal D :=
    hSm ▸ le_antisymm ((le_maximalIdeal Ideal.IsPrime.ne_top').trans hSm.ge)
      (hS.2 hQ1.1 ((le_maximalIdeal Ideal.IsPrime.ne_top').trans hSm.ge))
  rw [show Q = maximalIdeal D from le_antisymm (le_maximalIdeal Ideal.IsPrime.ne_top') (hQ1m ▸ hyp258)]
  infer_instance

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1000000 in
theorem exists_normal_dim_one {p : ℕ} [Fact p.Prime] {D : Type} [CommRing D] [IsDomain D] [IsCNL D]
    [PerfectField (ResidueField D)] [CharP (ResidueField D) p] (hD : ¬ IsField D) (hdim : Ring.DimensionLEOne D) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (_ : IsCNL V) (j : D →+* V),
      Function.Injective j ∧ j.IsIntegral := by
  let K := FractionRing D
  let V := integralClosure D K
  have : Module.Finite D V := finite_integralClosure p D K K
  have : IsCNL V := isCNL_of_finite_of_isDomain (algebraMap D V) (RingHom.finite_algebraMap.2 inferInstance)
  have : Algebra.IsIntegral D V := Algebra.IsIntegral.of_finite D V
  have hinj : Function.Injective (algebraMap D V) := fun a b h =>
    IsFractionRing.injective D K (congrArg Subtype.val h)
  have : IsIntegrallyClosed V := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have : Ring.DimensionLEOne V := Ring.DimensionLEOne.integralClosure D K
  have : IsIntegralClosure V V (FractionRing V) := inferInstance
  have : IsDedekindRing V := { (inferInstance : IsNoetherianRing V), (inferInstance : Ring.DimensionLEOne V), this with }
  have : IsDedekindDomain V := {}
  have hV : ¬ IsField V := fun h => hD ((Algebra.IsIntegral.isField_iff_isField hinj).2 h)
  have : IsDiscreteValuationRing V := ((IsDiscreteValuationRing.TFAE V hV).out 3 1).1 ‹_›
  exact ⟨V, inferInstance, inferInstance, ‹_›, ‹_›, algebraMap D V, hinj, fun x => Algebra.IsIntegral.isIntegral x⟩

theorem exists_arc_of_dim_one {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    {D : Type} [CommRing D] [IsDomain D] [IsCNL D] (hD : ¬ IsField D) (hdim : Ring.DimensionLEOne D)
    (c : k →+* D) (hc : Function.Surjective ((residue D).comp c)) :
    ∃ α : D →+* PowerSeries k, Function.Injective α ∧ α.comp c = PowerSeries.C := by
  let e := RingEquiv.ofBijective ((residue D).comp c) ⟨((residue D).comp c).injective, hc⟩
  have : IsAlgClosed (ResidueField D) := IsAlgClosed.of_ringEquiv k _ e
  have : CharP (ResidueField D) p := charP_of_injective_ringHom (f := e.toRingHom) e.injective p
  have : CharP D p := charP_of_injective_ringHom c.injective p
  obtain ⟨V, _, _, _, _, j, hinj, hj⟩ := exists_normal_dim_one (p := p) hD hdim
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hm := hϖ.maximalIdeal_eq
  let _ : Algebra k V := (j.comp c).toAlgebra
  have hres : Function.Surjective ((residue V).comp (algebraMap k V)) := by
    let π : D →+* k := e.symm.toRingHom.comp (residue D)
    have hπ : ∀ x, residue D (c (π x)) = residue D x := fun x => e.apply_symm_apply (residue D x)
    have h : ((residue V).comp j) = ((residue V).comp (algebraMap k V)).comp π := by
      ext x
      have : c (π x) - x ∈ maximalIdeal D := Ideal.Quotient.eq.1 (hπ x)
      symm
      refine Ideal.Quotient.eq.2 ?_
      rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← map_sub]
      exact (Ideal.le_radical.trans (radical_map_maximalIdeal hj).le) (Ideal.mem_map_of_mem j this)
    have hi : ((residue V).comp j).IsIntegral :=
      RingHom.IsIntegral.trans j (residue V) hj
        (RingHom.isIntegral_of_surjective _ residue_surjective)
    rw [h] at hi
    exact (IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.IsIntegral.tower_top _ _ hi)).2
  have : IsCNL k := { isAdicComplete := by rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance }
  obtain ⟨f, hf⟩ := exists_eval (R := k) (maximalIdeal V) (fun _ : Unit => ϖ) (fun _ => by
    rw [hm]; exact Ideal.mem_span_singleton_self ϖ)
  let I : Ideal (MvPowerSeries Unit k) := Ideal.span {MvPowerSeries.X ()}
  have : IsAdicComplete I (MvPowerSeries Unit k) :=
    isAdicComplete_of_le (M := MvPowerSeries Unit k) (I := maximalIdeal _) (by
      rw [Ideal.span_singleton_le_iff_mem, mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
      simp) (Submodule.fg_span_singleton _)
  have hmap : I.map f.toRingHom = maximalIdeal V := by
    rw [Ideal.map_span, Set.image_singleton, hm]; simp [hf]
  have hsurj : Function.Surjective f.toRingHom := by
    refine surjective_of_mk_map_comp_surjective (I := I) _ (haus := by rw [hmap]; infer_instance) fun z => ?_
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨a, ha⟩ := hres (residue V z)
    refine ⟨algebraMap k _ a, Ideal.Quotient.eq.2 ?_⟩
    rw [hmap]
    rw [show f.toRingHom (algebraMap k _ a) = algebraMap k V a from f.commutes a]
    exact Ideal.Quotient.eq.1 ha
  let F : PowerSeries k →+* V := f.toRingHom
  have hFinj : Function.Injective F := by
    by_contra h
    rw [RingHom.injective_iff_ker_eq_bot] at h
    have hP : (RingHom.ker F).IsPrime := RingHom.ker_isPrime F
    exact IsDiscreteValuationRing.not_isField V ((RingHom.quotientKerEquivOfSurjective (f := F) hsurj).symm.toMulEquiv.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 (hP.isMaximal h)))
  let E := RingEquiv.ofBijective F ⟨hFinj, hsurj⟩
  refine ⟨E.symm.toRingHom.comp j, E.symm.injective.comp hinj, RingHom.ext fun x => ?_⟩
  apply E.injective
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply]
  exact (f.commutes x).symm

theorem exists_arc {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    {A : Type} [CommRing A] [IsDomain A] [IsCNL A] (c : k →+* A) (hc : Function.Surjective ((residue A).comp c))
    {a : A} (ha : a ≠ 0) : ∃ α : A →+* PowerSeries k, α a ≠ 0 ∧ α.comp c = PowerSeries.C := by
  by_cases hA : IsField A
  · have h0 : maximalIdeal A = ⊥ := (IsLocalRing.isField_iff_maximalIdeal_eq).1 hA
    have hr : Function.Injective (residue A) := by
      rw [RingHom.injective_iff_ker_eq_bot, ker_residue, h0]
    let e := RingEquiv.ofBijective ((residue A).comp c) ⟨((residue A).comp c).injective, hc⟩
    let β : A →+* k := e.symm.toRingHom.comp (residue A)
    have hβ : Function.Injective β := e.symm.injective.comp hr
    refine ⟨PowerSeries.C.comp β, fun h => ha (hβ ?_), RingHom.ext fun x => congrArg PowerSeries.C (e.symm_apply_apply x)⟩
    rw [map_zero]; exact PowerSeries.C_injective (h.trans (map_zero _).symm)
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (fun h => hA ((IsLocalRing.isField_iff_maximalIdeal_eq).2 h))
  have hb : a * u ≠ 0 := mul_ne_zero ha hu0
  obtain ⟨P, ⟨hP, hbP⟩, hmax⟩ := (wellFounded_gt (α := Ideal A)).has_min {P : Ideal A | P.IsPrime ∧ a * u ∉ P}
    ⟨⊥, Ideal.isPrime_bot, by simpa using hb⟩
  have : IsCNL (A ⧸ P) := isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk P) := .of_surjective _ Ideal.Quotient.mk_surjective
  have ht : Ideal.Quotient.mk P (a * u) ∈ maximalIdeal (A ⧸ P) := map_nonunit _ _ (Ideal.mul_mem_left _ a hu)
  have ht0 : Ideal.Quotient.mk P (a * u) ≠ 0 := fun h => hbP (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have hall : ∀ Q : Ideal (A ⧸ P), Q.IsPrime → Q ≠ ⊥ → Ideal.Quotient.mk P (a * u) ∈ Q := fun Q hQ hQ0 => by
    by_contra h
    refine hmax (Q.comap (Ideal.Quotient.mk P)) ⟨inferInstance, fun h' => h h'⟩ ?_
    refine lt_of_le_of_ne (fun x hx => ?_) fun e => hQ0 ?_
    · show Ideal.Quotient.mk P x ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact Q.zero_mem
    · rw [← Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q, ← e, Ideal.map_quotient_self]
  have hD : ¬ IsField (A ⧸ P) := fun h => ht0 (by
    rw [(IsLocalRing.isField_iff_maximalIdeal_eq).1 h] at ht; simpa using ht)
  have hdim : Ring.DimensionLEOne (A ⧸ P) := ⟨fun {Q} h0 hQ => isMaximal_of_forall_mem ht0 hall Q h0⟩
  obtain ⟨α, hα, hαc⟩ := exists_arc_of_dim_one (p := p) hD hdim ((Ideal.Quotient.mk P).comp c) (fun z => by
    obtain ⟨w, rfl⟩ := residue_surjective z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨x, hx⟩ := hc (residue A w)
    refine ⟨x, Ideal.Quotient.eq.2 ?_⟩
    rw [RingHom.comp_apply, ← map_sub]
    exact map_nonunit _ _ (Ideal.Quotient.eq.1 hx))
  refine ⟨α.comp (Ideal.Quotient.mk P), fun h => ?_, by rw [RingHom.comp_assoc, hαc]⟩
  apply ht0
  apply hα
  rw [map_zero, map_mul, map_mul, show α (Ideal.Quotient.mk P a) = 0 from h, zero_mul]

end ArtinAllFieldsProofs.CompleteLocalDomainArc
