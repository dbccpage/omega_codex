import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.Unimodularity
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.TorsionImage
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.DualityPairing
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory CategoryTheory NumberField
open scoped TensorProduct Topology
noncomputable section

open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsLemmas.CongruenceUnimodularity in
theorem ArtinAllFieldsProofs.P3_11.schwartzHomologyDuality_holds : ArtinAllFieldsProofs.P3_11.SchwartzHomologyDuality := by
  unfold ArtinAllFieldsProofs.P3_11.SchwartzHomologyDuality
  intro hO hH E _ N _ p b hp hb Kt hKt Np T₁ J Jt t _ _ hJ hJt _ O _ _ _ _ hpu _ ι hι V _ _ _ _ σ W _ _ ρ σℂ B hLk
    T _ _ opO hsupp hhecke Tc _ _ β hβ hspan θ L hLK hLχ a hop n hdie
  obtain ⟨K, χ⟩ := L
  dsimp only at hLK hLχ
  subst hLK
  obtain rfl : χ = (1 : K →* ℂˣ) := hLχ
  have hp0 : p ≠ 0 := hp.out.ne_zero
  obtain ⟨hcK, hoK⟩ := J_compact_open p b hp0 hb Kt hKt K hJ
  letI : MeasurableSpace (ArithmeticGroupCohomology.GLa E N) := borel _
  haveI : BorelSpace (ArithmeticGroupCohomology.GLa E N) := ⟨rfl⟩
  haveI : LocallyCompactSpace (ArithmeticGroupCohomology.GLa E N) := hcK.locallyCompactSpace_of_mem_nhds_of_group (hoK.mem_nhds (one_mem K))
  let μ : Measure (ArithmeticGroupCohomology.GLa E N) := Measure.haar
  have D : Dat ι K σ σℂ B μ :=
    { cpt := hcK
      opn := hoK
      semilin := hLk.semilin
      contra := hLk.contra
      basis := by
        obtain ⟨κ, e, h1, h2⟩ := hLk.basis
        exact ⟨κ, Module.Finite.finite_basis e, e, h1, h2⟩
      haar := inferInstance
      shift := fun f hf hs g => integral_shift μ hf hs g }
  have hσ1 : ∀ h : ArithmeticGroupCohomology.GLa E N, (∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w h = 1) → σℂ h = 1 :=
    fun h hh => (hLk.atP h 1 fun w hw => by rw [hh w hw, map_one]).trans (map_one σℂ)
  have hJtK : Jt ≤ K := fun g hg => (hJ g).2 fun w =>
    ⟨fun hw i j => ⟨0, zero_mem _, by simp [((hJt g).1 hg w).1 hw, Matrix.one_apply]⟩, ((hJt g).1 hg w).2⟩
  have hmem : ∀ t, ∀ F ∈ SchwartzLifting.A O K σ, ArithmeticGroupCohomology.transl (V ⊗[O] O) (opO t) F ∈ SchwartzLifting.A O K σ := fun t F hF => by
    refine transl_mem D Jt hι hJtK (fun j hj => hσ1 j fun w hw => ((hJt j).1 hj w).1 hw) _ (hhecke t) (fun j => ?_) hF
    obtain ⟨q, hq⟩ := ArtinAllFieldsLemmas.HeckeSchwartzConv.exists_pPart p (j : ArithmeticGroupCohomology.GLa E N)
    have hqK : q ∈ K := (hJ q).2 fun w => by
      refine ⟨fun hw => ?_, fun hw => ?_⟩
      · rw [(hq w).1 hw]; exact ((hJ _).1 j.2 w).1 hw
      · rw [(hq w).2 hw]; exact one_mem _
    refine ⟨⟨q, hqK⟩, q⁻¹ * j, (hJt _).2 fun w => ⟨fun hw => ?_, fun hw => ?_⟩, (mul_inv_cancel_left _ _).symm,
      fun h hh => ArtinAllFieldsLemmas.HeckeSchwartzConv.gl_ext fun w => ?_⟩
    · rw [map_mul, map_inv, (hq w).1 hw, inv_mul_cancel]
    · rw [map_mul, map_inv, (hq w).2 hw, inv_one, one_mul]
      exact ((hJ _).1 j.2 w).2 hw
    · rw [map_mul, map_mul]
      by_cases hw : (p : 𝓞 E) ∈ w.asIdeal
      · rw [hsupp t h hh w hw, one_mul, mul_one]
      · rw [(hq w).2 hw, one_mul, mul_one]
  let f : T → (Rep.of (SchwartzLifting.leftTranslationRep₄ O K σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N)) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ O K σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N))) := fun t =>
    Rep.ofHom ⟨(ArithmeticGroupCohomology.transl (V ⊗[O] O) (opO t)).restrict (hmem t), fun γ => LinearMap.ext fun F => Subtype.ext (funext fun x => by
      change ArithmeticGroupCohomology.transl (V ⊗[O] O) (opO t) (fun y => F.1 ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E N γ)⁻¹ * y)) x =
        ArithmeticGroupCohomology.transl (V ⊗[O] O) (opO t) F.1 ((ArithmeticGroupCohomology.rationalToAdelicGL₅ E N γ)⁻¹ * x)
      rw [ArtinAllFieldsLemmas.HeckeSchwartzConv.transl_apply, ArtinAllFieldsLemmas.HeckeSchwartzConv.transl_apply]
      simp [mul_assoc])⟩
  obtain ⟨S, hS⟩ := hO E N K hcK hoK
  obtain ⟨R, hR⟩ := ArtinAllFieldsLemmas.ShapiroFiniteGeneration.exists_reps K (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) S hS
  have : Module.Finite O (groupHomology (Rep.of (SchwartzLifting.leftTranslationRep₄ O K σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N))) n) := by
    classical
    refine ArtinAllFieldsLemmas.ShapiroFiniteGeneration.finite_of_id_sum R _ _ _
      (ArtinAllFieldsLemmas.ShapiroFiniteGeneration.sum_eq_id (M := O) K σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) hcK hoK R hR) n fun g _ => ?_
    have : Module.Finite O (ArtinAllFieldsLemmas.ShapiroFiniteGeneration.W O K σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) g) :=
      inferInstanceAs (Module.Finite O (V ⊗[O] O))
    have := hH E N K hcK hoK g O (ArtinAllFieldsLemmas.ShapiroFiniteGeneration.W O K σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) g) this n
    exact Module.Finite.equiv (groupHomology.indIso (IntegralWeightHeckeData.Gam (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) K g) _ n).toLinearEquiv.symm
  obtain ⟨t, ht, c, hc⟩ := key ι (A := Rep.of (SchwartzLifting.leftTranslationRep₄ O K σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N)))
    (C := Rep.of (AutomorphicCohomology.coefficientRepresentation a ρ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N))) hι p hpu β hβ hspan θ (pair D)
    (fun γ x y => pair_rho D (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) ρ hLk.rat γ x y)
    (fun z x y => pair_alg D z x y) f
    (fun t x y => pair_op D (β t) (opO t) (hop t) (fun h hh => hσ1 h (hsupp t h hh)) x y _ fun g => rfl)
    n hdie
  refine ⟨t, ht, c, fun g hg y => ?_⟩
  have e : g = f t := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun F =>
    Subtype.ext (funext fun x => hg F x)))
  rw [e]
  exact hc y
