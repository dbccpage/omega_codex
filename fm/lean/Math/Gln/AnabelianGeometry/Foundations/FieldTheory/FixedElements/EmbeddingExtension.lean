import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedElements.PurelyInseparableStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.AutomorphismExtension.Main02

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties IntermediateField

theorem exists_algEquiv_extending_adjoinSimple_embedding {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (F L : IntermediateField K Ω)
    (x : Ω) (hFL : F ≤ L) (hxL : x ∈ L) (htr : Algebra.trdeg K L < Cardinal.aleph0)
    (φ0 : IntermediateField.adjoin F {x} →ₐ[F] Ω) :
    ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ F, σ c = c) ∧ σ x = φ0 (AdjoinSimple.gen F x) := by
  let L0 : IntermediateField K Ω := (IntermediateField.adjoin F {x}).restrictScalars K
  let e : L0 ≃ₐ[K] (IntermediateField.adjoin F {x}) :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let φ : L0 →ₐ[K] Ω := (φ0.restrictScalars K).comp e.toAlgHom
  have hLY : L0 ≤ L := by
    show (IntermediateField.adjoin F {x}).restrictScalars K ≤ L
    rw [IntermediateField.restrictScalars_adjoin]
    refine IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun y hy => hFL hy) ?_)
    rintro y rfl
    exact hxL
  have hL0 : Algebra.trdeg K L0 < Cardinal.aleph0 :=
    (trdeg_le_of_injective (IntermediateField.inclusion hLY)
      (IntermediateField.inclusion hLY).injective).trans_lt htr
  obtain ⟨σ, hσ⟩ := placeDivisorTenthStatement_holds p K k Ω hp hU L0 hL0 φ
  refine ⟨σ, fun b hb => ?_, ?_⟩
  · have hbL : b ∈ L0 := (IntermediateField.mem_restrictScalars K).2
      ((IntermediateField.adjoin F {x}).algebraMap_mem ⟨b, hb⟩)
    rw [hσ ⟨b, hbL⟩]
    show φ0 ⟨b, _⟩ = b
    exact φ0.commutes ⟨b, hb⟩
  · have haL : x ∈ L0 :=
      (IntermediateField.mem_restrictScalars K).2 (IntermediateField.mem_adjoin_simple_self F x)
    rw [hσ ⟨x, haL⟩]
    rfl

theorem fixedElementHasPowerInField_holds : FixedElementHasPowerInField := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU F L z _hk0 hFL hzL htr hfix
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have : Fact p.Prime := ⟨hp⟩
  have : IsAlgClosed Ω := hU.2.2.1
  by_cases halg : IsAlgebraic F z
  · have hxi : IsIntegral F z := halg.isIntegral
    obtain ⟨n, g, hg, hgq⟩ := exists_separable_of_irreducible p (minpoly.irreducible hxi) hp.ne_zero
    set y := z ^ p ^ n with hy
    have hyg : aeval y g = 0 := by
      rw [hy, ← Polynomial.expand_aeval, hgq, minpoly.aeval]
    have hyi : IsIntegral F y := hxi.pow _
    have hsep : (minpoly F y).Separable := hg.of_dvd (minpoly.dvd F y hyg)
    have hyL : y ∈ L := by rw [hy]; exact pow_mem hzL _
    have hroot : ∀ r ∈ (minpoly F y).rootSet Ω, r = y := by
      intro r hr
      have hr' : r ∈ (minpoly F y).aroots Ω := by
        rw [mem_rootSet] at hr
        exact (mem_aroots).2 ⟨hr.1, hr.2⟩
      obtain ⟨σ, hσF, hσy⟩ := exists_algEquiv_extending_adjoinSimple_embedding hp hU F L y hFL hyL htr
        ((algHomAdjoinIntegralEquiv F hyi).symm ⟨r, hr'⟩)
      rw [algHomAdjoinIntegralEquiv_symm_apply_gen] at hσy
      rw [show r = σ y from hσy.symm, hy, map_pow, hfix σ hσF]
    have hcard := card_rootSet_eq_natDegree (K := Ω) hsep (IsAlgClosed.splits _)
    have hle : Fintype.card ((minpoly F y).rootSet Ω) ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      exact Subtype.ext ((hroot a a.2).trans (hroot b b.2).symm)
    have hpos : 0 < (minpoly F y).natDegree := minpoly.natDegree_pos hyi
    have h1 : (minpoly F y).natDegree = 1 := by omega
    obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff).1 h1
    have hyF : y ∈ F := by rw [← hc]; exact c.2
    exact ⟨n, hyF⟩
  · exfalso
    have htr0 : Transcendental F z := halg
    have htr1 : Transcendental F (z + 1) := by
      intro h1
      apply halg
      have := (isAlgebraic_iff_isIntegral.1 h1).sub (isIntegral_one : IsIntegral F (1 : Ω))
      simpa using isAlgebraic_iff_isIntegral.2 this
    let ψ : F[X] →ₐ[F] Ω := Polynomial.aeval (z + 1)
    have hψ : Function.Injective ψ := transcendental_iff_injective.1 htr1
    let φ1 : RatFunc F →ₐ[F] Ω :=
      RatFunc.liftAlgHom ψ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hψ)
    let φ0 : IntermediateField.adjoin F {z} →ₐ[F] Ω :=
      φ1.comp (RatFunc.algEquivOfTranscendental z htr0).symm.toAlgHom
    have hX : (RatFunc.algEquivOfTranscendental z htr0).symm (AdjoinSimple.gen F z) = RatFunc.X := by
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [RatFunc.algEquivOfTranscendental_X]
      rfl
    have hφa : φ0 (AdjoinSimple.gen F z) = z + 1 := by
      simp [φ0, φ1, ψ, hX, RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X]
    obtain ⟨σ, hσF, hσz⟩ := exists_algEquiv_extending_adjoinSimple_embedding hp hU F L z hFL hzL htr φ0
    rw [hφa, hfix σ hσF] at hσz
    have := congrArg (· - z) hσz
    simp at this

end PadicSections.G.Mv
