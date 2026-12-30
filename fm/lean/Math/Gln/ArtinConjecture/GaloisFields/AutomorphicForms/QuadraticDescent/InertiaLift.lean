import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.DeterminantStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.AlgebraicClosurePlaces
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Polynomial DworkFamily.St
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.QuadraticDescentOffP
open LocalCorrespondence LocalCorrespondence.LF

variable {K1 : Fld} [NumberField K1] {v : RamanujanSelberg.Pl K1}

theorem exists_mem_inertia_of_deg_eq_zero {i : Qb →+* (lf v).Kb} (hi : RegularReciprocity.St.Over v i) {w : (lf v).W} (hw : deg w = 0) {g : AbsGaloisRat}
    (hg : RegularReciprocity.St.IsWeilGroupImage i w g) (hgF : g ∈ Gal K1) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 K1) = v.asIdeal ∧ g ∈ Ine P ⊓ Gal K1 := by
  haveI : Algebra.IsAlgebraic K1 Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K1
  haveI : IsAlgClosure K1 Qb := ⟨inferInstance, inferInstance⟩
  let φ : AlgebraicClosurePlaces.FieldAlgebraicClosure K1 ≃ₐ[K1] Qb := IsAlgClosure.equiv K1 (AlgebraicClosurePlaces.FieldAlgebraicClosure K1) Qb
  let ι : AlgebraicClosurePlaces.FieldAlgebraicClosure K1 →+* (lf v).Kb := i.comp φ.toRingEquiv.toRingHom
  have hι : AlgebraicClosurePlaces.Lies ι := fun a => by
    show i (φ (algebraMap K1 _ a)) = _
    rw [φ.commutes]
    exact hi a
  have hfix : ∀ a : K1, g (algebraMap K1 Qb a) = algebraMap K1 Qb a := fun a =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgF (a : Qb) a.2
  let gQ : Qb ≃ₐ[K1] Qb := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) hfix
  let g' : AlgebraicClosurePlaces.AbsoluteGaloisGroupOfField K1 := (φ.trans gQ).trans φ.symm
  have hg' : ∀ z, ι (g' z) = w.1.1 (ι z) := fun z => by
    show i (φ (φ.symm (gQ (φ z)))) = _
    rw [φ.apply_symm_apply]
    exact hg (φ z)
  let ψ : Zb →+* 𝓞 (AlgebraicClosurePlaces.FieldAlgebraicClosure K1) := RingOfIntegers.mapRingHom φ.symm.toRingEquiv.toRingHom
  let P : Ideal Zb := (AlgebraicClosurePlaces.ix ι).comap ψ
  haveI hPp : P.IsPrime := Ideal.IsPrime.comap ψ (hK := AlgebraicClosurePlaces.isPrime_idealOfEmbedding ι)
  have hu : P.under (𝓞 K1) = v.asIdeal := by
    rw [← AlgebraicClosurePlaces.under_ix_eq_asIdeal hι]
    ext a
    show ψ (algebraMap (𝓞 K1) Zb a) ∈ AlgebraicClosurePlaces.ix ι ↔ algebraMap (𝓞 K1) _ a ∈ AlgebraicClosurePlaces.ix ι
    rw [show ψ (algebraMap (𝓞 K1) Zb a) = algebraMap (𝓞 K1) _ a from RingOfIntegers.ext (φ.symm.commutes (a : K1))]
  haveI : Algebra.IsIntegral (𝓞 K1) Zb := ⟨fun y => by
    have h := RingOfIntegers.isIntegral_coe y
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom (𝓞 K1) Zb Qb)
      RingOfIntegers.coe_injective).1 h.tower_top⟩
  haveI : (P.comap (algebraMap (𝓞 K1) Zb)).IsMaximal := by
    rw [← Ideal.under_def, hu]; exact v.isMaximal
  refine ⟨P, CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 K1) P inferInstance, hu, fun x => ?_, hgF⟩
  show ψ (g • x - x) ∈ AlgebraicClosurePlaces.ix ι
  have e : ψ (g • x) = g' • ψ x := RingOfIntegers.ext (by
    show φ.symm (g (x : Qb)) = φ.symm (gQ (φ (φ.symm (x : Qb))))
    rw [φ.apply_symm_apply]
    rfl)
  rw [map_sub, e]
  exact AlgebraicClosurePlaces.deg_zero hι hw hg' (ψ x)

variable {K2 : Fld} [NumberField K2] {h : K1 ≤ K2} {u : RamanujanSelberg.Pl K2}

theorem lift_deg0 (hnorm : ∀ g ∈ Gal K1, ∀ x ∈ K2, g x ∈ K2) (hL : LocalCorrespondence.LLC)
    (hur : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 K1) = v.asIdeal → Ine P ⊓ Gal K1 ≤ Gal K2)
    (e : LocalCorrespondence.Ext (lf v) (lf u)) (he : letI := (IntermediateField.inclusion h).toRingHom.toAlgebra; e.Over)
    {k : ℕ} (hq : (lf u).q = (lf v).q ^ k) (hk : 0 < k)
    {w : (lf v).W} (hw : deg w = 0) : ∃ w' : (lf u).W, deg w' = 0 ∧ e.Im w' w := by
  obtain ⟨i, hi⟩ := e_loc3.over_ex v
  obtain ⟨g, hg, hgF⟩ := e_loc3.img_ex hi w
  obtain ⟨P, hP, hPu, hgI⟩ := exists_mem_inertia_of_deg_eq_zero hi hw hg hgF
  have hg2 : g ∈ Gal K2 := hur P hP hPu hgI
  let j : Qb →+* (lf u).Kb := e.b.toRingHom.comp i
  let em : K2 →+* (lf u).Kb := (algebraMap (lf u).K _).comp (algebraMap K2 (lf u).K)
  haveI : CharZero (lf u).Kb := (RingHom.charZero_iff j.injective).1 inferInstance
  haveI : Algebra.IsAlgebraic ℚ K2 := Algebra.IsAlgebraic.of_finite ℚ K2
  have hem : ∀ z : K2, ∃ z' ∈ K2, em z = j z' := by
    letI : Algebra K1 K2 := (IntermediateField.inclusion h).toRingHom.toAlgebra
    letI : Algebra K1 (lf u).Kb := (j.comp (algebraMap K1 Qb)).toAlgebra
    haveI : IsScalarTower K1 K2 Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let j' : Qb →ₐ[K1] (lf u).Kb := { j with commutes' := fun _ => rfl }
    let em' : K2 →ₐ[K1] (lf u).Kb :=
      { em with
        commutes' := fun a => by
          show algebraMap (lf u).K _ (algebraMap K2 _ (algebraMap K1 K2 a)) = e.b (i (a : Qb))
          rw [hi a, e.comm, he a] }
    haveI : Algebra.IsAlgebraic K1 Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K1
    intro z
    let k2 : K2 →ₐ[K1] Qb := IsScalarTower.toAlgHom K1 K2 Qb
    haveI : Algebra.IsAlgebraic K1 K2 := Algebra.IsAlgebraic.of_injective k2 k2.injective
    letI : Algebra Qb (lf u).Kb := j.toAlgebra
    haveI : IsScalarTower K1 Qb (lf u).Kb := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hz : IsIntegral K1 z := Algebra.IsIntegral.isIntegral z
    have hr : em' z ∈ j' '' (minpoly K1 z).rootSet Qb := by
      rw [(IsAlgClosed.splits ((minpoly K1 z).map (algebraMap K1 Qb))).image_rootSet j',
        mem_rootSet_of_ne (minpoly.ne_zero hz), aeval_algHom_apply, minpoly.aeval, map_zero]
    obtain ⟨y, hy, hy'⟩ := hr
    rw [mem_rootSet_of_ne (minpoly.ne_zero hz), ← minpoly.algHom_eq k2 k2.injective] at hy
    haveI : IsAlgClosure K1 Qb := ⟨inferInstance, inferInstance⟩
    haveI : Normal K1 Qb := IsAlgClosure.normal K1 Qb
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic (k2 z)) hy
    refine ⟨y, ?_, hy'.symm⟩
    rw [show y = σ.symm (k2 z) from by rw [← hσ, AlgEquiv.symm_apply_apply]]
    exact hnorm (σ.symm.restrictScalars ℚ)
      ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun a ha => σ.symm.commutes ⟨a, ha⟩) _ z.2
  let τ : (lf u).Kb ≃+* (lf u).Kb := (e.b.symm.trans w.1.1.toRingEquiv).trans e.b
  have τ_apply : ∀ z, τ (e.b z) = e.b (w.1.1 z) := fun z => by
    show e.b (w.1.1 (e.b.symm (e.b z))) = _
    rw [e.b.symm_apply_apply]
  have hτK : ∀ z : K2, τ (em z) = em z := fun z => by
    obtain ⟨z', hz', hzz⟩ := hem z
    rw [hzz]
    show τ (e.b (i z')) = e.b (i z')
    rw [τ_apply, ← hg z', (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg2 z' hz']
  letI := e.f.toAlgebra
  haveI : ContinuousSMul (lf v).K (lf u).K := continuousSMul_of_algebraMap _ _ e.cont
  let b := Module.finBasis ℚ K2
  let S : Submodule (lf v).K (lf u).K :=
    Submodule.span (lf v).K (Set.range fun n => algebraMap K2 (lf u).K (b n))
  have hS : ∀ z : K2, algebraMap K2 (lf u).K z ∈ S := fun z => by
    rw [← b.sum_repr z, map_sum]
    refine sum_mem fun n _ => ?_
    rw [Algebra.smul_def, map_mul, show algebraMap K2 (lf u).K (algebraMap ℚ K2 (b.repr z n)) =
      algebraMap (lf v).K (lf u).K (algebraMap K1 (lf v).K (algebraMap ℚ K1 (b.repr z n))) by
        simp only [eq_ratCast, map_ratCast], ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  haveI : FiniteDimensional (lf v).K S := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hST : ∀ c, c ∈ S := fun c =>
    (Submodule.closed_of_finiteDimensional S).closure_subset_iff.2
      (Set.range_subset_iff.2 hS) (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K2) K2 u c)
  have hτ : ∀ c : (lf u).K, τ (algebraMap _ _ c) = algebraMap _ _ c := fun c => by
    induction hST c using Submodule.span_induction with
    | mem x hx => obtain ⟨n, rfl⟩ := hx; exact hτK (b n)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, map_mul, hx]
      congr 1
      show τ (algebraMap _ _ (e.f a)) = algebraMap _ _ (e.f a)
      rw [← e.comm, τ_apply, w.1.1.commutes]
  let σ : (lf u).Kb ≃ₐ[(lf u).K] (lf u).Kb := AlgEquiv.ofRingEquiv (f := τ) hτ
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 (lf u)).2.2
  have hgen : ((σ * (Φ⁻¹).1.1, Multiplicative.ofAdd (1 : ℤ)) :
      ((lf u).Kb ≃ₐ[(lf u).K] (lf u).Kb) × Multiplicative ℤ) ∈ (lf u).W := by
    refine Subgroup.subset_closure ⟨rfl, fun ζ m hm hz => ?_⟩
    show σ ((Φ⁻¹).1.1 ζ) = _
    have h1 : (Φ⁻¹).1.1 ζ = ζ ^ (lf u).q := by
      have h0 := (AlgebraicClosurePlaces.weilGroup_apply_of_pow_q_pow_eq_self Φ hm hz).2 hΦ
      conv_lhs => rw [← h0]
      exact Φ.1.1.symm_apply_apply _
    have hfix : σ ζ = ζ := by
      show τ ζ = ζ
      have hz' : e.b.symm ζ ^ (lf v).q ^ (k * m) = e.b.symm ζ := by
        rw [← map_pow, pow_mul, ← hq, hz]
      conv_lhs => rw [← e.b.apply_symm_apply ζ]
      rw [τ_apply, (AlgebraicClosurePlaces.weilGroup_apply_of_pow_q_pow_eq_self w (Nat.mul_pos hk hm) hz').1 hw, e.b.apply_symm_apply]
    rw [h1, map_pow, hfix]
  refine ⟨⟨_, hgen⟩ * Φ, ?_, fun z => ?_⟩
  · show Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ) * Φ.1.2) = 0
    rw [toAdd_mul, toAdd_ofAdd]
    have : Φ.1.2.toAdd = -1 := hΦ
    omega
  · show e.b (w.1.1 z) = σ ((Φ⁻¹).1.1 (Φ.1.1 (e.b z)))
    rw [show (Φ⁻¹).1.1 (Φ.1.1 (e.b z)) = e.b z from Φ.1.1.symm_apply_apply _]
    exact (τ_apply z).symm

end ArtinGaloisProofs.QuadraticDescentOffP
end
