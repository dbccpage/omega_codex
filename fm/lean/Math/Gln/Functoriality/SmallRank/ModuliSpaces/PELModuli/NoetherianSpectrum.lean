import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.GaloisRepresentations.TateModule.BasisAndProjectionSurjectiveTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.LinearAlgebra.Endomorphisms.QuasiUnipotent
section
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace Adm

theorem finite_clopen (T : Type) [CommRing T] [IsNoetherianRing T] :
    {C : Set (PrimeSpectrum T) | IsClopen C}.Finite := by
  have hf := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := PrimeSpectrum T)
  refine (hf.powerset.image fun S : Set (Set (PrimeSpectrum T)) => Set.sUnion S).subset fun C hC => ?_
  refine ⟨{Z ∈ irreducibleComponents (PrimeSpectrum T) | Z ⊆ C}, fun Z hZ => hZ.1, ?_⟩
  apply Set.Subset.antisymm
  · exact Set.sUnion_subset fun Z hZ => hZ.2
  · intro x hx
    obtain ⟨Z, hZ, hxZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
      isIrreducible_singleton
    refine ⟨Z, ⟨hZ, ?_⟩, hxZ rfl⟩
    exact hZ.1.2.isPreconnected.subset_isClopen hC ⟨x, hxZ rfl, hx⟩

theorem isClopen_sInter (T : Type) [CommRing T] [IsNoetherianRing T] (S : Set (Set (PrimeSpectrum T)))
    (h : ∀ C ∈ S, IsClopen C) : IsClopen (⋂₀ S) := by
  have hS : S.Finite := (finite_clopen T).subset h
  rw [Set.sInter_eq_biInter]
  exact hS.isClopen_biInter fun C hC => h C hC

theorem isClopen_iInter (T : Type) [CommRing T] [IsNoetherianRing T] {ι : Sort*} (C : ι → Set (PrimeSpectrum T))
    (h : ∀ j, IsClopen (C j)) : IsClopen (⋂ j, C j) := by
  rw [← Set.sInter_range]
  exact isClopen_sInter T _ (by rintro _ ⟨j, rfl⟩; exact h j)

theorem isUnit_of_ne_zero {k : Type} [Field k] [NumberField k] {T : Type} [CommRing T] [Algebra ℚ T]
    (s : 𝓞 k →+* T) (x : 𝓞 k) (hx : x ≠ 0) : IsUnit (s x) := by
  have hd := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 k) x
  have hn : Algebra.intNorm ℤ (𝓞 k) x ≠ 0 := by simpa using hx
  have hu : IsUnit (s (algebraMap ℤ (𝓞 k) (Algebra.intNorm ℤ (𝓞 k) x))) := by
    rw [eq_intCast, map_intCast, ← map_intCast (algebraMap ℚ T)]
    exact (IsUnit.mk0 _ (by exact_mod_cast hn)).map _
  exact isUnit_of_dvd_unit (map_dvd s hd) hu

end Adm
end UnitaryShimuraModels
end
end
section
open Polynomial TensorProduct
noncomputable section
set_option linter.style.haveILetI false
set_option linter.deprecated false
namespace UnitaryShimuraModels
namespace Adm
variable {R : Type} [CommRing R]

theorem quadC {C : Type} [CommRing C] [Algebra R C] (a : C) (α α' : R) (u : Rˣ) (hu : (u : R) = α - α')
    (hq : (a - algebraMap R C α) * (a - algebraMap R C α') = 0) :
    IsIdempotentElem (algebraMap R C ↑u⁻¹ * (a - algebraMap R C α')) ∧
    a - algebraMap R C α = algebraMap R C (α - α') * (algebraMap R C ↑u⁻¹ * (a - algebraMap R C α') - 1) := by
  have h1 : algebraMap R C ↑u⁻¹ * (algebraMap R C α - algebraMap R C α') = 1 := by
    rw [← map_sub, ← hu, ← map_mul, Units.inv_mul, map_one]
  refine ⟨?_, ?_⟩
  · unfold IsIdempotentElem
    linear_combination (algebraMap R C ↑u⁻¹) ^ 2 * hq + algebraMap R C ↑u⁻¹ * (a - algebraMap R C α') * h1
  · rw [map_sub]
    linear_combination (-(a - algebraMap R C α')) * h1

theorem zC {C : Type} [CommRing C] (Y e H c w : C) (he : IsIdempotentElem e) (hQ : Y * (c + Y * H) = 0)
    (hw : w * c = 1) : IsIdempotentElem (Y * e * (-w * H)) ∧ Y * e = Y * e * (Y * e * (-w * H)) := by
  have hF : Y * e = Y * e * (Y * e * (-w * H)) := by
    unfold IsIdempotentElem at he
    linear_combination (w * e) * hQ - (Y * e) * hw + (w * H * Y ^ 2) * he
  refine ⟨?_, hF⟩
  unfold IsIdempotentElem
  linear_combination (-(-w * H)) * hF


section NC
variable {E : Type} [Ring E] [Algebra R E]

theorem quadE (a : E) (α α' : R) (u : Rˣ) (hu : (u : R) = α - α')
    (hq : (a - algebraMap R E α) * (a - algebraMap R E α') = 0) :
    IsIdempotentElem (algebraMap R E ↑u⁻¹ * (a - algebraMap R E α')) ∧
    a - algebraMap R E α = algebraMap R E (α - α') * (algebraMap R E ↑u⁻¹ * (a - algebraMap R E α') - 1) := by
  let S := Algebra.adjoin R ({a} : Set E)
  letI : CommRing S := Algebra.adjoinCommRingOfComm R (s := {a}) (by simp)
  let aS : S := ⟨a, Algebra.subset_adjoin rfl⟩
  have hq' : (aS - algebraMap R S α) * (aS - algebraMap R S α') = 0 := Subtype.ext hq
  obtain ⟨h1, h2⟩ := quadC aS α α' u hu hq'
  exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩

theorem zE (b e : E) (he : IsIdempotentElem e) (hbe : Commute b e) (β : R) (Q : R[X])
    (hQ : (b - algebraMap R E β) * aeval b Q = 0) (hQu : IsUnit (Q.eval β)) :
    ∃ E' G : E, IsIdempotentElem E' ∧ (b - algebraMap R E β) * e = (b - algebraMap R E β) * e * E' ∧
      E' = (b - algebraMap R E β) * e * G := by
  obtain ⟨u, hu⟩ := hQu
  set h := (Q - C (Q.eval β)) /ₘ (X - C β)
  have hdiv : (X - C β) * h = Q - C (Q.eval β) := mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot])
  have hQ2 : aeval b Q = algebraMap R E (Q.eval β) + (b - algebraMap R E β) * aeval b h := by
    have := congrArg (aeval b) hdiv
    simp only [map_mul, map_sub, aeval_X, aeval_C] at this
    rw [this]; abel
  have hcomm : ∀ x ∈ ({b, e} : Set E), ∀ y ∈ ({b, e} : Set E), x * y = y * x := by
    rintro x (rfl | rfl) y (rfl | rfl) <;> first | rfl | exact hbe | exact hbe.symm
  let S := Algebra.adjoin R ({b, e} : Set E)
  letI : CommRing S := Algebra.adjoinCommRingOfComm R (fun a_ ha_ b_ hb_ _ => (hcomm) a_ ha_ b_ hb_)
  have hbS : b ∈ S := Algebra.subset_adjoin (by simp)
  have heS : e ∈ S := Algebra.subset_adjoin (by simp)
  have hHS : aeval b h ∈ S := by
    have : aeval b h ∈ Algebra.adjoin R ({b} : Set E) := Polynomial.aeval_mem_adjoin_singleton R b
    exact Algebra.adjoin_mono (by simp) this
  let Y : S := ⟨b, hbS⟩ - algebraMap R S β
  obtain ⟨h1, h2⟩ := zC Y ⟨e, heS⟩ ⟨aeval b h, hHS⟩ (algebraMap R S (Q.eval β)) (algebraMap R S ↑u⁻¹)
    (Subtype.ext he) (Subtype.ext (by
      show (b - algebraMap R E β) * (algebraMap R E (Q.eval β) + (b - algebraMap R E β) * aeval b h) = 0
      rw [← hQ2]; exact hQ))
    (by rw [← map_mul, ← hu, Units.inv_mul, map_one])
  exact ⟨_, _, congrArg Subtype.val h1, congrArg Subtype.val h2, rfl⟩

end NC

end Adm
end UnitaryShimuraModels
end
end
section
open TensorProduct Module
noncomputable section
set_option linter.style.haveILetI false
namespace UnitaryShimuraModels
namespace Adm
variable {T : Type} [CommRing T] {V : Type} [AddCommGroup V] [Module T V]

theorem range_retract (P : Module.End T V) (hP : IsIdempotentElem P) :
    P.rangeRestrict ∘ₗ (LinearMap.range P).subtype = LinearMap.id := by
  refine LinearMap.ext fun ⟨v, w, hw⟩ => Subtype.ext ?_
  subst hw
  show P (P w) = P w
  exact congrArg (fun f : Module.End T V => f w) hP

theorem isClopen_rank [IsNoetherianRing T] [Module.Finite T V] [Module.Projective T V]
    (P : Module.End T V) (hP : IsIdempotentElem P) (n : ℕ) :
    IsClopen {x : PrimeSpectrum T | rankAtStalk (LinearMap.range P) x = n} := by
  haveI : Module.Projective T (LinearMap.range P) :=
    Module.Projective.of_split (LinearMap.range P).subtype P.rangeRestrict (range_retract P hP)
  haveI : Module.Finite T (LinearMap.range P) := Module.Finite.range P
  haveI := Module.finitePresentation_of_projective T (LinearMap.range P)
  exact (isLocallyConstant_rankAtStalk (R := T) (M := LinearMap.range P)).isClopen_fiber n

theorem finrank_conj [Module.Finite T V] [Module.Projective T V] {Ω : Type} [Field Ω] [Algebra T Ω] {W : Type} [AddCommGroup W] [Module Ω W]
    (e : Ω ⊗[T] V ≃ₗ[Ω] W) (P : Module.End T V) (hP : IsIdempotentElem P) (x : PrimeSpectrum Ω) :
    finrank Ω (LinearMap.range (e.conj (P.baseChange Ω))) =
      rankAtStalk (LinearMap.range P) (PrimeSpectrum.comap (algebraMap T Ω) x) := by
  haveI : Module.Projective T (LinearMap.range P) :=
    Module.Projective.of_split (LinearMap.range P).subtype P.rangeRestrict (range_retract P hP)
  haveI : Module.Finite T (LinearMap.range P) := Module.Finite.range P
  set i := (LinearMap.range P).subtype
  set p := P.rangeRestrict
  have hpi : p ∘ₗ i = LinearMap.id := range_retract P hP
  have hPe : P.baseChange Ω = (i.baseChange Ω) ∘ₗ (p.baseChange Ω) := by
    rw [← LinearMap.baseChange_comp]; rfl
  have hbpi : (p.baseChange Ω) ∘ₗ (i.baseChange Ω) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hpi, LinearMap.baseChange_id]
  have hinj : Function.Injective (i.baseChange Ω) := by
    intro a b h
    have := congrArg (p.baseChange Ω) h
    rwa [← LinearMap.comp_apply, hbpi, ← LinearMap.comp_apply, hbpi] at this
  have hsurj : Function.Surjective (p.baseChange Ω) := fun y =>
    ⟨i.baseChange Ω y, by rw [← LinearMap.comp_apply, hbpi]; rfl⟩
  have hr : LinearMap.range (P.baseChange Ω) = LinearMap.range (i.baseChange Ω) := by
    rw [hPe, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr hsurj)]
  have h1 : LinearMap.range (e.conj (P.baseChange Ω)) = (LinearMap.range (P.baseChange Ω)).map (e : _ →ₗ[Ω] W) := by
    rw [LinearEquiv.conj_apply, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
      LinearMap.range_comp]
  rw [h1, LinearEquiv.finrank_map_eq, hr, ← (LinearEquiv.ofInjective _ hinj).finrank_eq,
    ← rankAtStalk_baseChange (R := T) (M := LinearMap.range P) x, rankAtStalk_eq_finrank_of_free]
  rfl

end Adm
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
noncomputable section
set_option linter.style.haveILetI false
namespace UnitaryShimuraModels
open AbS
namespace Adm
variable {R : Type} [CommRing R] {g : ℕ} {X : AbS R g} (d : X.Lie)

theorem isD_id : Lie.IsDifferentialOf d d (Hom.id X) LinearMap.id := fun T _ _ I h a v =>
  Subtype.ext (by rw [Hom.app_val]; exact Category.comp_id _)

theorem isD_zero : Lie.IsDifferentialOf d d 0 0 := fun T _ _ I h a v => by
  rw [LinearMap.zero_apply, tmul_zero, map_zero]
  exact map_zero (Pt.res X ((d.τ T I h) (a ⊗ₜ v)).1 ((d.τ T I h) (a ⊗ₜ v)).2)

theorem isD_add {φ ψ : Hom X X} {D D' : d.V →ₗ[R] d.V} (h1 : Lie.IsDifferentialOf d d φ D) (h2 : Lie.IsDifferentialOf d d ψ D') :
    Lie.IsDifferentialOf d d (φ + ψ) (D + D') := fun T _ _ I h a v => by
  rw [Hom.add_app, h1, h2, LinearMap.add_apply, tmul_add, map_add]

theorem isD_comp {φ ψ : Hom X X} {D D' : d.V →ₗ[R] d.V} (h1 : Lie.IsDifferentialOf d d φ D) (h2 : Lie.IsDifferentialOf d d ψ D') :
    Lie.IsDifferentialOf d d (Hom.comp φ ψ) (D ∘ₗ D') := fun T _ _ I h a v => by
  rw [Hom.comp_app, h2, h1]; rfl

def LieDifferentialRingHom (hD : ExistsUniqueLieDifferential) : End X →+* Module.End R d.V where
  toFun φ := Classical.choose (hD R g g X X d d φ).exists
  map_one' := ((hD R g g X X d d (End.h (1 : End X))).unique (Classical.choose_spec (hD R g g X X d d (End.h (1 : End X))).exists)
    (isD_id d))
  map_mul' φ ψ := (hD R g g X X d d (φ * ψ)).unique (Classical.choose_spec (hD R g g X X d d _).exists)
    (isD_comp d (Classical.choose_spec (hD R g g X X d d φ).exists)
      (Classical.choose_spec (hD R g g X X d d ψ).exists))
  map_zero' := ((hD R g g X X d d (End.h (0 : End X))).unique (Classical.choose_spec (hD R g g X X d d (End.h (0 : End X))).exists)
    (isD_zero d))
  map_add' φ ψ := (hD R g g X X d d (φ + ψ)).unique (Classical.choose_spec (hD R g g X X d d _).exists)
    (isD_add d (Classical.choose_spec (hD R g g X X d d φ).exists)
      (Classical.choose_spec (hD R g g X X d d ψ).exists))

theorem isD_Dv (hD : ExistsUniqueLieDifferential) (φ : End X) : Lie.IsDifferentialOf d d (End.h φ) (LieDifferentialRingHom d hD φ) :=
  Classical.choose_spec (hD R g g X X d d φ).exists

theorem eq_Dv_of_isD (hD : ExistsUniqueLieDifferential) (φ : End X) (D : d.V →ₗ[R] d.V) (h : Lie.IsDifferentialOf d d (End.h φ) D) :
    D = LieDifferentialRingHom d hD φ := (hD R g g X X d d φ).unique h (isD_Dv d hD φ)

end Adm
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
noncomputable section
set_option linter.style.haveILetI false
namespace UnitaryShimuraModels
open AbS
namespace Adm

theorem Dv_eq_conj_baseChange (hD : ExistsUniqueLieDifferential) {T Ω : Type} [CommRing T] [CommRing Ω] [Algebra T Ω] {g : ℕ} (X : AbS T g)
    (X' : AbS Ω g) (gA : X'.A ⟶ X.A) (hX : IsBC (algebraMap T Ω) X X' gA) (d : X.Lie) (d' : X'.Lie)
    (e : Ω ⊗[T] d.V ≃ₗ[Ω] d'.V)
    (he : ∀ (Tt : Type) [CommRing Tt] [Algebra T Tt] [Algebra Ω Tt] [IsScalarTower T Ω Tt]
      (I : Ideal Tt) (h : I * I = ⊥) (a : I) (v : d.V),
      (d'.τ Tt I h (a ⊗ₜ e (1 ⊗ₜ v))).1 ≫ gA = (d.τ Tt I h (a ⊗ₜ v)).1)
    (φ : End X) (φ' : End X') (hφ : Hom.m (End.h φ') ≫ gA = gA ≫ Hom.m (End.h φ)) :
    LieDifferentialRingHom d' hD φ' = e.conj ((LieDifferentialRingHom d hD φ).baseChange Ω) := by
  symm
  apply eq_Dv_of_isD
  intro Tt _ _ I h a v'
  letI : Algebra T Tt := ((algebraMap Ω Tt).comp (algebraMap T Ω)).toAlgebra
  haveI : IsScalarTower T Ω Tt := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have ext : ∀ x y : X'.P Tt, x.1 ≫ gA = y.1 ≫ gA → x = y := fun x y hxy =>
    Subtype.ext (hX.pb.hom_ext hxy (x.2.trans y.2.symm))
  have pure : ∀ (a : I) (v : d.V), Hom.app (End.h φ') _ (d'.τ Tt I h (a ⊗ₜ e (1 ⊗ₜ v))) =
      d'.τ Tt I h (a ⊗ₜ e (1 ⊗ₜ LieDifferentialRingHom d hD φ v)) := fun a v => by
    apply ext
    rw [Hom.app_val, Category.assoc, hφ, ← Category.assoc, he, he]
    have := isD_Dv d hD φ Tt I h a v
    rw [← this, Hom.app_val]
  obtain ⟨w, rfl⟩ := e.surjective v'
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction w using TensorProduct.induction_on generalizing a with
  | zero => simp only [map_zero, tmul_zero]
  | tmul c v =>
    have h1 : (c ⊗ₜ v : Ω ⊗[T] d.V) = c • ((1 : Ω) ⊗ₜ v) := by rw [smul_tmul', smul_eq_mul, mul_one]
    have h2 : (c ⊗ₜ LieDifferentialRingHom d hD φ v : Ω ⊗[T] d.V) = c • ((1 : Ω) ⊗ₜ LieDifferentialRingHom d hD φ v) := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.baseChange_tmul, h1, h2, map_smul, map_smul, ← smul_tmul, ← smul_tmul]
    exact pure _ v
  | add x y hx hy =>
    rw [map_add, tmul_add, map_add, map_add, hx, hy, map_add, map_add, tmul_add, map_add]
end Adm
end UnitaryShimuraModels
end
end
section
open Polynomial NumberField
noncomputable section
set_option linter.style.haveILetI false
namespace UnitaryShimuraModels
namespace Adm
variable {k : Type} [Field k] [NumberField k] (D : Dat k) {R : Type} [CommRing R] (s : 𝓞 k →+* R)
  {E : Type} [Ring E] [Algebra R E] (ρ : D.O →+* E)

theorem a_rel : (D.a : D.O) * D.a - D.t₀ * D.a + D.m₀ = 0 := by
  have h1 : star (D.a : D.O) = D.t₀ - D.a := eq_sub_of_add_eq' D.a_tr
  have h2 := D.a_mul_star
  rw [h1, mul_sub, ← Int.cast_comm] at h2
  rw [← h2]; abel

theorem quad_rel : (ρ D.a - algebraMap R E (s (D.τ D.a))) * (ρ D.a - algebraMap R E (s (D.τ D.a'))) = 0 := by
  have hs : s (D.τ D.a) + s (D.τ D.a') = D.t₀ := by
    rw [← map_add, ← map_add, Dat.a', add_sub_cancel, map_intCast, map_intCast]
  have hm : (D.a : D.O) * (D.a' : D.O) = D.m₀ := by
    have h1 : star (D.a : D.O) = D.t₀ - D.a := eq_sub_of_add_eq' D.a_tr
    show (D.a : D.O) * ((D.t₀ - D.a : D.Z) : D.O) = D.m₀
    push_cast; rw [← h1, D.a_mul_star]
  have hm' : s (D.τ D.a) * s (D.τ D.a') = D.m₀ := by
    rw [← map_mul, ← map_mul, show D.a * D.a' = (D.m₀ : D.Z) from Subtype.ext (by rw [Subring.coe_mul, hm]; simp),
      map_intCast, map_intCast]
  set A := algebraMap R E (s (D.τ D.a))
  set A' := algebraMap R E (s (D.τ D.a'))
  have hc : ρ D.a * A' = A' * ρ D.a := (Algebra.commutes _ _).symm
  have e1 : (ρ D.a - A) * (ρ D.a - A') = ρ D.a * ρ D.a - (A + A') * ρ D.a + A * A' := by
    rw [sub_mul, mul_sub, mul_sub, hc, add_mul]; abel
  rw [e1, ← map_add, hs, ← map_mul (algebraMap R E), hm', map_intCast, map_intCast,
    ← map_intCast ρ D.t₀, ← map_intCast ρ D.m₀, ← map_mul, ← map_mul, ← map_sub, ← map_add, a_rel, map_zero]

theorem z_rel [Algebra ℚ R] (z : D.Z) : ∃ Q : R[X],
    (ρ z - algebraMap R E (s (D.τ z))) * aeval (ρ z) Q = 0 ∧ IsUnit (Q.eval (s (D.τ z))) := by
  have hz : IsIntegral ℤ (D.τ z) := Algebra.IsIntegral.isIntegral _
  have hdeg := minpoly.natDegree_pos hz
  have hpd : aeval (D.τ z) (derivative (minpoly ℤ (D.τ z))) ≠ 0 := by
    intro h
    have hdvd := minpoly.isIntegrallyClosed_dvd hz h
    have hne : derivative (minpoly ℤ (D.τ z)) ≠ 0 := fun h0 => by
      have := Polynomial.derivative_eq_zero.mp h0
      omega
    have h1 := natDegree_le_of_dvd hdvd hne
    have h2 := natDegree_derivative_lt (p := minpoly ℤ (D.τ z)) (by omega)
    omega
  have hf : ∀ q : ℤ[X], eval (s (D.τ z)) (q.map (algebraMap ℤ R)) = s (aeval (D.τ z) q) := fun q => by
    rw [eval_map_algebraMap]; exact Polynomial.aeval_algHom_apply s.toIntAlgHom (D.τ z) q
  have hroot : IsRoot ((minpoly ℤ (D.τ z)).map (algebraMap ℤ R)) (s (D.τ z)) := by
    show eval _ _ = 0
    rw [hf, minpoly.aeval, map_zero]
  have hzero : aeval z (minpoly ℤ (D.τ z)) = 0 := D.τ_inj (by
    rw [map_zero]
    exact (Polynomial.aeval_algHom_apply D.τ.toIntAlgHom z _).symm.trans (minpoly.aeval ℤ _))
  refine ⟨((minpoly ℤ (D.τ z)).map (algebraMap ℤ R)) /ₘ (X - C (s (D.τ z))), ?_, ?_⟩
  · have hdiv := mul_divByMonic_eq_iff_isRoot.mpr hroot
    have := congrArg (aeval (ρ z)) hdiv
    rw [map_mul, map_sub, aeval_X, aeval_C] at this
    rw [this, aeval_map_algebraMap]
    exact (Polynomial.aeval_algHom_apply ((ρ.comp (Subring.center D.O).subtype).toIntAlgHom) z _).trans
      (by rw [hzero, map_zero])
  · have hder := congrArg derivative (mul_divByMonic_eq_iff_isRoot.mpr hroot)
    have := congrArg (eval (s (D.τ z))) hder
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at this
    rw [this, derivative_map, hf]
    exact isUnit_of_ne_zero s _ hpd

end Adm
end UnitaryShimuraModels
end
end
section
open TensorProduct Module
noncomputable section
set_option linter.style.haveILetI false
namespace UnitaryShimuraModels
namespace Adm
variable {T : Type} [CommRing T] {V : Type} [AddCommGroup V] [Module T V]
  {Ω : Type} [Field Ω] [Algebra T Ω] {W : Type} [AddCommGroup W] [Module Ω W]

theorem ker_eq_range (P : Module.End Ω W) (hP : IsIdempotentElem P) (c : Ω) (hc : c ≠ 0) (M : Module.End Ω W)
    (hM : M = algebraMap Ω _ c * (P - 1)) : LinearMap.ker M = LinearMap.range P := by
  ext v
  simp only [LinearMap.mem_ker, LinearMap.mem_range, hM, Module.End.mul_apply, Module.algebraMap_end_apply,
    LinearMap.sub_apply, Module.End.one_apply, smul_eq_zero, hc, false_or, sub_eq_zero]
  constructor
  · intro h; exact ⟨v, h⟩
  · rintro ⟨w, rfl⟩; exact congrArg (fun f : Module.End Ω W => f w) hP

omit [Algebra T Ω] in
theorem conj_zero_iff [Module.Finite Ω W] (Φ : Module.End T V →+* Module.End Ω W) (Y ea Ez G : Module.End T V)
    (hF : Y * ea = Y * ea * Ez) (hG : Ez = Y * ea * G) :
    (∀ v ∈ LinearMap.range (Φ ea), Φ Y v = 0) ↔ finrank Ω (LinearMap.range (Φ Ez)) = 0 := by
  rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h
    have h0 : Φ (Y * ea) = 0 := by
      ext w; rw [map_mul, Module.End.mul_apply]; exact h _ ⟨w, rfl⟩
    rw [hG, map_mul, h0, zero_mul]
  · intro h v ⟨w, hw⟩
    have : Φ (Y * ea) = 0 := by rw [hF, map_mul, h, mul_zero]
    rw [← hw, ← Module.End.mul_apply, ← map_mul, this, LinearMap.zero_apply]

def baseChangeConj (e : Ω ⊗[T] V ≃ₗ[Ω] W) : Module.End T V →+* Module.End Ω W :=
  e.conjRingEquiv.toRingHom.comp (Module.End.baseChangeHom T Ω V).toRingHom

theorem baseChangeConj_apply (e : Ω ⊗[T] V ≃ₗ[Ω] W) (f : Module.End T V) :
    baseChangeConj e f = e.conj (f.baseChange Ω) := rfl

theorem baseChangeConj_algebraMap (e : Ω ⊗[T] V ≃ₗ[Ω] W) (t : T) :
    baseChangeConj e (algebraMap T _ t) = algebraMap Ω _ (algebraMap T Ω t) := by
  rw [baseChangeConj_apply]
  ext w
  obtain ⟨w', rfl⟩ := e.surjective w
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, Module.algebraMap_end_apply, ← map_smul]
  congr 1
  induction w' using TensorProduct.induction_on with
  | zero => simp
  | tmul c v => rw [LinearMap.baseChange_tmul, Module.algebraMap_end_apply, ← smul_tmul, smul_tmul',
      algebraMap_smul]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

end Adm
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry TensorProduct Module NumberField IsLocalRing
noncomputable section
set_option linter.style.haveILetI false
namespace UnitaryShimuraModels
open AbS
namespace Adm
variable {k : Type} [Field k] [NumberField k]

theorem kottwitzCondition_locus_clopen (hEx : LieEx) (hD : ExistsUniqueLieDifferential) (hBC : LieAlgebraBaseChange) (D : Dat k) (T : Type) [CommRing T]
    [IsNoetherianRing T] [Algebra ℚ T] (s : 𝓞 k →+* T) (hs : IsUnit (s D.dis)) (X : AbS T D.g)
    (ι : D.O →+* End X) :
    ∃ C : Set (PrimeSpectrum T), IsClopen C ∧ ∀ (Ω : Type) [Field Ω] (φ : T →+* Ω) (X' : AbS Ω D.g)
      (ι' : D.O →+* End X') (gA : X'.A ⟶ X.A), IsBC φ X X' gA →
      (∀ b, Hom.m (End.h (ι' b)) ≫ gA = gA ≫ Hom.m (End.h (ι b))) →
      (KottwitzCondition₂ D (φ.comp s) X' ι' ↔ PrimeSpectrum.comap φ (closedPoint Ω) ∈ C) := by
  obtain ⟨d⟩ := (hEx T D.g X).1
  set ρ := (LieDifferentialRingHom d hD).comp ι
  have hu : IsUnit (s (D.τ D.a) - s (D.τ D.a')) := by have := hs; rwa [Dat.dis, map_sub] at this
  obtain ⟨u, hu'⟩ := hu
  set ea := algebraMap T (Module.End T d.V) ↑u⁻¹ * (ρ D.a - algebraMap T _ (s (D.τ D.a')))
  obtain ⟨hea, hA⟩ := quadE (ρ D.a) _ _ u hu' (quad_rel D s ρ)
  have hz : ∀ z : D.Z, ∃ Ez G : Module.End T d.V, IsIdempotentElem Ez ∧
      (ρ z - algebraMap T _ (s (D.τ z))) * ea = (ρ z - algebraMap T _ (s (D.τ z))) * ea * Ez ∧
      Ez = (ρ z - algebraMap T _ (s (D.τ z))) * ea * G := fun z => by
    obtain ⟨Q, hQ, hQu⟩ := z_rel D s ρ z
    refine zE (ρ z) ea hea ?_ _ Q hQ hQu
    have hza : Commute (ρ z) (ρ D.a) := by
      show ρ z * ρ D.a = ρ D.a * ρ z
      rw [← map_mul, ← map_mul, Subring.mem_center_iff.mp z.2 (D.a : D.O)]
    exact (Algebra.commute_algebraMap_right _ _).mul_right
      (hza.sub_right (Algebra.commute_algebraMap_right _ _))
  choose Ez G hEz hF hG using hz
  refine ⟨{x | rankAtStalk (LinearMap.range ea) x = D.N} ∩
    ⋂ z, {x | rankAtStalk (LinearMap.range (Ez z)) x = 0},
    (isClopen_rank ea hea _).inter (isClopen_iInter T _ fun z => isClopen_rank _ (hEz z) 0), ?_⟩
  intro Ω _ φ X' ι' gA hX hι
  letI := φ.toAlgebra
  have core : ∀ (d' : X'.Lie) (Dv' : D.O →+* Module.End Ω d'.V), (∀ b, Dv' b = LieDifferentialRingHom d' hD (ι' b)) →
      (((∀ (z : D.Z) (v : d'.V), Dv' D.a v = (φ.comp s) (D.τ D.a) • v → Dv' z v = (φ.comp s) (D.τ z) • v) ∧
        ∀ 𝔭 : PrimeSpectrum Ω, rankAtStalk
          (LinearMap.ker (Dv' D.a - (φ.comp s) (D.τ D.a) • (1 : Module.End Ω d'.V))) 𝔭 = D.N) ↔
      PrimeSpectrum.comap φ (closedPoint Ω) ∈ ({x | rankAtStalk (LinearMap.range ea) x = D.N} ∩
        ⋂ z, {x | rankAtStalk (LinearMap.range (Ez z)) x = 0})) := by
    intro d' Dv' hDv'
    obtain ⟨e, he⟩ := hBC T Ω D.g X X' gA hX d d'
    have hΦ : ∀ b, Dv' b = baseChangeConj e (ρ b) := fun b =>
      (hDv' b).trans (Dv_eq_conj_baseChange hD X X' gA hX d d' e he (ι b) (ι' b) (hι b))
    have hsc : ∀ (c : T) (f : Module.End Ω d'.V), (φ.comp s) (D.τ D.a) • f = algebraMap Ω _ (φ (s (D.τ D.a))) * f :=
      fun c f => by rw [Algebra.smul_def]; rfl
    have hM : Dv' D.a - (φ.comp s) (D.τ D.a) • (1 : Module.End Ω d'.V) =
        algebraMap Ω _ (φ (s (D.τ D.a) - s (D.τ D.a'))) * (baseChangeConj e ea - 1) := by
      have hA' : ρ D.a - algebraMap T _ (s (D.τ D.a)) =
          algebraMap T _ (s (D.τ D.a) - s (D.τ D.a')) * (ea - 1) := hA
      have := congrArg (baseChangeConj e) hA'
      rw [map_sub (baseChangeConj e) (ρ D.a), map_mul, map_sub (baseChangeConj e) ea 1, map_one, baseChangeConj_algebraMap,
        baseChangeConj_algebraMap] at this
      rw [hΦ, hsc 0, mul_one]; exact this
    have hc : φ (s (D.τ D.a) - s (D.τ D.a')) ≠ 0 := by
      rw [← hu']; exact (u.isUnit.map φ).ne_zero
    have hker := ker_eq_range (baseChangeConj e ea) (hea.map (baseChangeConj e)) _ hc _ hM
    have hrk : ∀ 𝔭 : PrimeSpectrum Ω, rankAtStalk
        (LinearMap.ker (Dv' D.a - (φ.comp s) (D.τ D.a) • (1 : Module.End Ω d'.V))) 𝔭 =
        rankAtStalk (LinearMap.range ea) (PrimeSpectrum.comap φ (closedPoint Ω)) := fun 𝔭 => by
      rw [hker, rankAtStalk_eq_finrank_of_free]
      exact finrank_conj e ea hea (closedPoint Ω)
    have hfr : ∀ P : Module.End T d.V, IsIdempotentElem P → finrank Ω (LinearMap.range (baseChangeConj e P)) =
        rankAtStalk (LinearMap.range P) (PrimeSpectrum.comap φ (closedPoint Ω)) := fun P hP =>
      finrank_conj e P hP _
    have hz' : ∀ z : D.Z, (∀ v : d'.V, Dv' D.a v = (φ.comp s) (D.τ D.a) • v → Dv' z v = (φ.comp s) (D.τ z) • v) ↔
        rankAtStalk (LinearMap.range (Ez z)) (PrimeSpectrum.comap φ (closedPoint Ω)) = 0 := fun z => by
      rw [← hfr _ (hEz z), ← conj_zero_iff (baseChangeConj e) _ ea (Ez z) (G z) (hF z) (hG z), ← hker]
      refine forall_congr' fun v => ?_
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero,
        map_sub, baseChangeConj_algebraMap, LinearMap.sub_apply, Module.algebraMap_end_apply, ← hΦ, sub_eq_zero]
      exact Iff.rfl
    constructor
    · rintro ⟨hzc, hr⟩
      refine ⟨?_, Set.mem_iInter.mpr fun z => (hz' z).mp (hzc z)⟩
      show rankAtStalk (LinearMap.range ea) (PrimeSpectrum.comap φ (closedPoint Ω)) = D.N
      rw [← hrk (closedPoint Ω)]; exact hr _
    · rintro ⟨hr, hzs⟩
      exact ⟨fun z => (hz' z).mpr (Set.mem_iInter.mp hzs z), fun 𝔭 => (hrk 𝔭).trans hr⟩
  constructor
  · rintro ⟨d'', Dv'', hIsD, hzc, hr⟩
    exact (core d'' Dv'' (fun b => eq_Dv_of_isD d'' hD (ι' b) _ (hIsD b))).mp ⟨hzc, hr⟩
  · intro hx
    obtain ⟨d'⟩ := (hEx Ω D.g X').1
    obtain ⟨h1, h2⟩ := (core d' ((LieDifferentialRingHom d' hD).comp ι') (fun b => rfl)).mpr hx
    exact ⟨d', (LieDifferentialRingHom d' hD).comp ι', fun b => isD_Dv d' hD (ι' b), h1, h2⟩

end Adm
end UnitaryShimuraModels
end
end
section
open Topology
noncomputable section
namespace UnitaryShimuraModels
namespace Adm

theorem isClosed_of_stable (T : Type) [CommRing T] [IsNoetherianRing T] (S : Set (PrimeSpectrum T))
    (hS : ∀ x y : PrimeSpectrum T, x ⤳ y → (x ∈ S ↔ y ∈ S)) : IsClosed S := by
  have hf := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := PrimeSpectrum T)
  have hU : S = ⋃ Z ∈ {Z ∈ irreducibleComponents (PrimeSpectrum T) | Z ⊆ S}, Z := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨Z, hZ, hxZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
        isIrreducible_singleton
      refine Set.mem_biUnion ⟨hZ, fun y hy => ?_⟩ (hxZ rfl)
      have hc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
      have hg : closure {IsIrreducible.genericPoint hZ.1} = Z := by
        rw [IsIrreducible.genericPoint_closure_eq hZ.1, hc.closure_eq]
      have h1 : IsIrreducible.genericPoint hZ.1 ⤳ x := specializes_iff_mem_closure.mpr (by rw [hg]; exact hxZ rfl)
      have h2 : IsIrreducible.genericPoint hZ.1 ⤳ y := specializes_iff_mem_closure.mpr (by rw [hg]; exact hy)
      exact (hS _ _ h2).mp ((hS _ _ h1).mpr hx)
    · exact Set.iUnion₂_subset fun Z hZ => hZ.2
  rw [hU]
  exact (hf.subset fun Z hZ => hZ.1).isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1

theorem isClopen_of_stable (T : Type) [CommRing T] [IsNoetherianRing T] (S : Set (PrimeSpectrum T))
    (hS : ∀ x y : PrimeSpectrum T, x ⤳ y → (x ∈ S ↔ y ∈ S)) : IsClopen S :=
  ⟨isClosed_of_stable T S hS,
    isClosed_compl_iff.mp (isClosed_of_stable T Sᶜ fun x y h => not_congr (hS x y h))⟩

end Adm
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField IsLocalRing Topology
noncomputable section
namespace UnitaryShimuraModels
open AbS
namespace Adm
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}

def MarkAt {Ω : Type} [Field Ω] (u : NaiveModuliObject₂ i Ω) : Prop :=
  ∃ μ : Mark D u.X u.ι u.u.pol i.t,
    (∀ j, (μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (μ.η (i.x r)).1 = spm (algebraMap Ω Ω) ≫ (u.Q r).1

def MarkOver {T : Type} [CommRing T] (u : NaiveModuliObject₂ i T) (x : PrimeSpectrum T) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (φ : T →+* Ω) (u' : NaiveModuliObject₂ i Ω) (gA : u'.X.A ⟶ u.X.A),
    u.IsNaiveObjectBaseChange₂ φ u' gA ∧ PrimeSpectrum.comap φ (closedPoint Ω) = x ∧ MarkAt u'

def MarkingWellDefined : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] [Algebra ℚ T] (u : NaiveModuliObject₂ i T) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : T →+* Ω)
  (u' : NaiveModuliObject₂ i Ω) (gA : u'.X.A ⟶ u.X.A), u.IsNaiveObjectBaseChange₂ φ u' gA → MarkOver u (PrimeSpectrum.comap φ (closedPoint Ω)) →
    MarkAt u'

def MarkingSpecializationInvariant : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (T : Type) [CommRing T]
  [IsNoetherianRing T] [Algebra ℚ T] (u : NaiveModuliObject₂ i T) (x y : PrimeSpectrum T), x ⤳ y →
    (MarkOver u x ↔ MarkOver u y)

end Adm

open Adm in
theorem admClopen_of_lie_of_marking (hEx : LieEx) (hD : ExistsUniqueLieDifferential) (hBC : LieAlgebraBaseChange) (hWD : MarkingWellDefined) (hSp : MarkingSpecializationInvariant) : AdmClopen := by
  intro k _ _ D i T _ _ _ s u hs
  obtain ⟨C₁, hC₁, hK⟩ := kottwitzCondition_locus_clopen hEx hD hBC D T s hs u.X u.ι
  refine ⟨C₁ ∩ {x | MarkOver u x}, hC₁.inter (isClopen_of_stable T _ fun x y h => hSp k D i T u x y h), ?_⟩
  intro Ω _ _ φ u' gA hu
  show KottwitzCondition₂ D (φ.comp s) u'.X u'.ι ∧ MarkAt u' ↔ _
  rw [hK Ω φ u'.X u'.ι gA hu.1 hu.2.1]
  constructor
  · rintro ⟨hk, hm⟩; exact ⟨hk, Ω, inferInstance, inferInstance, φ, u', gA, hu, rfl, hm⟩
  · rintro ⟨hk, hm⟩; exact ⟨hk, hWD k D i T u Ω φ u' gA hu hm⟩

end UnitaryShimuraModels
end
end
section
namespace UnitaryShimuraModels

theorem admClopen_of_marking (hWD : Adm.MarkingWellDefined) (hSp : Adm.MarkingSpecializationInvariant) : AdmClopen :=
  admClopen_of_lie_of_marking lieEx_holds lieD_holds lieBC_holds hWD hSp

end UnitaryShimuraModels
end
section
noncomputable section
namespace UnitaryShimuraModels
namespace UniformisationClosure
variable {k : Type} [Field k] [NumberField k] (D : Dat k)

def mL (m : ℕ) : AddSubgroup D.V := (D.Λ.toAddSubgroup).map (nsmulAddMonoidHom m)

theorem mem_multipleLattice {m : ℕ} {y : D.V} : y ∈ mL D m ↔ ∃ z ∈ D.Λ, m • z = y := by
  simp [mL]

variable {D} in
theorem V_inv {m : ℕ} (hm : 0 < m) (y : D.V) : (m : ℚ)⁻¹ • m • y = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

variable {D} in
theorem V_div {m : ℕ} (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

instance countable_V_Lam : Countable (D.V ⧸ D.Λ.toAddSubgroup) := by
  have hs : Function.Surjective (fun q : (Σ _ : ℕ+, Fin (2 * D.g) → ℤ) =>
      (QuotientAddGroup.mk (∑ j, q.2 j • (((q.1 : ℕ) : ℚ)⁻¹ • D.e j)) : D.V ⧸ D.Λ.toAddSubgroup)) := by
    intro y
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, hn, hy⟩ := D.tors y
    obtain ⟨c, z, hz, he⟩ := D.e_span n _ hn hy
    refine ⟨⟨⟨n, hn⟩, c⟩, ?_⟩
    have h1 : y = ∑ j, c j • ((n : ℚ)⁻¹ • D.e j) + z := by
      have := congrArg (fun w => (n : ℚ)⁻¹ • w) he
      simp only [V_inv hn, smul_add, Finset.smul_sum] at this
      rw [this]; congr 1
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    simp only [PNat.mk_coe]
    rw [QuotientAddGroup.eq, h1, neg_add_cancel_left]
    exact hz
  exact hs.countable

instance countable_quotient_multipleLattice (m : ℕ+) : Countable (D.V ⧸ mL D m) := by
  have hs : Function.Surjective (QuotientAddGroup.map D.Λ.toAddSubgroup (mL D m) (nsmulAddMonoidHom (m : ℕ))
      (fun y hy => by rw [AddSubgroup.mem_comap]; exact (mem_multipleLattice D).2 ⟨y, hy, by simp⟩)) := by
    intro y
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine ⟨QuotientAddGroup.mk (((m : ℕ) : ℚ)⁻¹ • y), ?_⟩
    show (QuotientAddGroup.mk (nsmulAddMonoidHom (m : ℕ) (((m : ℕ) : ℚ)⁻¹ • y)) : D.V ⧸ mL D m) = _
    simp [V_div m.pos]
  exact hs.countable

variable {D}
def Bd (δ : D.G) (m : ℕ) : Prop := 0 < m ∧ ∀ y ∈ D.Λ, m • δ • y ∈ D.Λ ∧ m • δ⁻¹ • y ∈ D.Λ

theorem exists_Bd (δ : D.G) : ∃ m, Bd δ m := by
  obtain ⟨a, ha, h1⟩ := D.G_commensurable δ
  obtain ⟨b, hb, h2⟩ := D.G_commensurable δ⁻¹
  refine ⟨a * b, Nat.mul_pos ha hb, fun y hy => ⟨?_, ?_⟩⟩
  · rw [mul_comm, mul_smul]; exact nsmul_mem (h1 y hy) _
  · rw [mul_smul]; exact nsmul_mem (h2 y hy) _

theorem core {δ δ' : D.G} {m n : ℕ} (hn : 0 < n) (h : Bd δ m) (h' : Bd δ' m)
    (hd : ∀ j, δ • ((n : ℚ)⁻¹ • D.e j) - δ' • ((n : ℚ)⁻¹ • D.e j) ∈ mL D m) :
    ∀ y ∈ D.Λ, (δ⁻¹ * δ') • y ∈ D.Λ := by
  intro y hy
  have hm := h.1
  obtain ⟨c, z, hz, rfl⟩ := D.e_span (m * m) y (Nat.mul_pos hm hm) hy
  have h1 : ∀ j, (δ⁻¹ * δ') • D.e j - D.e j ∈ D.Λ := by
    intro j
    obtain ⟨w, hw, he⟩ := (mem_multipleLattice D).1 (hd j)
    have h2 : δ' • D.e j = δ • D.e j - n • m • w := by
      have a1 : δ • D.e j = n • δ • ((n : ℚ)⁻¹ • D.e j) := by rw [smul_comm, V_div hn]
      have a2 : δ' • D.e j = n • δ' • ((n : ℚ)⁻¹ • D.e j) := by rw [smul_comm, V_div hn]
      rw [he, a1, a2, ← smul_sub]; abel_nf
    have h3 : (δ⁻¹ * δ') • D.e j - D.e j = -(n • m • δ⁻¹ • w) := by
      rw [mul_smul, h2, smul_sub, inv_smul_smul, smul_comm δ⁻¹ n, smul_comm δ⁻¹ m]; abel
    rw [h3]
    exact neg_mem (nsmul_mem (h.2 w hw).2 _)
  have h4 : (δ⁻¹ * δ') • ((m * m) • z) ∈ D.Λ := by
    have : (δ⁻¹ * δ') • ((m * m) • z) = m • δ⁻¹ • m • δ' • z := by
      simp only [mul_smul, smul_comm δ' m, smul_comm δ⁻¹ m]
    rw [this]
    exact (h.2 _ (h'.2 z hz).1).2
  have h5 : (δ⁻¹ * δ') • (∑ j, c j • D.e j) ∈ D.Λ := by
    rw [Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_comm]
    refine zsmul_mem ?_ _
    have := D.Λ.add_mem (h1 j) (D.e_mem j)
    simpa using this
  rw [smul_add]
  exact D.Λ.add_mem h5 h4

variable (D) in
theorem countable_cosets (i : Lev D) (hr : i.r = 0) :
    ∃ (C : Type) (_ : Countable C) (f : D.G → C), ∀ δ δ', f δ = f δ' → δ⁻¹ * δ' ∈ i.K := by
  choose mm hmm using (exists_Bd (D := D))
  let mp : D.G → ℕ+ := fun δ => ⟨mm δ, (hmm δ).1⟩
  let code : (m : ℕ+) → D.G → (Fin (2 * D.g) → D.V ⧸ mL D m) :=
    fun m δ j => QuotientAddGroup.mk (δ • ((i.n : ℚ)⁻¹ • D.e j))
  refine ⟨Σ m : ℕ+, (Fin (2 * D.g) → D.V ⧸ mL D m), inferInstance, fun δ => ⟨mp δ, code (mp δ) δ⟩, ?_⟩
  intro δ δ' he
  have hn : 0 < i.n := by have := i.hn; omega
  have key : ∀ (a b : ℕ+), a = b → Bd δ a → Bd δ' b → HEq (code a δ) (code b δ') → δ⁻¹ * δ' ∈ i.K := by
    rintro a _ rfl h1 h2 h3
    have h4 := eq_of_heq h3
    have hd : ∀ j, δ • ((i.n : ℚ)⁻¹ • D.e j) - δ' • ((i.n : ℚ)⁻¹ • D.e j) ∈ mL D a := by
      intro j
      have := QuotientAddGroup.eq.1 (congrFun h4 j)
      rw [← neg_mem_iff]
      simpa [sub_eq_add_neg, add_comm] using this
    have hd' : ∀ j, δ' • ((i.n : ℚ)⁻¹ • D.e j) - δ • ((i.n : ℚ)⁻¹ • D.e j) ∈ mL D a := fun j => by
      rw [← neg_sub]; exact neg_mem (hd j)
    have c1 := core hn h1 h2 hd
    have c2 := core hn h2 h1 hd'
    refine ⟨fun y => ⟨fun hy => ?_, c1 y⟩, fun j => ?_, fun s => absurd s.2 (by omega)⟩
    · have := c2 _ hy
      simpa [mul_smul] using this
    · obtain ⟨w, hw, he⟩ := (mem_multipleLattice D).1 (hd' j)
      have h5 : (δ⁻¹ * δ') • ((i.n : ℚ)⁻¹ • D.e j) - (i.n : ℚ)⁻¹ • D.e j = (a : ℕ) • δ⁻¹ • w := by
        rw [smul_comm (a : ℕ) δ⁻¹, he, smul_sub, inv_smul_smul, mul_smul]
      rw [h5]
      exact (h1.2 w hw).2
  obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 he
  exact key _ _ e1 (hmm δ) (hmm δ') e2

end UniformisationClosure
end UnitaryShimuraModels
end
end
section
open NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace LevelGroupFixedPoints
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem fix_tors (i : Lev D) (M : ℕ) (hM : 0 < M) {a : D.G} (ha : a ∈ (i.full M hM).K) {y : D.V}
    (hy : M • y ∈ D.Λ) : a • y - y ∈ D.Λ := by
  obtain ⟨c, z, hz, e⟩ := D.e_span M (M • y) hM hy
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hinv : ∀ v : D.V, (M : ℚ)⁻¹ • (M • v) = v := fun v => by
    rw [← Nat.cast_smul_eq_nsmul ℚ M, smul_smul, inv_mul_cancel₀ hM', one_smul]
  have e' : y = ∑ j, c j • ((M : ℚ)⁻¹ • D.e j) + z := by
    have := congrArg (fun v => (M : ℚ)⁻¹ • v) e
    simp only [hinv, smul_add, Finset.smul_sum] at this
    rw [this]
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  have hfix : ∀ j, a • ((M : ℚ)⁻¹ • D.e j) - (M : ℚ)⁻¹ • D.e j ∈ D.Λ := fun j => by
    have := ha.2.2 (Fin.natAdd i.r j)
    simpa [Lev.full, Fin.append_right] using this
  have hz' : a • z - z ∈ D.Λ := D.Λ.sub_mem ((ha.1 z).2 hz) hz
  have e2 : a • y - y = ∑ j, c j • (a • ((M : ℚ)⁻¹ • D.e j) - (M : ℚ)⁻¹ • D.e j) + (a • z - z) := by
    conv_lhs => rw [e']
    rw [smul_add, Finset.smul_sum]
    simp only [smul_comm a (c _), smul_sub, Finset.sum_sub_distrib]
    abel
  rw [e2]
  exact D.Λ.add_mem (D.Λ.sum_mem fun j _ => zsmul_mem (hfix j) (c j)) hz'

theorem conj_lvl (i : Lev D) (δ : D.G) : ∃ (M : ℕ) (hM : 0 < M), ∀ a ∈ (i.full M hM).K,
    a ∈ i.K ∧ δ⁻¹ * a * δ ∈ i.K := by
  obtain ⟨n₁, h₁, H₁⟩ := D.G_commensurable δ
  obtain ⟨n₂, h₂, H₂⟩ := D.G_commensurable δ⁻¹
  have hn : 0 < i.n := by have := i.hn; omega
  have hR : 0 < i.n * i.m := Nat.mul_pos hn i.hm
  have hM : 0 < i.n * i.m * n₁ * n₂ := Nat.mul_pos (Nat.mul_pos hR h₁) h₂
  refine ⟨_, hM, fun a ha => ⟨⟨ha.1, ha.2.1, fun s => ?_⟩, ?_⟩⟩
  · have := ha.2.2 (Fin.castAdd _ s)
    simpa [Lev.full] using this
  have hn₂ : (n₂ : ℚ) ≠ 0 := by exact_mod_cast h₂.ne'
  have key : ∀ a ∈ (i.full _ hM).K, ∀ y : D.V, (i.n * i.m) • y ∈ D.Λ → (δ⁻¹ * a * δ) • y - y ∈ D.Λ := by
    intro a ha y hy
    let w : D.V := (n₂ : ℚ)⁻¹ • (δ • y)
    have hw : n₂ • w = δ • y := by
      rw [← Nat.cast_smul_eq_nsmul ℚ n₂, smul_smul, mul_inv_cancel₀ hn₂, one_smul]
    have hMw : (i.n * i.m * n₁ * n₂) • w ∈ D.Λ := by
      rw [mul_smul, hw, mul_comm (i.n * i.m) n₁, mul_smul, smul_comm (i.n * i.m) δ y]
      exact H₁ _ hy
    have h1 := fix_tors i _ hM ha hMw
    have e1 : n₂ • δ⁻¹ • (a • w - w) = δ⁻¹ • (a • (n₂ • w) - n₂ • w) := by
      rw [smul_comm n₂ δ⁻¹, smul_sub n₂, smul_comm n₂ a]
    have e2 : (δ⁻¹ * a * δ) • y - y = n₂ • δ⁻¹ • (a • w - w) := by
      rw [e1, hw, smul_sub, inv_smul_smul, mul_smul, mul_smul]
    rw [e2]
    exact H₂ _ h1
  have sub : ∀ a ∈ (i.full _ hM).K, ∀ y ∈ D.Λ, (δ⁻¹ * a * δ) • y ∈ D.Λ := fun a ha y hy => by
    have := D.Λ.add_mem (key a ha y (nsmul_mem hy _)) hy
    rwa [sub_add_cancel] at this
  refine ⟨fun y => ⟨fun h => ?_, sub a ha y⟩, fun j => key a ha _ ?_, fun s => key a ha _ ?_⟩
  · have h2 := sub a⁻¹ ((i.full _ hM).K.inv_mem ha) _ h
    have e : (δ⁻¹ * a⁻¹ * δ) • (δ⁻¹ * a * δ) • y = y := by
      simp [mul_smul]
    rwa [e] at h2
  · have hn' : (i.n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have e : i.n • (i.n : ℚ)⁻¹ • D.e j = D.e j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ i.n, smul_smul, mul_inv_cancel₀ hn', one_smul]
    rw [mul_comm, mul_smul, e]
    exact nsmul_mem (D.e_mem j) _
  · rw [mul_comm, mul_smul, smul_comm]
    exact nsmul_mem (i.hx s) _

end LevelGroupFixedPoints
end UnitaryShimuraModels
end
end
section
noncomputable section
namespace UnitaryShimuraModels.GoodReductionCriterion₂
def TateModuleUnipotence : Prop := ∀ {p : ℕ} [Fact p.Prime] {M : Type} [AddCommGroup M] {G : Type} [Monoid G] [DistribMulAction G M]
    (g : G) {a : ℕ} (_ : 3 ≤ p ^ a) (_ : ∀ x ∈ Submodule.torsionBy ℤ M ((p ^ a : ℕ) : ℤ), g • x = x)
    {m : ℕ} (_ : 0 < m) {n : ℕ} (_ : ((TateModule.rep p M G g) ^ m - 1) ^ n = 0),
    (TateModule.rep p M G g - 1) ^ n = 0
variable {M : Type} [AddCommGroup M] {G : Type} [Group G] [DistribMulAction G M]

theorem pow_fix (l : ℕ) (w : G) (h : ∀ x : M, l • x = 0 → w • x = x) (n : ℕ) :
    ∀ x : M, l ^ n • x = 0 → w ^ l ^ n • x = x := by
  have hp : ∀ (k : ℕ) (x : M), l • x = 0 → w ^ k • x = x := fun k x hx =>
    (MulAction.stabilizer G x).pow_mem (h x hx) k
  induction n with
  | zero => intro x hx; simp only [pow_zero, one_smul] at hx; simp [hx]
  | succ n ih =>
    intro x hx
    have h1 : w ^ l ^ n • (l • x) = l • x := ih _ (by rw [← mul_smul, ← pow_succ, hx])
    have hd : l • (w ^ l ^ n • x - x) = 0 := by rw [smul_sub, ← smul_comm, h1, sub_self]
    have h2 : ∀ k : ℕ, (w ^ l ^ n) ^ k • x = x + k • (w ^ l ^ n • x - x) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', mul_smul, ihk, smul_add, smul_comm, hp _ _ hd, succ_nsmul]; abel
    rw [pow_succ, pow_mul, h2, hd, add_zero]

theorem wild_fix (l p : ℕ) (hlp : l.Coprime p) (w : G) (h : ∀ x : M, l • x = 0 → w • x = x) (n a : ℕ)
    (x : M) (hx : l ^ n • x = 0) (ha : w ^ p ^ a • x = x) : w • x = x := by
  have h1 : w ^ l ^ n ∈ MulAction.stabilizer G x := pow_fix l w h n x hx
  have h2 : w ^ p ^ a ∈ MulAction.stabilizer G x := ha
  have hc : IsCoprime ((l ^ n : ℕ) : ℤ) ((p ^ a : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow _ _ hlp)
  obtain ⟨u, v, huv⟩ := hc
  have : w = (w ^ l ^ n) ^ u * (w ^ p ^ a) ^ v := by
    rw [← zpow_natCast w, ← zpow_natCast w, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ u, mul_comm _ v,
      huv, zpow_one]
  have h3 : w ∈ MulAction.stabilizer G x := by
    rw [this]; exact mul_mem (zpow_mem h1 _) (zpow_mem h2 _)
  exact h3

theorem unip (hT : TateModuleUnipotence) (l d q : ℕ) [hl : Fact l.Prime] (hq : 2 ≤ q)
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((l ^ n : ℕ) : ℤ)) = (l ^ n) ^ d) (τ φ : G)
    (hτ : ∀ x : M, l ^ 2 • x = 0 → τ • x = x)
    (hrel : ∀ (n : ℕ) (x : M), l ^ n • x = 0 → (φ * τ) • x = (τ ^ q * φ) • x) :
    ∃ N : ℕ, ∀ (n : ℕ) (x : M), l ^ n • x = 0 → (fun y => τ • y - y)^[N] x = 0 := by
  obtain ⟨⟨b⟩, hsurj⟩ := TateModule.nonempty_basis_and_forall_exists_proj_eq_of_natCard_torsionBy_eq_pow l M d hcard
  let ρ := TateModule.rep l M G
  let F : Module.End ℤ_[l] (TateModule l M) →+* Module.End ℚ_[l] (Fin d → ℚ_[l]) :=
    (Matrix.toLinAlgEquiv' (R := ℚ_[l]) (n := Fin d)).toRingEquiv.toRingHom.comp
      ((RingHom.mapMatrix (algebraMap ℤ_[l] ℚ_[l])).comp (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom)
  have hF : Function.Injective F := by
    intro x y h
    exact (LinearMap.toMatrixAlgEquiv b).injective (Matrix.map_injective (IsFractionRing.injective ℤ_[l] ℚ_[l])
      ((Matrix.toLinAlgEquiv' (R := ℚ_[l]) (n := Fin d)).injective h))
  have hr : ρ φ * ρ τ = ρ τ ^ q * ρ φ := by
    rw [← map_pow, ← map_mul, ← map_mul]
    ext x n
    exact hrel n _ ((natCast_zsmul _ _).symm.trans (TateModule.torsion x n))
  obtain ⟨e, he, N, hN⟩ := Module.End.exists_isNilpotent_pow_sub_one_of_mul_eq_pow_mul_of_isUnit
    (F (ρ τ)) (F (ρ φ)) (((Group.isUnit τ).map ρ).map F) (((Group.isUnit φ).map ρ).map F) hq
    (by rw [← map_pow, ← map_mul F, ← map_mul F, hr])
  have h1 : (ρ τ ^ e - 1) ^ N = 0 := hF (by simpa using hN)
  have h2 := hT τ (a := 2)
    (by have := hl.out.two_le; nlinarith) (fun x hx => hτ x ((natCast_zsmul _ _).symm.trans hx)) he h1
  refine ⟨N, fun n x hx => ?_⟩
  obtain ⟨y, rfl⟩ := hsurj n x ((natCast_zsmul _ _).trans hx)
  have h3 : ∀ (k : ℕ) (y : TateModule l M), (fun y => τ • y - y)^[k] ((y : ℕ → M) n) =
      ((((ρ τ - 1) ^ k) y : TateModule l M) : ℕ → M) n := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ, Module.End.mul_apply, ← ih, Function.iterate_succ_apply]; rfl
  rw [h3, h2]; rfl

variable {k : Type} [Field k] [NumberField k] {D : Dat k}
theorem mem_T1 {l : ℕ} {c : D.Z} {x : D.V ⧸ D.Λ} :
    x ∈ T1 D l c ↔ ∃ n : ℕ, l ^ n • x = 0 ∧ (c : D.O) ^ n • x = 0 := Iff.rfl

theorem fix_T1 (dv : Div D) [Module D.O M] [SMulCommClass G D.O M] (j : (D.V ⧸ D.Λ) →ₗ[D.O] M)
    (hj : Function.Injective j) (hs : ∀ (x : M) (n : ℕ), 0 < n → n • x = 0 → ∃ y, j y = x) (τ : G) (N : ℕ)
    (hN : ∀ (n : ℕ) (x : M), dv.l ^ n • x = 0 → (fun y => τ • y - y)^[N] x = 0)
    (x : T1 D dv.l dv.c) : τ • j x = j x := by
  let F : M →ₗ[D.O] M := DistribMulAction.toLinearMap D.O M τ - LinearMap.id
  have hF : ∀ y, F y = τ • y - y := fun y => rfl
  let j' : T1 D dv.l dv.c →ₗ[D.O] M := j.comp (Submodule.subtype _)
  have hj' : Function.Injective j' := hj.comp Subtype.val_injective
  have hm : ∀ x, F (j' x) ∈ LinearMap.range j' := by
    rintro ⟨x, n, h1, h2⟩
    have e1 : dv.l ^ n • F (j x) = 0 := by rw [← map_nsmul, ← map_nsmul, h1, map_zero, map_zero]
    have e2 : (dv.c : D.O) ^ n • F (j x) = 0 := by rw [← map_smul, ← map_smul, h2, map_zero, map_zero]
    obtain ⟨y, hy⟩ := hs _ _ (pow_pos dv.prime.pos n) e1
    refine ⟨⟨y, n, hj ?_, hj ?_⟩, hy⟩
    · rw [map_nsmul, hy, e1, map_zero]
    · rw [map_smul, hy, e2, map_zero]
  let u : Module.End D.O (T1 D dv.l dv.c) :=
    (LinearEquiv.ofInjective j' hj').symm.toLinearMap.comp ((F.comp j').codRestrict _ hm)
  have hu : ∀ x, j' (u x) = F (j' x) := fun x =>
    congrArg Subtype.val ((LinearEquiv.ofInjective j' hj').apply_symm_apply ⟨F (j' x), hm x⟩)
  have hp : ∀ (m : ℕ) x, j' ((u ^ m) x) = (fun y => τ • y - y)^[m] (j' x) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [pow_succ, Module.End.mul_apply, ih, hu, Function.iterate_succ_apply]; rfl
  have h0 : u = 0 := dv.nonil u ⟨N, by
    ext1 x
    apply hj'
    obtain ⟨n, h1, -⟩ := x.2
    rw [hp, hN n _ (by rw [← map_nsmul]; show j (dv.l ^ n • x.1) = 0; rw [h1, map_zero])]; simp⟩
  have := hu x
  rw [h0, hF] at this
  simp only [LinearMap.zero_apply, map_zero] at this
  exact sub_eq_zero.1 this.symm

theorem T1_div (l : ℕ) (hl : l.Prime) (c : D.Z) (hfin : Finite {x : D.V ⧸ D.Λ // l • x = 0}) (m : ℕ) (hm : 0 < m)
    (x : T1 D l c) : ∃ y : T1 D l c, m • y = x := by
  have hl1 : ∀ x : T1 D l c, ∃ y : T1 D l c, l • y = x := by
    rintro ⟨x, n, h1, h2⟩
    obtain ⟨v, rfl⟩ := D.Λ.mkQ_surjective x
    set y := D.Λ.mkQ ((l : ℚ)⁻¹ • v)
    have hy : l • y = D.Λ.mkQ v := by
      rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hl.ne_zero), one_smul]
    have hz : ∀ a : ℕ, l • ((c : D.O) ^ (a + n) • y) = 0 := fun a => by
      rw [smul_comm, hy, pow_add, mul_smul, h2, smul_zero]
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun a : ℕ => (⟨_, hz a⟩ : {x : D.V ⧸ D.Λ // l • x = 0}))
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm he.symm (by omega)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have he' : (c : D.O) ^ (a + r + 1 + n) • y = (c : D.O) ^ (a + n) • y := (congrArg Subtype.val he).symm
    have hk : ∀ s : ℕ, (c : D.O) ^ (s * (r + 1) + (a + n)) • y = (c : D.O) ^ (a + n) • y := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [show (s + 1) * (r + 1) + (a + n) = s * (r + 1) + (a + r + 1 + n) by ring, pow_add, mul_smul, he',
          ← mul_smul, ← pow_add, ih]
    have ht : l • ((c : D.O) ^ (n * (r + 1)) • y) = 0 := by
      rw [show n * (r + 1) = n * r + n by ring]; exact hz _
    refine ⟨⟨y - (c : D.O) ^ (n * (r + 1)) • y, a + n + 1, ?_, ?_⟩, Subtype.ext ?_⟩
    · rw [pow_succ, mul_smul, smul_sub, ht, sub_zero, hy, pow_add, mul_smul, h1, smul_zero]
    · rw [pow_succ', mul_smul, smul_sub, ← mul_smul, ← pow_add, add_comm (a + n), hk, sub_self, smul_zero]
    · show l • (y - _) = _
      rw [smul_sub, ht, sub_zero, hy]
  have hl2 : ∀ (a : ℕ) (x : T1 D l c), ∃ y : T1 D l c, l ^ a • y = x := by
    intro a
    induction a with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ a ih =>
      intro x
      obtain ⟨y, rfl⟩ := ih x
      obtain ⟨z, rfl⟩ := hl1 y
      exact ⟨z, by rw [pow_succ, mul_smul]⟩
  obtain ⟨a, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' l hl.ne_one
  obtain ⟨y, rfl⟩ := hl2 a x
  obtain ⟨n, h1, -⟩ := y.2
  have h1' : l ^ n • y = 0 := Subtype.ext h1
  have hc : IsCoprime ((m' : ℕ) : ℤ) ((l ^ n : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hl).2 hm').symm)
  obtain ⟨u, v, huv⟩ := hc
  refine ⟨u • y, ?_⟩
  rw [mul_smul]; congr 1
  have : y = (u * m' + v * (l ^ n : ℕ) : ℤ) • y := by rw [huv, one_smul]
  conv_rhs => rw [this, add_smul, mul_smul v, natCast_zsmul, h1', smul_zero, add_zero, mul_comm, mul_smul,
    natCast_zsmul]
end UnitaryShimuraModels.GoodReductionCriterion₂
end
end
