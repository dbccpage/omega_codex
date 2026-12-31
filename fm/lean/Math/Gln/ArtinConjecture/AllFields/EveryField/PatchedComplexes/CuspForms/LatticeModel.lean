import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LocallyAlgebraicDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeModel.LocallyAlgebraicSpan
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeModel.BorelCharacters
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open Polynomial Topology Ch _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio _root_.ArtinAllFields.Top.PrincipalSeries₂ LatticeModel

namespace LatticeModel
variable {p N : ℕ} [Fact p.Prime] {K W : Type} [Field K] [NumberField K] [AddCommGroup W] [Module ℂ W] (X : Side p K) (S : Finset (Pl K)) (ξ : Top.Chars K N ℂ)
  (σ : Representation ℂ (GA K N) W) (y : W)

def cf : Module.Dual ℂ W →ₗ[ℂ] GA K N → ℂ := .pi fun a => .applyₗ (σ (modelCoordinateChange X a) y)

theorem matrixCoefficient_apply (ℓ a) : cf X σ y ℓ a = ℓ (σ (modelCoordinateChange X a) y) := rfl

theorem cf_mul_left (ℓ g a) : cf X σ y ℓ (g * a) = cf X σ y (ℓ ∘ₗ σ (X.nat g)) a := by rw [matrixCoefficient_apply, swap_mul_eq_nat_mul_swap, map_mul]; rfl

theorem cf_mul_right_of_eigenvector {b} {z : ℂ} (h : σ (fl X b) y = z • y) (ℓ a) : cf X σ y ℓ (a * b) = z * cf X σ y ℓ a := by simp [matrixCoefficient_apply, swap_mul_eq_swap_mul_flip, h]

def fn : (ξ.on S fun _ => ⊤).ind ℂ →ₗ[ℂ] GA K N → ℂ := .funLeft ℂ ℂ (modelCoordinateChange X) ∘ₗ Submodule.subtype _

theorem fn_apply (F a) : fn X S ξ F a = F.1 (modelCoordinateChange X a) := rfl

theorem fn_inj : Function.Injective (fn X S ξ) := fun _ _ h => Subtype.ext (funext fun a => by simpa only [fn_apply, adelic_swap_swap] using congrFun h (modelCoordinateChange X a))

variable {S} (hS : wild p K ⊆ S)
include hS

theorem isSmoothCompactInduced_function (F) : Sm (xi (S := S) X ξ) (fn X S ξ F) := by
  obtain ⟨lc, eqv, Y, c, su⟩ := F.2
  refine ⟨lc.comp_continuous (continuous_adelic_swap X), fun a b => ?_, _, c.image (continuous_adelic_swap X), fun a n => ?_⟩
  · rw [fn_apply, swap_mul_eq_swap_mul_flip]; exact eqv _ _ (isBorelAt_dgs X ξ hS b) _
  obtain ⟨h, t, B, m⟩ := su (modelCoordinateChange X a) n
  exact (of_isBor X ξ hS B).imp fun b e => ⟨_, m, by rw [swap_mul_eq_swap_mul_flip, adelic_swap_swap, e.1]⟩

theorem fn_onto (F) (sm : Sm (xi (S := S) X ξ) F) : ∃ u, fn X S ξ u = F := by
  obtain ⟨lc, eqv, Y, c, su⟩ := sm
  refine ⟨⟨F ∘ modelCoordinateChange X, lc.comp_continuous (continuous_adelic_swap X), fun h t B a => ?_, _, c.image (continuous_adelic_swap X), fun a n => ?_⟩, funext fun a => congrArg F (adelic_swap_swap X a)⟩
  · obtain ⟨b, e, k⟩ := of_isBor X ξ hS B
    have := eqv (modelCoordinateChange X a) b
    rwa [e, k, ← swap_mul_eq_swap_mul_flip] at this
  obtain ⟨b, m⟩ := su _ n
  exact ⟨_, _, isBorelAt_dgs X ξ hS b, _, m, by rw [swap_mul_eq_swap_mul_flip, adelic_swap_swap]⟩

theorem tensorMul_hecke {v} (hv : v ∉ S) (i : Fin N) (fix : ∀ k, σ (ArithmeticGroupCohomology.localToAdelicGL v k) y = y) (T : Module.End ℂ ((ξ.on S fun _ => ⊤).ind ℂ)) (hT : ∀ F, (T F).1 = Top.hecke v i F.1) (x) :
    tensorMul (cf X σ y) (fn X S ξ) (T.lTensor _ x) = heckeT v (i + 1) (tensorMul (cf X σ y) (fn X S ξ) x) := by
  have e (k : GL (Fin N) (AdelicSymplecticBasics.Fv K v)) : fl X (ArithmeticGroupCohomology.localToAdelicGL v k) = ArithmeticGroupCohomology.localToAdelicGL v k := by
    simpa [part_single, cmp_loc_self] using fl_part_eq_of_forall_notMem (X := X) (T := {v}) (fun _ c => off_P hS _ (c ▸ hv)) (ArithmeticGroupCohomology.localToAdelicGL v k)
  have r (ℓ F a k) : tensorMul (cf X σ y) (fn X S ξ) (ℓ ⊗ₜ F) (a * ArithmeticGroupCohomology.localToAdelicGL v k) = cf X σ y ℓ a * F.1 (modelCoordinateChange X a * ArithmeticGroupCohomology.localToAdelicGL v k) := by
    simp only [tensorMul_tmul, matrixCoefficient_apply, fn_apply, swap_mul_eq_swap_mul_flip, e, map_mul, Module.End.mul_apply, fix]
  rw [← Top.PrincipalSeries₂.hecke_eq]
  · funext a
    rw [Top.InductionDescent₂.hecke_eq_sum]
    induction x with
    | zero => simp
    | tmul ℓ F => simp only [r]; rw [LinearMap.lTensor_tmul, tensorMul_tmul, fn_apply, hT, Top.InductionDescent₂.hecke_eq_sum, Finset.mul_sum]
    | add _ _ x y => simp only [map_add, Pi.add_apply, x, y, Finset.sum_add_distrib]
  · intro k m a
    induction x with
    | zero => simp
    | tmul ℓ F => rw [r, ind_right F.2 (loc_mem m) fun w c => cmp_loc_ne (ne_of_mem_of_not_mem c hv) _]; rfl
    | add _ _ x y => simp only [map_add, Pi.add_apply, x, y]
end LatticeModel

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : CharactersWithLocalConditions.Fld} [NumberField K] [NumberField.IsTotallyComplex K] {O W : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra ℤ_[p] O] [AddCommGroup W] [Module ℂ W] {X : Side p K} {S V : Finset (Pl K)} {δ : Fin N → (Af K)ˣ →* Oˣ} {e : O →+* ℂ}

theorem IsAlgRep.exists_dat [Module.Finite ℤ_[p] O] {ι : ℚ_[p] →+* ℂ} {m} {σ : Representation ℂ (GA K N) W} {y} (h : IsAlgRep ι m σ y) (inj : Function.Injective e)
    (eι : ∀ a : ℤ_[p], e (algebraMap _ _ a) = ι a) (low : IsLow X δ m S) :
    ∃ D : HidaTheory.Dat p N O ℂ (S : Set (Pl K)), D.For X δ ∧ IsModel X S (smooth X δ m e) (σ.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N)) e D.ps := by
  have := h.fin
  have hS := low.lev.wild
  obtain ⟨D, rfl, hc, hχ, hψ⟩ : ∃ D : HidaTheory.Dat p N O ℂ (S : Set (Pl K)), D.e = e ∧ D.𝔄 = (cf X σ y).range ∧ D.χ = BorelIwasawa.chi X S δ ∧
      ∀ b, D.ψ b = D.e (D.χ b) * xi X (smooth X δ m e) b := by
    refine ⟨⟨e, inj, (cf X σ y).range, Submodule.fg_range _, ?_, fun b => e (BorelIwasawa.chi X S δ b) * xi X (smooth X δ m e) b, ?_, BorelIwasawa.chi X S δ, ?_, ?_⟩, rfl, rfl, rfl, fun _ => rfl⟩
    · rintro _ ⟨ℓ, rfl⟩ g
      exact ⟨_, (funext (cf_mul_left X σ y ℓ g)).symm⟩
    · rintro _ ⟨ℓ, rfl⟩ a b
      rw [chi_mul_xi X e eι]
      exact cf_mul_right_of_eigenvector X σ y (h.eig S hS _ _ fun v c => tri_cmpGL_dgs X b v (hS c)) ℓ a
    · exact (xi_near X e low).imp fun _ k => ⟨k.1, fun b m => by rw [k.2 b m, mul_one]⟩
    · obtain ⟨ℓ, k⟩ := h.top
      refine ⟨_, ⟨ℓ ∘ₗ σ (modelCoordinateChange X 1)⁻¹, rfl⟩, fun l o => ?_⟩
      rw [← one_mul l, matrixCoefficient_apply, swap_mul_eq_swap_mul_flip, map_mul, LinearMap.comp_apply, Module.End.mul_apply, σ.inv_self_apply, k _ (low_flip X o)]
  have dense (ℓ a) (k : ∀ᶠ x in 𝓝 a, cf X σ y ℓ x = 0) : ℓ = 0 := h.dense ℓ (modelCoordinateChange X a) <| by
    simpa only [matrixCoefficient_apply, adelic_swap_swap] using ((continuous_adelic_swap X).tendsto' _ _ (adelic_swap_swap X a)).eventually k
  let : Algebra (FractionRing O) ℂ := (IsFractionRing.lift inj).toAlgebra
  have he (o) : algebraMap (FractionRing O) ℂ (algebraMap O _ o) = D.e o := IsFractionRing.lift_algebraMap inj o
  obtain ⟨κ, hκ⟩ : ∃ κ : ℚ_[p] →+* FractionRing O, ∀ a : ℤ_[p], κ a = algebraMap O _ (algebraMap _ _ a) :=
    ⟨_, IsFractionRing.lift_algebraMap (K := ℚ_[p]) (g := (algebraMap O (FractionRing O)).comp (algebraMap ℤ_[p] O)) <|
      (IsFractionRing.injective O (FractionRing O)).comp fun a b k => PadicInt.ext (ι.injective ((eι a).symm.trans ((congrArg D.e k).trans (eι b))))⟩
  have hι : (algebraMap _ ℂ).comp κ = ι := IsFractionRing.ringHom_ext (A := ℤ_[p]) fun a => (congrArg (algebraMap _ ℂ) (hκ a)).trans ((he _).trans (eι a))
  have rat : D.𝔄 ≤ .span ℂ {α ∈ D.𝔄 | ∃ g ∈ cts O (FractionRing O) (GA K N), algebraMap _ ℂ ∘ g = α} := by
    refine hc.le.trans ?_
    rw [← Submodule.map_top, ← h.rat, Submodule.map_span_le]
    exact fun ℓ ⟨f, c, k⟩ => Submodule.subset_span ⟨hc.ge ⟨ℓ, rfl⟩, _, padic_comp_mem_cts κ hκ (c.comp (continuous_adelic_swap X)), funext fun a => (RingHom.congr_fun hι _).trans (k _).symm⟩
  refine ⟨D, ⟨low.lev, hχ, lc_mod D he rat⟩, tensorMul (cf X σ y) (fn X S _), tensorMul_injective dense (fn_inj X S _) fun F => (isSmoothCompactInduced_function X _ hS F).lc, le_antisymm ?_ ?_,
    fun γ x a => ?_, fun V le a => ?_⟩
  · rintro _ ⟨x, rfl⟩
    induction x with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul ℓ F => exact mul_mem_span D hψ he rat (xi_mem X D.e _ fun o => ⟨_, he o⟩) (hc.ge ⟨ℓ, rfl⟩) (isSmoothCompactInduced_function X _ hS F)
    | add _ _ x y => rw [map_add]; exact add_mem x y
  · exact Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => mem_range D hψ hc dense (fn_onto X _ hS))
  · induction x with
    | zero => simp only [map_zero, Pi.zero_apply]
    | tmul ℓ F =>
      have k : X.nat (X.emb γ) = ArithmeticGroupCohomology.rationalToAdelicGL₅ K N γ := nat_nat X _
      rw [tensorMul_tmul, cf_mul_left, fn_apply, swap_mul_eq_nat_mul_swap, map_inv, k]
      exact congrArg (fun g => cf X σ y (ℓ ∘ₗ σ g) a * F.1 ((ArithmeticGroupCohomology.rationalToAdelicGL₅ K N γ)⁻¹ * modelCoordinateChange X a)) (map_inv (ArithmeticGroupCohomology.rationalToAdelicGL₅ K N) γ)
    | add _ _ x y => simp only [map_add, Pi.add_apply, x, y]
  · have hv : a.1.1 ∉ S := mt (le ·) a.1.2
    refine tensorMul_hecke X _ σ y hS hv a.2 (fun k => ?_) (onSeries S V _ (.X a)).toLinearMap fun F => ?_
    · simpa using h.eig S hS (ArithmeticGroupCohomology.localToAdelicGL a.1.1 k) (fun _ _ => 1) fun w c => by rw [cmp_loc_ne (ne_of_mem_of_not_mem (hS c) hv)]; exact tri_one
    · rw [onSeries, MvPolynomial.rename_X]; exact (series S _).op_X ℂ hv a.2 F

end ArtinAllFields.EF.Sh.PatchedCuspForms
