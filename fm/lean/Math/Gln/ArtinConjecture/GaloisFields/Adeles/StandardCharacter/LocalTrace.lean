import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.StandardCharacterTrace
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.DedekindDomain.CompletionBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.StandardCharacterTrace₂

theorem trace_pi {R : Type} [Field R] {ι : Type} [Fintype ι] (M : ι → Type) [∀ i, Field (M i)]
    [∀ i, Algebra R (M i)] [∀ i, FiniteDimensional R (M i)] (t : ∀ i, M i) :
    Algebra.trace R (∀ i, M i) t = ∑ i, Algebra.trace R (M i) (t i) := by
  let b : ∀ i, Module.Basis (Fin (Module.finrank R (M i))) R (M i) := fun i => Module.finBasis R (M i)
  let B := Pi.basis b
  rw [Algebra.trace_eq_matrix_trace B, Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.trace_eq_matrix_trace (b i), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, B, Pi.basis_repr, Pi.basis_apply]
  congr 1
  simp

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

instance fintype_place_extension (v : RamanujanSelberg.Pl F) : Fintype (v.Extension (𝓞 K)) :=
  have := Extension.finite (𝓞 F) F K (𝓞 K) v
  Fintype.ofFinite _

theorem eq_on {v : RamanujanSelberg.Pl F} {M : Type} [TopologicalSpace M] [T2Space M]
    {f g : v.adicCompletion F → M} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a : F, f (algebraMap F _ a) = g (algebraMap F _ a)) : f = g :=
  (HeightOneSpectrum.denseRange_algebraMap F v).equalizer hf hg (funext h)

open scoped TensorProduct.RightActions in
theorem finrank_V (v : RamanujanSelberg.Pl F) :
    Module.finrank (v.adicCompletion F) (Π u : v.Extension (𝓞 K), u.1.adicCompletion K) = Module.finrank F K := by
  rw [← adicCompletion.finrank_tensorProduct_adicCompletion_eq_finrank_pi_adicCompletion F K (𝓞 K) v,
    TensorProduct.finrank_rightAlgebra]

open scoped TensorProduct.RightActions in
theorem span_V (v : RamanujanSelberg.Pl F) (t : Π u : v.Extension (𝓞 K), u.1.adicCompletion K) :
    t ∈ Submodule.span (v.adicCompletion F)
      (Set.range fun x : K => algebraMap K (Π u : v.Extension (𝓞 K), u.1.adicCompletion K) x) := by
  obtain ⟨z, rfl⟩ := adicCompletion.baseChangeRight_surjective F K (𝓞 K) v t
  induction z with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul x c =>
    have : adicCompletion.baseChangeRight F K (𝓞 K) v (x ⊗ₜ c) =
        c • algebraMap K (Π u : v.Extension (𝓞 K), u.1.adicCompletion K) x := by
      funext u
      rw [Pi.smul_apply, Algebra.smul_def, mul_comm]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

theorem tr_sum (v : RamanujanSelberg.Pl F) (a : K) :
    algebraMap F (v.adicCompletion F) (Algebra.trace F K a) =
      ∑ u : v.Extension (𝓞 K), Algebra.trace (v.adicCompletion F) (u.1.adicCompletion K) (algebraMap K _ a) := by
  let Kv := v.adicCompletion F
  let V := Π u : v.Extension (𝓞 K), u.1.adicCompletion K
  let b := Module.finBasis F K
  let β : Fin (Module.finrank F K) → V := fun i => algebraMap K V (b i)
  have hcomm : ∀ r : F, algebraMap K V (algebraMap F K r) = algebraMap Kv V (algebraMap F Kv r) := fun r => by
    funext u
    exact ((Extension.adicCompletionSemialgHom F K u).commutes r).symm
  have hexp : ∀ x : K, algebraMap K V x = ∑ i, algebraMap F Kv (b.repr x i) • β i := by
    intro x
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, hcomm, Algebra.smul_def]
  have hspan : ⊤ ≤ Submodule.span Kv (Set.range β) := by
    intro t _
    have ht := span_V v t
    refine Submodule.span_le.2 ?_ ht
    rintro _ ⟨x, rfl⟩
    show algebraMap K V x ∈ _
    rw [hexp x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hcard : Fintype.card (Fin (Module.finrank F K)) = Module.finrank Kv V := by
    rw [Fintype.card_fin, finrank_V]
  let B := basisOfTopLeSpanOfCardEqFinrank β hspan hcard
  have hB : ⇑B = β := coe_basisOfTopLeSpanOfCardEqFinrank β hspan hcard
  have hrep : ∀ x : K, ∀ i, B.repr (algebraMap K V x) i = algebraMap F Kv (b.repr x i) := by
    intro x i
    rw [hexp x, ← hB, B.repr_sum_self]
  have h1 : Algebra.trace Kv V (algebraMap K V a) = algebraMap F Kv (Algebra.trace F K a) := by
    rw [Algebra.trace_eq_matrix_trace B, Algebra.trace_eq_matrix_trace b, Matrix.trace, Matrix.trace,
      map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, hB, β, ← map_mul]
    exact hrep _ i
  rw [← h1, trace_pi]
  rfl

theorem tr_int (v : RamanujanSelberg.Pl F) (u : v.Extension (𝓞 K)) (b : u.1.adicCompletion K)
    (hb : b ∈ u.1.adicCompletionIntegers K) :
    Algebra.trace (v.adicCompletion F) (u.1.adicCompletion K) b ∈ v.adicCompletionIntegers F := by
  have h1 : IsIntegral (v.adicCompletionIntegers F) (⟨b, hb⟩ : u.1.adicCompletionIntegers K) :=
    Algebra.IsIntegral.isIntegral _
  haveI : IsScalarTower (v.adicCompletionIntegers F) (u.1.adicCompletionIntegers K) (u.1.adicCompletion K) :=
    .of_algebraMap_eq fun _ => rfl
  have h2 : IsIntegral (v.adicCompletionIntegers F) b :=
    h1.map (IsScalarTower.toAlgHom (v.adicCompletionIntegers F) (u.1.adicCompletionIntegers K)
      (u.1.adicCompletion K))
  have h3 := Algebra.isIntegral_trace (L := v.adicCompletion F) h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  rw [← hy]
  exact y.2

theorem e_tr (v : RamanujanSelberg.Pl F) (u : v.Extension (𝓞 K)) (e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf u.1)) (he : e.Over)
    (b : (LocalCorrespondence.lf u.1).K) : e.tr b = Algebra.trace (v.adicCompletion F) (u.1.adicCompletion K) b := by
  have hc : Continuous (Extension.adicCompletionSemialgHom F K u) :=
    Extension.adicCompletionSemialgHom_continuous F K u
  have hf : (e.f : v.adicCompletion F → u.1.adicCompletion K) = Extension.adicCompletionSemialgHom F K u :=
    eq_on e.cont hc fun a => by
      rw [he a]
      exact ((Extension.adicCompletionSemialgHom F K u).commutes a).symm
  have hr : e.f = (Extension.adicCompletionSemialgHom F K u).toRingHom := RingHom.ext (congrFun hf)
  unfold LocalCorrespondence.Ext.tr
  rw [hr]

theorem tr_cont (v : RamanujanSelberg.Pl F) (u : v.Extension (𝓞 K)) :
    Continuous (Algebra.trace (v.adicCompletion F) (u.1.adicCompletion K)) :=
  IsModuleTopology.continuous_of_linearMap _

end ArtinGaloisProofs.StandardCharacterTrace₂
