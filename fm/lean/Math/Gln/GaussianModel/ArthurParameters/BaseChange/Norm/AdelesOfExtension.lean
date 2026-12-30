import Gln.GaussianModel.Foundations.Ideles.Adeles
import Mathlib.RingTheory.Trace.Basic

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change
open NumberField Filter Topology Module GaussianFoundations.Ideles mixedEmbedding
open scoped AdeleRing Classical
variable {E F L : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field L] [NumberField L]

namespace Norms

theorem exists_extension {D A B : Type} [AddCommGroup D] [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [T2Space B] [LocallyCompactSpace B] (i : D →+ A) (dense : DenseRange i) (f : D →+ B) (h : Tendsto f (comap i (𝓝 0)) (𝓝 0)) :
    ∃ g : A →+ B, Continuous g ∧ ∀ x, g (i x) = f x := by
  let a := IsTopologicalAddGroup.rightUniformSpace A
  let := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace B := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace B
  let : UniformSpace D := a.comap i
  have ind : IsUniformInducing i := ⟨rfl⟩
  have := IsUniformAddGroup.comap i
  have u : UniformContinuous f := uniformContinuous_of_tendsto_zero (by rwa [ind.isInducing.nhds_eq_comap, map_zero])
  have c := (uniformContinuous_uniformly_extend ind dense u).continuous
  have e := uniformly_extend_of_ind ind dense u
  exact ⟨.mk' ((ind.isDenseInducing dense).extend f) (dense.induction_on₂ (isClosed_eq (c.comp continuous_add) (c.fst'.add c.snd')) fun x y => by
    rw [← map_add, e, e, e, map_add]), c, e⟩

def pair : E × E →+* 𝔸[E] := (algebraMap E (InfiniteAdeleRing E)).prodMap (algebraMap E (IsDedekindDomain.FiniteAdeleRing (𝓞 E) E))

@[simp] theorem arch_pair (p : E × E) : arch (pair p) = mixedEmbedding E p.1 := arch_algebraMap p.1
@[simp] theorem ev_pair (v) (p : E × E) : ev v (pair p) = algebraMap E _ p.2 := rfl

theorem denseRange_pair : DenseRange (pair (E := E)) := fun z => mem_closure_iff_nhds.2 fun V m => by
  obtain ⟨N, ne, h⟩ := exists_small_subset (V := (z + ·) ⁻¹' V) ((continuous_const.add continuous_id).tendsto' 0 z (add_zero z) m)
  obtain ⟨a, p⟩ := ((InfiniteAdeleRing.ringEquiv_mixedSpace E).surjective.denseRange.comp (InfiniteAdeleRing.denseRange_algebraMap E)
    ((continuous_arch (K := E)).comp (.prodMk_left 0))).exists_dist_lt (arch z) (ε := (N : ℝ)⁻¹) (by positivity)
  obtain ⟨b, q⟩ := exists_add_integral (algebraMap E _ (N : E)⁻¹ * -z)
  refine ⟨pair (a, N * b), ?_, _, rfl⟩
  refine add_sub_cancel z (pair _) ▸ h (a := pair (a, N * b) - z) ⟨?_, fun v => ?_⟩
  · rw [map_sub, ← dist_eq_norm']; exact p.le
  · convert mul_le_of_le_one_right (norm_nonneg (N : v.adicCompletion E)) (q v)
    simp only [← norm_mul, map_sub, ev_pair, map_add, map_mul, ev_algebraMap, map_neg]
    simp only [map_inv₀, map_natCast]; congr 1; field_simp; ring

theorem eq_of_pair {X : Type} [TopologicalSpace X] [T2Space X] {f g : 𝔸[E] → X} (h : ∀ a b, f (pair (a, b)) = g (pair (a, b))) (p : Continuous f := by fun_prop)
    (q : Continuous g := by fun_prop) : ∀ x, f x = g x := congrFun (denseRange_pair.equalizer p q (funext fun _ => h _ _))

def archLinear (f : E →+ F) : mixedSpace E →L[ℝ] mixedSpace F := ((latticeBasis E).constr ℝ fun i => mixedEmbedding F (f (integralBasis E i))).toContinuousLinearMap

theorem archLinear_apply (f : E →+ F) (x) : archLinear f (mixedEmbedding E x) = mixedEmbedding F (f x) :=
  LinearMap.congr_fun (f := ((archLinear f).toLinearMap.toAddMonoidHom.comp (mixedEmbedding E).toAddMonoidHom).toRatLinearMap)
    (g := ((mixedEmbedding F).toAddMonoidHom.comp f).toRatLinearMap)
    ((integralBasis E).ext fun i => (congrArg (archLinear f) (latticeBasis_apply E i).symm).trans ((latticeBasis E).constr_basis ℝ _ i)) x

theorem exists_addMap (f : E →+ F) : ∃ g : 𝔸[E] →+ 𝔸[F], Continuous g ∧ ∀ x, g (pair x) = pair (f x.1, f x.2) := by
  obtain ⟨d, pos, int⟩ : ∃ d : ℕ, d ≠ 0 ∧ ∀ x : 𝓞 E, d * algebraMap F 𝔸[F] (f x) ∈ integral F := by
    choose d ne h using fun i => exists_nat_mul_integral (algebraMap F 𝔸[F] (f (RingOfIntegers.basis E i)))
    refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.2 fun i _ => ne i, fun x => ?_⟩
    rw [← (RingOfIntegers.basis E).sum_repr x]
    simp only [map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm]
    refine sum_mem fun i m => zsmul_mem ?_ _
    rw [← Finset.prod_erase_mul _ _ m, Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem _ _) (h i)
  refine exists_extension (pair (E := E)).toAddMonoidHom denseRange_pair (pair.toAddMonoidHom.comp (f.prodMap f)) (hasBasis_small.tendsto_right_iff.2 fun N ne => ?_)
  filter_upwards [preimage_mem_comap (small_mem_nhds (K := E) (mul_ne_zero ne pos) one_pos), preimage_mem_comap
    (((archLinear f).continuous.comp continuous_arch).tendsto' 0 0 (by simp) (Metric.closedBall_mem_nhds 0 (ε := (N : ℝ)⁻¹) (by positivity)))] with x p q
  refine ⟨by simpa [archLinear_apply] using q, fun v => ?_⟩
  obtain ⟨y, e⟩ := exists_int_eq (a := x.2 / (N * d : ℕ)) fun v => by rw [map_div₀, norm_div, map_natCast]; exact div_le_one_of_le₀ (p.2 v) (norm_nonneg _)
  have : x.2 = (N * d) • (y : E) := by rw [e, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (mul_ne_zero ne pos))]
  change ‖algebraMap F (v.adicCompletion F) (f x.2)‖ ≤ _
  convert mul_le_of_le_one_right (norm_nonneg (N : v.adicCompletion F)) (int y v)
  rw [this, map_nsmul, map_nsmul, ← norm_mul, map_mul, map_natCast, ev_algebraMap, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

end Norms
open Norms

@[irreducible] def addMap (f : E →+ F) : 𝔸[E] →+ 𝔸[F] := (exists_addMap f).choose

@[fun_prop] theorem continuous_addMap (f : E →+ F) : Continuous (addMap f) := by unfold addMap; exact (exists_addMap f).choose_spec.1
@[simp] theorem addMap_pair (f : E →+ F) (x) : addMap f (pair x) = pair (f x.1, f x.2) := by unfold addMap; exact (exists_addMap f).choose_spec.2 x
@[simp] theorem addMap_algebraMap (f : E →+ F) (x) : addMap f (algebraMap E _ x) = algebraMap F _ (f x) := addMap_pair f (x, x)
theorem algebraMap_eq_pair (x : E) : algebraMap E 𝔸[E] x = pair (x, x) := rfl

@[irreducible] def adeleMap (f : E →+* F) : 𝔸[E] →+* 𝔸[F] where
  __ := addMap f.toAddMonoidHom
  map_one' := by simpa using addMap_algebraMap f.toAddMonoidHom 1
  map_mul' := show ∀ x y, addMap f.toAddMonoidHom (x * y) = addMap f.toAddMonoidHom x * addMap f.toAddMonoidHom y from
    denseRange_pair.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun x y => by simp only [← map_mul pair, addMap_pair]; simp

section
variable (f : E →+* F)

theorem coe_adeleMap : ⇑(adeleMap f) = addMap f.toAddMonoidHom := by unfold adeleMap; rfl
@[fun_prop] theorem continuous_adeleMap : Continuous (adeleMap f) := coe_adeleMap f ▸ continuous_addMap _
@[simp] theorem adeleMap_pair (x) : adeleMap f (pair x) = pair (f x.1, f x.2) := by simp [coe_adeleMap]
@[simp] theorem adeleMap_algebraMap (x) : adeleMap f (algebraMap E _ x) = algebraMap F _ (f x) := adeleMap_pair f (x, x)
theorem adeleMap_comp (g : F →+* L) : ∀ x, adeleMap g (adeleMap f x) = adeleMap (g.comp f) x := eq_of_pair (by simp)
@[simp] theorem adeleMap_id : ∀ x, adeleMap (.id E) x = x := eq_of_pair (by simp)

theorem iterate_adeleMap (θ : F →+* F) (k x) : (adeleMap θ)^[k] x = adeleMap (θ ^ k) x := by
  induction k generalizing x with
  | zero => exact (adeleMap_id x).symm
  | succ k ih => rw [Function.iterate_succ_apply, ih, adeleMap_comp, pow_succ]; rfl

theorem exists_retraction : ∃ r : F →+ E, (∀ x, addMap r (adeleMap f x) = x) ∧ ∀ x y, addMap r (y * adeleMap f x) = addMap r y * x := by
  let := f.toAlgebra
  obtain ⟨r, e⟩ := Projective.exists_dual_eq_one E (one_ne_zero' F)
  have h (x y) : r (y * f x) = r y * x := by rw [mul_comm, mul_comm _ x]; exact r.map_smul x y
  have (x : E) : r (f x) = x := by simpa [e] using h x 1
  exact ⟨r, eq_of_pair (by simp [this]), denseRange_pair.prodMap denseRange_pair |> fun d x y => d.induction_on
    (p := fun p => addMap (r : F →+ E) (p.2 * adeleMap f p.1) = addMap (r : F →+ E) p.2 * p.1) (x, y) (isClosed_eq (by fun_prop) (by fun_prop))
      fun p => by simp only [Prod.map, ← map_mul pair, addMap_pair, adeleMap_pair]; simp [h, Prod.mul_def]⟩

theorem isClosedEmbedding_adeleMap : IsClosedEmbedding (adeleMap f) :=
  let ⟨r, e, _⟩ := exists_retraction f; Function.LeftInverse.isClosedEmbedding e (continuous_addMap r) (continuous_adeleMap f)

theorem adeleMap_mem_range {x} : adeleMap f x ∈ (algebraMap F 𝔸[F]).range ↔ x ∈ (algebraMap E 𝔸[E]).range :=
  let ⟨r, h, _⟩ := exists_retraction f
  ⟨fun ⟨y, e⟩ => ⟨r y, by rw [← addMap_algebraMap, e, h]⟩, fun ⟨y, e⟩ => ⟨f y, by rw [← e, adeleMap_algebraMap]⟩⟩

theorem arch_surjective : Function.Surjective (arch (K := E)) := fun y => ⟨_, arch_withArch y 0⟩
theorem arch_addMap (f : E →+ F) : ∀ x, arch (addMap f x) = archLinear f (arch x) := eq_of_pair (by simp [archLinear_apply])

def archMap : mixedSpace E →ₐ[ℝ] mixedSpace F :=
  have e (x) : archLinear f.toAddMonoidHom (arch x) = arch (adeleMap f x) := by rw [coe_adeleMap, arch_addMap]
  .ofLinearMap (archLinear f.toAddMonoidHom) (by simpa using e 1) (arch_surjective.forall₂.2 fun x y => by
    rw [← map_mul]; simp only [ContinuousLinearMap.coe_coe, e]; simp)

theorem arch_adeleMap (x) : arch (adeleMap f x) = archMap f (arch x) := by rw [coe_adeleMap, arch_addMap]; rfl

theorem normAtPlace_archMap (w) : ∀ x, normAtPlace w (archMap f x) = normAtPlace (w.comap f) x := by
  simp only [arch_surjective.forall, ← arch_adeleMap]
  exact eq_of_pair (by simp)

theorem archMap_star (x) : archMap f (star x) = star (archMap f x) := by
  have key {K : Type} [Field K] (w) (x y : mixedSpace K) :
      normAtPlace w y = normAtPlace w x ∧ normAtPlace w (x * y - algebraMap ℝ _ (normAtPlace w x ^ 2)) = 0 ↔ normAtPlace w (y - star x) = 0 := by
    have {k : Type} [RCLike k] (x y : k) : ‖y‖ = ‖x‖ ∧ ‖x * y - algebraMap ℝ _ (‖x‖ ^ 2)‖ = 0 ↔ ‖y - star x‖ = 0 := by
      rw [map_pow, ← RCLike.mul_conj, ← mul_sub]
      by_cases h : x = 0 <;> simp +contextual [h, sub_eq_zero]
    obtain h | h := w.isReal_or_isComplex
    · simp only [normAtPlace_apply_of_isReal h]; exact this _ _
    · simp only [normAtPlace_apply_of_isComplex h]; exact this _ _
  refine sub_eq_zero.1 (forall_normAtPlace_eq_zero_iff.1 fun w => (key ..).1 ?_)
  simpa only [← (archMap f).commutes, ← map_mul, ← map_sub, normAtPlace_archMap] using (key (w.comap f) x (star x)).2 (by simp)

theorem archMap_injective : Function.Injective (archMap f) :=
  let ⟨r, e, _⟩ := exists_retraction f
  Function.LeftInverse.injective (g := archLinear r) (arch_surjective.forall.2 fun x => by rw [← arch_adeleMap, ← arch_addMap, e])

end

variable [Algebra E F]

theorem sum_addMap_coord {J : Type} [Fintype J] (b : Basis J E F) :
    ∀ x, ∑ j, adeleMap (algebraMap E F) (addMap (b.coord j).toAddMonoidHom x) * algebraMap F _ (b j) = x :=
  eq_of_pair (p := continuous_finsetSum _ fun _ _ => ((continuous_adeleMap _).comp' (continuous_addMap _)).mul_const _) fun x y => by
  simp only [addMap_pair, adeleMap_pair, algebraMap_eq_pair, ← map_mul pair, ← map_sum pair]
  congr 1; ext <;> simp [Prod.fst_sum, Prod.snd_sum, ← Algebra.smul_def]

theorem addMap_mul_algebraMap (r : F →ₗ[E] E) (y : F) : ∀ x, addMap r.toAddMonoidHom (adeleMap (algebraMap E F) x * algebraMap F _ y) = x * algebraMap E _ (r y) :=
  eq_of_pair (p := (continuous_addMap _).comp' ((continuous_adeleMap _).mul_const _)) (q := continuous_mul_const _) fun a b => by
    simp only [addMap_pair, adeleMap_pair, algebraMap_eq_pair, ← map_mul pair]; simp [← Algebra.smul_def]

variable (E) in
theorem adeleMap_trace [IsGalois E F] : ∀ x, adeleMap (algebraMap E F) (addMap (Algebra.trace E F).toAddMonoidHom x) = ∑ σ : Gal(F/E), adeleMap (σ : F →+* F) x :=
  eq_of_pair fun x y => by
    simp only [addMap_pair, adeleMap_pair, ← map_sum pair]
    congr 1; ext <;> simp [Prod.fst_sum, Prod.snd_sum, trace_eq_sum_automorphisms]

theorem exists_adeleMap [IsGalois E F] {x} (h : ∀ σ : Gal(F/E), adeleMap (σ : F →+* F) x = x) : ∃ y, adeleMap (algebraMap E F) y = x := by
  obtain ⟨a, e⟩ := Algebra.trace_surjective E F 1
  refine ⟨_, (adeleMap_trace E (algebraMap F _ a * x)).trans ?_⟩
  simp only [map_mul, h, adeleMap_algebraMap, ← Finset.sum_mul, ← map_sum, RingHom.coe_coe, ← trace_eq_sum_automorphisms, e, map_one, one_mul]

end ArthurParameters.Change
