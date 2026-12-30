import Gln.AnabelianGeometry.ReciprocityLaw.LObject.FoxCocycles
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Determinant
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Topology

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open Matrix Polynomial Function CompletedGroupRing FoxCocycles
open scoped PowerSeries RightActions

namespace Values

section determinants
variable {k V A S ι : Type} [Field k] [AddCommGroup V] [Module k V] [Ring A] [Fintype S]
  [DecidableEq S] [Fintype ι] [DecidableEq ι]

theorem hasDeterminant_of_isCompl {U W : Submodule k V} (h : IsCompl U W) (F : V →ₗ[k] V)
    {P Q : k[X]} (hU : HasDeterminant (U : Set V) F P) (hW : HasDeterminant (W : Set V) F Q) :
    HasDeterminant Set.univ F (Q * P) := by
  refine HasDeterminant.of_ker_of_image (F' := W.mapQ W F (hW.mapsTo F.isLinear)) ⊤
    (fun _ _ => trivial) W.mkQ.isLinear (fun _ _ => rfl) (by simpa using hW)
    (hU.map W.mkQ.isLinear ⟨fun x _ => ⟨x, trivial, rfl⟩, ?_, fun y _ => ?_⟩ fun _ _ => rfl)
  · exact Set.injOn_iff_injective.2 (W.quotientEquivOfIsCompl U h.symm).symm.injective
  · obtain ⟨x, hx⟩ := (W.quotientEquivOfIsCompl U h.symm).symm.surjective y
    exact ⟨x, x.2, hx⟩

theorem hasDeterminant_comp (M : Matrix ι ι (Matrix S S k)) :
    HasDeterminant Set.univ (fun (u : ι → S → k) j => ∑ i, u i ᵥ* M i j)
      (comp ι ι S S k M).charpolyRev :=
  (HasDeterminant.vecMul _).map (LinearEquiv.curry k k ι S).isLinear
    (LinearEquiv.curry k k ι S).bijective.bijOn_univ fun u _ => by
      ext j s
      simp [vecMul, dotProduct, Fintype.sum_prod_type]

theorem value_mul {x D : ι → A} {a : A} (F : Lift x D a) (r : A → Matrix S S k) :
    F.value r * (((r a).charpolyRev : k⟦X⟧) * ((r F.F₂).charpolyRev : k⟦X⟧)) =
      ((comp ι ι S S k (F.F₁.map r)).charpolyRev : k⟦X⟧) := by
  rw [← PowerSeries.eq_mul_inv_iff_mul_eq (by simp [coeff_zero_eq_eval_zero]), Lift.value]
  congr!

end determinants

variable {K ι : Type} [Field K] {X : Extension K} {p : Presentation X} {ℓ : ℕ} [Fact ℓ.Prime]
  {Y : X.Level} [Fintype (X.E ⧸ Y.R.toSubgroup)] [DecidableEq (X.E ⧸ Y.R.toSubgroup)] [Fintype ι]

omit [Fintype (X.E ⧸ Y.R.toSubgroup)] [DecidableEq (X.E ⧸ Y.R.toSubgroup)] in
theorem continuousSMul_quotient : ContinuousSMul X.Δ (X.E ⧸ Y.R.toSubgroup) :=
  ⟨(continuous_smul (M := X.E)).comp (continuous_subtype_val.prodMap continuous_id)⟩

theorem vecMul_of (v : X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) (e : X.E) :
    v ᵥ* permutationHom ℓ Y.R (CompletedGroupRing.of ℓ e) = fun s => v (e • s) := by
  rw [coe_permutationHom, permutation_of, vecMul_permutationMatrix]

def cochain (u : ι → X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) :
    (ι → CompletedGroupRing ℓ X.E) →+ X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ] :=
  .mk' (fun w => ∑ i, u i ᵥ* permutationHom ℓ Y.R (w i)) fun _ _ => by
    simp [vecMul_add, Finset.sum_add_distrib]

theorem cochain_smul (u : ι → X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) (w : ι → CompletedGroupRing ℓ X.E)
    (t : CompletedGroupRing ℓ X.E) : cochain u (w <• t) = cochain u w ᵥ* permutationHom ℓ Y.R t := by
  simp [cochain, sum_vecMul]

theorem cochain_single [DecidableEq ι] (u : ι → X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) (i : ι) :
    cochain u (Pi.single i 1) = u i :=
  (Fintype.sum_eq_single i fun j hj => by simp [hj]).trans (by simp)

theorem continuous_cochain (u : ι → X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]) : Continuous (cochain u) :=
  have : ContinuousSMul ℤ_[ℓ] ℚ_[ℓ] := continuousSMul_of_algebraMap _ _ continuous_subtype_val
  have h : Continuous (permutationHom ℓ Y.R) := continuous_lift ..
  continuous_finsetSum _ fun i _ => continuous_const.matrix_vecMul (h.comp (continuous_apply i))

variable (p ℓ Y) in
abbrev differential := foxMap (X.E ⧸ Y.R.toSubgroup) ℚ_[ℓ] p.a p.b p.c

theorem cochain_column (u) : cochain u (p.column ℓ) = differential p ℓ Y u := by
  have h i : (permutationHom ℓ Y.R).toRingHom (p.column ℓ i) =
      foxDerivative (permutationMatrix X.Δ _ ℚ_[ℓ]) p.a p.b p.c i := by
    rw [Presentation.column, map_foxDerivative]
    congr 1
    exact MonoidHom.ext fun d =>
      (congrFun (coe_permutationHom ℓ Y.R) _).trans (permutation_of ℓ Y.R d.1)
  simp only [foxMap_apply, ← h]
  rfl

theorem exists_cochain_eq {f} (hf : f ∈ cocycles ℓ Y) (d : X.Δ) :
    ∃ w, p.row ℓ ⬝ᵥ w = CompletedGroupRing.of ℓ d.1 - 1 ∧
      cochain (f ∘ generators p.a p.b p.c) w = f d := by
  have hc : IsCocycle f := hf.2
  refine mem_of_generators p.isPresentation
    { carrier := {d | ∃ w, p.row ℓ ⬝ᵥ w = CompletedGroupRing.of ℓ d.1 - 1 ∧
        cochain (f ∘ generators p.a p.b p.c) w = f d}
      one_mem' := ⟨0, by simp, by simp [hc.apply_one]⟩
      mul_mem' := ?mul
      inv_mem' := ?inv } ?closed
    (fun i => ⟨Pi.single i 1, dotProduct_single_one .., cochain_single ..⟩) d
  case mul =>
    rintro x y ⟨w, hw, hx⟩ ⟨w', hw', hy⟩
    refine ⟨w <• CompletedGroupRing.of ℓ y.1 + w', by simp [hw, hw', sub_mul], ?_⟩
    rw [map_add, cochain_smul, vecMul_of, hx, hy]
    exact (funext (hc x y)).symm
  case inv =>
    rintro x ⟨w, hw, hx⟩
    refine ⟨-(w <• CompletedGroupRing.of ℓ x.1⁻¹), by simp [hw, sub_mul, ← map_mul], ?_⟩
    rw [map_neg, cochain_smul, vecMul_of, hx]
    exact (funext (hc.apply_inv x)).symm
  case closed =>
    convert isClosedMap_fst_of_compactSpace {z : X.Δ × _ | p.row ℓ ⬝ᵥ z.2 =
        CompletedGroupRing.of ℓ z.1.1 - 1 ∧ cochain (f ∘ generators p.a p.b p.c) z.2 = f z.1}
      ((isClosed_eq (by fun_prop)
        ((continuous_of.comp continuous_subtype_val.fst').sub continuous_const)).and
          (isClosed_eq (continuous_cochain _).snd' hf.1.fst'))
    ext
    simp

variable {e : X.E} (F : p.Lift ℓ e)

theorem differential_lift (u) : differential p ℓ Y (fun j => cochain u (F.F₁ᵀ j)) =
    differential p ℓ Y u ᵥ* permutationHom ℓ Y.R F.F₂ := by
  rw [← cochain_column, ← cochain_column, ← cochain_smul,
    ← show F.F₁ *ᵥ p.column ℓ = p.column ℓ <• F.F₂ from F.comm₂, mulVec_eq_sum, map_sum]
  simp only [cochain_smul]
  rfl

variable (exact : IsExact (CompletedGroupRing.map ℓ X.proj X.continuous) (p.row ℓ) (p.column ℓ))
include exact

theorem cochain_lift {f} (hf : f ∈ cocycles ℓ Y) (j) :
    cochain (f ∘ generators p.a p.b p.c) (F.F₁ᵀ j) =
      fun s => f (MulAut.conjNormal e (generators p.a p.b p.c j)) (e • s) := by
  obtain ⟨w, hw, h⟩ := exists_cochain_eq (p := p) hf (MulAut.conjNormal e (generators p.a p.b p.c j))
  obtain ⟨t, ht⟩ := (exact.exact₁ (F.F₁ᵀ j - w <• CompletedGroupRing.of ℓ e)).1 (by
    rw [dotProduct_sub, dotProduct_smul, hw, sub_eq_zero]
    refine (congrFun F.comm₁ j).trans ?_
    simp [Presentation.row, mul_sub, sub_mul, ← map_mul])
  rw [← vecMul_of, ← h, ← cochain_smul, ← sub_eq_zero, ← map_sub,
    ← show p.column ℓ <• t = _ from funext ht, cochain_smul, cochain_column,
    IsCocycle.foxMap_eq_zero hf.2 p.isPresentation.1, zero_vecMul]

theorem charpolyRev_F₁ {Z : ℚ_[ℓ][X]} (hZ : OnCocycles ℓ Y e Z) :
    ∃ B, HasDeterminant (Set.range (differential p ℓ Y)) (· ᵥ* permutationHom ℓ Y.R F.F₂) B ∧
      (comp _ _ _ _ _ (F.F₁.map (permutationHom ℓ Y.R))).charpolyRev = Z * B := by
  have linear : IsLinearMap ℚ_[ℓ] fun u j => cochain (Y := Y) u (F.F₁ᵀ j) := by
    constructor <;> intros <;> funext j <;>
      simp [cochain, add_vecMul, smul_vecMul, Finset.sum_add_distrib, Finset.smul_sum,
        -Fintype.sum_sum_type]
  obtain ⟨Z', B, hZ', hB, h⟩ :=
    (hasDeterminant_comp (F.F₁.map (permutationHom ℓ Y.R))).exists_ker_image linear
      (permutationHom ℓ Y.R F.F₂).vecMulLinear.isLinear (differential p ℓ Y).isLinear
      fun u _ => differential_lift F u
  refine ⟨B, Set.image_univ ▸ hB, h.trans (congrArg (· * B) (hZ'.unique ?_ linear))⟩
  refine HasDeterminant.map hZ (φ := (· ∘ generators p.a p.b p.c)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun f hf => ⟨trivial, IsCocycle.foxMap_eq_zero hf.2 p.isPresentation.1⟩,
      fun f hf f' hf' => IsCocycle.ext hf.2 hf'.2 p.isPresentation hf.1 hf'.1, fun u hu => ?_⟩
    fun f hf => (funext (cochain_lift F exact hf)).symm
  have := continuousSMul_quotient (Y := Y)
  obtain ⟨f, hc, hf, h⟩ := exists_cocycle p.isPresentation hu.2
  exact ⟨f, ⟨hc, hf⟩, h⟩

variable {ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ}

theorem vecMul_of_invariant (hε : p.ActsOnTop ℓ ε) {v : X.E ⧸ Y.R.toSubgroup → ℚ_[ℓ]}
    (hv : ∀ d ∈ X.Δ, ∀ s, v (d • s) = v s) :
    v ᵥ* permutationHom ℓ Y.R F.F₂ = ((ε (X.proj e)).val : ℚ_[ℓ]) • fun s => v (e • s) := by
  obtain ⟨w, hw⟩ := (exact.exact₀ (F.F₂ - (ε (X.proj e)).val • CompletedGroupRing.of ℓ e)).1
    (by simp [hε e F])
  have : v ᵥ* permutationHom ℓ Y.R (p.row ℓ ⬝ᵥ w) = 0 := by
    rw [dotProduct, map_sum, vecMul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, ← vecMul_vecMul, Presentation.row, map_sub, vecMul_sub, vecMul_of,
      funext (hv _ (Subtype.prop _))]
    simp
  rwa [hw, map_sub, vecMul_sub, sub_eq_zero, map_smul, vecMul_smul, vecMul_of] at this

theorem charpolyRev_F₂ (hε : p.n = 0 → p.ActsOnTop ℓ ε) {B I : ℚ_[ℓ][X]} (hI : OnInvariants ℓ Y e I)
    (hB : HasDeterminant (Set.range (differential p ℓ Y)) (· ᵥ* permutationHom ℓ Y.R F.F₂) B) :
    (permutationHom ℓ Y.R F.F₂).charpolyRev =
      B * if p.n = 0 then I.comp (((ε (X.proj e)).val : ℚ_[ℓ]) • .X) else 1 := by
  refine (HasDeterminant.vecMul _).unique ?_ (permutationHom ℓ Y.R F.F₂).vecMulLinear.isLinear
  split_ifs with hn
  · obtain ⟨U, -, hU⟩ := HasDeterminant.exists_submodule hI
    have := continuousSMul_quotient (Y := Y)
    refine hasDeterminant_of_isCompl (isCompl_range_foxMap p.isPresentation hn (I := U)
      fun w => (Set.ext_iff.1 hU w).symm.trans Subtype.forall')
      (permutationHom ℓ Y.R F.F₂).vecMulLinear ?_ hB
    rw [← hU]
    exact (HasDeterminant.smul hI _).congr fun v hv => (vecMul_of_invariant F exact (hε hn) hv).symm
  · rwa [(foxMap_surjective hn).range_eq, ← mul_one B] at hB

end Values

open Values in
theorem valueOnCocycles (resolution : FoxResolution) : ValueOnCocycles := by
  classical
  intro K _ _ X p ℓ _ ε hε Y e F Z M I hZ hM hI
  have := Fintype.ofFinite (X.E ⧸ Y.R.toSubgroup)
  obtain ⟨B, hB, h₁⟩ := charpolyRev_F₁ F (resolution K X p ℓ) hZ
  have h₀ : (permutationHom ℓ Y.R (CompletedGroupRing.of ℓ e)).charpolyRev = M :=
    ((HasDeterminant.vecMul _).congr fun v _ => vecMul_of v e).unique hM
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h := value_mul F (permutationHom ℓ Y.R)
  rw [h₀, h₁, charpolyRev_F₂ F (resolution K X p ℓ) hε hI hB, coe_permutationHom] at h
  have scale (q : ℚ_[ℓ]) : ((I.comp (q • .X) : ℚ_[ℓ][X]) : ℚ_[ℓ]⟦X⟧) = I.aeval (q • .X) := by
    have := aeval_algHom_apply (coeToPowerSeries.algHom ℚ_[ℓ]) (q • .X : ℚ_[ℓ][X]) I
    simpa [comp_eq_aeval] using this.symm
  rw [coe_mul, coe_mul, apply_ite toPowerSeries, scale, coe_one] at h
  exact mul_right_cancel₀ (mt coe_eq_zero_iff.1 hB.ne_zero) (by linear_combination h)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
