import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.ReferenceFunction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology IsLocalRing Function
namespace ArtinAllFieldsProofs.ReferenceFunctionContinuity
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.C.Rec
open ArtinAllFields.EF ArtinAllFields.EF.An
open scoped ArtinSoluble.L.Vec.CoefficientExtension₂
open ArtinAllFields.EF.Op (mu IsCont)
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N]

theorem support_referenceFunction₂ {Λ : Type} [CommRing Λ] [Algebra (Z2 p) Λ] (w : Fin N → ℤ) : Function.support (ref (K := K) Λ w) ⊆ Vec.cpt K N := fun x h => by
  by_contra n
  exact h (if_neg fun m => n (Circ.iw_le_cptG m))

theorem inc_referenceFunction_apply (w : Fin N → ℤ) (x : GL (Fin N) K) : Vec.inc (ref (Z2 p) w x) =
    if x ∈ iwahoriSubgroup₈ K N then ClassicalWeights.NormToPadicComplex (ClassicalWeights.hwf (fun i => w i + i) x⁻¹.1) else 0 := by
  simp only [ref]
  split_ifs with h
  · simp only [Algebra.algebraMap_self_apply, ClassicalWeights.hwf, map_prod, ClassicalWeights.det_submatrix_eq_leadingMinor,
      ClassicalWeights.inc_cycPow (ClassicalWeights.norm_leadingMinor_of_mem_iwahori ((iwahoriSubgroup₈ K N).inv_mem h) _), Nat.cast_succ, add_assoc]
  · exact map_zero _

theorem continuous_inc_comp_referenceFunction (w : Fin N → ℤ) : Continuous (Vec.inc ∘ ref (K := K) (Z2 p) w) := by
  rw [show (Vec.inc ∘ ref (K := K) (Z2 p) w) = _ from funext (inc_referenceFunction_apply w)]
  have nm : Continuous (ClassicalWeights.NormToPadicComplex (p := p) (K := K)) := continuous_finsetProd _ fun σ _ =>
    (AddMonoidHomClass.isometry_of_norm _ (Vec.FarTwistSite.norm_embIn σ)).continuous
  refine continuous_if (fun x hx => ?_) ?_ continuousOn_const
  · rw [show frontier {x : GL (Fin N) K | x ∈ iwahoriSubgroup₈ K N} = ∅ from
      (show IsClopen (iwahoriSubgroup₈ K N : Set (GL (Fin N) K)) from ⟨(iwahoriSubgroup₈ K N).isClosed_of_isOpen isOpen_iwahori₇, isOpen_iwahori₇⟩).frontier_eq] at hx
    exact hx.elim
  · change ContinuousOn _ (closure (iwahoriSubgroup₈ K N : Set (GL (Fin N) K)))
    rw [IsClosed.closure_eq (show IsClosed (iwahoriSubgroup₈ K N : Set (GL (Fin N) K)) from (iwahoriSubgroup₈ K N).isClosed_of_isOpen isOpen_iwahori₇)]
    refine nm.comp_continuousOn (continuousOn_finsetProd _ fun i _ => ?_)
    refine ContinuousOn.zpow₀ ?_ _ fun x hx => .inl ?_
    · exact ((Units.continuous_coe_inv (M := Matrix (Fin N) (Fin N) K)).matrix_submatrix _ _).matrix_det.continuousOn
    · exact norm_ne_zero_iff.1 (by rw [ClassicalWeights.det_submatrix_eq_leadingMinor, ClassicalWeights.norm_leadingMinor_of_mem_iwahori ((iwahoriSubgroup₈ K N).inv_mem hx)]; exact one_ne_zero)

theorem referenceFunction_eq {Λ : Type} [CommRing Λ] [Algebra (Z2 p) Λ] (w : Fin N → ℤ) :
    ref (K := K) Λ w = algebraMap (Z2 p) Λ ∘ ref (Z2 p) w := funext fun x => by
  simp only [ref, Function.comp_apply, apply_ite (algebraMap (Z2 p) Λ), Algebra.algebraMap_self_apply, map_zero]

theorem comp_referenceFunction {Λ Λ' : Type} [CommRing Λ] [Algebra (Z2 p) Λ] [CommRing Λ'] [Algebra (Z2 p) Λ'] (j : Λ →+* Λ')
    (hj : j.comp (algebraMap (Z2 p) Λ) = algebraMap _ _) (w : Fin N → ℤ) : j ∘ ref (K := K) Λ w = ref Λ' w := by
  rw [referenceFunction_eq (Λ := Λ), referenceFunction_eq (Λ := Λ'), ← Function.comp_assoc, ← hj, RingHom.coe_comp]

theorem isCont_referenceFunction₂ {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] (w : Fin N → ℤ) :
    IsCont (maximalIdeal Λ) (ref (K := K) Λ w) := by
  rw [referenceFunction_eq]
  refine (ClassicalWeights.cont_of (p := p) Vec.inc (fun a b h => Vec.CoefficientExtension₂.dvd_iff.2 (by simpa only [Vec.CoefficientExtension₂.norm_inc] using h))
    (continuous_inc_comp_referenceFunction w) (.of_support_subset_isCompact Vec.RationalInterpolation.isCompact_cpt ?_)).map _ (map_nonunit _)
  exact (Function.support_comp_subset (map_zero _) _).trans (support_referenceFunction₂ w)

variable [Fact (7 ≤ p)] {F : Model 𝔈 K} {s : Bool}
  {G G' Λ Λ' C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} {S' : Vec.Site K E'}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [IsAdicComplete (maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ']
  [NormedField C] [NormedAlgebra ℂ_[p] C] [CompleteSpace C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [CompleteSpace A] [IsUltrametricDist A] {l : E.𝔸 Λ} {c : Vec.Pt K → A} {b : ℤ} {φ : GL (Fin N) K → Λ}
  {π : G →ₜ* G'} (hπ : E.IsHom E' π) (e : ∀ z : Kˣ, ‖(z : K)‖ = 1 → π (S.π z) = S'.π z) (j : Λ →+* Λ') [IsLocalHom j]
  (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z)
include e hj

theorem isScal_push {ι : Λ' →+* A} (hι : IsPoint ι) (h : IsScal C F S s b (ι.comp j) l c φ) (hf : IsCont (maximalIdeal Λ) φ)
    (le : Function.support φ ⊆ Vec.cpt K N) : IsScal C F S' s b ι (Edge.map hπ j l) c (j ∘ φ) := by
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] ℂ_[p] C
  have : IsUltrametricDist C := .of_normedAlgebra ℚ_[p]
  obtain ⟨n, o⟩ := h.isOver
  have key α : Edge.map hπ j l * mu F s S' Λ' (algebraMap Λ' _ ∘ j ∘ φ) α = Edge.map hπ j (l * mu F s S Λ (algebraMap Λ _ ∘ φ) α) := by
    rw [map_mul, map_mu hπ e j hj (MeasureScalarRules.cont_algebraMap hf) ((Function.support_comp_subset (map_zero _) _).trans le)]
    refine congrArg (_ * mu F s S' Λ' · α) (funext fun x => ?_)
    simp only [Function.comp, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ), Edge.map_algebraMap]
    simp [← IsScalarTower.algebraMap_apply]
  have t : Tendsto (fun y : Vec.Pt K × Chars G' C => (y.1, y.2.comp π)) (farOn C 𝔈 S' s b) (farOn C 𝔈 S s b) := by
    refine .inf (.inf (tendsto_id.prodMap (hπ.tendsto C)) (tendsto_principal_principal.2 fun y k u hu => ?_)) (tendsto_principal_principal.2 fun _ k => k)
    rw [← k u hu, ← e u hu]; rfl
  refine ⟨h.unit.map _, ?_, ?_⟩ <;> simp only [key]
  · obtain ⟨m, k⟩ := Edge.over_map j hπ
    exact ⟨m * (n + 1), fun α => (k _ _ _ (o α)).mono le_rfl (Nat.mul_le_mul_left _ n.le_succ)⟩
  filter_upwards [t.eventually h.value, MeasureScalarRules.of_near (E.val_map_uniform hι hπ j n)] with y a v
  refine ⟨a.1, fun α => ?_⟩
  rw [v n _ (o α)]
  exact a.2 α

end ArtinAllFieldsProofs.ReferenceFunctionContinuity
