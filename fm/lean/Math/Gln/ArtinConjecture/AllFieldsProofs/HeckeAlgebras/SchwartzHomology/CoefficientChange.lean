import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationLemmaStatements
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.ShapiroFiniteGeneration
import Mathlib.LinearAlgebra.DirectSum.Finsupp

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open scoped TensorProduct Topology Pointwise
open CategoryTheory
noncomputable section
namespace ArtinAllFieldsLemmas.InducedUniversalCoefficients
open ArtinAllFieldsProofs.P3_11
open ArtinAllFieldsLemmas.ShapiroFiniteGeneration (tensorLevelRepresentation bump bumpLinearMap)

variable {G : Type} [Group G] {O V M : Type} [CommRing O] [AddCommGroup V] [Module O V]
  [AddCommGroup M] [Module O M]

theorem transl_comp {N N' : Type} [AddCommGroup N] [Module O N] [AddCommGroup N'] [Module O N']
    (u : N →ₗ[O] N') (x : MonoidAlgebra O G) (F : G → N) (g : G) :
    ArithmeticGroupCohomology.transl N' x (u ∘ F) g = u (ArithmeticGroupCohomology.transl N x F g) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, LinearMap.add_apply, ha, hb]
  | single a r => simp [ArithmeticGroupCohomology.transl, LinearMap.funLeft_apply]

theorem transl_left {N : Type} [AddCommGroup N] [Module O N] (x : MonoidAlgebra O G) (a : G) (F : G → N) (g : G) :
    ArithmeticGroupCohomology.transl N x (LinearMap.funLeft O N (fun y => a * y) F) g = ArithmeticGroupCohomology.transl N x F (a * g) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add b c hb hc => simp [map_add, LinearMap.add_apply, hb, hc]
  | single b r => simp [ArithmeticGroupCohomology.transl, LinearMap.funLeft_apply, mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G] (J : Subgroup G) (σ : Representation O J V)

def tm (m : M) : V ⊗[O] O →ₗ[O] V ⊗[O] M :=
  (TensorProduct.mk O V M).flip m ∘ₗ (TensorProduct.rid O V).toLinearMap

theorem coeffChange_tensorCoeffAction (m : M) (j : J) (w : V ⊗[O] O) : tm m (SchwartzLifting.tensorCoeffAction J σ j w) = SchwartzLifting.tensorCoeffAction J σ j (tm m w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul v o => simp [tm, SchwartzLifting.tensorCoeffAction, map_smul]
  | add a b ha hb => simp [map_add, ha, hb]

theorem coeffChange_comp_mem (m : M) (F : SchwartzLifting.A O J σ) : tm m ∘ F.1 ∈ SchwartzLifting.A M J σ :=
  ⟨F.2.1.comp_left (map_zero (tm m)), fun g j => by rw [Function.comp_apply, F.2.2 g j, coeffChange_tensorCoeffAction]; rfl⟩

variable {Γ : Type} [Group Γ] (ι : Γ →* G)

def ψh (m : M) : Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) :=
  Rep.ofHom ⟨{ toFun := fun F => ⟨tm m ∘ F.1, coeffChange_comp_mem J σ m F⟩
               map_add' := fun a b => Subtype.ext (funext fun g => map_add (tm m) (a.1 g) (b.1 g))
               map_smul' := fun c a => Subtype.ext (funext fun g => map_smul (tm m) c (a.1 g)) },
    fun _ => LinearMap.ext fun _ => rfl⟩

theorem ψh_val (m : M) (F : SchwartzLifting.A O J σ) (g : G) : ((ψh J σ ι m).hom F).1 g = tm m (F.1 g) := rfl

theorem coset_rep (x : G) : (Quotient.out (x : G ⧸ J))⁻¹ * x ∈ J :=
  QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : G ⧸ J))

theorem supp_finite (hJ : IsOpen (J : Set G)) (F : SchwartzLifting.A M J σ) :
    {c : G ⧸ J | F.1 c.out ≠ 0}.Finite := by
  haveI := QuotientGroup.discreteTopology hJ
  refine (F.2.1.image (QuotientGroup.continuous_mk (N := J))).finite_of_discrete.subset ?_
  exact fun c hc => ⟨c.out, subset_tsupport _ hc, QuotientGroup.out_eq' c⟩

variable (M) in
def η (hJ : IsOpen (J : Set G)) : SchwartzLifting.A M J σ →ₗ[O] (G ⧸ J →₀ V ⊗[O] M) where
  toFun F := Finsupp.ofSupportFinite (fun c => F.1 c.out) (supp_finite J σ hJ F)
  map_add' a b := Finsupp.ext fun _ => rfl
  map_smul' r a := Finsupp.ext fun _ => rfl

theorem η_apply (hJ : IsOpen (J : Set G)) (F : SchwartzLifting.A M J σ) (c : G ⧸ J) : η M J σ hJ F c = F.1 c.out := rfl

theorem η_bij [T2Space G] (hK : IsCompact (J : Set G)) (hJ : IsOpen (J : Set G)) :
    Function.Bijective (η M J σ hJ) := by
  refine ⟨fun a b h => Subtype.ext (funext fun x => ?_), ?_⟩
  · have e : x = (Quotient.out (x : G ⧸ J)) * ((⟨_, coset_rep J x⟩ : J) : G) := by simp
    rw [e, a.2.2, b.2.2]
    exact congrArg _ (DFunLike.congr_fun h (x : G ⧸ J))
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    intro φ _
    induction φ using Finsupp.induction_linear with
    | zero => exact Submodule.zero_mem _
    | add a b ha hb => exact Submodule.add_mem _ (ha trivial) (hb trivial)
    | single c w =>
      refine ⟨bumpLinearMap M J σ c.out hK w, Finsupp.ext fun c' => ?_⟩
      rw [η_apply]
      change bump J σ c.out w c'.out = _
      by_cases hc : c = c'
      · subst hc
        have h : (c.out)⁻¹ * c.out ∈ J := by simp
        rw [Finsupp.single_eq_same, bump, dif_pos h]
        have : (⟨_, h⟩ : J) = 1 := Subtype.ext (by simp)
        rw [this, inv_one, map_one]; rfl
      · have h : ¬ (c.out)⁻¹ * c'.out ∈ J := fun h => hc <| by
          rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c']; exact QuotientGroup.eq.2 h
        rw [bump, dif_neg h, Finsupp.single_eq_of_ne' hc]

variable [T2Space G]

variable (M) in
def ηe (hK : IsCompact (J : Set G)) (hJ : IsOpen (J : Set G)) : SchwartzLifting.A M J σ ≃ₗ[O] (G ⧸ J →₀ V ⊗[O] M) :=
  LinearEquiv.ofBijective (η M J σ hJ) (η_bij J σ hK hJ)

variable (M) in
open Classical in
def Ψe (hK : IsCompact (J : Set G)) (hJ : IsOpen (J : Set G)) : (SchwartzLifting.A O J σ) ⊗[O] M ≃ₗ[O] SchwartzLifting.A M J σ :=
  TensorProduct.congr (ηe O J σ hK hJ) (LinearEquiv.refl O M) ≪≫ₗ
    TensorProduct.finsuppLeft O O (V ⊗[O] O) M (G ⧸ J) ≪≫ₗ
    Finsupp.mapRange.linearEquiv (TensorProduct.congr (TensorProduct.rid O V) (LinearEquiv.refl O M)) ≪≫ₗ
    (ηe M J σ hK hJ).symm

theorem Ψe_tmul (hK : IsCompact (J : Set G)) (hJ : IsOpen (J : Set G)) (F : SchwartzLifting.A O J σ) (m : M) :
    Ψe M J σ hK hJ (F ⊗ₜ m) = (ψh J σ ι m).hom F := by
  refine (ηe M J σ hK hJ).symm_apply_eq.2 (Finsupp.ext fun c => ?_)
  simp [ηe, η_apply]
  rfl

theorem eq_zero_of_smul_eq_zero_sections [IsDomain O] [Module.Free O V] (hK : IsCompact (J : Set G)) (hJ : IsOpen (J : Set G))
    (r : O) (F : SchwartzLifting.A O J σ) (hr : r ≠ 0) (h : r • F = 0) : F = 0 := by
  apply (ηe O J σ hK hJ).injective
  apply ((Finsupp.mapRange.linearEquiv (TensorProduct.rid O V))).injective
  refine Finsupp.ext fun c => ?_
  have h' := congrArg (fun F => Finsupp.mapRange.linearEquiv (TensorProduct.rid O V) (ηe O J σ hK hJ F) c) h
  simp only [map_smul, map_zero, Finsupp.smul_apply, Finsupp.zero_apply, smul_eq_zero] at h' ⊢
  exact h'.resolve_left hr

def rightConvolution (x : MonoidAlgebra O G) (hx : ∀ F ∈ SchwartzLifting.A O J σ, ArithmeticGroupCohomology.transl (V ⊗[O] O) x F ∈ SchwartzLifting.A O J σ) :
    Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ ι) :=
  Rep.ofHom ⟨(ArithmeticGroupCohomology.transl (V ⊗[O] O) x).restrict hx,
    fun γ => LinearMap.ext fun F => Subtype.ext (funext fun g => transl_left x _ F.1 g)⟩

theorem rightConvolution_val (x : MonoidAlgebra O G) (hx : ∀ F ∈ SchwartzLifting.A O J σ, ArithmeticGroupCohomology.transl (V ⊗[O] O) x F ∈ SchwartzLifting.A O J σ)
    (F : SchwartzLifting.A O J σ) (g : G) : ((rightConvolution J σ ι x hx).hom F).1 g = ArithmeticGroupCohomology.transl (V ⊗[O] O) x F.1 g := rfl

theorem ψh_comm (x : MonoidAlgebra O G) (hx : ∀ F ∈ SchwartzLifting.A O J σ, ArithmeticGroupCohomology.transl (V ⊗[O] O) x F ∈ SchwartzLifting.A O J σ)
    (f : Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι) ⟶ Rep.of (SchwartzLifting.leftTranslationRep₄ M J σ ι))
    (hf : ∀ F g, (f.hom F).1 g = ArithmeticGroupCohomology.transl (V ⊗[O] M) x F.1 g) (m : M) :
    ψh J σ ι m ≫ f = rightConvolution J σ ι x hx ≫ ψh J σ ι m := by
  ext F : 3
  refine Subtype.ext (funext fun g => ?_)
  exact (hf _ g).trans (transl_comp (tm m) x F.1 g)

end ArtinAllFieldsLemmas.InducedUniversalCoefficients
