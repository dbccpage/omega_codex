import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.LocalPower
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.BranchCycle
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceCompletion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open Filter Topology Weights NumberField Pointwise IntermediateField
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)
open ProPGrothendieck.CurvesBelowTowersStatements (GeometricFunctionField geometricFunctionFieldInclusion)

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

structure LocalModel (X : Extension K) (ι : AlgebraicClosure K →+* PadicAlgCl p) where
  k : Type
  [field : Field k]
  [algebra : Algebra K k]
  [padic : Algebra ℚ_[p] k]
  [embedding : Algebra k (PadicAlgCl p)]
  [tower : IsScalarTower ℚ_[p] k (PadicAlgCl p)]
  [finite : FiniteDimensional ℚ_[p] k]
  M : X.Model k
  θ : PadicAlgCl p →ₐ[k] M.C.Ω
  θ_apply : ∀ y, θ (ι y) = M.θ y

variable {X : Extension K} {ι : AlgebraicClosure K →+* PadicAlgCl p}

theorem nonempty_localModel [NumberField K] {v : Place K} (hX : X.IsHyperbolic) (hv : Induces ι v)
    (h : X.HasModelNear v) : Nonempty (LocalModel X ι) := by
  obtain ⟨k, _, _, _, _, _, ⟨M⟩⟩ := h
  obtain ⟨j, hj⟩ := CurvePlace.exists_completion_equiv v (ι.comp (algebraMap K _)) hv
  have := CurvePlace.finiteDimensional_adjoin_range (ι.comp (algebraMap K _))
  generalize adjoin ℚ_[p] (Set.range (ι.comp (algebraMap K _))) = F at j hj this
  let _ : Algebra F k := ((algebraMap _ k).comp j.symm.toRingHom).toAlgebra
  have : Module.Finite F k := (RingHom.finite_algebraMap.2 ‹_›).comp j.symm.finite
  let _ : Algebra ℚ_[p] k := ((algebraMap F k).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℚ_[p] F k := .of_algebraMap_eq' rfl
  have : FiniteDimensional ℚ_[p] k := .trans _ F _
  obtain ⟨t⟩ : Nonempty (k →ₐ[F] PadicAlgCl p) := ⟨IsAlgClosed.lift⟩
  let _ := t.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] k (PadicAlgCl p) :=
    .of_algebraMap_eq fun x => (t.commutes (algebraMap _ _ x)).symm
  have : Algebra.IsAlgebraic k (PadicAlgCl p) := .tower_top (K := ℚ_[p]) k
  obtain ⟨θ⟩ : Nonempty (PadicAlgCl p →ₐ[k] M.C.Ω) := ⟨IsAlgClosed.lift⟩
  obtain ⟨e, he⟩ := M.exists_of_embedding hX (θ.toRingHom.comp ι) fun x => by
    refine (congrArg θ ((hj x).symm.trans ((t.commutes _).symm.trans (congrArg t ?_)))).trans
      (θ.commutes _)
    exact (congrArg (algebraMap _ k) (j.symm_apply_apply _)).trans
      (IsScalarTower.algebraMap_apply ..).symm
  exact ⟨⟨k, M.conj hX e, θ, fun y => (DFunLike.congr_fun he y).symm⟩⟩

abbrev punctured {k : Type} [Field k] (C : FieldCurve k) (V : ValuationSubring C.Ω) : FieldCurve k :=
  { C with cusps := {V.comap (algebraMap C.F C.Ω)}, finite := Set.finite_singleton _ }

theorem mem_punctured {k : Type} [Field k] {C : FieldCurve k} {V W : ValuationSubring C.Ω}
    {P : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (algebraicClosure k C.Ω) (GeometricFunctionField C.F)}
    (hP : W.comap (algebraMap (GeometricFunctionField C.F) C.Ω) = P.1)
    (h : W.comap (algebraMap C.F C.Ω) = V.comap (algebraMap C.F C.Ω)) :
    P ∈ (punctured C V).geometricCusps := by
  change P.1.comap (geometricFunctionFieldInclusion C.F) = _
  rw [← hP]
  exact h

private theorem isGalois {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] [CharZero M] [IsAlgClosed Ω]
    (h : Algebra.IsAlgebraic M Ω) : IsGalois M Ω :=
  have : IsAlgClosure M Ω := ⟨inferInstance, h⟩
  inferInstance

namespace LocalModel
attribute [instance] field algebra padic embedding tower finite
variable (N : LocalModel X ι)

instance instCharZeroK : CharZero N.k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective

instance instIsAlgClosureKPadicAlgCl : IsAlgClosure N.k (PadicAlgCl p) := ⟨inferInstance, .tower_top (K := ℚ_[p]) N.k⟩

def Extends (s : N.M.C.Ω ≃ₐ[N.M.C.F] N.M.C.Ω) (σ : padicAbsGaloisGroup p) : Prop := ∀ y, N.θ (σ y) = s (N.θ y)

theorem exists_eq {x : N.M.C.Ω} (hx : IsAlgebraic N.k x) : ∃ y, N.θ y = x :=
  hx.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) N.θ

theorem eventually_fixed (y : PadicAlgCl p) : ∀ᶠ σ : padicAbsGaloisGroup p in 𝓝 1, σ y = y :=
  (Layers.Places.isLocallyConstant_apply (F := ℚ_[p]) y).eventually_eq 1

theorem eventually_extends : ∀ᶠ σ : padicAbsGaloisGroup p in 𝓝 1, ∃ s, N.Extends s σ := by
  let b := Module.finBasis ℚ_[p] N.k
  let t := (IsScalarTower.toAlgHom ℚ_[p] N.k (PadicAlgCl p)).toLinearMap
  filter_upwards [eventually_all.2 fun i => eventually_fixed (t (b i))] with σ hσ
  exact N.M.C.exists_lift N.θ (.ofRingEquiv (f := σ.toRingEquiv)
    (LinearMap.congr_fun (b.ext (f₁ := σ.toLinearMap ∘ₗ t) (f₂ := t) hσ)))

theorem eventually_apply_eq {x : N.M.C.Ω} (hx : x ∈ GeometricFunctionField N.M.C.F) :
    ∀ᶠ σ : padicAbsGaloisGroup p in 𝓝 1, ∀ s, N.Extends s σ → s x = x := by
  induction hx using adjoin_induction with
  | mem x hx => exact .of_forall fun _ s _ => s.commutes ⟨x, hx⟩
  | algebraMap x =>
    obtain ⟨y, hy⟩ := N.exists_eq (mem_algebraicClosure_iff.1 x.2)
    filter_upwards [eventually_fixed y] with σ hσ s hs
    change s x = x
    rw [← hy, ← hs, hσ]
  | add x y _ _ hx hy => filter_upwards [hx, hy] with σ hx hy s hs; rw [map_add, hx s hs, hy s hs]
  | inv x _ hx => filter_upwards [hx] with σ hx s hs; rw [map_inv₀, hx s hs]
  | mul x y _ _ hx hy => filter_upwards [hx, hy] with σ hx hy s hs; rw [map_mul, hx s hs, hy s hs]

theorem eventually_smul_eq (V : ValuationSubring N.M.C.Ω) :
    ∀ᶠ σ : padicAbsGaloisGroup p in 𝓝 1, ∀ s, N.Extends s σ → ∀ W ∈ N.M.C.places,
      W.comap (algebraMap N.M.C.F _) = V.comap (algebraMap N.M.C.F _) →
      ∃ d ∈ N.M.C.geometric, (d * s) • W = W := by
  have finite := (punctured N.M.C V).finite_geometricCusps
  have separate (P P' : ValuationSubring (GeometricFunctionField N.M.C.F)) : ∃ x, (x ∈ P ↔ x ∈ P') → P = P' := by
    by_contra! h
    exact (h 0).2 (ValuationSubring.ext _ _ fun x => (h x).1)
  choose x hx using separate
  filter_upwards [finite.eventually_all.2 fun P _ => finite.eventually_all.2 fun P' _ =>
    N.eventually_apply_eq (x P.1 P'.1).2] with σ hσ s hs W hW hWV
  obtain ⟨P, hP⟩ := (N.M.C.mem_places_iff_exists_geometric _).1 (N.M.C.smul_mem_places hW s)
  obtain ⟨P', hP'⟩ := (N.M.C.mem_places_iff_exists_geometric _).1 hW
  have fixed := hσ P (mem_punctured hP ((N.M.C.comap_smul W s).trans hWV)) P' (mem_punctured hP' hWV) s hs
  have same : P.1 = P'.1 := hx _ _ <| by
    generalize x P.1 P'.1 = y at fixed
    rw [← hP, ← hP']
    change y.1 ∈ s • W ↔ y.1 ∈ W
    rw [Layers.Places.mem_smul_iff, s.symm_apply_eq.2 fixed.symm]
  have : IsAlgClosed (algebraicClosure N.k N.M.C.Ω) := IsAlgClosure.isAlgClosed N.k
  obtain ⟨-, halg, -, -, ψ, -, -, -, hψ, -⟩ := ProPGrothendieck.geometricGroup_comparison 2 N.k N.M.C.Ω N.M.C.F N.M.C.cusps
    ⟨N.M.C.fg, N.M.C.trdeg, N.M.C.constants, N.M.C.algebraic, N.M.C.finite⟩
  have := isGalois halg
  obtain ⟨δ, hδ⟩ := Layers.Places.exists_smul_eq_of_comap_eq (hP.trans same) hP'
  refine ⟨ψ δ, (ψ δ).2, (mul_smul ..).trans (.trans (ValuationSubring.ext _ _ fun y => ?_) hδ)⟩
  simp only [ValuationSubring.mem_smul_pointwise_iff_exists, AlgEquiv.smul_def, hψ]

variable {N} {s : N.M.C.Ω ≃ₐ[N.M.C.F] N.M.C.Ω} {σ : padicAbsGaloisGroup p}

theorem Extends.mul (h : N.Extends s σ) {d} (hd : d ∈ N.M.C.geometric) : N.Extends (d * s) σ := by
  intro y
  rw [AlgEquiv.mul_apply, ← h, (N.M.C.mem_geometric d).1 hd _
    ((Algebra.IsAlgebraic.isAlgebraic _).algHom N.θ)]

theorem Extends.exists_eq (h : N.Extends s σ) {e : X.E} (he : ∀ y, ι (X.proj e y) = σ (ι y)) :
    ∃ d : X.Δ, N.M.f s = d * e := by
  refine ⟨⟨N.M.f s * e⁻¹, ?_⟩, by simp⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  ext y
  apply N.M.θ.injective
  rw [N.M.proj_apply, ← N.θ_apply, ← h, ← he, N.θ_apply]

open LObject.BranchCycle in
theorem Extends.isCyclotomicPower (h : N.Extends s σ) {V : ValuationSubring N.M.C.Ω}
    (hV : V ∈ N.M.C.places) (hs : s • V = V) {t} (ht : t ∈ N.M.C.inertia V) :
    IsCyclotomicPower σ t (s * t * s⁻¹) := by
  refine .of_quotients fun H m hm hH => (exists_isExponent σ hm).imp fun a ha => ⟨ha, ?_⟩
  have roots (ζ : N.M.C.Ω) (hζ : ζ ^ m = 1) : s ζ = ζ ^ a := by
    obtain ⟨y, rfl⟩ := N.exists_eq (.of_pow hm (hζ ▸ isAlgebraic_one))
    rw [← h, ha y (N.θ.injective (by simpa using hζ)), map_pow]
  obtain ⟨κ, M, _, _, _, _, _, _, _, _, _, _, _, _, ψ, hψ, restrict, point⟩ :=
    exists_geometricField N.M.C
  obtain ⟨b, hb⟩ := restrict s
  obtain ⟨P, -, hP⟩ := point V hV
  lift t to N.M.C.geometric using N.M.C.inertia_subset_geometric hV ht
  simpa using map_conj_eq_pow (s := s.toRingEquiv) (δ' := ψ.symm (MulAut.conjNormal s t)) hb
    (fun z => by
      rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := s) (x := z), hs]
      rfl)
    ((hP (ψ.symm t)).1 (by simpa using ht)) (by simp [← hψ])
    ((QuotientGroup.mk' H.toSubgroup).comp (N.M.C.geometric.subtype.comp (.mk' ψ (map_mul ψ))))
    ((isLocallyConstant_mk H).comp_continuous ψ.continuous.subtype_val) hm hH roots

theorem hasCyclotomicCusps (N : LocalModel X ι) : HasCyclotomicCusps X ι := by
  rintro x ⟨I, hI, hx⟩
  obtain ⟨V, hV, -, hIV⟩ := N.M.cuspGroups.le hI
  obtain ⟨t, ht, htx⟩ := hIV.le hx
  refine ((continuous_subtype_val.snd.tendsto (1 : localGroup X ι)).eventually
    (N.eventually_extends.and (N.eventually_smul_eq V))).mono fun z ⟨⟨s, hs⟩, h⟩ => ?_
  obtain ⟨δ, hδ, fixed⟩ := h s hs V hV rfl
  obtain ⟨d, hd⟩ := (hs.mul hδ).exists_eq z.2
  have := ((hs.mul hδ).isCyclotomicPower hV fixed ht).map N.M.f N.M.continuous
  rw [map_mul, map_mul, map_inv, hd, htx] at this
  exact ⟨d, .of_coe this⟩

end LocalModel
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
