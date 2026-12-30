import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GraphVertexHomology
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CanonicalGeneratorsModels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph
open Matrix Reduction Weights.CurvePlace IntermediateField
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)
open AbsoluteGrothendieck.CurveSurfaceGroup (Ine)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃ NuA IsQuotE)

namespace Vertex
variable {p : ℕ} [Fact p.Prime]

section places
variable {κ M : Type} [Field κ] [Field M] [Algebra κ M]

theorem keepsPlace_iff_exists {δ : GaloisGroup M} :
    KeepsPlace κ δ ↔ ∃ (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ M) (O : _), Ine V O δ := by
  constructor
  · rintro ⟨O, hO, hδ⟩
    exact ⟨⟨O.comap (algebraMap M _), hO.2,
      fun e => hO.1 (valuationSubring_eq_top M fun m => e.ge (ValuationSubring.mem_top m))⟩,
      O, rfl, hδ⟩
  · rintro ⟨V, O, e, hδ⟩
    refine ⟨O, ⟨?_, fun c => e.ge (V.2.1 c)⟩, hδ⟩
    rintro rfl
    exact V.2.2 e.symm

theorem mem_of_generator [CharZero κ] [IsAlgClosed κ] [Algebra (RatFunc κ) M]
    [FiniteDimensional (RatFunc κ) M] [IsScalarTower κ (RatFunc κ) M] {ε : ℕ+ → κ} (hε : IsCompatiblePrimitiveRootSystem₃ ε)
    {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place κ M} {O} {γ δ : GaloisGroup M} (hγ : NuA ε V γ) (hδ : Ine V O δ)
    (U : Subgroup (GaloisGroup M)) [hn : U.Normal] (hU : IsClosed (U : Set (GaloisGroup M)))
    (h : γ ∈ U) : δ ∈ U := by
  obtain ⟨O', h1, h2⟩ := hγ
  obtain ⟨g, hg⟩ := AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.as_conj hδ.1 h1.1
  have := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h) hU
    (AbsoluteGrothendieck.ProLQuotientsDensityOne.RestrictionField.qc_gen hε h1 h2 (AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure.inertia_conj_of_valuationSubring_iff hδ h1.1 hg).2)
  simpa using hn.mem_comm this

end places

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E F : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [Group F] [TopologicalSpace F] [T2Space F] {ι : F →* E}
  {π : E →* Γ} {n g : ℕ} {x : Fin n → F}

variable (p ι x) in
def IsCompletedCurve {k κ : Type} [Field k] [Field κ] [Algebra k κ] (r : E → κ ≃ₐ[k] κ) : Prop :=
  ∃ (C : FieldCurve k) (θ : κ →ₐ[k] C.Ω) (L : filledH1 p x ≃ₗ[ℚ_[p]] cohomology C p),
    ∀ e u w, ι w = e * ι u * e⁻¹ → ∃ (s : C.Ω ≃ₐ[C.F] C.Ω) (y z : C.geometric),
      (∀ c, θ (r e c) = s (θ c)) ∧ z.1 = s * y.1 * s⁻¹ ∧
      (∀ f, (L f).1 y = f.1 u) ∧ ∀ f, (L f).1 z = f.1 w

theorem isCompletedCurve_of_descentDatum {k κ M Ω : Type} [Field k] [Field κ] [Field M] [Field Ω]
    [Algebra k κ] [Algebra κ M] [Algebra M Ω] [Algebra κ Ω] [Algebra k Ω] [IsScalarTower k κ Ω]
    [IsScalarTower κ M Ω] [IsGalois M Ω] [CharZero k] [IsAlgClosed Ω] [IsAlgClosed κ]
    [Algebra.IsAlgebraic k κ] (D : DescentDatum k κ M Ω E) {ρ : (Ω ≃ₐ[M] Ω) →* F}
    (hD : ∀ γ, D.restrict γ = ι (ρ γ)) (hι : Function.Injective ι) (hc : Continuous ρ)
    (hρ : Function.Surjective ρ) (hexact : ∀ e e', D.proj e = D.proj e' → ∃ γ, ι (ρ γ) = e * e'⁻¹)
    (hzero : ∀ f ∈ filledH1 p x, ∀ δ, KeepsPlace κ δ → f (ρ δ) = 0)
    (hx : ∀ i, ∃ δ, KeepsPlace κ δ ∧ IsConj (ρ δ) (x i))
    (hker : ∀ U : Subgroup (Ω ≃ₐ[M] Ω), U.Normal → IsOpen (U : Set (Ω ≃ₐ[M] Ω)) →
      (∀ δ, KeepsPlace κ δ → δ ∈ U) → ρ.ker ≤ U) : IsCompletedCurve p ι x D.proj := by
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have hγ (γ) : D.hom (D.inclusion γ) = ι (ρ γ) := (D.hom_inclusion γ).trans (hD γ)
  obtain ⟨j, hj⟩ := exists_geometricEquiv D
  obtain ⟨L, hL⟩ := exists_cohomologyEquiv D.curve j (KeepsPlace κ)
    (fun δ => by rw [hj]; exact keepsPlace_iff D δ) hc hρ hzero hx hker
  refine ⟨D.curve, IsScalarTower.toAlgHom k κ Ω, L, fun e u w huw => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, D.hom s = e := by
    obtain ⟨s, hs⟩ := D.curve.exists_lift (IsScalarTower.toAlgHom k κ Ω) (D.proj e)
    obtain ⟨γ, h⟩ := hexact e (D.hom s) <| AlgEquiv.ext fun c =>
      (algebraMap κ Ω).injective ((hs c).trans (D.proj_hom s c).symm)
    exact ⟨D.inclusion γ * s, by rw [D.hom.map_mul, hγ, h, inv_mul_cancel_right]⟩
  obtain ⟨γ, rfl⟩ := hρ u
  obtain ⟨δ, hδ⟩ := (D.mem_geometric _).1
    (D.curve.normal_geometric.conj_mem _ ((D.mem_geometric _).2 ⟨γ, rfl⟩) s)
  obtain rfl : ρ δ = w :=
    hι (by rw [huw, ← hγ, hδ, D.hom.map_mul, D.hom.map_mul, D.hom.map_inv, hγ])
  exact ⟨s, j γ, j δ, D.proj_hom s, by rw [hj, hj, hδ], fun f => hL f γ, fun f => hL f δ⟩

theorem isCompletedCurve (k : Type) [Field k] [Algebra k (PadicAlgCl p)]
    [Algebra.IsAlgebraic k (PadicAlgCl p)] (r : E → PadicAlgCl p ≃ₐ[k] PadicAlgCl p)
    (hr : ∀ e c, r e c = (π e).1 c) (hs : Function.Surjective r) (hι : Function.Injective ι)
    (hπ : π.ker ≤ ι.range) (h : IsQuotE p ι π x g True) : IsCompletedCurve p ι x r := by
  obtain ⟨M, _, _, _, _, _, b, S, ρ, a, ε, Φ,
    ⟨-, -, hS, hc, hρ, hunr, ha, hinj, hopen, hΦρ, hΦa, hΦ, hε, hx⟩, -, hfull⟩ := h
  have : CharZero k := (algebraMap k (PadicAlgCl p)).charZero
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) M).injective
  let _ : Algebra k M := ((algebraMap (PadicAlgCl p) M).comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k (PadicAlgCl p) M := .of_algebraMap_eq' rfl
  have hker (e : E) (he : π e = 1) : ∃ γ, ι (ρ γ) = e := hρ.exists.1 (hπ he)
  obtain ⟨D, rfl, hD⟩ : ∃ D : DescentDatum k (PadicAlgCl p) M (AlgebraicClosure M) E,
      D.proj = r ∧ ∀ γ, D.restrict γ = ι (ρ γ) :=
    ⟨{ fg := fg_top_of_ratFunc _ M
       trdeg := trdeg_algebraicClosure _ M
       N := AbsoluteGrothendieck.CrossedProductExtension.Fx ρ
       act := Φ
       injective := hinj
       isOpen := hopen
       exists_act := fun T hT => hΦ T fun z hz => hT _ fun e => by rw [hΦa, hz]
       proj := r
       surjective := hs
       act_constant := fun e c z hz => by
         obtain rfl : z = algebraMap M _ (algebraMap _ M c) := Subtype.ext hz
         rw [hΦa, (ha _).1, hr]
         rfl
       restrict := fun γ => ι (ρ γ)
       act_restrict := hΦρ
       exists_restrict := fun e he =>
         hker e (Subtype.ext (AlgEquiv.ext fun c => (hr e c).symm.trans (he c))) },
      rfl, fun _ => rfl⟩
  refine isCompletedCurve_of_descentDatum D hD hι hc hρ (fun e e' h => hker _ ?_) (fun f hf δ hδ => ?_)
    (fun i => ?_) fun U hn ho hU γ h => hfull trivial γ h U hn ho
      fun V O δ _ hδ => hU δ (keepsPlace_iff_exists.2 ⟨V, O, hδ⟩)
  · rw [map_mul, map_inv, mul_inv_eq_one]
    exact Subtype.ext (AlgEquiv.ext fun c => by rw [← hr, h, hr])
  · obtain ⟨V, O, hδ⟩ := keepsPlace_iff_exists.1 hδ
    by_cases hV : V ∈ S
    · obtain ⟨i, rfl⟩ := (hS V).1 hV
      obtain ⟨γ, h1, h2⟩ := hx i
      exact mem_of_generator hε h1 hδ ((toHom hf.2.1).ker.comap ρ)
        ((isClosed_ker hf.2.1 hf.1).preimage hc) ((eq_of_isConj hf.2.1 h2).trans (hf.2.2 i))
    · rw [hunr δ fun _ _ _ h => h V O δ hV hδ]
      exact (toHom hf.2.1).map_one
  · obtain ⟨γ, ⟨O, h, -⟩, h'⟩ := hx i
    exact ⟨γ, keepsPlace_iff_exists.2 ⟨_, O, h⟩, h'⟩

end Vertex

theorem filledIsCurveRep : FilledIsCurveRep := by
  intro p _ Γ E F _ _ _ _ _ _ _ _ _ _ ι π n g N x b hΓ _ hπ hι hker h
  obtain ⟨k, rfl⟩ : ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p), k.fixingSubgroup = Γ :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨Γ, Γ.isClosed_of_isOpen hΓ⟩⟩
  obtain ⟨C, θ, L, hL⟩ := Vertex.isCompletedCurve k (fun e => fixingSubgroupEquiv k (π e))
    (fun _ _ => rfl) ((fixingSubgroupEquiv k).surjective.comp hπ) hι hker.ge h
  choose τ hτ using fun g : LocalGroup p => Vertex.exists_actsBy_of_constants (b.map L) θ g
  refine ⟨τ, ⟨k, C, θ, b.map L, (InfiniteGalois.isOpen_iff_finite k).1 hΓ, fun s g => hτ g s⟩,
    fun e u w huw => ?_⟩
  obtain ⟨s, y, z, hs, hyz, hy, hz⟩ := hL e u w huw
  simpa only [Module.Basis.map_apply, hy, hz] using hτ (π e).1 s hs y z hyz

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Graph
