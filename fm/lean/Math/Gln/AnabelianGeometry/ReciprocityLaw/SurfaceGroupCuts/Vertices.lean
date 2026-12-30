import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.LocalDefs
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.VertexExtension
import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.VertexWeights
import Gln.AnabelianGeometry.ReciprocityLaw.UnrestrictedRamification.MultiplierComposition

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
open NumberField Filter Topology Weights

namespace Vertex
variable {K L : Type} [Field K] [Field L] [Algebra K L] {X : Extension K} {X' : Extension L}
  {Γ : Cut X.Δ} {v : Γ.Vertex} (M : X.VertexNormalizer Γ v X') {p : ℕ} [Fact p.Prime]
  (ι : AlgebraicClosure L →+* PadicAlgCl p)

def below : AlgebraicClosure K →+* PadicAlgCl p := ι.comp M.τ.symm

def localMap : localGroup X' ι →* localGroup X (below M ι) :=
  ((M.map.prodMap (.id _)).comp (localGroup X' ι).subtype).codRestrict _ fun z =>
    M.τ.surjective.forall.2 fun y => by simpa [below, ← M.proj_apply] using z.2 y

theorem continuous_localMap : Continuous (localMap M ι) :=
  ((M.continuous.prodMap continuous_id).comp continuous_subtype_val).subtype_mk _

variable [NumberField K] [NumberField L]

theorem charactersLift_local (hX : X.IsHyperbolic) (κ : AlgebraicClosure K →+* PadicAlgCl p) :
    CharactersLift p (localProj X κ).ker := by
  obtain ⟨g, n, hg, a, b, c, h, -⟩ := hX.type
  exact charactersLift (preAll_of_isSurfacePresentation (localKerEquiv X κ).symm h) hg

theorem local_weights (hX : X.IsHyperbolic) (hX' : X'.IsHyperbolic)
    (h : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X (below M ι))) : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X' ι) := by
  obtain ⟨S, hS⟩ := hX'.exists_finset_generating
  obtain ⟨T, hT, hd⟩ := Layers.Existence.exists_finite_dense_of_isOpenEmbedding
    (localKerEquiv X' ι).toMonoidHom (localKerEquiv X' ι).toHomeomorph.isOpenEmbedding S
    fun _ => hS.ge trivial
  exact weights_of_embedding (continuous_localMap M ι) (π := localProj X (below M ι)) (fun _ => rfl)
    (fun _ _ h => Subtype.ext (M.injective.prodMap Function.injective_id (congrArg Subtype.val h)))
    (charactersLift_local hX _) hT.toFinset (by rwa [hT.coe_toFinset]) h

theorem local_weightOne (hX : X.IsHyperbolic) (h : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p (localProj X (below M ι))) {y : X.Δ}
    (hy : y ∈ Γ.group v) (hp : IsProP p y) (h1 : y ≠ 1)
    (hχ : ∀ᶠ z : localGroup X (below M ι) in 𝓝 1, ∃ d : X.Δ,
      Tendsto (fun m => y ^ (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicCyclotomicChar z.1.2).val.appr m) atTop
        (𝓝 (d * MulAut.conjNormal z.1.1 y * d⁻¹))) : AbsoluteGrothendieck.CharacterOnH2FromWeights.W1E p (localProj X' ι) := by
  obtain ⟨x, rfl⟩ := (range_inclusion M).ge hy
  let e := (localKerEquiv X (below M ι)).symm
  have hc : IsCyclotomic (e (inclusion M x)) := hχ.mono fun z ⟨d, hd⟩ => by
    have hz (y) : e (MulAut.conjNormal z.1.1 y) = MulAut.conjNormal z (e y) :=
      (localKerEquiv X _).symm_apply_eq.2 rfl
    exact ⟨e d, by simpa only [Function.comp_def, map_mul, map_inv, map_pow, hz, coe_localProj] using
      ((map_continuous e).tendsto _).comp hd⟩
  exact weightOne_of_embedding (continuous_localProj X _)
    ((isOpen_decomposition _).isOpenMap_subtype_val.comp (isOpenMap_localProj X _))
    (continuous_localMap M ι) (fun _ => rfl) (charactersLift_local hX _) h
    ((localKerEquiv X' ι).symm x) (hp.map e.toMonoidHom e.continuous)
    ((map_ne_one_iff e e.injective).2 h1) hc

end Vertex

open Vertex Strong in
theorem vertexNormalizers_of (rigidity : Rigidity) (periodic : PeriodicOfKept)
    (cyclotomic : PeriodicCyclotomic) (conversion : Conversion) (weight : DeterminantWeight)
    (balanced : BalancedOfWeightOne) : VertexNormalizers := by
  intro K _ _ X Γ hX hT hW hΓ v
  have hr := rigidity X.Δ Γ
  obtain ⟨L, _, hL, _, X', M, ho⟩ := exists_vertexNormalizer hΓ hr v
  have hX' := Vertex.isHyperbolic M hΓ hr
  have hE (p) [Fact p.Prime] := (conversion.hodgeTateAt_iff K X hX.type p).1
  have hE' (p) [Fact p.Prime] (h : X.HodgeTateAt p) (ι) := local_weights M ι hX hX' (hE p h _)
  refine ⟨L, _, hL, _, X', ⟨M⟩, hX',
    hT.mono fun p h _ => (conversion.hodgeTateAt_iff L X' hX'.type p).2 (hE' p h), ?_,
    periodic_eq_empty M hΓ.isCut hr ho⟩
  filter_upwards [eventually_prime_under (K := L)
    ((eventually_cofinite_ne 2).and ((eventually_places_over hW).and hT))] with w h
  obtain ⟨p, hp, ι, hw, hι⟩ := localBasics.embedding L w
  obtain ⟨odd, hW, hT⟩ := h p hp.out hw
  obtain ⟨u, hu, hκ⟩ := exists_induces (below M ι)
  obtain ⟨f, hf⟩ := Vertex.exists_edge Γ hΓ.edge.some v
  obtain ⟨y, hy, h1, hyp⟩ := hr.exists_proP (.inl f) p hp.out
  refine weightsAt_of_isBalancedAt conversion weight hX' hw (fun ι _ => hE' p hT ι)
    (balanced L X' hX' p ι w odd hι (hE' p hT) ?_)
  exact local_weightOne M ι hX (hE p hT _) (procyclicClosure_le (Γ.isClosed v) (hf ▸ Γ.loop_mem _) hy) hyp h1
    (cyclotomic K X p _ u hX odd hκ hT (hW hp.out u hu) y
      ⟨hyp, periodic K X Γ hΓ y (Vertex.mem_edgeElements Γ hy) h1⟩)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts
