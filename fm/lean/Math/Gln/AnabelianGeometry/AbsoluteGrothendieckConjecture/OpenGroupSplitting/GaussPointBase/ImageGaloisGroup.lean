import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.ImageTotallyRamified
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.ImageResidueField

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (P : gaussFieldModel p d) (K : IntermediateField (completedMaxUnramified p) ℂ_[p])
  [FiniteDimensional (completedMaxUnramified p) K]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem galois_exists_imageFieldFixer_inducing_algEquiv (L : IntermediateField (imageField P K) P.Cl.F.Cp)
    (hL : FiniteDimensional (imageField P K) L) (e : L ≃ₐ[imageField P K] L) :
    ∃ σ : imageFieldFixer P K, ∀ y : L, σ • (y : P.Cl.F.Cp) = (e y : P.Cl.F.Cp) := by
  classical
  have hinj : Function.Injective P.PadicComplexEmbeddingPart.io := injective_gaussPoint_io P
  let f' := imageFieldEquiv P K
  have hf' : ∀ x : K, ((f' x : imageField P K) : P.Cl.F.Cp) = P.PadicComplexEmbeddingPart.io (x : ℂ_[p]) :=
    fun _ => rfl
  let L0 : IntermediateField K ℂ_[p] :=
    Subfield.toIntermediateField (L.toSubfield.comap P.PadicComplexEmbeddingPart.io) (fun x => by
      change P.PadicComplexEmbeddingPart.io (x : ℂ_[p]) ∈ L
      rw [← hf' x]
      exact L.algebraMap_mem (f' x))
  have hL0 : ∀ y : ℂ_[p], y ∈ L0 ↔ P.PadicComplexEmbeddingPart.io y ∈ L := fun _ => Iff.rfl
  let gf : L0 →+* L :=
    { toFun := fun y => ⟨P.PadicComplexEmbeddingPart.io y, (hL0 _).1 y.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hgf : ∀ y : L0, ((gf y : L) : P.Cl.F.Cp) = P.PadicComplexEmbeddingPart.io (y : ℂ_[p]) := fun _ => rfl
  have hbij : Function.Bijective gf := by
    refine ⟨fun a b h => Subtype.ext (hinj (by rw [← hgf, ← hgf, h])), fun y => ?_⟩
    have halg : IsAlgebraic (imageField P K) (y : P.Cl.F.Cp) :=
      IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic y)
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (mem_fieldRange_of_isAlgebraic_imageField P K _ halg)
    exact ⟨⟨x, (hL0 x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩
  let g : L0 ≃+* L := RingEquiv.ofBijective gf hbij
  have hg : ∀ y : L0, ((g y : L) : P.Cl.F.Cp) = P.PadicComplexEmbeddingPart.io (y : ℂ_[p]) := fun _ => rfl
  have hgalg : ∀ x : K, g (algebraMap K L0 x) =
      algebraMap (imageField P K) L (f' x) := fun x => Subtype.ext rfl
  have hcomp : (algebraMap K L0).comp (f'.symm : imageField P K →+* K) =
      (g.symm : L →+* L0).comp (algebraMap (imageField P K) L) := by
    refine RingHom.ext fun x => ?_
    change algebraMap K L0 (f'.symm x) = g.symm (algebraMap _ L x)
    rw [RingEquiv.eq_symm_apply, hgalg, RingEquiv.apply_symm_apply]
  have hfin : FiniteDimensional K L0 := Module.Finite.of_equiv_equiv f'.symm g.symm hcomp
  let e0 : L0 ≃ₐ[K] L0 :=
    AlgEquiv.ofRingEquiv (f := g.trans (e.toRingEquiv.trans g.symm)) (fun x => by
      change g.symm (e (g (algebraMap K L0 x))) = algebraMap K L0 x
      rw [RingEquiv.symm_apply_eq, hgalg]
      exact e.commutes (f' x))
  obtain ⟨τ, hτK, hτ⟩ := exists_inertia_inducing_algEquiv K L0 hfin e0
  obtain ⟨σ, hσ⟩ := P.PadicComplexEmbeddingPart.res_onto τ
  have hσG : σ ∈ imageFieldFixer P K := by
    rw [mem_fixingPreimageSubgroup_iff, hσ]
    exact hτK
  refine ⟨⟨σ, hσG⟩, fun y => ?_⟩
  obtain ⟨y0, rfl⟩ := g.surjective y
  have h5 : g (e0 y0) = e (g y0) := by
    simp only [e0, AlgEquiv.ofRingEquiv_apply, RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv,
      RingEquiv.apply_symm_apply]
  have h3 : σ • ((g y0 : L) : P.Cl.F.Cp) = ((e (g y0) : L) : P.Cl.F.Cp) := by
    have h2 := P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant σ (y0 : ℂ_[p])
    rw [hσ, hτ y0] at h2
    rw [← h5, hg, hg]
    exact h2
  exact h3

theorem mem_imageField_of_fixed_of_isAlgebraic (x : P.Cl.F.Cp) (hfix : ∀ σ : P.Cl.F.G, σ ∈ imageFieldFixer P K → σ • x = x)
    (hal : IsAlgebraic (imageField P K) x) : x ∈ imageField P K := by
  obtain ⟨x0, rfl⟩ := RingHom.mem_fieldRange.1 (mem_fieldRange_of_isAlgebraic_imageField P K x hal)
  obtain ⟨q, hq0, hq⟩ := hal
  let e := imageFieldEquiv P K
  have hx0 : IsAlgebraic K x0 := by
    refine ⟨q.map (e.symm : imageField P K →+* K),
      (Polynomial.map_ne_zero_iff e.symm.injective).2 hq0, ?_⟩
    apply injective_gaussPoint_io P
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    rw [Polynomial.aeval_def] at hq
    have : (P.PadicComplexEmbeddingPart.io.comp (algebraMap K ℂ_[p])).comp
        (e.symm : imageField P K →+* K) = algebraMap (imageField P K) P.Cl.F.Cp := by
      ext k
      change P.PadicComplexEmbeddingPart.io ((e.symm k : K) : ℂ_[p]) = (k : P.Cl.F.Cp)
      rw [← imageFieldEquiv_apply, RingEquiv.apply_symm_apply]
    rw [this]
    exact hq
  by_contra hn
  have hn0 : x0 ∉ K := fun h => hn (io_mem_imageField P K x0 h)
  obtain ⟨τ, hτK, hτx⟩ := exists_inertia_fixing_smul_ne K x0 hx0 hn0
  obtain ⟨σ, hσ⟩ := P.PadicComplexEmbeddingPart.res_onto τ
  have hσG : σ ∈ imageFieldFixer P K := by
    rw [mem_fixingPreimageSubgroup_iff, hσ]
    exact hτK
  have h1 := hfix σ hσG
  rw [P.PadicComplexEmbeddingPart.padicComplexEmbeddingEquivariant, hσ] at h1
  exact hτx (injective_gaussPoint_io P h1)

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
