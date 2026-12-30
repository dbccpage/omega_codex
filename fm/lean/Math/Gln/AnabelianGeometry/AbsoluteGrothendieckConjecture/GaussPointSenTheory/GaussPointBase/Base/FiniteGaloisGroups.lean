import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedUnramifiedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.GaloisPreliminaries

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem galois_exists_smul_eq_algEquiv_completedMaxUnramified {Cp : Type} [Field Cp] (io : ℂ_[p] →+* Cp) {G : Type} [Group G]
    [MulSemiringAction G Cp] (res : G →* padicInertiaSubgroup p) (hres : Function.Surjective res)
    (hequiv : ∀ (σ : G) (x : ℂ_[p]), σ • io x = io (res σ • x))
    (hC : ∀ y : Cp, IsAlgebraic ((completedMaxUnramified p).map io) y → y ∈ io.fieldRange)
    (L : IntermediateField ((completedMaxUnramified p).map io) Cp) (hL : FiniteDimensional ((completedMaxUnramified p).map io) L)
    (hG : IsGalois ((completedMaxUnramified p).map io) L) (e : L ≃ₐ[(completedMaxUnramified p).map io] L) :
    ∃ σ : G, ∀ y : L, σ • (y : Cp) = (e y : Cp) := by
  classical
  have hinj : Function.Injective io := io.injective
  let f' : completedMaxUnramified p ≃+* (completedMaxUnramified p).map io :=
    RingEquiv.ofBijective (show completedMaxUnramified p →+* (completedMaxUnramified p).map io from
      { toFun := fun x => ⟨io x, Subfield.mem_map.2 ⟨x, x.2, rfl⟩⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b => Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b => Subtype.ext (by simp) })
      ⟨fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)), fun y => by
        obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 y.2
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hf' : ∀ x : completedMaxUnramified p, ((f' x : (completedMaxUnramified p).map io) : Cp) = io (x : ℂ_[p]) := fun _ => rfl
  let L0 : IntermediateField (completedMaxUnramified p) ℂ_[p] :=
    Subfield.toIntermediateField (L.toSubfield.comap io) (fun x => by
      change io (x : ℂ_[p]) ∈ L
      rw [← hf' x]
      exact L.algebraMap_mem (f' x))
  have hL0 : ∀ y : ℂ_[p], y ∈ L0 ↔ io y ∈ L := fun _ => Iff.rfl
  let gf : L0 →+* L :=
    { toFun := fun y => ⟨io y, (hL0 _).1 y.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hgf : ∀ y : L0, ((gf y : L) : Cp) = io (y : ℂ_[p]) := fun _ => rfl
  have hbij : Function.Bijective gf := by
    refine ⟨fun a b h => Subtype.ext (hinj (by rw [← hgf, ← hgf, h])), fun y => ?_⟩
    have halg : IsAlgebraic ((completedMaxUnramified p).map io) (y : Cp) :=
      IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic y)
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (hC _ halg)
    exact ⟨⟨x, (hL0 x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩
  let g : L0 ≃+* L := RingEquiv.ofBijective gf hbij
  have hg : ∀ y : L0, ((g y : L) : Cp) = io (y : ℂ_[p]) := fun _ => rfl
  have hgalg : ∀ x : completedMaxUnramified p, g (algebraMap (completedMaxUnramified p) L0 x) =
      algebraMap ((completedMaxUnramified p).map io) L (f' x) := fun x => Subtype.ext rfl
  have hcomp : (algebraMap (completedMaxUnramified p) L0).comp (f'.symm : (completedMaxUnramified p).map io →+* completedMaxUnramified p) =
      (g.symm : L →+* L0).comp (algebraMap ((completedMaxUnramified p).map io) L) := by
    refine RingHom.ext fun x => ?_
    change algebraMap (completedMaxUnramified p) L0 (f'.symm x) = g.symm (algebraMap _ L x)
    rw [RingEquiv.eq_symm_apply, hgalg, RingEquiv.apply_symm_apply]
  have hfin : FiniteDimensional (completedMaxUnramified p) L0 := Module.Finite.of_equiv_equiv f'.symm g.symm hcomp
  have hgal : IsGalois (completedMaxUnramified p) L0 := IsGalois.of_equiv_equiv hcomp
  let e0 : L0 ≃ₐ[completedMaxUnramified p] L0 :=
    AlgEquiv.ofRingEquiv (f := g.trans (e.toRingEquiv.trans g.symm)) (fun x => by
      change g.symm (e (g (algebraMap (completedMaxUnramified p) L0 x))) = algebraMap (completedMaxUnramified p) L0 x
      rw [RingEquiv.symm_apply_eq, hgalg]
      exact e.commutes (f' x))
  obtain ⟨τ, hτ⟩ := (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).galK L0 hfin hgal e0
  obtain ⟨σ, hσ⟩ := hres τ
  refine ⟨σ, fun y => ?_⟩
  obtain ⟨y0, rfl⟩ := g.surjective y
  have he0 : e0 y0 = g.symm (e (g y0)) := rfl
  rw [hg, hequiv, hσ, hτ, he0, ← hg, RingEquiv.apply_symm_apply]

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
