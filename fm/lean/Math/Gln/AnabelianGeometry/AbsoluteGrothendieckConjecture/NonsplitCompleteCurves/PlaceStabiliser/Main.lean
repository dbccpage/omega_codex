import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.PlaceStabiliser.PlacesOfTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.IntermediateStatements

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.PlaceStabiliser
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers Topology
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Base p} {A : ClosedSurfaceGroupGalois.L0.Arith X}

section
variable (T : Pre0 A) (O : Place (Qb p) T.KK)

theorem sk_near (f : T.E) (z : T.KK) : ∃ W : Set (CrossedProduct A), IsOpen W ∧ (f : CrossedProduct A) ∈ W ∧
    ∀ h : T.E, (h : CrossedProduct A) ∈ W → T.act h z = T.act f z := by
  obtain ⟨N, U, hN, hU, hfix⟩ := T.cont z
  let W0 : Set (CrossedProduct A) := CrossedProduct.left ⁻¹' (N : Set X.F) ∩
    (fun g : CrossedProduct A => ((g.right : A.G1) : padicAbsGaloisGroup p)) ⁻¹' (U : Set (padicAbsGaloisGroup p))
  have hW0 : IsOpen W0 := (hN.preimage CrossedProduct.continuous_left).inter
    (hU.preimage (continuous_subtype_val.comp CrossedProduct.continuous_right))
  refine ⟨(fun g => (f : CrossedProduct A)⁻¹ * g) ⁻¹' W0, hW0.preimage (continuous_const.mul continuous_id), ?_, fun h hh => ?_⟩
  · show (f : CrossedProduct A)⁻¹ * f ∈ W0
    rw [inv_mul_cancel]; exact ⟨N.one_mem, U.one_mem⟩
  · have h1 : T.act (f⁻¹ * h) z = z := hfix (f⁻¹ * h) hh.1 hh.2
    have h2 : h = f * (f⁻¹ * h) := by group
    rw [h2, map_mul]
    change T.act f (T.act (f⁻¹ * h) z) = _
    rw [h1]

def sk_H : Subgroup (CrossedProduct A) where
  carrier := {g | ∃ hg : g ∈ T.E, ∀ z, z ∈ O.1 ↔ T.act ⟨g, hg⟩ z ∈ O.1}
  one_mem' := ⟨T.E.one_mem, fun z => by
    rw [show (⟨1, T.E.one_mem⟩ : T.E) = 1 from rfl, map_one]; rfl⟩
  mul_mem' := fun {g g'} ⟨hg, h⟩ ⟨hg', h'⟩ => ⟨T.E.mul_mem hg hg', fun z => by
    rw [show (⟨g * g', T.E.mul_mem hg hg'⟩ : T.E) = ⟨g, hg⟩ * ⟨g', hg'⟩ from rfl, map_mul, h', h]; rfl⟩
  inv_mem' := fun {g} ⟨hg, h⟩ => ⟨T.E.inv_mem hg, fun z => by
    rw [show (⟨g⁻¹, T.E.inv_mem hg⟩ : T.E) = (⟨g, hg⟩ : T.E)⁻¹ from rfl, h (T.act (⟨g, hg⟩ : T.E)⁻¹ z),
      ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl⟩

theorem sk_H_closed : IsClosed (sk_H T O : Set (CrossedProduct A)) := by
  refine closure_subset_iff_isClosed.1 fun f hf => ?_
  have hfE : f ∈ T.E := (sk_E_closed T).closure_subset_iff.2 (fun g hg => hg.1) hf
  refine ⟨hfE, fun z => ?_⟩
  obtain ⟨W, hW, hfW, hact⟩ := sk_near T ⟨f, hfE⟩ z
  obtain ⟨g, hgW, hgE, hgP⟩ := mem_closure_iff.1 hf W hW hfW
  rw [← hact ⟨g, hgE⟩ hgW]; exact hgP z
end

theorem sk_sec (H : Subgroup (CrossedProduct A)) (hH : IsClosed (H : Set (CrossedProduct A))) (G3 : Subgroup (padicAbsGaloisGroup p))
    (hG3 : IsOpen (G3 : Set (padicAbsGaloisGroup p)))
    (hex : ∀ σ ∈ G3, ∃ e ∈ H, ((e.right : A.G1) : padicAbsGaloisGroup p) = σ) (huq : ∀ e ∈ H, e.right = 1 → e = 1) :
    ∃ sec : G3 →* CrossedProduct A, Continuous sec ∧ ∀ σ : G3, (((sec σ).right : A.G1) : padicAbsGaloisGroup p) = σ := by
  let gr : CrossedProduct A → padicAbsGaloisGroup p := fun g => ((g.right : A.G1) : padicAbsGaloisGroup p)
  have hgr : Continuous gr := continuous_subtype_val.comp CrossedProduct.continuous_right
  let K : Set (CrossedProduct A) := (H : Set (CrossedProduct A)) ∩ gr ⁻¹' (G3 : Set (padicAbsGaloisGroup p))
  have hKc : IsClosed K := hH.inter ((G3.isClosed_of_isOpen hG3).preimage hgr)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  let f : K → G3 := fun g => ⟨gr g.1, g.2.2⟩
  have hfc : Continuous f := (hgr.comp continuous_subtype_val).subtype_mk _
  have hinj : ∀ g g' : CrossedProduct A, g ∈ H → g' ∈ H → gr g = gr g' → g = g' := fun g g' hg hg' h =>
    inv_mul_eq_one.1 (huq _ (H.mul_mem (H.inv_mem hg) hg') (by
      rw [CrossedProduct.mul_right, CrossedProduct.inv_right, show g.right = g'.right from Subtype.ext h, inv_mul_cancel]))
  have hbij : Function.Bijective f := by
    refine ⟨fun g g' h => Subtype.ext (hinj _ _ g.2.1 g'.2.1 (congrArg (Subtype.val : G3 → padicAbsGaloisGroup p) h)),
      fun σ => ?_⟩
    obtain ⟨e, he, her⟩ := hex σ σ.2
    exact ⟨⟨e, he, by simp only [Set.mem_preimage, gr, her]; exact σ.2⟩, Subtype.ext her⟩
  let h := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij)
  have hr : ∀ σ : G3, gr ((h.symm σ : K) : CrossedProduct A) = σ := fun σ => by
    have : f (h.symm σ) = σ := (Equiv.ofBijective f hbij).apply_symm_apply σ
    exact congrArg (Subtype.val : G3 → padicAbsGaloisGroup p) this
  have hm : ∀ σ : G3, ((h.symm σ : K) : CrossedProduct A) ∈ H := fun σ => (h.symm σ).2.1
  let sec : G3 →* CrossedProduct A :=
    { toFun := fun σ => ((h.symm σ : K) : CrossedProduct A)
      map_one' := hinj _ _ (hm 1) H.one_mem (by rw [hr]; rfl)
      map_mul' := fun σ τ => hinj _ _ (hm _) (H.mul_mem (hm σ) (hm τ)) (by
        rw [hr]
        change _ = gr _ * gr _
        rw [hr, hr]; rfl) }
  exact ⟨sec, continuous_subtype_val.comp h.symm.continuous, fun σ => hr σ⟩

theorem sk_main (p : ℕ) [Fact p.Prime] (hG : GaloisTheoryStatement p) : Sec_Cut p := by
  intro X A T
  obtain ⟨O⟩ := sk_place (Qb p) T.KK
  obtain ⟨U, hU, hk⟩ := sk_keeper hG T.toPre0 O
  obtain ⟨s, h1, h2⟩ := sk_sec (sk_H T.toPre0 O) (sk_H_closed T.toPre0 O) U hU
    (fun σ hσ => let ⟨e, he, hr⟩ := hk σ hσ; ⟨e, ⟨e.2, he⟩, hr⟩)
    (fun e he hr => congrArg Subtype.val (T.cusp O ⟨e, he.1⟩ hr he.2))
  exact ⟨U, s, hU, h1, h2⟩

end

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.PlaceStabiliser
