import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.PlaceStabiliser.CrossedProductTopology
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

namespace AbsoluteGrothendieck.SurfaceGroupCrossedProduct.PlaceStabiliser
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers Topology
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : BaseAtEveryPrime p} {A : ClosedSurfaceGroupGalois.L0.ArithAtEveryPrime X}

theorem sk_cont_into_atEveryPrime {Y : Type} [TopologicalSpace Y] {f : Y → CrossedProductAtEveryPrime A} (h1 : Continuous fun y => (f y).left)
    (h2 : Continuous fun y => (f y).right) : Continuous f :=
  continuous_induced_rng.2 (h1.prodMk h2)

instance instIsTopologicalGroupCrossedProductAtEveryPrime : IsTopologicalGroup (CrossedProductAtEveryPrime A) where
  continuous_mul := by
    refine sk_cont_into_atEveryPrime ?_ ?_
    · simp only [CrossedProductAtEveryPrime.mul_left]
      have c1 : Continuous fun q : CrossedProductAtEveryPrime A × CrossedProductAtEveryPrime A => A.ρ1 q.1.right q.2.left :=
        A.cont.comp ((CrossedProductAtEveryPrime.continuous_right.comp continuous_fst).prodMk (CrossedProductAtEveryPrime.continuous_left.comp continuous_snd))
      have c2 : Continuous fun q : CrossedProductAtEveryPrime A × CrossedProductAtEveryPrime A => A.co q.1.right q.2.right :=
        A.co_cont.comp ((CrossedProductAtEveryPrime.continuous_right.comp continuous_fst).prodMk (CrossedProductAtEveryPrime.continuous_right.comp continuous_snd))
      exact ((CrossedProductAtEveryPrime.continuous_left.comp continuous_fst).mul c1).mul c2
    · simp only [CrossedProductAtEveryPrime.mul_right]
      exact (CrossedProductAtEveryPrime.continuous_right.comp continuous_fst).mul (CrossedProductAtEveryPrime.continuous_right.comp continuous_snd)
  continuous_inv := by
    refine sk_cont_into_atEveryPrime ?_ ?_
    · simp only [CrossedProductAtEveryPrime.inv_left]
      have c0 : Continuous fun a : CrossedProductAtEveryPrime A => a.right⁻¹ := CrossedProductAtEveryPrime.continuous_right.inv
      exact (A.co_cont.comp (c0.prodMk CrossedProductAtEveryPrime.continuous_right)).inv.mul
        (A.cont.comp (c0.prodMk CrossedProductAtEveryPrime.continuous_left.inv))
    · simp only [CrossedProductAtEveryPrime.inv_right]
      exact CrossedProductAtEveryPrime.continuous_right.inv

def sk_homeo_atEveryPrime : CrossedProductAtEveryPrime A ≃ₜ X.F × A.G1 where
  toFun a := (a.left, a.right)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := CrossedProductAtEveryPrime.continuous_pair
  continuous_invFun := sk_cont_into_atEveryPrime continuous_fst continuous_snd

instance sk_compact_atEveryPrime : CompactSpace (CrossedProductAtEveryPrime A) := by
  haveI : CompactSpace A.G1 := isCompact_iff_compactSpace.1 (A.G1.isClosed_of_isOpen A.G1_open).isCompact
  exact sk_homeo_atEveryPrime.symm.compactSpace

theorem sk_mul_inv_of_right_atEveryPrime {e e' : CrossedProductAtEveryPrime A} (h : e'.right = e.right) :
    e * e'⁻¹ = CrossedProductAtEveryPrime.inl (e.left * e'.left⁻¹) := by
  conv_lhs => rw [← CrossedProductAtEveryPrime.inl_left_mul_inr_right e, ← CrossedProductAtEveryPrime.inl_left_mul_inr_right e', h]
  rw [mul_inv_rev, ← mul_assoc, mul_assoc (CrossedProductAtEveryPrime.inl e.left), mul_inv_cancel, mul_one, ← map_inv, ← map_mul]
variable (T : Pre0AtEveryPrime A)

theorem sk_inl_closure_atEveryPrime {l : X.F} (hl : CrossedProductAtEveryPrime.inl l ∈ closure (T.E : Set (CrossedProductAtEveryPrime A))) : l ∈ T.D := by
  have hD : IsClosed ((T.D : Subgroup X.F) : Set X.F) := T.D_closed
  rw [← SetLike.mem_coe, ← hD.closure_eq]
  refine mem_closure_iff.2 fun W hW hlW => ?_
  have h1 : IsOpen ((fun v => l * v) ⁻¹' W) := hW.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h1 (by simpa using hlW)
  obtain ⟨U, hU, himg⟩ := T.img N.toSubgroup N.isOpen
  let B : Set (CrossedProductAtEveryPrime A) := (fun g : CrossedProductAtEveryPrime A => l⁻¹ * g.left) ⁻¹' (N : Set X.F) ∩
    (fun g : CrossedProductAtEveryPrime A => ((g.right : A.G1) : padicAbsGaloisGroup p)) ⁻¹' (U : Set (padicAbsGaloisGroup p))
  have hB : IsOpen B := (N.isOpen.preimage (continuous_const.mul CrossedProductAtEveryPrime.continuous_left)).inter
    (hU.preimage (continuous_subtype_val.comp CrossedProductAtEveryPrime.continuous_right))
  have hlB : CrossedProductAtEveryPrime.inl l ∈ B := ⟨by simp, by simpa using U.one_mem⟩
  obtain ⟨e, heB, heE⟩ := mem_closure_iff.1 hl B hB hlB
  obtain ⟨e', he'N, he'r⟩ := himg _ heB.2
  have hr : (e' : CrossedProductAtEveryPrime A).right = e.right := Subtype.ext he'r
  have hmem : CrossedProductAtEveryPrime.inl (e.left * (e' : CrossedProductAtEveryPrime A).left⁻¹) ∈ T.E := by
    rw [← sk_mul_inv_of_right_atEveryPrime hr]; exact T.E.mul_mem heE (T.E.inv_mem e'.2)
  refine ⟨e.left * (e' : CrossedProductAtEveryPrime A).left⁻¹, ?_, hmem⟩
  have h2 : l⁻¹ * (e.left * (e' : CrossedProductAtEveryPrime A).left⁻¹) ∈ N.toSubgroup := by
    rw [← mul_assoc]; exact N.toSubgroup.mul_mem heB.1 (N.toSubgroup.inv_mem he'N)
  have h3 := hN h2
  simpa using h3

theorem sk_E_closed_atEveryPrime : IsClosed (T.E : Set (CrossedProductAtEveryPrime A)) := by
  refine closure_subset_iff_isClosed.1 fun f hf => ?_
  obtain ⟨U, hU, himg⟩ := T.img ⊤ isOpen_univ
  let R : Subgroup A.G1 := T.E.map CrossedProductAtEveryPrime.rightHom
  have hle : U.comap A.G1.subtype ≤ R := fun σ hσ => by
    obtain ⟨e, -, he⟩ := himg _ hσ
    exact ⟨e, e.2, Subtype.ext he⟩
  have hRo : IsOpen (R : Set A.G1) := Subgroup.isOpen_mono hle (hU.preimage continuous_subtype_val)
  have hRc : IsClosed (R : Set A.G1) := R.isClosed_of_isOpen hRo
  have hsub : (T.E : Set (CrossedProductAtEveryPrime A)) ⊆ CrossedProductAtEveryPrime.right ⁻¹' (R : Set A.G1) := fun e he => ⟨e, he, rfl⟩
  have h1 := CrossedProductAtEveryPrime.continuous_right.closure_preimage_subset (R : Set A.G1) (closure_mono hsub hf)
  rw [hRc.closure_eq] at h1
  obtain ⟨e0, he0, he0r⟩ := h1
  have hsub2 : (T.E : Set (CrossedProductAtEveryPrime A)) ⊆ (fun g => g * e0⁻¹) ⁻¹' (T.E : Set (CrossedProductAtEveryPrime A)) := fun g hg =>
    T.E.mul_mem hg (T.E.inv_mem he0)
  have h2 := (continuous_mul_right e0⁻¹).closure_preimage_subset _ (closure_mono hsub2 hf)
  have h3 : f * e0⁻¹ = CrossedProductAtEveryPrime.inl (f * e0⁻¹).left := CrossedProductAtEveryPrime.eq_inl _ (by simp [← he0r])
  have h2' : f * e0⁻¹ ∈ closure (T.E : Set (CrossedProductAtEveryPrime A)) := h2
  rw [h3] at h2'
  have h4 := sk_inl_closure_atEveryPrime T h2'
  have h5 : f = CrossedProductAtEveryPrime.inl (f * e0⁻¹).left * e0 := by rw [← h3]; group
  rw [SetLike.mem_coe, h5]
  exact T.E.mul_mem h4 he0

end

end AbsoluteGrothendieck.SurfaceGroupCrossedProduct.PlaceStabiliser
