import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointStatement

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem continuous_of_left_right {Y : Type} [TopologicalSpace Y] {f : Y → CrossedProductGroup A} (h1 : Continuous fun y => (f y).left)
    (h2 : Continuous fun y => (f y).right) : Continuous f :=
  continuous_induced_rng.2 (h1.prodMk h2)

instance crossedProduct_isTopologicalGroup : IsTopologicalGroup (CrossedProductGroup A) where
  continuous_mul := by
    refine continuous_of_left_right ?_ ?_
    · simp only [CrossedProductGroup.mul_left]
      have c1 : Continuous fun q : CrossedProductGroup A × CrossedProductGroup A => A.ρ1 q.1.right q.2.left :=
        A.cont.comp ((CrossedProductGroup.continuous_right.comp continuous_fst).prodMk (CrossedProductGroup.continuous_left.comp continuous_snd))
      have c2 : Continuous fun q : CrossedProductGroup A × CrossedProductGroup A => A.co q.1.right q.2.right :=
        A.co_cont.comp ((CrossedProductGroup.continuous_right.comp continuous_fst).prodMk (CrossedProductGroup.continuous_right.comp continuous_snd))
      exact ((CrossedProductGroup.continuous_left.comp continuous_fst).mul c1).mul c2
    · simp only [CrossedProductGroup.mul_right]
      exact (CrossedProductGroup.continuous_right.comp continuous_fst).mul (CrossedProductGroup.continuous_right.comp continuous_snd)
  continuous_inv := by
    refine continuous_of_left_right ?_ ?_
    · simp only [CrossedProductGroup.inv_left]
      have c0 : Continuous fun a : CrossedProductGroup A => a.right⁻¹ := CrossedProductGroup.continuous_right.inv
      exact (A.co_cont.comp (c0.prodMk CrossedProductGroup.continuous_right)).inv.mul
        (A.cont.comp (c0.prodMk CrossedProductGroup.continuous_left.inv))
    · simp only [CrossedProductGroup.inv_right]
      exact CrossedProductGroup.continuous_right.inv

def crossedProductHomeomorphProd : CrossedProductGroup A ≃ₜ X.F × A.G1 where
  toFun a := (a.left, a.right)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := CrossedProductGroup.continuous_pair
  continuous_invFun := continuous_of_left_right continuous_fst continuous_snd

instance crossedProduct_compactSpace : CompactSpace (CrossedProductGroup A) := by
  haveI : CompactSpace A.G1 := isCompact_iff_compactSpace.1 (A.G1.isClosed_of_isOpen A.G1_open).isCompact
  exact crossedProductHomeomorphProd.symm.compactSpace

instance crossedProduct_t2Space : T2Space (CrossedProductGroup A) := crossedProductHomeomorphProd.isEmbedding.t2Space

theorem mul_inv_eq_inl_of_right_eq {e e' : CrossedProductGroup A} (h : e'.right = e.right) :
    e * e'⁻¹ = CrossedProductGroup.inl (e.left * e'.left⁻¹) := by
  conv_lhs => rw [← CrossedProductGroup.inl_left_mul_inr_right e, ← CrossedProductGroup.inl_left_mul_inr_right e', h]
  rw [mul_inv_rev, ← mul_assoc, mul_assoc (CrossedProductGroup.inl e.left), mul_inv_cancel, mul_one, ← map_inv, ← map_mul]

variable (T : Pre0 A)

theorem mem_D_of_inl_mem_closure {l : X.F} (hl : CrossedProductGroup.inl l ∈ closure (T.E : Set (CrossedProductGroup A))) : l ∈ T.D := by
  have hD : IsClosed ((T.D : Subgroup X.F) : Set X.F) := T.D_closed
  rw [← SetLike.mem_coe, ← hD.closure_eq]
  refine mem_closure_iff.2 fun W hW hlW => ?_
  have h1 : IsOpen ((fun v => l * v) ⁻¹' W) := hW.preimage (continuous_const.mul continuous_id)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h1 (by simpa using hlW)
  obtain ⟨U, hU, himg⟩ := T.img N.toSubgroup N.isOpen
  let B : Set (CrossedProductGroup A) := (fun g : CrossedProductGroup A => l⁻¹ * g.left) ⁻¹' (N : Set X.F) ∩
    (fun g : CrossedProductGroup A => ((g.right : A.G1) : padicAbsGaloisGroup p)) ⁻¹' (U : Set (padicAbsGaloisGroup p))
  have hB : IsOpen B := (N.isOpen.preimage (continuous_const.mul CrossedProductGroup.continuous_left)).inter
    (hU.preimage (continuous_subtype_val.comp CrossedProductGroup.continuous_right))
  have hlB : CrossedProductGroup.inl l ∈ B := ⟨by simp, by simpa using U.one_mem⟩
  obtain ⟨e, heB, heE⟩ := mem_closure_iff.1 hl B hB hlB
  obtain ⟨e', he'N, he'r⟩ := himg _ heB.2
  have hr : (e' : CrossedProductGroup A).right = e.right := Subtype.ext he'r
  have hmem : CrossedProductGroup.inl (e.left * (e' : CrossedProductGroup A).left⁻¹) ∈ T.E := by
    rw [← mul_inv_eq_inl_of_right_eq hr]; exact T.E.mul_mem heE (T.E.inv_mem e'.2)
  refine ⟨e.left * (e' : CrossedProductGroup A).left⁻¹, ?_, hmem⟩
  have h2 : l⁻¹ * (e.left * (e' : CrossedProductGroup A).left⁻¹) ∈ N.toSubgroup := by
    rw [← mul_assoc]; exact N.toSubgroup.mul_mem heB.1 (N.toSubgroup.inv_mem he'N)
  have h3 := hN h2
  simpa using h3

theorem isClosed_tower_E : IsClosed (T.E : Set (CrossedProductGroup A)) := by
  refine closure_subset_iff_isClosed.1 fun f hf => ?_
  obtain ⟨U, hU, himg⟩ := T.img ⊤ isOpen_univ
  let R : Subgroup A.G1 := T.E.map CrossedProductGroup.rightHom
  have hle : U.comap A.G1.subtype ≤ R := fun σ hσ => by
    obtain ⟨e, -, he⟩ := himg _ hσ
    exact ⟨e, e.2, Subtype.ext he⟩
  have hRo : IsOpen (R : Set A.G1) := Subgroup.isOpen_mono hle (hU.preimage continuous_subtype_val)
  have hRc : IsClosed (R : Set A.G1) := R.isClosed_of_isOpen hRo
  have hsub : (T.E : Set (CrossedProductGroup A)) ⊆ CrossedProductGroup.right ⁻¹' (R : Set A.G1) := fun e he => ⟨e, he, rfl⟩
  have h1 := CrossedProductGroup.continuous_right.closure_preimage_subset (R : Set A.G1) (closure_mono hsub hf)
  rw [hRc.closure_eq] at h1
  obtain ⟨e0, he0, he0r⟩ := h1
  have hsub2 : (T.E : Set (CrossedProductGroup A)) ⊆ (fun g => g * e0⁻¹) ⁻¹' (T.E : Set (CrossedProductGroup A)) := fun g hg =>
    T.E.mul_mem hg (T.E.inv_mem he0)
  have h2 := (continuous_mul_right e0⁻¹).closure_preimage_subset _ (closure_mono hsub2 hf)
  have h3 : f * e0⁻¹ = CrossedProductGroup.inl (f * e0⁻¹).left := CrossedProductGroup.eq_inl _ (by simp [← he0r])
  have h2' : f * e0⁻¹ ∈ closure (T.E : Set (CrossedProductGroup A)) := h2
  rw [h3] at h2'
  have h4 := mem_D_of_inl_mem_closure T h2'
  have h5 : f = CrossedProductGroup.inl (f * e0⁻¹).left * e0 := by rw [← h3]; group
  rw [SetLike.mem_coe, h5]
  exact T.E.mul_mem h4 he0

end
end AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
