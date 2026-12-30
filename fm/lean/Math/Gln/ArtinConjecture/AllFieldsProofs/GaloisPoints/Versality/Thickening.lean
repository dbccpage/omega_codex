import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.Versality.Basic

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YVersal1
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k]
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {M : MatRep F.G κ k} {ξ : F.G → k}

theorem thick_apply (h : ∀ g g', ξ (g * g') = ξ g + ξ g') (g : F.G) :
    thick M ξ g = fromBlocks (M g) (ξ g • M g) 0 (M g) := by
  rw [thick, dif_pos h]; rfl

theorem thick_elim (h : ∀ g g', ξ (g * g') = ξ g + ξ g') (g : F.G) (u v : κ → k) :
    thick M ξ g *ᵥ Sum.elim u v = Sum.elim (M g *ᵥ u + ξ g • (M g *ᵥ v)) (M g *ᵥ v) := by
  rw [thick_apply h, fromBlocks_mulVec]
  simp [smul_mulVec]

theorem thick_inl (h : ∀ g g', ξ (g * g') = ξ g + ξ g') (g : F.G) (x : κ ⊕ κ → k) :
    (thick M ξ g *ᵥ x) ∘ Sum.inl = M g *ᵥ (x ∘ Sum.inl) + ξ g • (M g *ᵥ (x ∘ Sum.inr)) := by
  conv_lhs => rw [← Sum.elim_comp_inl_inr x, thick_elim h]
  rw [Sum.elim_comp_inl]

theorem thick_inr (h : ∀ g g', ξ (g * g') = ξ g + ξ g') (g : F.G) (x : κ ⊕ κ → k) :
    (thick M ξ g *ᵥ x) ∘ Sum.inr = M g *ᵥ (x ∘ Sum.inr) := by
  conv_lhs => rw [← Sum.elim_comp_inl_inr x, thick_elim h]
  rw [Sum.elim_comp_inr]

theorem thick_isRep (hM : M.IsRep A S.set) (hξ : ξ ∈ S.homs k) : (thick M ξ).IsRep A S.set := by
  refine ⟨hM.p_mem, fun i j => ?_, fun g hg => by
    rw [thick_apply hξ.1, hM.unr g hg, homs_inertia hξ hg, zero_smul, fromBlocks_one]⟩
  simp only [thick_apply hξ.1]
  rcases i with i | i <;> rcases j with j | j <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  · exact hM.cont i j
  · exact (homs_cont hξ).mul (hM.cont i j)
  · exact .const 0
  · exact hM.cont i j

theorem thick_fix (h : ∀ g g', ξ (g * g') = ξ g + ξ g') {H : Set F.G} (hf : ∀ y, (∀ g ∈ H, M g *ᵥ y = y) → y = 0)
    (x : κ ⊕ κ → k) (hx : ∀ g ∈ H, thick M ξ g *ᵥ x = x) : x = 0 := by
  have hv : x ∘ Sum.inr = 0 := hf _ fun g hg => by rw [← thick_inr h, hx g hg]
  have hu : x ∘ Sum.inl = 0 := hf _ fun g hg => by
    simpa [hv] using ((thick_inl (M := M) h g x).symm.trans (congrArg (· ∘ Sum.inl) (hx g hg)))
  rw [← Sum.elim_comp_inl_inr x, hu, hv]
  ext (i | i) <;> rfl

theorem thick_gone (h : ∀ g g', ξ (g * g') = ξ g + ξ g') (hg : Gone M S) : Gone (thick M ξ) S := fun z hz =>
  inv_eq_bot_iff.2 fun x hx => thick_fix h (H := {g | g • z = z}) (inv_eq_bot_iff.1 (hg z hz)) x hx

theorem thick_reg (h : ∀ g g', ξ (g * g') = ξ g + ξ g') (hr : Reg M S T) : Reg (thick M ξ) S T := fun v hv =>
  det_ne_iff.2 fun x hx => thick_fix h (H := {frob v}) (fun y hy => det_ne_iff.1 (hr v hv) y (hy _ rfl)) x
    (fun g hg => hg ▸ hx)

def topMap : (κ → k) →ₗ[k] κ ⊕ κ → k where
  toFun u := Sum.elim u 0
  map_add' u v := by ext (i | i) <;> simp
  map_smul' c u := by ext (i | i) <;> simp

def botMap : (κ ⊕ κ → k) →ₗ[k] κ → k := LinearMap.funLeft k k Sum.inr

theorem topMap_comm (h : ∀ g g', ξ (g * g') = ξ g + ξ g') (g : F.G) (u : κ → k) :
    topMap (M g *ᵥ u) = thick M ξ g *ᵥ topMap u := by
  simp [topMap, thick_elim h]

theorem botMap_comm (h : ∀ g g', ξ (g * g') = ξ g + ξ g') (g : F.G) (x : κ ⊕ κ → k) :
    botMap (thick M ξ g *ᵥ x) = M g *ᵥ botMap x := thick_inr h g x

def down (h : ∀ g g', ξ (g * g') = ξ g + ξ g') : Arr A (thick M ξ) S →ₗ[k] Arr A M S where
  toFun f := ⟨fun g => botMap (f.1 g), push botMap (botMap_comm h) f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_thick (hξ : ξ ∈ S.homs k) (hM : M.IsRep A S.set) (h : Gone M S) :
    finrank k (Arr A (thick M ξ) S) = finrank k (LinearMap.range (down (A := A) (M := M) (S := S) hξ.1)) + finrank k (Arr A M S) := by
  have := finiteDimensional_selmerCocycles₂ (thick_isRep hM hξ) (S.set \ E.P)
  set f := down (A := A) (M := M) (S := S) hξ.1
  rw [← f.finrank_range_add_finrank_ker]
  congr 1
  have := finiteDimensional_selmerCocycles₂ hM (S.set \ E.P)
  let up : Arr A M S →ₗ[k] LinearMap.ker f :=
    { toFun u := ⟨⟨fun g => topMap (u.1 g), push topMap (topMap_comm hξ.1) u.2⟩, rfl⟩
      map_add' a b := Subtype.ext (Subtype.ext (funext fun g => map_add topMap _ _))
      map_smul' c a := Subtype.ext (Subtype.ext (funext fun g => map_smul topMap c _)) }
  refine (LinearEquiv.ofBijective up ⟨fun a b e => Subtype.ext (funext fun g => funext fun i =>
    congrFun (congrFun (congrArg (fun t => t.1.1) e) g) (Sum.inl i)), fun t => ?_⟩).finrank_eq.symm
  obtain ⟨⟨t, ht⟩, hk⟩ := t
  have hb : ∀ g, t g ∘ Sum.inr = 0 := fun g => congrFun (congrArg Subtype.val hk) g
  have hm : (fun g => t g ∘ Sum.inl) ∈ Arr A M S := by
    refine ⟨⟨fun g g' => ?_, IsCont.map ht.1.cont (LinearMap.funLeft A k Sum.inl), fun g hg => by simp [ht.1.unr g hg]⟩, fun z hz => ?_⟩
    · show t (g * g') ∘ Sum.inl = _
      rw [ht.1.mul g g']
      show t g ∘ Sum.inl + (thick M ξ g *ᵥ t g') ∘ Sum.inl = _
      rw [thick_inl hξ.1, hb, mulVec_zero, smul_zero, add_zero]
      rfl
    · obtain ⟨x, hx⟩ := ht.2 z hz
      have hv : x ∘ Sum.inr = 0 := inv_eq_bot_iff.1 (h z hz.1) _ fun g hg => by
        have := (hb g).symm.trans (congrArg (· ∘ Sum.inr) (hx g hg))
        exact sub_eq_zero.1 ((congrArg (· - x ∘ Sum.inr) (thick_inr hξ.1 g x).symm).trans this.symm)
      refine ⟨x ∘ Sum.inl, fun g hg => ?_⟩
      show t g ∘ Sum.inl = _
      rw [hx g hg]
      show (thick M ξ g *ᵥ x) ∘ Sum.inl - x ∘ Sum.inl = _
      rw [thick_inl hξ.1, hv, mulVec_zero, smul_zero, add_zero]
      rfl
  refine ⟨⟨_, hm⟩, Subtype.ext (Subtype.ext (funext fun g => ?_))⟩
  show Sum.elim (t g ∘ Sum.inl) 0 = t g
  rw [← hb g, Sum.elim_comp_inl_inr]

theorem exists_lift (hξ : ξ ∈ S.homs k) (hM : M.IsRep A S.set) (h : Gone M S)
    (hr : selmerCorank A S (thick M ξ) = 2 * selmerCorank A S M) {b : F.G → κ → k} (hb : b ∈ Arr A M S) :
    ∃ b' : F.G → κ → k, (fun g => Sum.elim (b' g) (b g)) ∈ Arr A (thick M ξ) S := by
  have := finiteDimensional_selmerCocycles₂ hM (S.set \ E.P)
  have e1 := finrank_levelArrows hM h
  have e2 := finrank_levelArrows (thick_isRep hM hξ) (thick_gone hξ.1 h)
  have e3 := finrank_thick hξ hM h
  rw [Fintype.card_sum] at e2
  have e : LinearMap.range (down (A := A) (M := M) (S := S) hξ.1) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨f, hf⟩ := (e.symm ▸ Submodule.mem_top : (⟨b, hb⟩ : Arr A M S) ∈ LinearMap.range (down (A := A) (M := M) (S := S) hξ.1))
  refine ⟨fun g => f.1 g ∘ Sum.inl, ?_⟩
  convert f.2 using 1
  funext g
  conv_rhs => rw [← Sum.elim_comp_inl_inr (f.1 g)]
  exact congrArg _ (congrFun (congrArg Subtype.val hf) g).symm

theorem cobd_mem_range (hξ : ξ ∈ S.homs k) (hM : M.IsRep A S.set) (x : κ → k) :
    ∃ f, (down (A := A) (M := M) (S := S) hξ.1 f : F.G → κ → k) = cobd M.lin x := by
  refine ⟨⟨_, (thick_isRep hM hξ).range_cobd_le _ ⟨Sum.elim (0 : κ → k) x, rfl⟩⟩, funext fun g => ?_⟩
  show (thick M ξ g *ᵥ Sum.elim (0 : κ → k) x - Sum.elim (0 : κ → k) x) ∘ Sum.inr = _
  rw [thick_elim hξ.1]
  rfl

end ArtinAllFieldsProofs.YVersal1
