import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.FrameProduct

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageProductLaws
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.Pat.FrameProduct ArtinAllFields.EF.BlockStep₂
open ArtinAllFields.OperatorCalculus (pi piMap)
variable {ι I σ : Type} {R : I → Type} [∀ i, CommRing (R i)] {r p : ℕ} {g : ℤ} {own polar : Set ι} {b : ℤ → ℕ}

theorem isProd_span [Finite σ] (c : σ → ∀ i, R i) :
    IsProd (fun i => Ideal.span (Set.range (c · i))) (Ideal.span (Set.range c)) :=
  ⟨Submodule.fg_span (Set.finite_range c), fun i => by rw [Ideal.map_span, ← Set.range_comp]; rfl⟩

theorem span_top {c : σ → ∀ i, R i} {i : I} (h : ¬ ∀ a, c a i ≠ 1) : Ideal.span (Set.range (c · i)) = ⊤ := by
  push Not at h
  obtain ⟨a, ha⟩ := h
  exact (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨a, ha⟩)

theorem smul_productMatrix {X Y : ∀ i, Cx (R i)} (u : ∀ i, R i) (f : ∀ i, Mat (X i) (Y i)) : u • pm f = pm fun i => u i • f i := rfl

theorem isKos {B E : ∀ i, Cx (R i)} {t : Fin r → ∀ i, R i} {φ : ∀ i, Finset (Fin r) → Mat (B i) (E i)}
    (h : ∀ i, IsKos g (t · i) (φ i)) : IsKos g t fun J => pm (φ · J) := by
  intro J i j e
  have hR (a : Fin r) : ((-1 : ∀ m, R m) ^ {b ∈ J | b < a}.card * t a) • pm (φ · (insert a J)) i j =
      productLinearMap B E i j fun m => ((-1 : R m) ^ {b ∈ J | b < a}.card * t a m) • φ m (insert a J) i j := rfl
  have hL : comm (g + J.card) (pm (φ · J)) i j = productLinearMap B E i j fun m => comm (g + J.card) (φ m J) i j := rfl
  rw [hL, Finset.sum_congr rfl fun a _ => hR a, ← map_sum]
  congr 1
  funext m
  rw [h m J i j e, Finset.sum_apply]

variable {Y : ∀ i, BoundarySequence (R i)}

theorem laws_top {A : Type} [CommRing A] {Y : BoundarySequence A} (sp : IsSplit Y.incl Y.proj) (Z : Y.E ⟶ Y.E)
    (dZ : Fin (r + 1) → (Y.E ⟶ Y.E)) (op : ι → Y.SequenceOperator) (φ : Finset (Fin r) → Mat Y.B Y.E) :
    ∃ Φ : Maps r Y, Φ.Laws p ⊤ g Z dZ op own polar b φ := by
  have nu {X X' : Cx A} (n : ℤ) (f : Mat X X') : Null (⊤ : Ideal A) n f := fun i j _ => ⟨0, 0, by simp⟩
  have ch {X X' : Cx A} (n : ℤ) (f : Mat X X') : IsChainMapMod (⊤ : Ideal A) n f := fun i j _ => by simp
  refine ⟨⟨0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩, ?_⟩
  exact
    { split := sp, augmentation_compatibility := ch _ _, Theta_isChainMap := ch _ _, m_isChainMap := ch _ _, iZero_isChainMap := ch _ _, cap_isChainMap := fun _ => ⟨ch _ _, ch _ _, ch _ _⟩
      cap_incl := fun _ => nu _ _, cap_proj := fun _ => nu _ _, Θ_incl := nu _ _, proj_m := nu _ _, i₀_Z := nu _ _
      mirror := fun _ _ => nu _ _, root := fun _ => trivial, op_aug := fun _ => nu _ _, op_capB := fun _ _ => nu _ _
      op_i₀ := fun _ _ => nu _ _, op_capX := fun _ _ _ => nu _ _, cap_comm := fun _ _ => nu _ _, kos := fun _ => ⟨1, nu _ _⟩
      ends := fun _ _ => ⟨0, fun _ => ch _ _, nu _ _⟩, pole := fun _ _ _ _ => ⟨0, fun _ => ch _ _, nu _ _⟩
      one := fun _ _ => ⟨0, 0, ch _ _, ch _ _, nu _ _⟩, two := fun _ _ => ⟨0, 0, ch _ _, ch _ _, nu _ _⟩ }

theorem core_top {A : Type} [CommRing A] {Y : BoundarySequence A} (sp : IsSplit Y.incl Y.proj) (Z : Y.E ⟶ Y.E)
    (dZ : Fin (r + 1) → (Y.E ⟶ Y.E)) (op : ι → Y.SequenceOperator) :
    ∃ Φ : Maps r Y, Φ.Core p ⊤ g Z dZ op own :=
  (laws_top (polar := ∅) (b := fun _ => 0) sp Z dZ op fun _ => 0).imp fun _ h => h.toCore

abbrev sq (Y : ∀ i, BoundarySequence (R i)) : BoundarySequence (∀ i, R i) :=
  ⟨pi fun i => (Y i).E, _, _, _, piMap fun i => (Y i).incl, piMap fun i => (Y i).proj⟩

def sqOp (f : ∀ i, (Y i).SequenceOperator) : (sq Y).SequenceOperator :=
  ⟨piMap fun i => (f i).E, piMap fun i => (f i).B, piMap fun i => (f i).W, piMap fun i => (f i).X,
    congrArg piMap (funext fun i => (f i).incl), congrArg piMap (funext fun i => (f i).proj)⟩

def maps (Φ : ∀ i, Maps r (Y i)) : Maps r (sq Y) :=
  ⟨pm fun i => (Φ i).aug, pm fun i => (Φ i).Θ, pm fun i => (Φ i).m, pm fun i => (Φ i).i₀,
    fun c => pm fun i => (Φ i).capB c, fun c => pm fun i => (Φ i).capW c, fun c => pm fun i => (Φ i).capX c, fun s i => (Φ i).c s⟩

theorem piMap_smul {X X' : ∀ i, Cx (R i)} (u : ∀ i, R i) (f : ∀ i, X i ⟶ X' i) :
    piMap (fun i => u i • f i) = u • piMap f := by
  ext k x
  exact funext fun m => rfl

variable {Φ : ∀ i, Maps r (Y i)} {𝔟 : ∀ i, Ideal (R i)} {𝔠 : Ideal (∀ i, R i)}
  {Z : ∀ i, (Y i).E ⟶ (Y i).E} {dZ : Fin (r + 1) → ∀ i, (Y i).E ⟶ (Y i).E} {op : ι → ∀ i, (Y i).SequenceOperator}
  {φ : ∀ i, Finset (Fin r) → Mat (Y i).B (Y i).E}

theorem core (e : IsProd 𝔟 𝔠) (h : ∀ i, (Φ i).Core p (𝔟 i) g (Z i) (dZ · i) (op · i) own) :
    (maps Φ).Core p 𝔠 g (piMap Z) (fun a => piMap (dZ a)) (fun ν => sqOp (op ν)) own where
  split := ArtinAllFields.Pat.FrameProduct.isSplit fun i => (h i).split
  augmentation_compatibility := isChainMapMod_product e fun i => (h i).augmentation_compatibility
  Theta_isChainMap := isChainMapMod_product e fun i => (h i).Theta_isChainMap
  m_isChainMap := isChainMapMod_product e fun i => (h i).m_isChainMap
  iZero_isChainMap := isChainMapMod_product e fun i => (h i).iZero_isChainMap
  cap_isChainMap c := ⟨isChainMapMod_product e fun i => ((h i).cap_isChainMap c).1, isChainMapMod_product e fun i => ((h i).cap_isChainMap c).2.1, isChainMapMod_product e fun i => ((h i).cap_isChainMap c).2.2⟩
  cap_incl c := null e (fun i => (h i).cap_incl c) (by simp only [maps, mat_piMap]; rfl)
  cap_proj c := null e (fun i => (h i).cap_proj c) (by simp only [maps, mat_piMap]; rfl)
  Θ_incl := null e (fun i => (h i).Θ_incl) (by simp only [maps, mat_piMap]; rfl)
  proj_m := null e (fun i => (h i).proj_m) (by simp only [maps, mat_piMap]; rfl)
  i₀_Z := null e (fun i => (h i).i₀_Z) (by simp only [maps, mat_piMap]; rfl)
  mirror η d := null e (fun i => (h i).mirror η d)
    (by simp only [maps, mat_piMap, word_piMat, ← map_zsmul, ← map_sum]; rw [Finset.sum_fn]; rfl)
  root s := (mem_iff e).2 fun i => (h i).root s
  op_aug ν := by
    have H := inter e fun i => (h i).op_aug ν
    rw [piMap_smul (fun i => (Φ i).c false)] at H
    exact H
  op_capB ν c := inter e fun i => (h i).op_capB ν c
  op_i₀ ν hν := by
    have H := inter e fun i => (h i).op_i₀ ν hν
    rw [piMap_smul (fun i => (Φ i).c true)] at H
    exact H
  op_capX ν hν c := inter e fun i => (h i).op_capX ν hν c

theorem dies_prod_of_forall_dies (e : IsProd 𝔟 𝔠) {k : ℤ} {f : ∀ i, Mat (Y i).B (Y i).E} {F : Mat (sq Y).B (sq Y).E}
    (h : ∀ i, (Φ i).VanishesOnCommonKernel (𝔟 i) g k (f i)) (hF : F = pm f) : (maps Φ).VanishesOnCommonKernel 𝔠 g k F := by
  choose N Θ h1 h2 h3 using h
  exact ⟨pm N, pm Θ, isChainMapMod_product e h1, isChainMapMod_product e h2, null e h3 (by subst hF; simp only [maps, mat_piMap]; rfl)⟩

theorem laws (e : IsProd 𝔟 𝔠) (h : ∀ i, (Φ i).Laws p (𝔟 i) g (Z i) (dZ · i) (op · i) own polar b (φ i)) :
    (maps Φ).Laws p 𝔠 g (piMap Z) (fun a => piMap (dZ a)) (fun ν => sqOp (op ν)) own polar b fun J => pm (φ · J) where
  toCore := core e fun i => (h i).toCore
  cap_comm c c' := null e (fun i => (h i).cap_comm c c') rfl
  kos J := by
    choose u hu using fun i => (h i).kos J
    exact ⟨MulEquiv.piUnits.symm u, null e hu (by simp only [maps, word_piMat]; rfl)⟩
  ends ν hν := by
    choose k h1 h2 using fun i => (h i).ends ν hν
    refine ⟨fun η => pm (k · η), fun η => isChainMapMod_product e (h1 · η), null e h2 ?_⟩
    simp only [maps, word_piMat]
    exact congrArg₂ (· - ·) (mat_piMap _)
      (piMat_sum (fun i => words r (b i)) fun η m => k m η ∘[g] (Φ m).aug ∘[deg η] word (Φ m).capB η)
  pole ν hν ν' hν' := by
    choose k h1 h2 using fun i => (h i).pole ν hν ν' hν'
    refine ⟨fun η => pm (k · η), fun η => isChainMapMod_product e (h1 · η), null e h2 ?_⟩
    simp only [maps, word_piMat]
    exact congrArg₂ (· - ·) (mat_piMap fun m => (Y m).proj ≫ (op ν m).X ≫ (op ν' m).X)
      (piMat_sum (fun i => words r (b i)) fun η m => word (Φ m).capX η ∘[-g - r] (Φ m).i₀ ∘[g + r - deg η] k m η)
  one ν hν := dies_prod_of_forall_dies e (fun i => (h i).one ν hν)
    (by
      have hs (a : Fin (r + 1)) : mat (piMap (dZ a)) ∘[g] (maps Φ).aug ∘[1] (maps Φ).capB (some a) ∘[0] mat (sqOp (op ν)).B =
          pm fun m => mat (dZ a m) ∘[g] (Φ m).aug ∘[1] (Φ m).capB (some a) ∘[0] mat (op ν m).B := by
        simp only [maps, sqOp, mat_piMap]; rfl
      refine (Finset.sum_congr rfl fun a _ => hs a).trans ((map_sum pm _ _).symm.trans (congrArg pm ?_))
      funext m
      rw [Finset.sum_apply])
  two ν hν := dies_prod_of_forall_dies e (fun i => (h i).two ν hν) (by simp only [maps, sqOp, mat_piMap]; rfl)

theorem core_exists [Finite σ] {c : σ → ∀ i, R i} (sp : ∀ i, IsSplit (Y i).incl (Y i).proj)
    (h : ∀ i, (∀ a, c a i ≠ 1) → ∃ Φ : Maps r (Y i), Φ.Core p (Ideal.span (Set.range (c · i))) g (Z i) (dZ · i) (op · i) own) :
    ∃ Φ : Maps r (sq Y), Φ.Core p (Ideal.span (Set.range c)) g (piMap Z) (fun a => piMap (dZ a)) (fun ν => sqOp (op ν)) own := by
  have H (i : I) : ∃ Φ : Maps r (Y i), Φ.Core p (Ideal.span (Set.range (c · i))) g (Z i) (dZ · i) (op · i) own := by
    by_cases hc : ∀ a, c a i ≠ 1
    · exact h i hc
    · rw [span_top hc]; exact core_top (sp i) _ _ _
  choose Φ hΦ using H
  exact ⟨maps Φ, core (isProd_span c) hΦ⟩

theorem laws_exists [Finite σ] {c : σ → ∀ i, R i} (sp : ∀ i, IsSplit (Y i).incl (Y i).proj)
    (h : ∀ i, (∀ a, c a i ≠ 1) →
      ∃ Φ : Maps r (Y i), Φ.Laws p (Ideal.span (Set.range (c · i))) g (Z i) (dZ · i) (op · i) own polar b (φ i)) :
    ∃ Φ : Maps r (sq Y), Φ.Laws p (Ideal.span (Set.range c)) g (piMap Z) (fun a => piMap (dZ a))
      (fun ν => sqOp (op ν)) own polar b fun J => pm (φ · J) := by
  have H (i : I) : ∃ Φ : Maps r (Y i),
      Φ.Laws p (Ideal.span (Set.range (c · i))) g (Z i) (dZ · i) (op · i) own polar b (φ i) := by
    by_cases hc : ∀ a, c a i ≠ 1
    · exact h i hc
    · rw [span_top hc]; exact laws_top (sp i) _ _ _ _
  choose Φ hΦ using H
  exact ⟨maps Φ, laws (isProd_span c) hΦ⟩

end ArtinAllFieldsProofs.StageProductLaws
