import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Flanders.CompleteSpaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RegularityBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Matrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GaugedSpaces

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Finset

attribute [local instance] Abelian.hasFiniteBiproducts

variable {α β : Type} [Fintype α] [Fintype β] {x η : ℝ}

section
variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {T U V W : C} (f : α → β → (U ⟶ V))

def blockMatrixRank : ℝ := rank (biproduct.matrix f)

theorem blockMatrixRank_comp (g : V ⟶ W) : blockMatrixRank (f · · ≫ g) = rank (biproduct.matrix f ≫ biproduct.map fun _ => g) := congrArg rank (by ext; simp)

theorem comp_blockMatrixRank (g : T ⟶ U) : blockMatrixRank (g ≫ f · ·) = rank (biproduct.map (fun _ => g) ≫ biproduct.matrix f) := congrArg rank (by ext; simp)

theorem blockMatrixRank_comp_le (g : V ⟶ W) : blockMatrixRank (f · · ≫ g) ≤ blockMatrixRank f := (blockMatrixRank_comp ..).trans_le (rank_comp_le_left ..)

theorem comp_blockMatrixRank_le (g : T ⟶ U) : blockMatrixRank (g ≫ f · ·) ≤ blockMatrixRank f := (comp_blockMatrixRank ..).trans_le (rank_comp_le_right ..)

theorem rank_copies (g : U ⟶ V) : rank (biproduct.map fun _ : α => g) = Fintype.card α * rank g := by simp [rank_biproduct_map]

theorem blockMatrixRank_le_comp (g : V ⟶ W) : blockMatrixRank f ≤ blockMatrixRank (f · · ≫ g) + Fintype.card β * (len V - rank g) := by
  have := rank_frobenius (biproduct.matrix f) (biproduct.map fun _ => 𝟙 V) (biproduct.map fun _ => g)
  rw [show biproduct.map (fun _ : β => 𝟙 V) ≫ _ = biproduct.map fun _ => g by ext; simp, ← blockMatrixRank_comp, ← blockMatrixRank_comp, rank_copies, rank_copies] at this
  simp only [Category.comp_id, rank_id] at this; linarith

variable {f}

theorem blockMatrixRank_le_of_fix {i : T ⟶ U} {e : U ⟶ U} (a : i ≫ e = i) (b : ∀ i j, e ≫ f i j = f i j) : blockMatrixRank f ≤ blockMatrixRank (i ≫ f · ·) + Fintype.card α * (rank e - rank i) := by
  have := rank_frobenius (biproduct.map fun _ => i) (biproduct.map fun _ => e) (biproduct.matrix f)
  rw [← Category.assoc, show biproduct.map (fun _ : α => i) ≫ _ = biproduct.map fun _ => i by ext; simp [a], ← comp_blockMatrixRank, ← comp_blockMatrixRank, rank_copies, rank_copies] at this
  simp only [b] at this; linarith

theorem rank_sum_le_card {g : α → (U ⟶ V)} (l : ∀ i, rank (g i) ≤ x) : rank (∑ i, g i) ≤ Fintype.card α * x := by grw [rank_sum_le, sum_le_sum fun i _ => l i]; simp

theorem blockMatrixRank_le_add {g : α → β → (U ⟶ V)} (l : ∀ i j, rank (g i j - f i j) ≤ x) : blockMatrixRank f ≤ blockMatrixRank g + Fintype.card α * (Fintype.card β * x) := by
  classical
  have : biproduct.matrix f = biproduct.matrix g - ∑ i, ∑ j, biproduct.π _ i ≫ (g i j - f i j) ≫ biproduct.ι (fun _ => V) j := by
    ext; simp [Preadditive.sum_comp, Preadditive.comp_sum, biproduct.ι_π_assoc, biproduct.ι_π, ite_comp, comp_ite]
  grw [blockMatrixRank, this, rank_sub_le]
  exact add_le_add le_rfl (rank_sum_le_card fun i => rank_sum_le_card fun j => by grw [rank_comp_le_right, rank_comp_le_left, l])

theorem blockMatrixRank_unit (g : U ⟶ V) : blockMatrixRank (fun _ _ : Unit => g) = rank g := by
  rw [blockMatrixRank, show biproduct.matrix (fun _ _ : Unit => g) = (biproductUniqueIso _).hom ≫ g ≫ (biproductUniqueIso fun _ => V).inv by ext; simp, rank_epi_comp, rank_comp_mono]

end

section
open GaussianFoundations.Laurent QuaternionForms
variable {K U V W : Type} [OpField K] [AddCommGroup U] [Module Kᵐᵒᵖ U] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W]

abbrev sp (u : elen (ModuleCat.of Kᵐᵒᵖ U) ≠ ⊤) : Spaces Kᵐᵒᵖ := ⟨(toQuot _).obj (.of _ U), serreQuotientLength_obj.trans_ne u⟩

variable (u : elen (ModuleCat.of Kᵐᵒᵖ U) ≠ ⊤) (v : elen (ModuleCat.of Kᵐᵒᵖ V) ≠ ⊤) (w : elen (ModuleCat.of Kᵐᵒᵖ W) ≠ ⊤)

def spMap : (U →ₗ[Kᵐᵒᵖ] V) →+ (sp u ⟶ sp v) := .mk' (fun f => ObjectProperty.homMk ((toQuot _).map (ModuleCat.ofHom f))) fun _ _ => ObjectProperty.hom_ext _ (toQuot _).map_add

theorem spMap_comp (f g) : spMap u v f ≫ spMap v w g = spMap u w (g ∘ₗ f) := ObjectProperty.hom_ext _ ((toQuot _).map_comp ..).symm

theorem rank_spMap (f) : RamanujanBound.rank (spMap u v f) = (Rk f.range ⊥).toReal := Language.Thick.rank_eq_erank _ _ (.refl _) |>.trans (congrArg _ (Robustness.Sub.erank_eq _))

variable (K α) in
theorem free_ne_top : elen (ModuleCat.of Kᵐᵒᵖ (α → K)) ≠ ⊤ := Rk.ne_top (⊤ : Submodule Kᵐᵒᵖ (α → K)) ⊥

variable {γ δ : Type} [Fintype γ] [Fintype δ]

def mx : Matrix β α K →+ (sp (free_ne_top α K) ⟶ sp (free_ne_top β K)) := (spMap _ _).comp (.mk' Mx.lin fun _ _ => LinearMap.ext fun _ => Matrix.add_mulVec ..)

theorem matrixHom_comp (A : Matrix β α K) (B : Matrix γ β K) : mx A ≫ mx B = mx (B * A) := (spMap_comp ..).trans (congrArg _ (LinearMap.ext fun _ => Matrix.mulVec_mulVec ..))

theorem rank_matrixHom (A : Matrix β α K) : RamanujanBound.rank (mx A) = Mx.rk A := rank_spMap ..

theorem blockMatrixRank_eq_rk (A : α → β → Matrix δ γ K) : blockMatrixRank (mx <| A · ·) = Mx.rk (.of fun (j : β × δ) (i : α × γ) => A i.1 j.1 j.2 i.2) := by
  classical
  let p {α γ : Type} (i : α) : Matrix γ (α × γ) K := .of fun k x => if x = (i, k) then 1 else 0
  have inv (α γ : Type) [Fintype α] [Fintype γ] : biproduct.desc (fun i : α => mx (p (γ := γ) i).transpose) ≫ biproduct.lift (mx <| p ·) = 𝟙 _ := by
    refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
    simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, matrixHom_comp, Category.id_comp]
    obtain rfl | n := eq_or_ne i j
    · rw [biproduct.ι_π_self, show p (γ := γ) i * (p (γ := γ) i).transpose = 1 by ext; simp [p, Matrix.mul_apply, Matrix.one_apply, eq_comm]]
      exact ObjectProperty.hom_ext _ ((congrArg _ (ModuleCat.hom_ext (LinearMap.ext Matrix.one_mulVec))).trans ((toQuot _).map_id _))
    · rw [biproduct.ι_π_ne _ n, show p (γ := γ) j * (p (γ := γ) i).transpose = 0 by ext; simp [p, Matrix.mul_apply, n], map_zero]
  have := epi_of_epi_fac (inv α γ); have := mono_of_mono_fac (inv β δ)
  rw [blockMatrixRank, ← rank_comp_mono _ (biproduct.desc fun j : β => mx (p (γ := δ) j).transpose), ← rank_epi_comp (biproduct.lift fun i : α => mx (p (γ := γ) i)), ← rank_matrixHom]
  simp only [biproduct.matrix_desc, biproduct.lift_desc, matrixHom_comp, ← map_sum]
  congr 2; ext ⟨_, _⟩ ⟨_, _⟩; simp [p, Matrix.sum_apply, Matrix.mul_apply, ite_and]

end

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R]
  [Algebra ℚ R] {Γ : GrMod 𝒜 (Spaces R)} {W : G → Spaces R}

theorem exists_quotient (φ : ∀ a, Γ.obj a ⟶ W a) {𝒞 : Finset G} {D : Finset (Axes.Form 𝒜)} {n : ℕ} (few : #𝒞 ≤ n ∧ #D ≤ n) (pos : 0 < η)
    (stable : ∀ a ∈ 𝒞, ∀ b ∈ 𝒞, ∀ s, rank (kernel.ι (φ a) ≫ Γ.act a b s ≫ φ b) ≤ η) (kill : ∀ y ∈ D, ∀ b ∈ 𝒞, rank (Γ.act (b + -y.g) b y.x ≫ φ b) ≤ η) :
    ∃ (N : _) (p : Γ ⟶ N), Epi p ∧ (∀ y ∈ D, ∀ a, p.app a ≫ N.act a (a + y.g) y.x = 0) ∧ ∀ b ∈ 𝒞, len (N.obj b) ≤ rank (φ b) + (n + 1) * η ∧
      ∀ {α β : Type} [Fintype α] [Fintype β] {U} (f : α → β → (U ⟶ Γ.obj b)), blockMatrixRank (f · · ≫ φ b) ≤ blockMatrixRank (f · · ≫ p.app b) + Fintype.card β * (2 * n * ((n + 1) * η)) := by
  choose c large zero using fun a : 𝒞 => Wild.exists_corner (G := 𝒞 → B) (η := n * η)
    (.mk' (fun s => biproduct.lift fun b : 𝒞 => kernel.ι (φ a) ≫ Γ.act a b (s b) ≫ φ b) fun _ _ => biproduct.hom_ext _ _ (by simp))
    (fun s => by
      rw [AddMonoidHom.mk'_apply, biproduct.lift_eq]
      grw [rank_sum_le_card fun b => (rank_comp_le_left ..).trans (stable a a.2 _ b.2 _), Fintype.card_coe, few.1]) pos
  choose Z i u fac short using fun a : 𝒞 => Lift.exists_generated Γ ((c a).k ≫ kernel.ι (φ a))
  let m (y : D) : Γ.twist (-y.1.g) ⟶ Γ := GrMod.homMk (fun a => Γ.act _ a y.1.x) fun a b s m => by
    change Γ.act _ _ s ≫ _ = _
    exact (Γ.act_mul _ _ m (by abel)).symm.trans ((y.1.central s).eq ▸ Γ.act_mul _ _ y.1.mem (by abel))
  let all := biprod.desc (biproduct.desc i) (biproduct.desc m)
  have l a b : (i a).app b ≫ (cokernel.π all).app b = 0 := congrArg (·.app b) (show i a ≫ cokernel.π all = 0 by
    simpa [all, -cokernel.condition] using (biproduct.ι Z a ≫ biprod.inl) ≫= cokernel.condition all)
  have r y b : (m y).app b ≫ (cokernel.π all).app b = 0 := congrArg (·.app b) (show m y ≫ cokernel.π all = 0 by
    simpa [all, -cokernel.condition] using (biproduct.ι _ y ≫ biprod.inr) ≫= cokernel.condition all)
  refine ⟨_, cokernel.π all, inferInstance, fun y k a => ?_, fun b mem => ⟨?_, fun {α β} _ _ U f => ?_⟩⟩
  · have : Γ.act (a + y.g + -y.g) _ y.x ≫ _ = 0 := r ⟨y, k⟩ (a + y.g)
    rwa [add_neg_cancel_right, (cokernel.π all).comm] at this
  · have := rank_add_rank_le (f := (c ⟨b, mem⟩).k ≫ kernel.ι (φ b)) (g := (cokernel.π all).app b) (by rw [← fac ⟨b, mem⟩, Category.assoc, l, comp_zero])
    rw [rank_of_mono, rank_of_epi] at this
    linarith [(large ⟨b, mem⟩).1, len_kernel (φ b)]
  let e : ∀ j : 𝒞 ⊕ D, Σ T, T ⟶ W b := Sum.elim (fun a => ⟨_, kernel.ι (c a).q ≫ biproduct.π (fun b : 𝒞 => W b) ⟨b, mem⟩⟩) fun y => ⟨_, Γ.act (b + -y.1.g) b y.1.x ≫ φ b⟩
  let π := cokernel.π (biproduct.desc (e · |>.2))
  have z j : (e j).2 ≫ π = 0 := by simpa [π, -cokernel.condition] using biproduct.ι (e · |>.1) j ≫= cokernel.condition (biproduct.desc (e · |>.2))
  have small : len (W b) - rank π ≤ 2 * n * ((n + 1) * η) := by
    rw [rank_of_epi, len_cokernel, sub_sub_cancel, biproduct.desc_eq]
    refine (rank_sum_le_card (x := (n + 1) * η) fun j => (rank_comp_le_right ..).trans ?_).trans (by gcongr; norm_cast; simp; omega)
    obtain a | y := j
    · exact (rank_le_src _).trans (by linarith! [(large a).2, len_kernel (c a).q, rank_of_epi (c a).q])
    · exact (kill y y.2 b mem).trans (le_mul_of_one_le_left pos.le (by simp))
  obtain ⟨g, eq⟩ := CokernelCofork.IsColimit.desc' (isColimitOfHasCokernelOfPreservesColimit (GrMod.eval 𝒜 _ b) all) (φ b ≫ π) <| by
    have one a : (i a).app b ≫ φ b ≫ π = 0 := rank_eq_zero_iff.1 <| (rank_nonneg _).antisymm' <| by
      have k s : (u a ≫ (Z a).act a b s) ≫ (i a).app b = ((c a).k ≫ kernel.ι (φ a)) ≫ Γ.act a b s := by rw [Category.assoc, (i a).comm, ← fac, Category.assoc]
      have h := Lift.reach_comp_le (u a ≫ (Z a).act a b ·) ((i a).app b)
      simp only [k] at h
      linarith [short a b, Lift.reach_add_rank (f := (u a ≫ (Z a).act a b ·)) ((i a).app b ≫ φ b ≫ π) fun s => by
        rw [← Category.assoc, k]; simpa [e] using kernel.lift (c a).q _ ((Category.assoc ..).trans (zero a fun _ => s)) ≫= z (.inl a)]
    have two y : (m y).app b ≫ φ b ≫ π = 0 := (Category.assoc ..).symm.trans (z (.inr y))
    change (GrMod.eval 𝒜 _ b).map all ≫ _ = _
    simp only [all, biprod.desc_eq, biproduct.desc_eq, Functor.map_add, Functor.map_comp, Functor.map_sum]
    simp [Preadditive.sum_comp, one, two]
  grw [blockMatrixRank_le_comp _ π, small, ← blockMatrixRank_comp_le (f · · ≫ (cokernel.π all).app b) g]
  simp only [Category.assoc, ← eq]; rfl

end FormsAsCovers.Summit.Far.Tame
