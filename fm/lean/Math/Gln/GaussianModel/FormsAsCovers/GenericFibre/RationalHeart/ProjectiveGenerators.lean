import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.UltrapowerDensity
import Gln.GaussianModel.FormsAsCovers.Sheaf.RationalSheaves
import Gln.GaussianModel.FormsAsCovers.Sheaf.FreeMatrices

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits RamanujanBound FormsAsCovers.Sheaf
open scoped RamanujanBound.Freyd

def HasSmallRetractFamily (P : Type*) [Category P] : Prop := ∃ (ι : Type) (X : ι → P), ∀ Y, ∃ i, Nonempty (Retract Y (X i))

variable {P : Type*} [Category.{0} P]

theorem HasSmallRetractFamily.op : HasSmallRetractFamily P → HasSmallRetractFamily Pᵒᵖ := fun ⟨ι, X, h⟩ => ⟨ι, fun i => .op (X i), fun Y => (h Y.unop).imp fun _ => .map Retract.op⟩

variable [Preadditive P]

theorem HasSmallRetractFamily.freyd : HasSmallRetractFamily P → HasSmallRetractFamily (Freyd P) := fun ⟨ι, X, h⟩ => ⟨Σ i j, X i ⟶ X j, fun f => ⟨f.2.2⟩, fun Y => by
  obtain ⟨i, ⟨a⟩⟩ := h Y.R
  obtain ⟨j, ⟨b⟩⟩ := h Y.G
  have one (f : Y.G ⟶ Y.G) (k) (e : f = 𝟙 _) : Freyd.homMk f k = 𝟙 Y := by subst e; rfl
  exact ⟨⟨i, j, a.r ≫ Y.rel ≫ b.i⟩, ⟨Freyd.homMk b.i ⟨a.i, by simp⟩, Freyd.homMk b.r ⟨a.r, by simp⟩, by rw [Freyd.homMk_comp]; exact one _ _ b.retract⟩⟩⟩

variable [HasFiniteBiproducts P] {C : Type*} [Category C] [Abelian C] [SemiLength C] (Γ : P ⥤ C) [Γ.Additive]

instance [Linear ℚ P] : Linear ℚ (Formulas Γ) := inferInstanceAs (Linear ℚ (Formula P))

omit [Abelian C] [SemiLength C] [Γ.Additive] in
theorem HasSmallRetractFamily.generators (h : HasSmallRetractFamily P) : Nonempty (Generators (Formulas Γ)) := by
  obtain ⟨ι, X, h⟩ := h.op.freyd.op
  refine ⟨{ ι, P i := (Freyd.of _).obj (X i), projective i := ⟨fun f e k => @Freyd.exists_lift _ _ _ _ _ _ _ e k f⟩, covers (Z : Freyd _) := ?_ }⟩
  obtain ⟨i, ⟨a⟩⟩ := h Z.G
  exact ⟨i, (Freyd.of _).map a.r ≫ Z.π, epi_comp (C := Freyd _) ((Freyd.of _).map a.r) Z.π⟩

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] (𝒜 : G → σ) [GradedRing 𝒜]

theorem small_family_free : HasSmallRetractFamily (Sheaf.Free 𝒜) := ⟨Σ n, Fin n → G, fun d => ⟨Fin d.1, d.2⟩, fun V =>
  have e := Fintype.equivFin V.ι
  ⟨⟨_, V.deg ∘ e.symm⟩, ⟨Sheaf.Free.incl (W := ⟨_, V.deg ∘ e.symm⟩) e (by simp), Sheaf.Free.proj (W := ⟨_, V.deg ∘ e.symm⟩) e (by simp), by
    ext j i; rw [Sheaf.Free.mat_incl_comp]; simp [Sheaf.Free.proj, Matrix.one_apply]⟩⟩⟩

variable {𝒜} in
theorem smul_mem [Algebra ℚ B] {g x} (c : ℚ) (m : x ∈ 𝒜 g) : c • x ∈ 𝒜 g := by
  rw [← DirectSum.decompose_of_mem_same 𝒜 m, ← GradedRing.proj_apply, ← map_rat_smul]; exact SetLike.coe_mem _

instance [Algebra ℚ B] : Linear ℚ (Sheaf.Free 𝒜) where
  homModule V W :=
    letI : SMul ℚ (V ⟶ W) := ⟨fun c f => ⟨c • Sheaf.Free.mat f, fun j i => smul_mem c (f.2 j i)⟩⟩
    Subtype.val_injective.module ℚ (M₂ := V ⟶ W) (V.maps W).subtype fun _ _ => rfl
  smul_comp _ _ _ c f g := Subtype.ext (Matrix.mul_smul (Sheaf.Free.mat g) c (Sheaf.Free.mat f))
  comp_smul _ _ _ f c g := Subtype.ext (Matrix.smul_mul c (Sheaf.Free.mat g) (Sheaf.Free.mat f))

end FormsAsCovers.GenericFibreTheory.Rational
