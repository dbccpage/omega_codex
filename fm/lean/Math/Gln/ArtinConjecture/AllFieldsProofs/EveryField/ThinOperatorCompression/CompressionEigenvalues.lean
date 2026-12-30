import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.ChainMapCompression
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ThinOperatorCompression.NullOperatorHomotopy
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ThinOperatorCompressionProduct.ThinHeckeCommutation
open CategoryTheory ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
open ArtinAllFields.Pat (OO)

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {n : ℕ}
  {S : F.Lev} (𝔣 : Frame W n S) {𝔫 : Sh.Num F} (τ : 𝔣.Tower 𝔫) (g : 𝕋 (OO W) F n →+* R)

def opSpan : Submodule R (𝔣.cx τ g ⟶ 𝔣.cx τ g) := Submodule.span R (Set.range (𝔣.op τ g))

theorem comp_mem {f f' : 𝔣.cx τ g ⟶ 𝔣.cx τ g} (hf : f ∈ opSpan 𝔣 τ g) (hf' : f' ∈ opSpan 𝔣 τ g) : f ≫ f' ∈ opSpan 𝔣 τ g := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, rfl⟩ := hx
    induction hf' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Y, rfl⟩ := hy
      rw [← op_mul]; exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [Preadditive.comp_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [Linear.comp_smul]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add a b _ _ ha hb => rw [Preadditive.add_comp]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [Linear.smul_comp]; exact Submodule.smul_mem _ r ha

theorem op_mem (X : 𝔣.Ops 𝔫) : 𝔣.op τ g X ∈ opSpan 𝔣 τ g := Submodule.subset_span ⟨X, rfl⟩

theorem monoidAlgebraChainMap_mem_opSpan {B : Type} {M : Type*} [CommRing B] (κ : B →+* R) (ι : M → 𝔣.Ops 𝔫) (P : MonoidAlgebra B M) :
    monoidAlgebraChainMap κ (fun s => 𝔣.op τ g (ι s)) P ∈ opSpan 𝔣 τ g := by
  unfold monoidAlgebraChainMap
  exact Submodule.finsuppSum_mem _ _ _ _ fun s _ => Submodule.smul_mem _ _ (op_mem 𝔣 τ g _)

theorem eig_span {j : ℤ} (c : Vec (𝔣.cx τ g) j) (H : 𝔣.Ops 𝔫) (lam : R)
    (hl : ∀ X, c.val (𝔣.op τ g (X * H)) = lam * c.val (𝔣.op τ g X))
    (hr : ∀ X, c.val (𝔣.op τ g (H * X)) = lam * c.val (𝔣.op τ g X))
    {Y : 𝔣.cx τ g ⟶ 𝔣.cx τ g} (hY : Y ∈ opSpan 𝔣 τ g) :
    c.val (𝔣.op τ g H ≫ Y) = lam * c.val Y ∧ c.val (Y ≫ 𝔣.op τ g H) = lam * c.val Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨X, rfl⟩ := hx
    exact ⟨by rw [← op_mul, hl], by rw [← op_mul, hr]⟩
  | zero => simp [val_zero']
  | add a b _ _ ha hb =>
    rw [Preadditive.comp_add, Preadditive.add_comp, val_add', val_add', val_add', ha.1, hb.1, ha.2, hb.2]; constructor <;> ring
  | smul r a _ ha =>
    rw [Linear.comp_smul, Linear.smul_comp, val_smul', val_smul', val_smul', ha.1, ha.2]; constructor <;> ring

theorem htpy_add' {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} {f f' : Y ⟶ Y'} (h : ArtinAllFields.OperatorCalculus.Htpy f 0) (h' : ArtinAllFields.OperatorCalculus.Htpy f' 0) : ArtinAllFields.OperatorCalculus.Htpy (f + f') 0 :=
  ⟨(h.some.add h'.some).trans (Homotopy.ofEq (add_zero 0))⟩

theorem htpy_smul' {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} {f : Y ⟶ Y'} (r : R) (h : ArtinAllFields.OperatorCalculus.Htpy f 0) : ArtinAllFields.OperatorCalculus.Htpy (r • f) 0 :=
  ⟨(Homotopy.ofEq (by simp [Linear.comp_smul])).trans ((h.some.compRight (r • 𝟙 Y')).trans (Homotopy.ofEq (by simp)))⟩

theorem htpy_zero' {Y Y' : ArtinAllFields.OperatorCalculus.Cx R} : ArtinAllFields.OperatorCalculus.Htpy (0 : Y ⟶ Y') 0 := ⟨Homotopy.refl _⟩

theorem op_sub (X X' : 𝔣.Ops 𝔫) : 𝔣.op τ g (X - X') = 𝔣.op τ g X - 𝔣.op τ g X' := by
  have h := op_add 𝔣 τ g (X - X') X'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem homotopy_comm_monoidAlgebraChainMap {B : Type} {M : Type*} [CommRing B] (κ : B →+* R) (ι : M → 𝔣.Ops 𝔫) (P : MonoidAlgebra B M) (H : 𝔣.Ops 𝔫)
    (h : ∀ s, ArtinAllFields.OperatorCalculus.Htpy (𝔣.op τ g (H * ι s - ι s * H)) 0) :
    ArtinAllFields.OperatorCalculus.Htpy (monoidAlgebraChainMap κ (fun s => 𝔣.op τ g (ι s)) P ≫ 𝔣.op τ g H - 𝔣.op τ g H ≫ monoidAlgebraChainMap κ (fun s => 𝔣.op τ g (ι s)) P) 0 := by
  unfold monoidAlgebraChainMap Finsupp.sum
  rw [Preadditive.sum_comp, Preadditive.comp_sum, ← Finset.sum_sub_distrib]
  induction P.coeff.support using Finset.cons_induction with
  | empty => simpa using htpy_zero'
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    refine htpy_add' ?_ ih
    rw [Linear.smul_comp, Linear.comp_smul, ← smul_sub, ← op_mul, ← op_mul, ← op_sub]
    exact htpy_smul' _ (h a)

theorem val_sub' {Y : ArtinAllFields.OperatorCalculus.Cx R} {j : ℤ} (c : Vec Y j) (f f' : Y ⟶ Y) : c.val (f - f') = c.val f - c.val f' := by
  simp [Vec.val]

theorem eigen_compress {j : ℤ} (c : Vec (𝔣.cx τ g) j) {val : 𝔣.Ops 𝔫 → R} (hval : ∀ T, c.val (𝔣.op τ g T) = val T)
    (eig : 𝔣.Eigen g val) {G : 𝔣.cx τ g ⟶ 𝔣.cx τ g} (hG : G ∈ opSpan 𝔣 τ g)
    (hc : ∀ H : 𝔣.Ops 𝔫, (∃ v i, H = 𝔫.hecke _ S _ v i) → ArtinAllFields.OperatorCalculus.Htpy (G ≫ 𝔣.op τ g H - 𝔣.op τ g H ≫ G) 0)
    (u : Rˣ) (hu : (u : R) = c.val (G ≫ G)) :
    𝔣.Eigen g (fun T => (compress c G u hu).val (𝔣.op τ g T)) := by
  intro v hv i T
  have hl : ∀ X, c.val (𝔣.op τ g (X * 𝔫.hecke _ S _ v.1 i)) = g ((uT _ F n).rev v i) * c.val (𝔣.op τ g X) := fun X => by
    rw [hval, hval]; exact (eig v hv i X).1
  have hr : ∀ X, c.val (𝔣.op τ g (𝔫.hecke _ S _ v.1 i * X)) = g ((uT _ F n).rev v i) * c.val (𝔣.op τ g X) := fun X => by
    rw [hval, hval]; exact (eig v hv i X).2
  have hY : G ≫ 𝔣.op τ g T ≫ G ∈ opSpan 𝔣 τ g := comp_mem 𝔣 τ g hG (comp_mem 𝔣 τ g (op_mem 𝔣 τ g T) hG)
  have e := eig_span 𝔣 τ g c _ _ hl hr hY
  obtain ⟨N⟩ := hc _ ⟨v.1, i, rfl⟩
  simp only [compress_val]
  constructor
  · have k : c.val (G ≫ 𝔣.op τ g (T * 𝔫.hecke _ S _ v.1 i) ≫ G) = c.val (𝔣.op τ g (𝔫.hecke _ S _ v.1 i) ≫ G ≫ 𝔣.op τ g T ≫ G) +
        c.val (𝟙 _ ≫ (G ≫ 𝔣.op τ g (𝔫.hecke _ S _ v.1 i) - 𝔣.op τ g (𝔫.hecke _ S _ v.1 i) ≫ G) ≫ 𝔣.op τ g T ≫ G) := by
      rw [← val_add']; congr 1; simp only [op_mul, Category.id_comp, Preadditive.sub_comp, Category.assoc]; abel
    rw [k, e.1, val_htpy c _ _ _ N, add_zero]; ring
  · have k : c.val (G ≫ 𝔣.op τ g (𝔫.hecke _ S _ v.1 i * T) ≫ G) = c.val ((G ≫ 𝔣.op τ g T ≫ G) ≫ 𝔣.op τ g (𝔫.hecke _ S _ v.1 i)) -
        c.val ((G ≫ 𝔣.op τ g T) ≫ (G ≫ 𝔣.op τ g (𝔫.hecke _ S _ v.1 i) - 𝔣.op τ g (𝔫.hecke _ S _ v.1 i) ≫ G) ≫ 𝟙 _) := by
      rw [← val_sub']; congr 1; simp only [op_mul, Category.comp_id, Preadditive.comp_sub, Category.assoc]; abel
    rw [k, e.2, val_htpy c _ _ _ N, sub_zero]; ring
