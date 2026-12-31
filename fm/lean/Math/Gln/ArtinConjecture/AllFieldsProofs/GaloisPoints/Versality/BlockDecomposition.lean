import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.Versality.Thickening

set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YVersal1
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k]
open scoped Kronecker
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {ρ : MatRep F.G ι k} {η : F.G → k} {N : Matrix σ σ k}

def col (x : ι × σ → k) (s : σ) : ι → k := fun i => x (i, s)

theorem col_ext {x y : ι × σ → k} (h : ∀ s, col x s = col y s) : x = y :=
  funext fun ⟨i, s⟩ => congrFun (h s) i

def matrixMulColumns (N : Matrix σ σ k) (f : σ → ι → k) (s : σ) : ι → k := ∑ t, N s t • f t

theorem matrixMulColumns_matrixMulColumns (hN : N * N = 0) (f : σ → ι → k) (s : σ) : matrixMulColumns N (matrixMulColumns N f) s = 0 := by
  simp only [matrixMulColumns, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [← Finset.sum_smul, ← Matrix.mul_apply, hN, Matrix.zero_apply, zero_smul]

variable (ρ) in
def tw (hη : ∀ g g', η (g * g') = η g + η g') (hN : N * N = 0) : MatRep F.G (ι × σ) k where
  toFun g := ρ g ⊗ₖ (1 + η g • N)
  map_one' := by simp [add_one hη]
  map_mul' g g' := by
    rw [← mul_kronecker_mul, map_mul]
    congr 1
    simp [hη, add_smul, mul_add, add_mul, hN]
    abel

variable {hη : ∀ g g', η (g * g') = η g + η g'} {hN : N * N = 0}

theorem tw_col (g : F.G) (x : ι × σ → k) (s : σ) :
    col (tw ρ hη hN g *ᵥ x) s = ρ g *ᵥ (col x s + η g • matrixMulColumns N (col x) s) := by
  ext i
  simp only [tw, col, MonoidHom.coe_mk, OneHom.coe_mk, mulVec, dotProduct, matrixMulColumns, kroneckerMap_apply, Fintype.sum_prod_type,
    Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by ring

theorem tw_fix {H : Set F.G} (hf : ∀ y, (∀ g ∈ H, ρ g *ᵥ y = y) → y = 0) (x : ι × σ → k)
    (hx : ∀ g ∈ H, tw ρ hη hN g *ᵥ x = x) : x = 0 := by
  have hy : ∀ s, matrixMulColumns N (col x) s = 0 := fun s => hf _ fun g hg => by
    have e : ∀ t, col x t = ρ g *ᵥ (col x t + η g • matrixMulColumns N (col x) t) := fun t => by rw [← tw_col (hη := hη) (hN := hN), hx g hg]
    conv_rhs => rw [matrixMulColumns, Finset.sum_congr rfl fun t _ => congrArg (N s t • ·) (e t)]
    rw [← Finset.sum_congr rfl fun t _ => mulVec_smul (ρ g) (N s t) (col x t + η g • matrixMulColumns N (col x) t), ← mulVec_sum]
    congr 1
    simp only [smul_add, smul_comm _ (η g), Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [show ∑ t, N s t • matrixMulColumns N (col x) t = matrixMulColumns N (matrixMulColumns N (col x)) s from rfl, matrixMulColumns_matrixMulColumns hN, smul_zero, add_zero, matrixMulColumns]
  refine col_ext fun s => hf _ fun g hg => ?_
  have := tw_col (hη := hη) (hN := hN) (ρ := ρ) g x s
  rw [hx g hg, hy, smul_zero, add_zero] at this
  exact this.symm

theorem tw_gone (hg : Gone ρ S) : Gone (tw ρ hη hN) S := fun z hz =>
  inv_eq_bot_iff.2 fun x hx => tw_fix (H := {g | g • z = z}) (inv_eq_bot_iff.1 (hg z hz)) x hx

theorem tw_reg (hr : Reg ρ S T) : Reg (tw ρ hη hN) S T := fun v hv =>
  det_ne_iff.2 fun x hx => tw_fix (H := {frob v}) (fun y hy => det_ne_iff.1 (hr v hv) y (hy _ rfl)) x
    (fun g hg => hg ▸ hx)

theorem tw_eq_of_zero {g : F.G} (h : η g = 0) : tw ρ hη hN g = blockDiagonal fun _ => ρ g := by
  ext ⟨i, s⟩ ⟨j, t⟩
  simp [tw, h, blockDiagonal_apply, Matrix.one_apply]

theorem tw_isRep (hρ : ρ.IsRep A S.set) (hh : η ∈ S.homs k) : (tw ρ hη hN).IsRep A S.set := by
  refine ⟨hρ.p_mem, fun ⟨i, s⟩ ⟨j, t⟩ => ?_, fun g hg => by
    rw [tw_eq_of_zero (homs_inertia hh hg), hρ.unr g hg]; exact blockDiagonal_one⟩
  exact ((hρ.cont i j).mul ((IsCont.const ((1 : Matrix σ σ k) s t)).add ((homs_cont hh).mul (.const (N s t)))) : _)

theorem neg_transpose_sq (hN : N * N = 0) : -Nᵀ * -Nᵀ = 0 := by rw [neg_mul_neg, ← transpose_mul, hN, transpose_zero]

theorem tw_dual : (tw ρ hη hN).dual = tw ρ.dual hη (neg_transpose_sq hN) := by
  refine MonoidHom.ext fun g => ?_
  show (ρ g⁻¹ ⊗ₖ (1 + η g⁻¹ • N))ᵀ = (ρ g⁻¹)ᵀ ⊗ₖ (1 + η g • -Nᵀ)
  rw [← kroneckerMap_transpose, transpose_add, transpose_one, transpose_smul, add_inv hη, neg_smul, smul_neg]

variable {a b : ℕ}

abbrev Idx (a b : ℕ) : Type := Fin a ⊕ (Fin b ⊕ Fin b)

variable (k) in
def BottomToTopUnitMatrix (a b : ℕ) : Matrix (Idx a b) (Idx a b) k := Matrix.of fun
  | .inr (.inl x), .inr (.inr y) => if x = y then 1 else 0
  | _, _ => 0

theorem Nb_mul_self_eq_zero : BottomToTopUnitMatrix k a b * BottomToTopUnitMatrix k a b = 0 := by
  ext (s | s | s) (t | t | t) <;> simp [Matrix.mul_apply, BottomToTopUnitMatrix, Fintype.sum_sum_type]

theorem matrixMulColumns_inl (f : Idx a b → ι → k) (s : Fin a) : matrixMulColumns (BottomToTopUnitMatrix k a b) f (.inl s) = 0 := by simp [matrixMulColumns, BottomToTopUnitMatrix]
theorem matrixMulColumns_bot (f : Idx a b → ι → k) (s : Fin b) : matrixMulColumns (BottomToTopUnitMatrix k a b) f (.inr (.inr s)) = 0 := by simp [matrixMulColumns, BottomToTopUnitMatrix]
theorem matrixMulColumns_top (f : Idx a b → ι → k) (s : Fin b) : matrixMulColumns (BottomToTopUnitMatrix k a b) f (.inr (.inl s)) = f (.inr (.inr s)) := by
  simp [matrixMulColumns, BottomToTopUnitMatrix, Fintype.sum_sum_type]

variable (ρ) in
abbrev Blk (hη : ∀ g g', η (g * g') = η g + η g') (a b : ℕ) : MatRep F.G (ι × Idx a b) k := tw ρ hη (Nb_mul_self_eq_zero (a := a) (b := b))

def singleCopyEmbedding (s : Fin a) : (ι → k) →ₗ[k] ι × Idx a b → k where
  toFun u := fun
    | (i, .inl t) => if t = s then u i else 0
    | _ => 0
  map_add' u v := by ext ⟨i, t | t | t⟩ <;> simp [ite_add_zero]
  map_smul' c u := by ext ⟨i, t | t | t⟩ <;> simp

def doubleCopyEmbedding (s : Fin b) : (ι ⊕ ι → k) →ₗ[k] ι × Idx a b → k where
  toFun u := fun
    | (i, .inr (.inl t)) => if t = s then u (.inl i) else 0
    | (i, .inr (.inr t)) => if t = s then u (.inr i) else 0
    | _ => 0
  map_add' u v := by ext ⟨i, t | t | t⟩ <;> simp [ite_add_zero]
  map_smul' c u := by ext ⟨i, t | t | t⟩ <;> simp

def prA (s : Fin a) : (ι × Idx a b → k) →ₗ[k] ι → k := LinearMap.funLeft k k fun i => (i, .inl s)

def prB (s : Fin b) : (ι × Idx a b → k) →ₗ[k] ι ⊕ ι → k :=
  LinearMap.funLeft k k (Sum.elim (fun i => (i, .inr (.inl s))) fun i => (i, .inr (.inr s)))

theorem col_singleCopyEmbedding (s : Fin a) (u : ι → k) (t : Idx a b) :
    col (singleCopyEmbedding s u) t = if t = .inl s then u else 0 := by
  rcases t with t | t | t <;> ext i <;> simp [col, singleCopyEmbedding] <;> split <;> rfl

theorem singleCopyEmbedding_mulVec (s : Fin a) (g : F.G) (u : ι → k) : singleCopyEmbedding s (ρ g *ᵥ u) = Blk ρ hη a b g *ᵥ singleCopyEmbedding s u := by
  refine col_ext fun t => ?_
  rw [tw_col, col_singleCopyEmbedding, col_singleCopyEmbedding]
  rcases t with t | t | t
  · rw [matrixMulColumns_inl]; by_cases h : t = s <;> simp [h]
  · rw [matrixMulColumns_top, col_singleCopyEmbedding]; simp
  · rw [matrixMulColumns_bot]; simp

theorem doubleCopyEmbedding_mulVec (s : Fin b) (g : F.G) (u : ι ⊕ ι → k) : doubleCopyEmbedding s (thick ρ η g *ᵥ u) = Blk ρ hη a b g *ᵥ doubleCopyEmbedding s u := by
  refine col_ext fun t => ?_
  rw [tw_col]
  conv_lhs => rw [← Sum.elim_comp_inl_inr u, thick_elim hη]
  rcases t with t | t | t
  · rw [matrixMulColumns_inl, smul_zero, add_zero]
    ext i; simp [col, doubleCopyEmbedding, mulVec, dotProduct]
  · rw [matrixMulColumns_top]
    by_cases h : t = s
    · subst h
      ext i
      simp [col, doubleCopyEmbedding, mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    · ext i; simp [col, doubleCopyEmbedding, mulVec, dotProduct, h]
  · rw [matrixMulColumns_bot, smul_zero, add_zero]
    by_cases h : t = s
    · subst h
      ext i; simp [col, doubleCopyEmbedding, mulVec, dotProduct]
    · ext i; simp [col, doubleCopyEmbedding, mulVec, dotProduct, h]

theorem prA_mulVec (s : Fin a) (g : F.G) (x : ι × Idx a b → k) : prA s (Blk ρ hη a b g *ᵥ x) = ρ g *ᵥ prA s x := by
  show col (Blk ρ hη a b g *ᵥ x) (.inl s) = ρ g *ᵥ col x (.inl s)
  rw [tw_col, matrixMulColumns_inl, smul_zero, add_zero]

theorem prB_eq_sum_elim (s : Fin b) (x : ι × Idx a b → k) :
    prB s x = Sum.elim (col x (.inr (.inl s))) (col x (.inr (.inr s))) := by
  ext (i | i) <;> rfl

theorem prB_mulVec (s : Fin b) (g : F.G) (x : ι × Idx a b → k) : prB s (Blk ρ hη a b g *ᵥ x) = thick ρ η g *ᵥ prB s x := by
  rw [prB_eq_sum_elim, prB_eq_sum_elim, thick_elim hη, tw_col, tw_col, matrixMulColumns_top, matrixMulColumns_bot, smul_zero, add_zero, mulVec_add, mulVec_smul]

theorem sum_emb (x : ι × Idx a b → k) : ∑ s, singleCopyEmbedding s (prA s x) + ∑ s, doubleCopyEmbedding s (prB s x) = x := by
  ext ⟨i, t | t | t⟩ <;> simp [singleCopyEmbedding, doubleCopyEmbedding, prA, prB, Finset.sum_apply]

theorem finrank_blk (hρ : ρ.IsRep A S.set) (hh : η ∈ S.homs k) :
    finrank k (Arr A (Blk ρ hh.1 a b) S) = a * finrank k (Arr A ρ S) + b * finrank k (Arr A (thick ρ η) S) := by
  have := finiteDimensional_selmerCocycles₂ hρ (S.set \ E.P)
  have := finiteDimensional_selmerCocycles₂ (thick_isRep hρ hh) (S.set \ E.P)
  let Φ : Arr A (Blk ρ hh.1 a b) S →ₗ[k] (Fin a → Arr A ρ S) × (Fin b → Arr A (thick ρ η) S) :=
    { toFun h := (fun s => ⟨fun g => prA s (h.1 g), push _ (prA_mulVec s) h.2⟩, fun s => ⟨fun g => prB s (h.1 g), push _ (prB_mulVec s) h.2⟩)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hbij : Function.Bijective Φ := by
    refine ⟨fun h h' e => Subtype.ext (funext fun g => ?_), fun y => ?_⟩
    · rw [← sum_emb (h.1 g), ← sum_emb (h'.1 g)]
      congr 1 <;> refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
      · exact congrFun (congrArg Subtype.val (congrFun (congrArg Prod.fst e) s)) g
      · exact congrFun (congrArg Subtype.val (congrFun (congrArg Prod.snd e) s)) g
    · refine ⟨⟨∑ s, (fun g => singleCopyEmbedding s ((y.1 s).1 g)) + ∑ s, (fun g => doubleCopyEmbedding s ((y.2 s).1 g)),
        add_mem (sum_mem fun s _ => push _ (singleCopyEmbedding_mulVec s) (y.1 s).2) (sum_mem fun s _ => push _ (doubleCopyEmbedding_mulVec s) (y.2 s).2)⟩,
        Prod.ext (funext fun s => Subtype.ext (funext fun g => ?_)) (funext fun s => Subtype.ext (funext fun g => ?_))⟩
      · ext i; simp [Φ, prA, singleCopyEmbedding, doubleCopyEmbedding, Finset.sum_apply]
      · ext (i | i) <;> simp [Φ, prB, singleCopyEmbedding, doubleCopyEmbedding, Finset.sum_apply]
  rw [(LinearEquiv.ofBijective Φ hbij).finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp

end ArtinAllFieldsProofs.YVersal1
