import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.Statement
import Gln.Functoriality.SmallRank.GroupTheory.Adequacy.CocycleExtensions
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
namespace ClosureDimensionTranslation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

def coordM (g : Matrix ι ι K) : ι × ι → K := fun ij => g ij.1 ij.2

def trPoly (a b : Matrix ι ι K) : ι × ι → MvPolynomial (ι × ι) K :=
  fun ij => ∑ p, ∑ q, C (a ij.1 p * b q ij.2) * X (p, q)

theorem pmap_tr (a b x : Matrix ι ι K) : LarsenPinkRootElements.pmap (trPoly a b) (coordM x) = coordM (a * x * b) := by
  funext ij
  simp only [LarsenPinkRootElements.pmap, trPoly, coordM, map_sum, map_mul, eval_C, eval_X, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

def polyCompMulLeftRight (a b : Matrix ι ι K) (P : MvPolynomial (ι × ι) K) : MvPolynomial (ι × ι) K :=
  bind₁ (trPoly a b) P

theorem eval_bind {σ τ : Type} (f : τ → MvPolynomial σ K) (s : σ → K) (P : MvPolynomial τ K) :
    eval s (bind₁ f P) = eval (fun i => eval s (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem evalAt_polyCompMulLeftRight (a b x : Matrix ι ι K) (P : MvPolynomial (ι × ι) K) :
    evalAt x (polyCompMulLeftRight a b P) = evalAt (a * x * b) P := by
  have h := pmap_tr a b x
  change eval (coordM x) (bind₁ (trPoly a b) P) = eval (coordM (a * x * b)) P
  rw [eval_bind, ← h]
  rfl

theorem same_zero (hG : LarsenPinkRootElements.Geo K) {S T : Set (ι × ι → K)} {a : ℕ} (hST : S ⊆ T) (hT : LarsenPinkRootElements.Irr T)
    (hd : LarsenPinkRootElements.DimLt T (a + 1)) (hn : ¬ LarsenPinkRootElements.DimLt S a) (P : MvPolynomial (ι × ι) K)
    (hP : ∀ s ∈ S, eval s P = 0) : ∀ t ∈ T, eval t P = 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨t, ht, h⟩ := hc
  have h2 := hG.cut P hT hd ⟨t, ht, h⟩
  refine hn (hG.mono ?_ le_rfl h2)
  intro s hs
  exact ⟨fun R hR => hR s (hST hs), hP s hs⟩

theorem mem_coord {S : Set (GL ι K)} {g : GL ι K} (h : g ∈ S) : coordM g.val ∈ coordS S :=
  ⟨g, h, rfl⟩

theorem not_dim_tr (hG : LarsenPinkRootElements.Geo K) {S S' : Set (GL ι K)} {a : ℕ} (u v : Matrix ι ι K)
    (h : ∀ x ∈ S, ∃ y ∈ S', x.val = u * y.val * v) (hn : ¬ LarsenPinkRootElements.DimLt (coordS S) a) :
    ¬ LarsenPinkRootElements.DimLt (coordS S') a := by
  intro hd
  refine hn (hG.mono ?_ le_rfl ((hG.image (trPoly u v)).1 a hd))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, e⟩ := h x hx
  refine ⟨coordM y.val, mem_coord hy, ?_⟩
  rw [pmap_tr, ← e]
  rfl

def twoSidedTranslatePoly (g : Matrix ι ι K) : ι × ι → MvPolynomial ((ι × ι) ⊕ (ι × ι)) K :=
  fun ij => ∑ p, ∑ q, C (g p q) * X (Sum.inl (ij.1, p)) * X (Sum.inr (q, ij.2))

theorem pmap_trip_eq_coordM_mul (g x y : Matrix ι ι K) (w : (ι × ι) ⊕ (ι × ι) → K)
    (h1 : w ∘ Sum.inl = coordM x) (h2 : w ∘ Sum.inr = coordM y) :
    LarsenPinkRootElements.pmap (twoSidedTranslatePoly g) w = coordM (x * g * y) := by
  have e1 : ∀ p, w (Sum.inl p) = x p.1 p.2 := fun p => congrFun h1 p
  have e2 : ∀ p, w (Sum.inr p) = y p.1 p.2 := fun p => congrFun h2 p
  funext ij
  simp only [LarsenPinkRootElements.pmap, twoSidedTranslatePoly, coordM, map_sum, map_mul, eval_C, eval_X, Matrix.mul_apply,
    Finset.sum_mul, e1, e2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

theorem irr_coordS_mul_singleton_mul (hG : LarsenPinkRootElements.Geo K) {S : Set (GL ι K)} (hS : LarsenPinkRootElements.Irr (coordS S)) (g : GL ι K) :
    LarsenPinkRootElements.Irr (coordS (S * {g} * S)) := by
  have h := (hG.image (twoSidedTranslatePoly g.val)).2 ((hG.prod (X := coordS S) (Y := coordS S)).2 hS hS)
  have e : LarsenPinkRootElements.pmap (twoSidedTranslatePoly g.val) '' LarsenPinkRootElements.productSet (coordS S) (coordS S) = coordS (S * {g} * S) := by
    ext w
    constructor
    · rintro ⟨v, ⟨⟨x, hx, e1⟩, ⟨y, hy, e2⟩⟩, rfl⟩
      refine ⟨x * g * y, Set.mul_mem_mul (Set.mul_mem_mul hx rfl) hy, ?_⟩
      rw [pmap_trip_eq_coordM_mul g.val x.val y.val v e1.symm e2.symm]
      rfl
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨_, ⟨x, hx, g', hg', rfl⟩, y, hy, rfl⟩ := Set.mem_mul.1 hz
      have e : g' = g := hg'
      rw [e]
      refine ⟨Sum.elim (coordM x.val) (coordM y.val), ⟨⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩, ?_⟩
      · rfl
      · rfl
      · rw [pmap_trip_eq_coordM_mul g.val x.val y.val _ rfl rfl]
        rfl
  rwa [e] at h

theorem van_cl {S : Set (GL ι K)} {P : MvPolynomial (ι × ι) K}
    (h : ∀ s ∈ coordS S, eval s P = 0) : ∀ s ∈ coordS (zClosure S), eval s P = 0 := by
  rintro _ ⟨g, hg, rfl⟩
  exact hg P fun s hs => h _ ⟨s, hs, rfl⟩

theorem sub_cl (S : Set (GL ι K)) : S ⊆ zClosure S := fun s hs _ hP => hP s hs

theorem irr_cl {S : Set (GL ι K)} (hS : LarsenPinkRootElements.Irr (coordS S)) : LarsenPinkRootElements.Irr (coordS (zClosure S)) := by
  refine ⟨hS.1.mono (Set.image_mono (sub_cl S)), fun P Q h => ?_⟩
  have h2 : ∀ s ∈ coordS S, eval s P * eval s Q = 0 := fun s hs =>
    h s (Set.image_mono (sub_cl S) hs)
  rcases hS.2 P Q h2 with h3 | h3
  · exact Or.inl (van_cl h3)
  · exact Or.inr (van_cl h3)

theorem dim_cl {S : Set (GL ι K)} {d : ℕ} (hS : LarsenPinkRootElements.DimLt (coordS S) d) :
    LarsenPinkRootElements.DimLt (coordS (zClosure S)) d := by
  intro f
  obtain ⟨Q, hQ, h⟩ := hS f
  refine ⟨Q, hQ, fun s hs => ?_⟩
  have h2 : ∀ s ∈ coordS S, eval s (bind₁ f Q) = 0 := fun s hs => by rw [eval_bind]; exact h s hs
  have h3 := van_cl h2 s hs
  rwa [eval_bind] at h3

end ClosureDimensionTranslation
end AutomorphyLifting.Q
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
namespace ClosureDimensionTranslation

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem key_right (hG : LarsenPinkRootElements.Geo K) {S : Set (GL ι K)} {a : ℕ} (h1 : (1 : GL ι K) ∈ S)
    (hI : LarsenPinkRootElements.Irr (coordS S)) (hn : ¬ LarsenPinkRootElements.DimLt (coordS S) a) (g : GL ι K)
    (hd : LarsenPinkRootElements.DimLt (coordS (S * {g} * S)) (a + 1)) (P : MvPolynomial (ι × ι) K)
    (hP : ∀ x ∈ S, evalAt (x * g).val P = 0) :
    ∀ x ∈ S, ∀ y ∈ S, evalAt (x * g * y).val P = 0 := by
  have hsub : coordS (S * {g}) ⊆ coordS (S * {g} * S) := by
    refine Set.image_mono fun z hz => ?_
    have := Set.mul_mem_mul hz h1
    rwa [mul_one] at this
  have hn2 : ¬ LarsenPinkRootElements.DimLt (coordS (S * {g})) a := by
    refine not_dim_tr hG 1 (g⁻¹).val (fun x hx => ⟨x * g, Set.mul_mem_mul hx rfl, ?_⟩) hn
    rw [one_mul, ← Units.val_mul, mul_inv_cancel_right]
  have h3 := same_zero hG hsub (irr_coordS_mul_singleton_mul hG hI g) hd hn2 P (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, g', hg', rfl⟩ := Set.mem_mul.1 hz
    have e : g' = g := hg'
    rw [e]
    exact hP x hx)
  intro x hx y hy
  exact h3 _ (mem_coord (Set.mul_mem_mul (Set.mul_mem_mul hx rfl) hy))

end ClosureDimensionTranslation

theorem propX2 : PropX2 := by
  intro ι _ _ K _ _ G S a _ hSG h1 hI hd hn hg
  have hGeo : LarsenPinkRootElements.Geo K := LarsenPinkRootElements.geoT K
  have hkey := fun g (hgG : g ∈ G) => ClosureDimensionTranslation.key_right hGeo h1 hI hn g (hg g hgG)
  have hSN := ClosureDimensionTranslation.sub_cl S
  have hSS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ zClosure S := by
    intro x hx y hy P hP
    have := hkey 1 G.one_mem P (fun z hz => by rw [mul_one]; exact hP z hz) x hx y hy
    rwa [mul_one] at this
  have hSC : ∀ x ∈ S, ∀ n ∈ zClosure S, x * n ∈ zClosure S := by
    intro x hx n hn' P hP
    have h2 := hn' (ClosureDimensionTranslation.polyCompMulLeftRight x.val 1 P) (fun y hy => by
      rw [ClosureDimensionTranslation.evalAt_polyCompMulLeftRight, mul_one]
      exact hSS x hx y hy P hP)
    rwa [ClosureDimensionTranslation.evalAt_polyCompMulLeftRight, mul_one] at h2
  have hCC : ∀ m ∈ zClosure S, ∀ n ∈ zClosure S, m * n ∈ zClosure S := by
    intro m hm n hn' P hP
    have h2 := hm (ClosureDimensionTranslation.polyCompMulLeftRight 1 n.val P) (fun y hy => by
      rw [ClosureDimensionTranslation.evalAt_polyCompMulLeftRight, one_mul]
      exact hSC y hy n hn' P hP)
    rwa [ClosureDimensionTranslation.evalAt_polyCompMulLeftRight, one_mul] at h2
  have hinv : ∀ g ∈ zClosure S, g⁻¹ ∈ zClosure S := by
    intro g hgc P hP
    have hsub : coordS ({g} * S) ⊆ coordS (zClosure S) := by
      refine Set.image_mono fun z hz => ?_
      obtain ⟨g', hg', x, hx, rfl⟩ := Set.mem_mul.1 hz
      have e : g' = g := hg'
      rw [e]
      exact hCC g hgc x (hSN hx)
    have hn2 : ¬ LarsenPinkRootElements.DimLt (coordS ({g} * S)) a := by
      refine ClosureDimensionTranslation.not_dim_tr hGeo (g⁻¹).val 1 (fun x hx => ⟨g * x, Set.mul_mem_mul rfl hx, ?_⟩) hn
      rw [mul_one, ← Units.val_mul, inv_mul_cancel_left]
    have h3 := ClosureDimensionTranslation.same_zero hGeo hsub (ClosureDimensionTranslation.irr_cl hI) (ClosureDimensionTranslation.dim_cl hd) hn2
      (ClosureDimensionTranslation.polyCompMulLeftRight (g⁻¹).val 1 P) (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨g', hg', x, hx, rfl⟩ := Set.mem_mul.1 hz
        have e : g' = g := hg'
        rw [e]
        change evalAt _ _ = 0
        rw [ClosureDimensionTranslation.evalAt_polyCompMulLeftRight, mul_one, ← Units.val_mul, inv_mul_cancel_left]
        exact hP x hx)
    have h4 := h3 _ (ClosureDimensionTranslation.mem_coord (hSN h1))
    change evalAt _ _ = 0 at h4
    rw [ClosureDimensionTranslation.evalAt_polyCompMulLeftRight] at h4
    rwa [Units.val_one, mul_one, mul_one] at h4
  refine ⟨{ carrier := zClosure S
            mul_mem' := fun {x y} hx hy => hCC x hx y hy
            one_mem' := hSN h1
            inv_mem' := fun {x} hx => hinv x hx }, rfl, ?_⟩
  intro g hgG h hh
  change g * h * g⁻¹ ∈ zClosure S
  change h ∈ zClosure S at hh
  intro P hP
  have hR := hkey g hgG (ClosureDimensionTranslation.polyCompMulLeftRight 1 (g⁻¹).val P) (fun x hx => by
    rw [ClosureDimensionTranslation.evalAt_polyCompMulLeftRight, one_mul, ← Units.val_mul, mul_inv_cancel_right]
    exact hP x hx)
  have h2 := hh (ClosureDimensionTranslation.polyCompMulLeftRight g.val (g⁻¹).val P) (fun y hy => by
    rw [ClosureDimensionTranslation.evalAt_polyCompMulLeftRight]
    have := hR 1 h1 y hy
    rw [ClosureDimensionTranslation.evalAt_polyCompMulLeftRight, one_mul, one_mul, Units.val_mul] at this
    exact this)
  rw [ClosureDimensionTranslation.evalAt_polyCompMulLeftRight] at h2
  rw [Units.val_mul, Units.val_mul]
  exact h2

end AutomorphyLifting.Q

end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
namespace ColumnSubspaceUnipotents

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev AffineCoordIndex (ι : Type) := (ι ⊕ Fin 2) × (ι ⊕ Fin 2)

def isCol (ij : AffineCoordIndex ι) : Prop := ij.1.isLeft = true ∧ ij.2 = Sum.inr 0

instance : DecidablePred (isCol (ι := ι)) := fun _ => by unfold isCol; infer_instance

def zeroColumnCoords {F : Type} [Zero F] (s : AffineCoordIndex ι → F) : AffineCoordIndex ι → F := fun ij => if isCol ij then 0 else s ij

def zeroColumnPoly (K : Type) [Field K] : AffineCoordIndex ι → MvPolynomial (AffineCoordIndex ι) K :=
  fun ij => if isCol ij then 0 else X ij

def coordM {F : Type} (g : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) F) : AffineCoordIndex ι → F := fun ij => g ij.1 ij.2

variable {K : Type} [Field K]

theorem pmap_zeroColumnPoly (s : AffineCoordIndex ι → K) : LarsenPinkRootElements.pmap (zeroColumnPoly K) s = zeroColumnCoords s := by
  funext ij
  by_cases h : isCol ij <;> simp [LarsenPinkRootElements.pmap, zeroColumnPoly, zeroColumnCoords, h]

theorem lv_killC_comm {k : ℕ → Type} [∀ j, Field (k j)] (π : (∀ j, k j) →+* K)
    (a : ∀ j, AffineCoordIndex ι → k j) :
    LarsenPinkRootElements.LarsenPinkInequality₂.lv π (fun j => zeroColumnCoords (a j)) = zeroColumnCoords (LarsenPinkRootElements.LarsenPinkInequality₂.lv π a) := by
  funext ij
  by_cases h : isCol ij
  · simp only [LarsenPinkRootElements.LarsenPinkInequality₂.lv, zeroColumnCoords, h, if_true]
    exact map_zero π
  · simp [LarsenPinkRootElements.LarsenPinkInequality₂.lv, zeroColumnCoords, h]

theorem affine_matrix_inl_inl (g : Matrix ι ι K) (w : ι → K) (i i' : ι) :
    affineBlockMatrix g w (Sum.inl i) (Sum.inl i') = g i i' := by simp [affineBlockMatrix]

theorem affine_matrix_inl_inr_zero (g : Matrix ι ι K) (w : ι → K) (i : ι) :
    affineBlockMatrix g w (Sum.inl i) (Sum.inr 0) = w i := by simp [affineBlockMatrix]

theorem affine_matrix_inr_zero_row (g : Matrix ι ι K) (w : ι → K) (b : ι ⊕ Fin 2) :
    affineBlockMatrix g w (Sum.inr 0) b = (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K) (Sum.inr 0) b := by
  rcases b with b | b
  · simp [affineBlockMatrix]
  · have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl <;> simp [affineBlockMatrix]

theorem zeroColumnCoords_affine_matrix (g : Matrix ι ι K) (w : ι → K) :
    zeroColumnCoords (coordM (affineBlockMatrix g w)) = coordM (affineBlockMatrix g 0) := by
  funext ⟨x, b⟩
  by_cases h : isCol ((x, b) : AffineCoordIndex ι)
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨i, rfl⟩ : ∃ i, x = Sum.inl i := by
      cases x with
      | inl i => exact ⟨i, rfl⟩
      | inr r => simp at h1
    simp only [] at h2
    subst h2
    simp [zeroColumnCoords, coordM, isCol, affineBlockMatrix]
  · simp only [zeroColumnCoords, h, if_false, coordM]
    rcases x with i | r
    · rcases b with i' | s
      · simp [affineBlockMatrix]
      · have : s ≠ 0 := fun e => h ⟨rfl, by simp [e]⟩
        have hs : s = 1 := by omega
        subst hs
        simp [affineBlockMatrix]
    · rcases b with i' | s <;> simp [affineBlockMatrix]

theorem det_affine_matrix_of_det_ne_zero (g : Matrix ι ι K) (w : ι → K) (hg : g.det ≠ 0) : (affineBlockMatrix g w).det = 1 := by
  rw [affineBlockMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal]
  simp [Fin.prod_univ_two, hg]

theorem trans_mul_apply (v : ι → K) (g : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K)
    (x b : ι ⊕ Fin 2) : (affineBlockMatrix 1 v * g) x b =
      g x b + (match x with | Sum.inl i => v i * g (Sum.inr 0) b | Sum.inr _ => 0) := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases x with i | r
  · simp [affineBlockMatrix, Matrix.one_apply]
  · have hr : r = 0 ∨ r = 1 := by omega
    rcases hr with rfl | rfl <;> simp [affineBlockMatrix]

theorem zeroColumnCoords_translation_mul (v : ι → K) (g : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K)
    (hg : ∀ b, g (Sum.inr 0) b = (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K) (Sum.inr 0) b) :
    zeroColumnCoords (coordM (affineBlockMatrix 1 v * g)) = zeroColumnCoords (coordM g) := by
  funext ⟨x, b⟩
  by_cases h : isCol ((x, b) : AffineCoordIndex ι)
  · simp [zeroColumnCoords, h]
  · simp only [zeroColumnCoords, h, if_false, coordM, trans_mul_apply]
    rcases x with i | r
    · have hb : b ≠ Sum.inr 0 := fun e => h ⟨rfl, e⟩
      have : (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K) (Sum.inr 0) b = 0 :=
        Matrix.one_apply_ne hb.symm
      simp [hg, this]
    · simp

theorem col_trans (v : ι → K) (g : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K)
    (hg : ∀ b, g (Sum.inr 0) b = (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K) (Sum.inr 0) b) (i : ι) :
    (affineBlockMatrix 1 v * g) (Sum.inl i) (Sum.inr 0) = g (Sum.inl i) (Sum.inr 0) + v i := by
  simp [trans_mul_apply, hg]

theorem fibre_infinite [Infinite K] (i0 : ι) (W : Set (GL (ι ⊕ Fin 2) K))
    (hrow : ∀ g ∈ W, ∀ b, g.val (Sum.inr 0) b = (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K) (Sum.inr 0) b)
    (hT : ∀ g ∈ W, ∀ v : ι → K, ∃ h : GL (ι ⊕ Fin 2) K, h.val = affineBlockMatrix 1 v ∧ h * g ∈ W)
    {g : GL (ι ⊕ Fin 2) K} (hg : g ∈ W) :
    ¬ {s ∈ coordS W | zeroColumnCoords s = zeroColumnCoords (coordM g.val)}.Finite := by
  choose f hf1 hf2 using fun x : K => hT g hg (fun _ => x)
  refine Set.infinite_of_injective_forall_mem (f := fun x : K => coordM (f x * g).val) ?_ ?_
  · intro x y e
    have := congrFun e (Sum.inl i0, Sum.inr 0)
    simp only [coordM, Units.val_mul, hf1] at this
    rw [col_trans _ _ (hrow g hg), col_trans _ _ (hrow g hg)] at this
    exact add_left_cancel this
  · intro x
    refine ⟨⟨_, hf2 x, rfl⟩, ?_⟩
    simp only [Units.val_mul, hf1]
    exact zeroColumnCoords_translation_mul _ _ (hrow g hg)

theorem dim_kill [Infinite K] (hG : LarsenPinkRootElements.Geo K) (i0 : ι) (W : Set (GL (ι ⊕ Fin 2) K)) {a : ℕ}
    (hI : LarsenPinkRootElements.Irr (coordS W)) (hd : LarsenPinkRootElements.DimLt (coordS W) (a + 1))
    (hrow : ∀ g ∈ W, ∀ b, g.val (Sum.inr 0) b = (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K) (Sum.inr 0) b)
    (hT : ∀ g ∈ W, ∀ v : ι → K, ∃ h : GL (ι ⊕ Fin 2) K, h.val = affineBlockMatrix 1 v ∧ h * g ∈ W) :
    LarsenPinkRootElements.DimLt (zeroColumnCoords '' coordS W) a := by
  by_contra hc
  have e : (zeroColumnCoords '' coordS W) = LarsenPinkRootElements.pmap (zeroColumnPoly K) '' coordS W :=
    Set.image_congr fun s _ => (pmap_zeroColumnPoly s).symm
  rw [e] at hc
  obtain ⟨c, ⟨w, hw, hne⟩, hall⟩ :=
    hG.fib (e := 0) (b := a) (zeroColumnPoly K) hI (by simpa using hd) hc
  have h1 := hG.one.1 (hall _ hne)
  obtain ⟨g, hg, rfl⟩ := hw
  refine fibre_infinite i0 W hrow hT hg (h1.subset ?_)
  rintro s ⟨hs, e2⟩
  refine ⟨hs, ?_⟩
  rw [pmap_zeroColumnPoly, pmap_zeroColumnPoly] at *
  exact e2

end ColumnSubspaceUnipotents
end AutomorphyLifting.Q
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
namespace ColumnSubspaceUnipotents

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {F : Type} [Field F]

theorem ncard_kill {Hs : Set (GL ι F)} {c : GL ι F → ι → F} {Ds : Set (GL (ι ⊕ Fin 2) F)}
    (hD : Ds ⊆ affSet Hs c) : (zeroColumnCoords '' coordS Ds).ncard = (coordS Ds).ncard := by
  refine Set.InjOn.ncard_image ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  obtain ⟨g, -, hg⟩ := hD hx
  obtain ⟨g', -, hg'⟩ := hD hy
  have e1 : zeroColumnCoords (coordM x.val) = zeroColumnCoords (coordM y.val) := e
  rw [hg, hg', zeroColumnCoords_affine_matrix, zeroColumnCoords_affine_matrix] at e1
  have e2 : g = g' := Units.ext (by
    ext i i'
    have := congrFun e1 (Sum.inl i, Sum.inl i')
    simpa only [coordM, affine_matrix_inl_inl] using this)
  subst e2
  have : x = y := Units.ext (hg.trans hg'.symm)
  rw [this]

theorem kill_sub {Hs : Set (GL ι F)} {c : GL ι F → ι → F} {Ds Ls : Set (GL (ι ⊕ Fin 2) F)}
    (hD : Ds ⊆ affSet Hs c) (hL : Ls = affSet Hs 0) : zeroColumnCoords '' coordS Ds ⊆ coordS Ls := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨g, hgH, hg⟩ := hD hx
  have hdet : (affineBlockMatrix g.val (0 : ι → F)).det ≠ 0 := by
    rw [det_affine_matrix_of_det_ne_zero _ _ (Matrix.isUnits_det_units g).ne_zero]
    exact one_ne_zero
  obtain ⟨y, hy⟩ : ∃ y : GL (ι ⊕ Fin 2) F, y.val = affineBlockMatrix g.val (0 : ι → F) :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, rfl⟩
  refine ⟨y, by rw [hL]; exact ⟨g, hgH, hy⟩, ?_⟩
  have e : coordM y.val = zeroColumnCoords (coordM x.val) := by rw [hy, hg, zeroColumnCoords_affine_matrix]
  exact e
end

section
variable {K : Type} [Field K]

theorem st_kill {k : ℕ → Type} [∀ j, Field (k j)] {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}
    (hup : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Set (AffineCoordIndex ι → k j)) :
    LarsenPinkRootElements.LarsenPinkInequality₂.st U π (fun j => zeroColumnCoords '' S j) ⊆ zeroColumnCoords '' LarsenPinkRootElements.LarsenPinkInequality₂.st U π S := by
  rintro y ⟨a, ha, rfl⟩
  have : ∀ j, ∃ b : AffineCoordIndex ι → k j, a j ∈ zeroColumnCoords '' S j → b ∈ S j ∧ zeroColumnCoords b = a j := by
    intro j
    by_cases h : a j ∈ zeroColumnCoords '' S j
    · obtain ⟨b, hb, e⟩ := h
      exact ⟨b, fun _ => ⟨hb, e⟩⟩
    · exact ⟨0, fun x => (h x).elim⟩
  choose b hb using this
  refine ⟨LarsenPinkRootElements.LarsenPinkInequality₂.lv π b, ⟨b, ha.mono fun j hj => (hb j hj).1, rfl⟩, ?_⟩
  rw [← lv_killC_comm]
  exact (LarsenPinkRootElements.LarsenPinkInequality₂.ultralimitVec_eq_iff hup _ _).2 (ha.mono fun j hj => (hb j hj).2)

theorem dim_image [Infinite K] (hCl : PropCl) (hG : LarsenPinkRootElements.Geo K) (i0 : ι)
    (Dp : Subgroup (GL (ι ⊕ Fin 2) K)) {Hs : Set (GL ι K)} {c : GL ι K → ι → K} {a : ℕ}
    (hD : (Dp : Set (GL (ι ⊕ Fin 2) K)) ⊆ affSet Hs c)
    (hT : ∀ w, ∃ h ∈ zClosure (Dp : Set (GL (ι ⊕ Fin 2) K)), h.val = affineBlockMatrix 1 w)
    (hI : LarsenPinkRootElements.Irr (coordS (Dp : Set (GL (ι ⊕ Fin 2) K))))
    (hd : LarsenPinkRootElements.DimLt (coordS (Dp : Set (GL (ι ⊕ Fin 2) K))) (a + 1)) :
    LarsenPinkRootElements.DimLt (zeroColumnCoords '' coordS (Dp : Set (GL (ι ⊕ Fin 2) K))) a := by
  have hrow : ∀ g ∈ zClosure (Dp : Set (GL (ι ⊕ Fin 2) K)), ∀ b,
      g.val (Sum.inr 0) b = (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K) (Sum.inr 0) b := by
    intro g hg b
    have h1 := hg (X (Sum.inr 0, b) - C ((1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K) (Sum.inr 0) b))
      (fun s hs => by
        obtain ⟨g', _, e⟩ := hD hs
        simp [evalAt, e, affine_matrix_inr_zero_row])
    simpa [evalAt, sub_eq_zero] using h1
  have hTT : ∀ g ∈ zClosure (Dp : Set (GL (ι ⊕ Fin 2) K)), ∀ v : ι → K,
      ∃ h : GL (ι ⊕ Fin 2) K, h.val = affineBlockMatrix 1 v ∧ h * g ∈ zClosure (Dp : Set (GL (ι ⊕ Fin 2) K)) := by
    intro g hg v
    obtain ⟨h, hh, e⟩ := hT v
    refine ⟨h, e, ?_⟩
    have h2 := (hCl (ι ⊕ Fin 2) K).1 Dp Dp h hh g hg
    intro P hP
    refine h2 P fun s hs => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.1 hs
    exact hP _ (Dp.mul_mem hx hy)
  have h3 := dim_kill hG i0 _ (ClosureDimensionTranslation.irr_cl hI) (ClosureDimensionTranslation.dim_cl hd) hrow hTT
  exact hG.mono (Set.image_mono (Set.image_mono (ClosureDimensionTranslation.sub_cl _))) le_rfl h3

theorem ne_bot_of_dim (hG : LarsenPinkRootElements.Geo K) (Dp : Subgroup (GL (ι ⊕ Fin 2) K)) {a : ℕ} (ha : 1 ≤ a)
    (hnd : ¬ LarsenPinkRootElements.DimLt (coordS (Dp : Set (GL (ι ⊕ Fin 2) K))) a) : Dp ≠ ⊥ := by
  rintro rfl
  apply hnd
  have h1 : (coordS ((⊥ : Subgroup (GL (ι ⊕ Fin 2) K)) : Set (GL (ι ⊕ Fin 2) K))).Finite := by
    simp [coordS]
  exact hG.mono subset_rfl ha (hG.one.2 h1)

theorem nonempty_of_ne_bot (Dp : Subgroup (GL (ι ⊕ Fin 2) K)) {Hs : Set (GL ι K)}
    {c : GL ι K → ι → K} (hD : (Dp : Set (GL (ι ⊕ Fin 2) K)) ⊆ affSet Hs c) (hne : Dp ≠ ⊥) :
    Nonempty ι := by
  by_contra hι
  rw [not_nonempty_iff] at hι
  apply hne
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨g, -, e⟩ := hD hx
  refine Units.ext ?_
  rw [e]
  ext b b'
  rcases b with i | r
  · exact isEmptyElim i
  · rcases b' with i | s
    · exact isEmptyElim i
    · have hr : r = 0 ∨ r = 1 := by omega
      have hs : s = 0 ∨ s = 1 := by omega
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl <;> simp [affineBlockMatrix]
end

theorem upGrp_mono {k : ℕ → Type} [∀ j, Field (k j)] {K : Type} [Field K] {U : Ultrafilter ℕ}
    {π : (∀ j, k j) →+* K} {σ : Type} [Fintype σ] [DecidableEq σ] {S T : ∀ j, Set (GL σ (k j))}
    (h : ∀ j, S j ⊆ T j) : upGrp U π S ⊆ upGrp U π T :=
  fun _ hx => LarsenPinkRootElements.LarsenPinkInequality₂.st_mono (fun j => Set.image_mono (h j)) hx

end ColumnSubspaceUnipotents

open ColumnSubspaceUnipotents in
theorem propX4_of (hT : PropT) (hU1 : PropU1) (hCl : PropCl) : PropX4 := by
  intro ι _ _ k _ K _ _ _ U π H c Gh L0 D ρ ρ' ε a hUP hcoc hGh hL0 hspan htr hρ' ha hBd hDn
    hIrr hDim hnDim hnLe
  by_contra hlt
  have hlt' : ρ' * ((a : ℝ) - 1) ≤ ρ * a - ε := not_lt.1 hlt
  have hup := hUP.up
  have hN := hUP.big
  have hG : LarsenPinkRootElements.Geo K := LarsenPinkRootElements.geoT K
  obtain ⟨-, h2, -, -, h5⟩ := hU1 ι k K U π hup
  obtain ⟨g1, g2, g3, -, -⟩ := hU1 (ι ⊕ Fin 2) k K U π hup
  obtain ⟨Hp, hHp⟩ := h2 H
  obtain ⟨Ghp, hGhp⟩ := g2 Gh
  obtain ⟨Dp, hDp⟩ := g2 D
  obtain ⟨c', cc1, cc2, -, -⟩ := h5 (fun j => (H j : Set (GL ι (k j)))) c hcoc
  have eGh : (Ghp : Set (GL (ι ⊕ Fin 2) K)) = affSet (Hp : Set (GL ι K)) c' := by
    rw [hGhp, hHp, ← cc2]
    simp only [hGh]
  have hDle : Dp ≤ Ghp := by
    intro x hx
    rw [← SetLike.mem_coe, hGhp]
    rw [← SetLike.mem_coe, hDp] at hx
    exact upGrp_mono (fun j y hy => (hDn j).1 hy) hx
  have hNr : NormalisesSet (Ghp : Set (GL (ι ⊕ Fin 2) K)) (Dp : Set (GL (ι ⊕ Fin 2) K)) := by
    rw [hGhp, hDp]
    exact g3 _ _ fun j => (hDn j).2
  have eD : coordS (Dp : Set (GL (ι ⊕ Fin 2) K)) =
      stGrp U π fun j => (D j : Set (GL (ι ⊕ Fin 2) (k j))) := by
    rw [hDp]
    exact g1 _
  have hI : LarsenPinkRootElements.Irr (coordS (Dp : Set (GL (ι ⊕ Fin 2) K))) := by rw [eD]; exact hIrr
  have hd : LarsenPinkRootElements.DimLt (coordS (Dp : Set (GL (ι ⊕ Fin 2) K))) (a + 1) := by rw [eD]; exact hDim
  have hnd : ¬ LarsenPinkRootElements.DimLt (coordS (Dp : Set (GL (ι ⊕ Fin 2) K))) a := by rw [eD]; exact hnDim
  have hne := ne_bot_of_dim hG Dp ha hnd
  have hDsub : (Dp : Set (GL (ι ⊕ Fin 2) K)) ⊆ affSet (Hp : Set (GL ι K)) c' := by
    rw [← eGh]
    exact hDle
  obtain ⟨i0⟩ := nonempty_of_ne_bot Dp hDsub hne
  have hcoc' : IsCoc (Hp : Set (GL ι K)) c' := by rw [hHp]; exact cc1
  have hspan' : SpanAll (Hp : Set (GL ι K)) := by rw [hHp]; exact hspan
  have htr' : ∀ w, ∃ h ∈ zClosure (Ghp : Set (GL (ι ⊕ Fin 2) K)), h.val = affineBlockMatrix 1 w := by
    rw [hGhp]
    exact htr
  have hT2 := (hT ι K Hp c' Ghp hcoc' eGh hspan').2 htr' Dp hDle hNr hne
  have hdim := dim_image hCl hG i0 Dp hDsub hT2 hI hd
  have hDj : ∀ j, (D j : Set (GL (ι ⊕ Fin 2) (k j))) ⊆ affSet (H j : Set (GL ι (k j))) (c j) := by
    intro j
    rw [← hGh j]
    exact fun y hy => (hDn j).1 hy
  have hst : LarsenPinkRootElements.DimLt (LarsenPinkRootElements.LarsenPinkInequality₂.st U π fun j =>
      zeroColumnCoords '' coordS (D j : Set (GL (ι ⊕ Fin 2) (k j)))) (a - 1 + 1) := by
    rw [Nat.sub_add_cancel ha]
    refine hG.mono (st_kill hup _) le_rfl ?_
    have e : LarsenPinkRootElements.LarsenPinkInequality₂.st U π (fun j => coordS (D j : Set (GL (ι ⊕ Fin 2) (k j)))) =
        coordS (Dp : Set (GL (ι ⊕ Fin 2) K)) := eD.symm
    rw [e]
    exact hdim
  have hQ := hBd (a - 1) (fun j => zeroColumnCoords '' coordS (D j : Set (GL (ι ⊕ Fin 2) (k j))))
    (fun j => kill_sub (hDj j) (hL0 j)) hst
  simp only [ncard_kill (hDj _)] at hQ
  have e3 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
    rw [Nat.cast_sub ha]
    simp
  rw [e3] at hQ
  exact hnLe (hQ.mono hN hlt')

end AutomorphyLifting.Q

end
end
section

end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section
namespace AutomorphyLifting.Q
namespace ColumnVectorConjugation
open ClosureDimensionTranslation

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

def vecAsFirstColumn (w : ι → F) : Matrix ι (Fin 2) F := Matrix.of fun i j => if j = 0 then w i else 0

theorem vecAsFirstColumn_zero : vecAsFirstColumn (0 : ι → F) = 0 := by
  ext i j; simp [vecAsFirstColumn]

theorem vecAsFirstColumn_add (a b : ι → F) : vecAsFirstColumn (a + b) = vecAsFirstColumn a + vecAsFirstColumn b := by
  ext i j; by_cases h : j = 0 <;> simp [vecAsFirstColumn, h]

theorem vecAsFirstColumn_mul_diagonal (w : ι → F) (a : F) : vecAsFirstColumn w * Matrix.diagonal ![1, a] = vecAsFirstColumn w := by
  ext i j; fin_cases j <;> simp [vecAsFirstColumn, Matrix.mul_diagonal]

theorem mul_vecAsFirstColumn (g : Matrix ι ι F) (w : ι → F) : g * vecAsFirstColumn w = vecAsFirstColumn (g *ᵥ w) := by
  ext i j
  fin_cases j <;> simp [vecAsFirstColumn, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem affine_matrix_eq_fromBlocks_vecAsFirstColumn (g : Matrix ι ι F) (w : ι → F) :
    affineBlockMatrix g w = Matrix.fromBlocks g (vecAsFirstColumn w) 0 (Matrix.diagonal ![1, g.det⁻¹]) := rfl

theorem diag_mul (a b : F) : Matrix.diagonal ![(1 : F), a] * Matrix.diagonal ![1, b]
    = Matrix.diagonal ![1, a * b] := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i; fin_cases i <;> simp

theorem affine_matrix_mul_eq (g g' : Matrix ι ι F) (w w' : ι → F) :
    affineBlockMatrix g w * affineBlockMatrix g' w' = affineBlockMatrix (g * g') (g *ᵥ w' + w) := by
  rw [affine_matrix_eq_fromBlocks_vecAsFirstColumn, affine_matrix_eq_fromBlocks_vecAsFirstColumn, affine_matrix_eq_fromBlocks_vecAsFirstColumn, Matrix.fromBlocks_multiply, diag_mul, Matrix.det_mul, mul_inv,
    mul_vecAsFirstColumn, vecAsFirstColumn_mul_diagonal, vecAsFirstColumn_add]
  simp

theorem affine_matrix_one_zero_eq_one : affineBlockMatrix (1 : Matrix ι ι F) 0 = 1 := by
  have h : Matrix.diagonal ![(1 : F), 1] = 1 := by
    rw [← Matrix.diagonal_one]
    congr 1
    ext i; fin_cases i <;> simp
  rw [affine_matrix_eq_fromBlocks_vecAsFirstColumn, vecAsFirstColumn_zero, Matrix.det_one, inv_one, h, Matrix.fromBlocks_one]

theorem p_aff (g : Matrix ι ι F) (w : ι → F) : pLin (affineBlockMatrix g w) = g := by
  ext i i'; simp [pLin, affineBlockMatrix, Matrix.toBlocks₁₁]

theorem p_one : pLin (1 : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) F) = 1 := by
  rw [← affine_matrix_one_zero_eq_one, p_aff]

theorem det_affine_matrix_eq_one (g : GL ι F) (w : ι → F) : (affineBlockMatrix g.val w).det = 1 := by
  have : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
  simp [affineBlockMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, Fin.prod_univ_two, this]

def affineMatrixUnit (g : GL ι F) (w : ι → F) : GL (ι ⊕ Fin 2) F where
  val := affineBlockMatrix g.val w
  inv := affineBlockMatrix g⁻¹.val (-(g⁻¹.val *ᵥ w))
  val_inv := by
    rw [affine_matrix_mul_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]
    simp [affine_matrix_one_zero_eq_one]
  inv_val := by
    rw [affine_matrix_mul_eq, ← Units.val_mul, inv_mul_cancel]
    simp [affine_matrix_one_zero_eq_one]

def negAffineTranslation (v : ι → F) : GL (ι ⊕ Fin 2) F where
  val := affineBlockMatrix 1 (-v)
  inv := affineBlockMatrix 1 v
  val_inv := by rw [affine_matrix_mul_eq]; simp [affine_matrix_one_zero_eq_one]
  inv_val := by rw [affine_matrix_mul_eq]; simp [affine_matrix_one_zero_eq_one]

theorem negAffineTranslation_conj_affine_matrix (v : ι → F) (x : Matrix ι ι F) :
    (negAffineTranslation v).val * affineBlockMatrix x 0 * (negAffineTranslation v)⁻¹.val = affineBlockMatrix x (x *ᵥ v - v) := by
  change affineBlockMatrix 1 (-v) * affineBlockMatrix x 0 * affineBlockMatrix 1 v = _
  rw [affine_matrix_mul_eq, affine_matrix_mul_eq]
  simp [sub_eq_add_neg]

theorem cob_of_comm {S : Set (GL ι F)} {c : GL ι F → ι → F} (hc : IsCoc S c) {x g : GL ι F}
    (hx : x ∈ S) (hg : g ∈ S) (e : x * g = g * x) (d : (g.val - 1).det ≠ 0) :
    c x = x.val *ᵥ ((g.val - 1)⁻¹ *ᵥ c g) - (g.val - 1)⁻¹ *ᵥ c g := by
  have hu : IsUnit (g.val - 1).det := isUnit_iff_ne_zero.2 d
  have hv : (g.val - 1) *ᵥ ((g.val - 1)⁻¹ *ᵥ c g) = c g := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  generalize (g.val - 1)⁻¹ *ᵥ c g = v at hv ⊢
  have inj : ∀ a b : ι → F, (g.val - 1) *ᵥ a = (g.val - 1) *ᵥ b → a = b := fun a b h => by
    have := congrArg (fun w => (g.val - 1)⁻¹ *ᵥ w) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using this
  have e1 : c x + x.val *ᵥ c g = c g + g.val *ᵥ c x := by
    rw [← hc x hx g hg, ← hc g hg x hx, e]
  have hM : (g.val - 1) * x.val = x.val * (g.val - 1) := by
    simp only [sub_mul, mul_sub, one_mul, mul_one]
    rw [← Units.val_mul, ← Units.val_mul, e]
  apply inj
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec, hv, Matrix.sub_mulVec,
    Matrix.one_mulVec]
  exact sub_eq_sub_iff_add_eq_add.2 ((add_comm _ _).trans (e1.symm.trans (add_comm _ _)))
end

section
variable {α : Type} [Fintype α] [DecidableEq α] {K : Type} [Field K]

def genericMatrix₂ (α K : Type) [Field K] : Matrix α α (MvPolynomial (α × α) K) :=
  Matrix.of fun a b => X (a, b)

theorem mapMatrix_eval_genericMatrix (x : Matrix α α K) : (eval (coordM x)).mapMatrix (genericMatrix₂ α K) = x := by
  ext a b; simp [genericMatrix₂, coordM]

def genericAdjugateConj (g : Matrix α α K) : Matrix α α (MvPolynomial (α × α) K) :=
  genericMatrix₂ α K * g.map C * (genericMatrix₂ α K).adjugate

def genericAdjugateConjEntries (g : Matrix α α K) : α × α → MvPolynomial (α × α) K := fun ij => genericAdjugateConj g ij.1 ij.2

theorem pmap_genericAdjugateConjEntries (g x : Matrix α α K) :
    LarsenPinkRootElements.pmap (genericAdjugateConjEntries g) (coordM x) = coordM (x * g * x.adjugate) := by
  funext ij
  have e2 : (eval (coordM x)).mapMatrix (g.map C) = g := by ext a b; simp
  have e3 : (eval (coordM x)).mapMatrix (genericAdjugateConj g) = x * g * x.adjugate := by
    rw [genericAdjugateConj, map_mul, map_mul, e2, RingHom.map_adjugate, mapMatrix_eval_genericMatrix]
  exact congrFun (congrFun e3 ij.1) ij.2

theorem adj_eq {x : GL α K} (h : x.val.det = 1) : x.val.adjugate = x⁻¹.val := by
  have h1 : x.val * x.val.adjugate = 1 := by rw [Matrix.mul_adjugate, h, one_smul]
  calc x.val.adjugate = (x⁻¹.val * x.val) * x.val.adjugate := by
        rw [← Units.val_mul, inv_mul_cancel]; simp
    _ = x⁻¹.val := by rw [mul_assoc, h1, mul_one]
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

def blockDetSubOnePoly (δ : K) : MvPolynomial ((ι ⊕ Fin 2) × (ι ⊕ Fin 2)) K :=
  ((genericMatrix₂ (ι ⊕ Fin 2) K).toBlocks₁₁ - 1).det - C δ

theorem eval_blockDetSubOnePoly (x : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) K) (δ : K) :
    eval (coordM x) (blockDetSubOnePoly δ) = (pLin x - 1).det - δ := by
  rw [blockDetSubOnePoly, map_sub, eval_C, RingHom.map_det]
  congr 2
  ext a b
  by_cases h : a = b
  · subst h; simp [pLin, Matrix.toBlocks₁₁, genericMatrix₂, coordM]
  · simp [pLin, Matrix.toBlocks₁₁, genericMatrix₂, coordM, Matrix.one_apply, h]
end

end ColumnVectorConjugation
end AutomorphyLifting.Q
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q
namespace ColumnVectorConjugation
open ClosureDimensionTranslation

section
variable {α : Type} [Fintype α] [DecidableEq α] {F : Type} [Field F]

def conjClassUnder (L : Set (GL α F)) (g : GL α F) : Set (GL α F) := (fun x => x * g * x⁻¹) '' L
def centralizerIn (L : Set (GL α F)) (g : GL α F) : Set (GL α F) := {x | x ∈ L ∧ x * g = g * x}

theorem card_split (L : Subgroup (GL α F)) (hf : (L : Set (GL α F)).Finite) (g : GL α F) :
    (L : Set (GL α F)).ncard ≤ (conjClassUnder (L : Set (GL α F)) g).ncard * (centralizerIn (L : Set (GL α F)) g).ncard := by
  obtain ⟨y, hy⟩ := LarsenPinkRootElements.LarsenPinkInequality₂.big_fibre (L : Set (GL α F)) hf (fun x => x * g * x⁻¹)
  refine hy.trans (Nat.mul_le_mul_left _ ?_)
  rcases Set.eq_empty_or_nonempty {w ∈ (L : Set (GL α F)) | w * g * w⁻¹ = y} with e | ⟨x0, hx0, e0⟩
  · rw [e]; simp
  · refine Set.ncard_le_ncard_of_injOn (fun x => x0⁻¹ * x) ?_ ?_
      (hf.subset fun x hx => hx.1)
    · rintro x ⟨hx, e1⟩
      refine ⟨mul_mem (inv_mem hx0) hx, ?_⟩
      have e2 : x * g = x0 * g * x0⁻¹ * x := by
        rw [e0, ← e1]; group
      calc x0⁻¹ * x * g = x0⁻¹ * (x * g) := mul_assoc _ _ _
        _ = x0⁻¹ * (x0 * g * x0⁻¹ * x) := by rw [e2]
        _ = g * (x0⁻¹ * x) := by group
    · exact fun a _ b _ e => mul_left_cancel e

theorem ncard_coord (S : Set (GL α F)) : (coordS S).ncard = S.ncard :=
  Set.ncard_image_of_injective _ fun _ _ e => coord_inj e
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]

theorem det_class (Ls : Subgroup (GL (ι ⊕ Fin 2) K))
    (hs : ∀ x ∈ Ls, ∃ x1 : GL ι K, x.val = affineBlockMatrix x1.val 0) {x g : GL (ι ⊕ Fin 2) K}
    (hx : x ∈ Ls) (hg : g ∈ Ls) :
    (pLin (x * g * x⁻¹).val - 1).det = (pLin g.val - 1).det := by
  obtain ⟨x1, ex⟩ := hs x hx
  obtain ⟨y1, ey⟩ := hs x⁻¹ (inv_mem hx)
  obtain ⟨g1, eg⟩ := hs g hg
  have h1 : x1.val * y1.val = 1 := by
    have h2 : x.val * x⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    have h3 := congrArg pLin h2
    rwa [ex, ey, affine_matrix_mul_eq, p_aff, p_one] at h3
  have h4 : pLin (x * g * x⁻¹).val = x1.val * g1.val * y1.val := by
    rw [Units.val_mul, Units.val_mul, ex, ey, eg, affine_matrix_mul_eq, affine_matrix_mul_eq, p_aff]
  have h5 : x1.val * g1.val * y1.val - 1 = x1.val * (g1.val - 1) * y1.val := by
    rw [mul_sub, sub_mul, mul_one, h1]
  rw [h4, h5, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h1, Matrix.det_one,
    one_mul, eg, p_aff]

theorem dim_split (hG : LarsenPinkRootElements.Geo K) [Nonempty ι] (Ls : Subgroup (GL (ι ⊕ Fin 2) K))
    (hs : ∀ x ∈ Ls, ∃ x1 : GL ι K, x.val = affineBlockMatrix x1.val 0) {a' : ℕ}
    (hi : LarsenPinkRootElements.Irr (coordS (Ls : Set (GL (ι ⊕ Fin 2) K))))
    (hd : LarsenPinkRootElements.DimLt (coordS (Ls : Set (GL (ι ⊕ Fin 2) K))) (a' + 1))
    {g : GL (ι ⊕ Fin 2) K} (hg : g ∈ Ls) (hdet : (pLin g.val - 1).det ≠ 0) :
    ∃ b e : ℕ, b + e = a' ∧ 1 ≤ e ∧
      LarsenPinkRootElements.DimLt (coordS (conjClassUnder (Ls : Set (GL (ι ⊕ Fin 2) K)) g)) (b + 1) ∧
      LarsenPinkRootElements.DimLt (coordS (centralizerIn (Ls : Set (GL (ι ⊕ Fin 2) K)) g)) (e + 1) := by
  have hdet1 : ∀ x ∈ Ls, x.val.det = 1 := by
    intro x hx
    obtain ⟨x1, e⟩ := hs x hx
    rw [e]; exact det_affine_matrix_eq_one _ _
  have him : ∀ x ∈ Ls, LarsenPinkRootElements.pmap (genericAdjugateConjEntries g.val) (coordM x.val) = coordM (x * g * x⁻¹).val := by
    intro x hx
    rw [pmap_genericAdjugateConjEntries, adj_eq (hdet1 x hx)]
    rfl
  have hY : coordS (conjClassUnder (Ls : Set (GL (ι ⊕ Fin 2) K)) g) =
      LarsenPinkRootElements.pmap (genericAdjugateConjEntries g.val) '' coordS (Ls : Set (GL (ι ⊕ Fin 2) K)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨coordM x.val, ⟨x, hx, rfl⟩, him x hx⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x * g * x⁻¹, ⟨x, hx, rfl⟩, (him x hx).symm⟩
  have hmem : ∀ {x}, x ∈ Ls → coordM x.val ∈ coordS (Ls : Set (GL (ι ⊕ Fin 2) K)) :=
    fun hx => ⟨_, hx, rfl⟩
  have hcut : LarsenPinkRootElements.DimLt (coordS (conjClassUnder (Ls : Set (GL (ι ⊕ Fin 2) K)) g)) a' := by
    have h0 := hG.cut (blockDetSubOnePoly (pLin g.val - 1).det) hi hd ⟨coordM (1 : GL (ι ⊕ Fin 2) K).val,
      hmem (one_mem Ls), by
        rw [eval_blockDetSubOnePoly, Units.val_one, p_one, sub_self, Matrix.det_zero, zero_sub]
        exact neg_ne_zero.2 hdet⟩
    refine hG.mono ?_ le_rfl h0
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hz := mul_mem (mul_mem hx hg) (inv_mem hx)
    refine ⟨fun R hR => hR _ (hmem hz), ?_⟩
    change eval (coordM (x * g * x⁻¹).val) _ = 0
    rw [eval_blockDetSubOnePoly, det_class Ls hs hx hg, sub_self]
  have hne : (coordS (conjClassUnder (Ls : Set (GL (ι ⊕ Fin 2) K)) g)).Nonempty :=
    ⟨_, ⟨1 * g * 1⁻¹, ⟨1, one_mem Ls, rfl⟩, rfl⟩⟩
  rcases a' with _ | E
  · exact absurd (hG.zero.1 hcut) hne.ne_empty
  obtain ⟨b, hb, h0, h1⟩ := LarsenPinkRootElements.LarsenPinkInequality₂.exact_dim hG hne hcut
  refine ⟨b, E + 1 - b, by omega, by omega, h1, ?_⟩
  have hd' : LarsenPinkRootElements.DimLt (coordS (Ls : Set (GL (ι ⊕ Fin 2) K))) (E + 1 - b + b + 1) := by
    rwa [show E + 1 - b + b + 1 = E + 1 + 1 by omega]
  obtain ⟨c, ⟨_, ⟨x0, hx0, rfl⟩, hc⟩, exists_place_above₆⟩ :=
    hG.fib (genericAdjugateConjEntries g.val) hi hd' (hY ▸ h0)
  have hF := exists_place_above₆ _ hc
  refine hG.mono ?_ le_rfl ((hG.image (trPoly x0⁻¹.val 1)).1 _ hF)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨coordM (x0 * x).val, ⟨hmem (mul_mem hx0 hx.1), ?_⟩, ?_⟩
  · rw [him _ (mul_mem hx0 hx.1)]
    have e : x0 * x * g * (x0 * x)⁻¹ = x0 * g * x0⁻¹ := by
      rw [mul_inv_rev, mul_assoc x0, hx.2]; group
    rw [e]
    exact (him x0 hx0).symm
  · rw [pmap_tr]
    congr 1
    rw [mul_one, ← Units.val_mul, inv_mul_cancel_left]
end

end ColumnVectorConjugation
end AutomorphyLifting.Q
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

set_option linter.unusedSectionVars false

noncomputable section
namespace AutomorphyLifting.Q
namespace ColumnVectorConjugation
open ClosureDimensionTranslation

section
variable {α : Type} [Fintype α] [DecidableEq α] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type}
  [Field K] {U : Ultrafilter ℕ} {π : (∀ j, k j) →+* K}

theorem limit_gl_congr_of_eventually_eq (h : LarsenPinkRootElements.IsUltraproduct U π) {a b : ∀ j, GL α (k j)}
    (e : ∀ᶠ j in (U : Filter ℕ), a j = b j) : seqLimitGL π a = seqLimitGL π b := by
  refine coord_inj ?_
  rw [coord_seqLimitGL, coord_seqLimitGL]
  exact (LarsenPinkRootElements.LarsenPinkInequality₂.ultralimitVec_eq_iff h _ _).2 (e.mono fun j x =>
    congrArg (fun y : GL α (k j) => fun ij : α × α => y.val ij.1 ij.2) x)

theorem upGrp_subset_upGrp {S T : ∀ j, Set (GL α (k j))} (hs : ∀ j, S j ⊆ T j) :
    upGrp U π S ⊆ upGrp U π T :=
  fun _ hx => LarsenPinkRootElements.LarsenPinkInequality₂.st_mono (fun j => Set.image_mono (hs j)) hx

theorem up_image (h : LarsenPinkRootElements.IsUltraproduct U π) (S : ∀ j, Set (GL α (k j)))
    (f : ∀ j, GL α (k j) → GL α (k j)) (f' : GL α K → GL α K)
    (hf : ∀ x : ∀ j, GL α (k j), seqLimitGL π (fun j => f j (x j)) = f' (seqLimitGL π x)) :
    upGrp U π (fun j => f j '' S j) ⊆ f' '' upGrp U π S := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := exists_lim h _ hz
  have hx : ∀ j, ∃ x : GL α (k j), a j ∈ f j '' S j → x ∈ S j ∧ f j x = a j := by
    intro j
    by_cases t : a j ∈ f j '' S j
    · obtain ⟨x, hx⟩ := t
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun x => (t x).elim⟩
  choose x hx using hx
  refine ⟨seqLimitGL π x, (seqLimitGL_mem_upGrp_iff h S x).2 (ha.mono fun j t => (hx j t).1), ?_⟩
  rw [← hf]
  exact limit_gl_congr_of_eventually_eq h (ha.mono fun j t => (hx j t).2)

theorem up_cen (h : LarsenPinkRootElements.IsUltraproduct U π) (L : ∀ j, Set (GL α (k j))) (g : ∀ j, GL α (k j)) :
    upGrp U π (fun j => centralizerIn (L j) (g j)) ⊆ centralizerIn (upGrp U π L) (seqLimitGL π g) := by
  intro z hz
  refine ⟨upGrp_subset_upGrp (fun j x hx => hx.1) hz, ?_⟩
  obtain ⟨a, ha, rfl⟩ := exists_lim h _ hz
  rw [← seqLimitGL_mul, ← seqLimitGL_mul]
  exact limit_gl_congr_of_eventually_eq h (ha.mono fun j t => t.2)
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ → Type} [∀ j, Field (k j)] {K : Type}
  [Field K]

theorem det_lim (π : (∀ j, k j) →+* K) (g : ∀ j, GL (ι ⊕ Fin 2) (k j)) :
    (pLin (seqLimitGL π g).val - 1).det = π fun j => (pLin (g j).val - 1).det := by
  let M : Matrix ι ι (∀ j, k j) := Matrix.of fun a b j => (pLin (g j).val - 1) a b
  have e1 : (fun j => (pLin (g j).val - 1).det) = M.det := by
    funext j
    have h1 := RingHom.map_det (Pi.evalRingHom k j) M
    rw [Pi.evalRingHom_apply] at h1
    rw [h1]
    congr 1
  have e2 : pLin (seqLimitGL π g).val - 1 = π.mapMatrix M := by
    ext a b
    have e3 : (fun j => (1 : Matrix ι ι (k j)) a b) = if a = b then 1 else 0 := by
      funext j
      by_cases t : a = b
      · subst t
        rw [if_pos rfl, Matrix.one_apply_eq]
        rfl
      · rw [Matrix.one_apply_ne t, if_neg t]
        rfl
    have e4 : (fun j => (pLin (g j).val - 1) a b) =
        (fun j => (g j).val (Sum.inl a) (Sum.inl b)) - fun j => (1 : Matrix ι ι (k j)) a b := rfl
    have e5 : (π.mapMatrix M) a b = π (fun j => (pLin (g j).val - 1) a b) := rfl
    have e6 : (pLin (seqLimitGL π g).val - 1) a b =
        π (fun j => (g j).val (Sum.inl a) (Sum.inl b)) - (1 : Matrix ι ι K) a b := rfl
    rw [e5, e6, e4, map_sub, e3]
    by_cases t : a = b
    · subst t
      simp
    · simp [t]
  rw [e1, RingHom.map_det, e2]

theorem card_empty [IsEmpty ι] {F : Type} [Field F] (Gh : Subgroup (GL (ι ⊕ Fin 2) F))
    (H : Set (GL ι F)) (c : GL ι F → ι → F) [Finite Gh]
    (hGh : (Gh : Set (GL (ι ⊕ Fin 2) F)) = affSet H c) : Nat.card Gh ≤ 1 := by
  have key : ∀ h ∈ Gh, h = 1 := by
    intro h hh
    have h1 : h ∈ (Gh : Set (GL (ι ⊕ Fin 2) F)) := hh
    rw [hGh] at h1
    obtain ⟨g, -, e⟩ := h1
    have e1 : g.val = 1 := by ext i; exact isEmptyElim i
    have e2 : c g = 0 := by funext i; exact isEmptyElim i
    exact Units.ext (by rw [e, e1, e2, affine_matrix_one_zero_eq_one]; rfl)
  refine Finite.card_le_one_iff_subsingleton.2 ⟨fun x y => ?_⟩
  exact Subtype.ext ((key x x.2).trans (key y y.2).symm)

theorem fin_zero {F : Type} [Field F] {Gh L0 : Subgroup (GL (ι ⊕ Fin 2) F)} {H : Set (GL ι F)}
    {c : GL ι F → ι → F} (hf : (Gh : Set (GL (ι ⊕ Fin 2) F)).Finite)
    (hGh : (Gh : Set (GL (ι ⊕ Fin 2) F)) = affSet H c)
    (hL0 : (L0 : Set (GL (ι ⊕ Fin 2) F)) = affSet H 0) :
    (L0 : Set (GL (ι ⊕ Fin 2) F)).Finite := by
  refine Set.Finite.of_finite_image (f := fun h => pLin h.val) ((hf.image fun h => pLin h.val).subset ?_) ?_
  · rintro _ ⟨h, hh, rfl⟩
    rw [hL0] at hh
    obtain ⟨g, m, e⟩ := hh
    refine ⟨affineMatrixUnit g (c g), ?_, ?_⟩
    · rw [hGh]
      exact ⟨g, m, rfl⟩
    · change pLin (affineBlockMatrix g.val (c g)) = pLin h.val
      rw [e, p_aff, p_aff]
  · intro x hx y hy e
    rw [hL0] at hx hy
    obtain ⟨g, -, eg⟩ := hx
    obtain ⟨g', -, eg'⟩ := hy
    have e' : pLin x.val = pLin y.val := e
    rw [eg, eg', p_aff, p_aff] at e'
    exact Units.ext (by rw [eg, eg', e']; rfl)

theorem conj_mem {F : Type} [Field F] {Gh : Subgroup (GL (ι ⊕ Fin 2) F)}
    {H : Set (GL ι F)} {c : GL ι F → ι → F} (hc : IsCoc H c)
    (hGh : (Gh : Set (GL (ι ⊕ Fin 2) F)) = affSet H c) {x g : GL (ι ⊕ Fin 2) F} {x1 g1 : GL ι F}
    (mx : x1 ∈ H) (mg : g1 ∈ H) (ex : x.val = affineBlockMatrix x1.val 0) (eg : g.val = affineBlockMatrix g1.val 0)
    (e : x * g = g * x) (d : (g1.val - 1).det ≠ 0) :
    negAffineTranslation ((g1.val - 1)⁻¹ *ᵥ c g1) * x * (negAffineTranslation ((g1.val - 1)⁻¹ *ᵥ c g1))⁻¹ ∈
      (Gh : Set (GL (ι ⊕ Fin 2) F)) := by
  have e1 : x1 * g1 = g1 * x1 := by
    have e2 := congrArg (fun y : GL (ι ⊕ Fin 2) F => pLin y.val) e
    simp only [Units.val_mul, ex, eg, affine_matrix_mul_eq, p_aff] at e2
    exact Units.ext (by simpa only [Units.val_mul] using e2)
  rw [hGh]
  refine ⟨x1, mx, ?_⟩
  rw [Units.val_mul, Units.val_mul, ex, negAffineTranslation_conj_affine_matrix, cob_of_comm hc mx mg e1 d]
end

end ColumnVectorConjugation
end AutomorphyLifting.Q
end
end
section

open scoped Matrix Pointwise
open MvPolynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace AutomorphyLifting.Q
open ClosureDimensionTranslation ColumnVectorConjugation

theorem propX5_of (hU1 : PropU1) (hCl : PropCl) : PropX5 := by
  intro ι _ _ k _ K _ _ _ U π H c Gh L0 L Lh ρ ρ' ε a' hUP hcoc hGh hL0 hspan hρ hε0 hε hB hB' hL
    hIrr hd hnd hnot hLh hex
  obtain ⟨g, hg, hdet⟩ := hex
  have hG : LarsenPinkRootElements.Geo K := LarsenPinkRootElements.geoT K
  have h := hUP.up
  have hN := hUP.big
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨j, hj⟩ := (hN.eventually_gt_atTop 1).exists
    haveI := hUP.fin j
    have := card_empty (Gh j) _ _ (hGh j)
    have h1 : (Nat.card (Gh j) : ℝ) ≤ 1 := by exact_mod_cast this
    exact absurd hj (not_lt.2 h1)
  obtain ⟨hA1, hA2, -, -, -⟩ := hU1 (ι ⊕ Fin 2) k K U π h
  obtain ⟨-, -, -, -, hB5⟩ := hU1 ι k K U π h
  obtain ⟨c', -, -, hsh, -⟩ := hB5 (fun j => (H j : Set (GL ι (k j)))) c hcoc
  obtain ⟨Ls, eLs⟩ := hA2 L
  have hs : ∀ x ∈ Ls, ∃ x1 : GL ι K, x.val = affineBlockMatrix x1.val 0 := by
    intro x hx
    have h1 : x ∈ upGrp U π fun j => (L j : Set (GL (ι ⊕ Fin 2) (k j))) := by
      rw [← eLs]; exact hx
    have h2 : x ∈ upGrp U π fun j => affSet (H j : Set (GL ι (k j))) 0 :=
      upGrp_subset_upGrp (fun j y hy => by rw [← hL0 j]; exact (hL j).1 hy) h1
    rw [hsh] at h2
    obtain ⟨x1, -, e⟩ := h2
    exact ⟨x1, e⟩
  have hW : coordS (Ls : Set (GL (ι ⊕ Fin 2) K)) = stGrp U π fun j => (L j : Set _) := by
    rw [eLs]; exact hA1 _
  rw [← hW] at hIrr hd
  have hgs : g ∈ Ls := by
    rw [← SetLike.mem_coe, eLs]; exact hg
  obtain ⟨b, e, hbe, he1, hdY, hdC⟩ := dim_split hG Ls hs hIrr hd hgs hdet
  obtain ⟨gj, hgj, eg⟩ := exists_lim h _ hg
  have hg1 : ∀ j, ∃ g1 : GL ι (k j), gj j ∈ L j →
      g1 ∈ (H j : Set (GL ι (k j))) ∧ (gj j).val = affineBlockMatrix g1.val 0 := by
    intro j
    by_cases t : gj j ∈ L j
    · have h1 : gj j ∈ (L0 j : Set (GL (ι ⊕ Fin 2) (k j))) := (hL j).1 t
      rw [hL0 j] at h1
      obtain ⟨g1, m, e⟩ := h1
      exact ⟨g1, fun _ => ⟨m, e⟩⟩
    · exact ⟨1, fun x => (t x).elim⟩
  choose g1 hg1 using hg1
  let t : ∀ j, GL (ι ⊕ Fin 2) (k j) := fun j => negAffineTranslation (((g1 j).val - 1)⁻¹ *ᵥ c j (g1 j))
  let Y : ∀ j, Set (GL (ι ⊕ Fin 2) (k j)) := fun j =>
    conjClassUnder (L j : Set (GL (ι ⊕ Fin 2) (k j))) (gj j) ∩ (L0 j : Set (GL (ι ⊕ Fin 2) (k j)))
  let Cc : ∀ j, Set (GL (ι ⊕ Fin 2) (k j)) := fun j =>
    (fun x => t j * x * (t j)⁻¹) '' centralizerIn (L j : Set (GL (ι ⊕ Fin 2) (k j))) (gj j) ∩
      (Gh j : Set (GL (ι ⊕ Fin 2) (k j)))
  have hgood : ∀ᶠ j in (U : Filter ℕ), gj j ∈ L j ∧ ((g1 j).val - 1).det ≠ 0 := by
    have hD : ¬ ∀ᶠ j in (U : Filter ℕ), (pLin (gj j).val - 1).det = 0 := fun hc =>
      hdet (by rw [eg, det_lim]; exact (h.2 _).2 hc)
    filter_upwards [Ultrafilter.eventually_not.2 hD, hgj] with j h1 h2
    refine ⟨h2, fun h3 => h1 ?_⟩
    rw [(hg1 j h2).2, p_aff, h3]
  have hYd : LarsenPinkRootElements.LarsenPinkInequality₂.UltrafilterExponentLe U (subgroupCardSeq Gh) (fun j => (coordS (Y j)).ncard) (ρ' * b) := by
    refine hB' b (fun j => coordS (Y j)) (fun j => Set.image_mono Set.inter_subset_right) ?_
    have h1 : upGrp U π Y ⊆ conjClassUnder (Ls : Set (GL (ι ⊕ Fin 2) K)) g := by
      refine (upGrp_subset_upGrp fun j => Set.inter_subset_left).trans ?_
      refine (up_image h (fun j => (L j : Set (GL (ι ⊕ Fin 2) (k j))))
        (fun j x => x * gj j * x⁻¹) (fun x => x * g * x⁻¹) fun x => ?_).trans ?_
      · change seqLimitGL π (x * gj * x⁻¹) = _
        rw [seqLimitGL_mul, seqLimitGL_mul, seqLimitGL_inv, eg]
      · rw [eLs]
        exact subset_rfl
    have h2 : LarsenPinkRootElements.DimLt (coordS (upGrp U π Y)) (b + 1) := hG.mono (Set.image_mono h1) le_rfl hdY
    rw [hA1] at h2
    exact h2
  have hCd : LarsenPinkRootElements.LarsenPinkInequality₂.UltrafilterExponentLe U (subgroupCardSeq Gh) (fun j => (coordS (Cc j)).ncard) (ρ * e) := by
    refine hB e (fun j => coordS (Cc j)) (fun j => Set.image_mono Set.inter_subset_right) ?_
    have h1 : upGrp U π Cc ⊆ (fun x => seqLimitGL π t * x * (seqLimitGL π t)⁻¹) ''
        centralizerIn (Ls : Set (GL (ι ⊕ Fin 2) K)) g := by
      refine (upGrp_subset_upGrp fun j => Set.inter_subset_left).trans ?_
      refine (up_image h (fun j => centralizerIn (L j : Set (GL (ι ⊕ Fin 2) (k j))) (gj j))
        (fun j x => t j * x * (t j)⁻¹) (fun x => seqLimitGL π t * x * (seqLimitGL π t)⁻¹) fun x => ?_).trans ?_
      · change seqLimitGL π (t * x * t⁻¹) = _
        rw [seqLimitGL_mul, seqLimitGL_mul, seqLimitGL_inv]
      · refine Set.image_mono ?_
        rw [eLs, eg]
        exact up_cen h _ _
    have h2 : coordS (upGrp U π Cc) ⊆ LarsenPinkRootElements.pmap (trPoly (seqLimitGL π t).val (seqLimitGL π t)⁻¹.val) ''
        coordS (centralizerIn (Ls : Set (GL (ι ⊕ Fin 2) K)) g) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := h1 hz
      refine ⟨coordM x.val, ⟨x, hx, rfl⟩, ?_⟩
      rw [pmap_tr]
      rfl
    have h3 : LarsenPinkRootElements.DimLt (coordS (upGrp U π Cc)) (e + 1) := hG.mono h2 le_rfl ((hG.image _).1 _ hdC)
    rw [hA1] at h3
    exact h3
  have hcount : ∀ᶠ j in (U : Filter ℕ), (coordS (L j : Set (GL (ι ⊕ Fin 2) (k j)))).ncard ≤
      (coordS (Y j)).ncard * (coordS (Cc j)).ncard := by
    filter_upwards [hgood] with j ⟨m, d⟩
    rw [ncard_coord, ncard_coord, ncard_coord]
    have e1 : Y j = conjClassUnder (L j : Set (GL (ι ⊕ Fin 2) (k j))) (gj j) := by
      refine Set.inter_eq_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hL j).1 (mul_mem (mul_mem hx m) (inv_mem hx))
    have e2 : Cc j = (fun x => t j * x * (t j)⁻¹) ''
        centralizerIn (L j : Set (GL (ι ⊕ Fin 2) (k j))) (gj j) := by
      refine Set.inter_eq_left.2 ?_
      rintro _ ⟨x, ⟨hx, ec⟩, rfl⟩
      have h1 : x ∈ (L0 j : Set (GL (ι ⊕ Fin 2) (k j))) := (hL j).1 hx
      rw [hL0 j] at h1
      obtain ⟨x1, m1, ex⟩ := h1
      exact conj_mem (hcoc j) (hGh j) m1 (hg1 j m).1 ex (hg1 j m).2 ec d
    have e3 : ((fun x => t j * x * (t j)⁻¹) ''
        centralizerIn (L j : Set (GL (ι ⊕ Fin 2) (k j))) (gj j)).ncard =
        (centralizerIn (L j : Set (GL (ι ⊕ Fin 2) (k j))) (gj j)).ncard :=
      Set.ncard_image_of_injective _ fun x y e' => by simpa using e'
    rw [e1, e2, e3]
    have hf : (L j : Set (GL (ι ⊕ Fin 2) (k j))).Finite := by
      have := hUP.fin j
      exact (fin_zero (Set.toFinite _) (hGh j) (hL0 j)).subset (hL j).1
    exact card_split (L j) hf (gj j)
  refine hnot (((hYd.mul hN hCd).of_le hcount).mono hN ?_)
  have h1 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  have h2 : (a' : ℝ) = b + e := by exact_mod_cast hbe.symm
  rw [h2]
  nlinarith [mul_nonneg (sub_nonneg.2 hρ.le) (sub_nonneg.2 h1)]

end AutomorphyLifting.Q

end
end
