import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.DoubleCosets
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UnipotentCocompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UnipotentOrbits
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
section
open Matrix Module
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L
section ring
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem mat_mul (g h : EvenUnitaryGroup n A) : mat (g * h) = mat g * mat h := rfl
theorem mat_one : mat (1 : EvenUnitaryGroup n A) = 1 := rfl
theorem sh_conj (M : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A) (a b : EvenUnitaryIndex n) : (EvenFormMatrix n A * M * EvenFormMatrix n A) a b = M a.swap b.swap := by
  rcases a with a | a <;> rcases b with b | b <;>
    simp [EvenFormMatrix, mul_apply, Fintype.sum_sum_type, fromBlocks, one_apply]
theorem mat_inv (g : EvenUnitaryGroup n A) : mat g⁻¹ = EvenFormMatrix n A * (mat g)ᴴ * EvenFormMatrix n A := by
  have h : mat g * EvenFormMatrix n A * (mat g)ᴴ = EvenFormMatrix n A := g.2
  have e : mat g * (EvenFormMatrix n A * (mat g)ᴴ * EvenFormMatrix n A) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, evenFormMatrix_mul_self]
  exact Matrix.inv_eq_right_inv e ▸ (by
    show ((g.1⁻¹ : GL (EvenUnitaryIndex n) A)).val = (g.1.val)⁻¹
    rw [Matrix.coe_units_inv])
theorem mat_inv_apply (g : EvenUnitaryGroup n A) (a b : EvenUnitaryIndex n) : mat g⁻¹ a b = star (mat g b.swap a.swap) := by
  rw [mat_inv, sh_conj, conjTranspose_apply]
theorem mat_mul_inv (g : EvenUnitaryGroup n A) : mat g * mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
theorem mat_inv_mul (g : EvenUnitaryGroup n A) : mat g⁻¹ * mat g = 1 := by rw [← mat_mul, inv_mul_cancel]; rfl
theorem cols (g : EvenUnitaryGroup n A) : (mat g)ᴴ * EvenFormMatrix n A * mat g = EvenFormMatrix n A := by
  have e := mat_inv_mul g
  rw [mat_inv] at e
  have : EvenFormMatrix n A * ((mat g)ᴴ * EvenFormMatrix n A * mat g) = 1 := by simpa only [Matrix.mul_assoc] using e
  calc _ = EvenFormMatrix n A * EvenFormMatrix n A * ((mat g)ᴴ * EvenFormMatrix n A * mat g) := by rw [evenFormMatrix_mul_self, Matrix.one_mul]
    _ = EvenFormMatrix n A := by rw [Matrix.mul_assoc, this, Matrix.mul_one]
theorem cols_apply (g : EvenUnitaryGroup n A) (x y : EvenUnitaryIndex n) : ∑ i, star (mat g (.inl i) x) * mat g (.inr i) y +
    ∑ i, star (mat g (.inr i) x) * mat g (.inl i) y = EvenFormMatrix n A x y := by
  have := congrFun₂ (cols g) x y
  rw [← this]
  simp [mul_apply, EvenFormMatrix, Fintype.sum_sum_type, fromBlocks, one_apply]
  rw [add_comm]
theorem wl_swap_eq_neg (l : Fin n → ℤ) (x : EvenUnitaryIndex n) : wl l x.swap = -wl l x := by
  rcases x with x | x <;> simp [wl]
theorem fil_inv {l l' : Fin n → ℤ} {g : EvenUnitaryGroup n A} (h : Fil (wl l') (wl l) (mat g)) :
    Fil (wl l) (wl l') (mat g⁻¹) := fun a b e => by
  rw [mat_inv_apply, h _ _ (by rw [wl_swap_eq_neg, wl_swap_eq_neg]; omega), star_zero]
theorem mem_unipotentRadical_iff_rad {wt : EvenUnitaryIndex n → ℤ} {x : EvenUnitaryGroup n A} : x ∈ unitaryUnipotentRadical (EvenFormMatrix n A) wt ↔ Rad wt (mat x) :=
  Subgroup.mem_subgroupOf.trans mem_unipotentRadicalGL
theorem conj_iff {l l' : Fin n → ℤ} {g : EvenUnitaryGroup n A} (h : Fil (wl l') (wl l) (mat g)) (x : EvenUnitaryGroup n A) :
    x ∈ unitaryUnipotentRadical (EvenFormMatrix n A) (wl l) ↔ g * x * g⁻¹ ∈ unitaryUnipotentRadical (EvenFormMatrix n A) (wl l') := by
  simp only [mem_unipotentRadical_iff_rad, mat_mul]
  refine ⟨fun hx => h.conj (fil_inv h) (mat_mul_inv g) hx, fun hx => ?_⟩
  have := (fil_inv h).conj (by simpa using h) (mat_inv_mul g) hx
  have e : mat g⁻¹ * (mat g * mat x * mat g⁻¹) * mat g = mat x := by
    simp only [← mat_mul]; congr 1; group
  rwa [e] at this
theorem mat_siegelLevi (a : GL (Fin n) A) : mat (mH a) = fromBlocks a.val 0 0 (a⁻¹).valᴴ := rfl
theorem mat_siegelUnipotent₂ (b : Skew n A) : mat (nH b) = fromBlocks 1 b.1 0 1 := rfl
end ring
section field
variable {K : Type} [Field K] [StarRing K] {n : ℕ}
theorem S_zero {q : Fin n → ℤ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {x y : EvenUnitaryIndex n} (hx : wl q x = 1) (hy : 0 ≤ wl q y) :
    EvenFormMatrix n K x y = 0 := by
  rcases x with x | x <;> rcases y with y | y <;> simp only [wl, Sum.elim_inl, Sum.elim_inr] at hx hy
  · simp [EvenFormMatrix]
  · have : x ≠ y := by rintro rfl; omega
    simp [EvenFormMatrix, one_apply, this]
  · have := hq x; omega
  · have := hq x; omega
theorem exists_std (q : Fin n → ℤ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (γ : EvenUnitaryGroup n K) :
    ∃ (a : GL (Fin n) K) (b : Skew n K) (l : Fin n → ℤ), Antitone l ∧ (∀ i, l i = 1 ∨ l i = 0 ∨ l i = -1) ∧
      Fil (wl l) (wl q) (mat (mH a * nH b * γ)) := by
  classical
  let X := {x // wl q x = 1}
  let Y := {x // 0 ≤ wl q x}
  let TX : EvenUnitaryGroup n K → Matrix (Fin n) X K := fun g => of fun i x => mat g (.inl i) x.1
  let TY : EvenUnitaryGroup n K → Matrix (Fin n) Y K := fun g => of fun i x => mat g (.inl i) x.1
  let BX : EvenUnitaryGroup n K → Matrix (Fin n) X K := fun g => of fun i x => mat g (.inr i) x.1
  let BY : EvenUnitaryGroup n K → Matrix (Fin n) Y K := fun g => of fun i x => mat g (.inr i) x.1
  have rel : ∀ g : EvenUnitaryGroup n K, (TX g)ᴴ * BY g = -((BX g)ᴴ * TY g) := fun g => by
    ext x y
    have := cols_apply g x.1 y.1
    rw [S_zero hq x.2 y.2] at this
    simp only [mul_apply, conjTranspose_apply, of_apply, Matrix.neg_apply, TX, BY, BX, TY]
    linear_combination this
  have relX : (TX γ)ᴴ * BX γ = -((BX γ)ᴴ * TX γ) := by
    ext x y
    exact congrFun₂ (rel γ) x ⟨y.1, by rw [y.2]; simp⟩
  set A' : Matrix _ X K := TX γ
  set C : Matrix _ X K := BX γ
  obtain ⟨G, g1, g2⟩ := ginv C
  have sk : (-(A' * G - Gᴴ * A'ᴴ + Gᴴ * (A'ᴴ * C) * G)) ∈ skewAdjoint (Matrix (Fin n) (Fin n) K) := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose]
    simp only [conjTranspose_neg, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, relX, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  let b : Skew n K := ⟨_, sk⟩
  set g := nH b * γ with hg
  have gv : mat g = fromBlocks 1 b.1 0 1 * mat γ := rfl
  have eB : ∀ i x, mat g (.inr i) x = mat γ (.inr i) x := fun i x => by
    simp [gv, mul_apply, Fintype.sum_sum_type, one_apply]
  have eT : TX g = A' + b.1 * C := by
    ext i x; simp [TX, A', C, BX, gv, mul_apply, Fintype.sum_sum_type, one_apply]
  have eC : BX g = C := by ext i x; exact eB _ _
  have k1 : TX g * G = 0 := by
    have h1 : G * (C * G) = G := by rw [← Matrix.mul_assoc, g2]
    simp only [eT, b, Matrix.add_mul, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_assoc, h1]
    abel
  have k2 : (TX g)ᴴ * BY g = 0 := by
    have h1 : TX g = TX g * (1 - G * C) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, k1]; simp
    have h2 : C * (1 - G * C) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, g1]; simp
    rw [h1, conjTranspose_mul, Matrix.mul_assoc, rel, eC, Matrix.mul_neg, ← Matrix.mul_assoc,
      ← conjTranspose_mul, h2]; simp
  have k3 : Cᴴ * TY g = 0 := by rw [← eC, ← neg_neg (_ * _), ← rel, k2, neg_zero]
  obtain ⟨a, l, h1, h2, h3, h4, h5, h6⟩ := adapted (U₁ := Submodule.span K (Set.range (TX g)ᵀ))
    (U₃ := LinearMap.ker (Matrix.toLin' Cᴴ)) (Submodule.span_le.2 (by
      rintro _ ⟨x, rfl⟩
      exact funext fun z => congrFun₂ k3 z ⟨x.1, by rw [x.2]; simp⟩))
  refine ⟨a, b, l, h1, h2, fun x y hxy => ?_⟩
  rw [mul_assoc, ← hg]
  have hy : wl q y = 1 ∨ wl q y = 0 ∨ wl q y = -1 := by
    rcases y with y | y <;> simp only [wl, Sum.elim_inl, Sum.elim_inr] <;> have := hq y <;> omega
  have mv : mat (mH a * g) = fromBlocks a.val 0 0 (a⁻¹).valᴴ * mat g := rfl
  rcases x with i | i <;> simp only [wl, Sum.elim_inl, Sum.elim_inr] at hxy <;> have := h2 i
  · have e : mat (mH a * g) (.inl i) y = (a.val *ᵥ fun k => mat g (.inl k) y) i := by
      simp [mv, mul_apply, Fintype.sum_sum_type, mulVec, dotProduct]
    rw [e]
    rcases hy with hy | hy | hy
    · exact h3 _ (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩) i (hy ▸ hxy)
    · exact h4 _ (funext fun z => congrFun₂ k3 z ⟨y, hy.ge⟩) i (hy ▸ hxy)
    · change _ < wl q y at hxy; omega
  · have e : mat (mH a * g) (.inr i) y = ∑ k, star ((a⁻¹).val k i) * mat g (.inr k) y := by
      simp [mv, mul_apply, Fintype.sum_sum_type]
    rw [e]
    change _ < wl q y at hxy
    rcases hy with hy | hy | hy
    · have := congrFun (h6 i (by omega)) ⟨y, hy⟩
      have e2 := congrArg star this
      simp only [toLin'_apply, mulVec, dotProduct, conjTranspose_apply, C, BX, of_apply, Pi.zero_apply,
        star_zero, star_sum, star_mul', star_star] at e2
      simpa [eB, mul_comm] using e2
    · have m := h5 i (by omega)
      refine Submodule.span_induction (p := fun v _ => ∑ k, star (v k) * mat g (.inr k) y = 0) ?_ (by simp) ?_ ?_ m
      · rintro _ ⟨x, rfl⟩
        have := congrFun₂ k2 x ⟨y, hy.ge⟩
        simpa [mul_apply, TX, BY] using this
      · intro u v _ _ p p'; simp [add_mul, Finset.sum_add_distrib, p, p']
      · intro c v _ p; simp [mul_assoc, ← Finset.mul_sum, p]
    · omega
end field
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L
section ring
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
def SiegelParabolicOverRing (n : ℕ) (A : Type) [CommRing A] [StarRing A] : Subgroup (EvenUnitaryGroup n A) where
  carrier := {g | ∀ i k, mat g (.inr i) (.inl k) = 0}
  one_mem' i k := by simp [mat_one]
  mul_mem' {a b} ha hb i k := by
    have ha' : ∀ i k, mat a (.inr i) (.inl k) = 0 := ha
    have hb' : ∀ i k, mat b (.inr i) (.inl k) = 0 := hb
    show (mat a * mat b) _ _ = 0
    simp [mul_apply, Fintype.sum_sum_type, ha', hb']
  inv_mem' {a} ha i k := by
    have ha' : ∀ i k, mat a (.inr i) (.inl k) = 0 := ha
    show mat a⁻¹ _ _ = 0
    rw [mat_inv_apply]; simp only [Sum.swap_inl, Sum.swap_inr]; rw [ha' k i, star_zero]
theorem mem_siegelParabolicOverRing_iff {g : EvenUnitaryGroup n A} : g ∈ SiegelParabolicOverRing n A ↔ ∀ i k, mat g (.inr i) (.inl k) = 0 := Iff.rfl
theorem siegelLevi_mem_siegelParabolicOverRing (a : GL (Fin n) A) : UnitaryLift.mH a ∈ SiegelParabolicOverRing n A := fun i k => by simp [mat_siegelLevi]
theorem siegelUnipotent_mem_siegelParabolicOverRing (b : Skew n A) : UnitaryLift.nH b ∈ SiegelParabolicOverRing n A := fun i k => by simp [mat_siegelUnipotent₂]
theorem Jn_conjTranspose_eq_self : (Jn n A).valᴴ = (Jn n A).val := by
  ext i j; rw [conjTranspose_apply, Jn_val, Jn_val]
  by_cases h : i = j.rev
  · rw [if_pos h, if_pos (by rw [h, Fin.rev_rev]), star_one]
  · rw [if_neg h, if_neg (fun e => h (by rw [e, Fin.rev_rev])), star_zero]
theorem mat_w0 : mat (w0 n A) = fromBlocks 0 (Jn n A).val (Jn n A).val 0 := by
  have : ((Jn n A)⁻¹).valᴴ = (Jn n A).val := by rw [Jn_inv_eq_self, Jn_conjTranspose_eq_self]
  rw [show w0 n A = UnitaryLift.mH (Jn n A) * wH n A from rfl, mat_mul, mat_siegelLevi, show mat (wH n A) = EvenFormMatrix n A from rfl, this, EvenFormMatrix,
    fromBlocks_multiply]
  simp
theorem mat_w0_sq : mat (w0 n A) * mat (w0 n A) = 1 := by
  have : (Jn n A).val * (Jn n A).val = 1 := by rw [← Units.val_mul, Jn_mul_self_eq_one, Units.val_one]
  rw [mat_w0, fromBlocks_multiply]; simp [this]
theorem w0_inv : (w0 n A)⁻¹ = w0 n A := by
  refine (inv_eq_of_mul_eq_one_left ?_)
  exact Subtype.ext (Units.ext mat_w0_sq)
theorem w0_triv {β : Skew n A} (h : (w0 n A)⁻¹ * UnitaryLift.nH β * w0 n A ∈ SiegelParabolicOverRing n A) : UnitaryLift.nH β = 1 := by
  have e : mat (UnitaryLift.nH β) = mat (w0 n A) * mat ((w0 n A)⁻¹ * UnitaryLift.nH β * w0 n A) * mat (w0 n A) := by
    simp only [mat_mul, w0_inv, ← Matrix.mul_assoc, mat_w0_sq, Matrix.one_mul]
    rw [Matrix.mul_assoc, mat_w0_sq, Matrix.mul_one]
  have hb : β = 0 := by
    refine Subtype.ext (Matrix.ext fun i k => ?_)
    have := congrFun₂ e (.inl i) (.inr k)
    rw [mat_siegelUnipotent₂, fromBlocks_apply₁₂] at this
    rw [this]
    simp only [mat_w0, mul_apply, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
      zero_add, add_zero, h _ _]
    simp
  subst hb
  exact Subtype.ext (Units.ext (by
    show mat (UnitaryLift.nH 0) = mat 1
    rw [mat_siegelUnipotent₂, mat_one]; simp [fromBlocks_one]))
end ring
section field
variable {K : Type} [Field K] [StarRing K] {n j : ℕ}
theorem classify (h1 : 1 ≤ j) (h2 : j ≤ n) (γ : EvenUnitaryGroup n K) : ∃ g, g * γ⁻¹ ∈ SiegelParabolicOverRing n K ∧
    ((∃ l c, Cut l c ∧ Fil (wl l) (wl (qj n j)) (mat g)) ∨
      (j = n ∧ (g ∈ SiegelParabolicOverRing n K ∨ ∃ β, g * UnitaryLift.nH β * w0 n K ∈ SiegelParabolicOverRing n K))) := by
  classical
  obtain ⟨a, b, l, an, vals, fil⟩ := exists_std (qj n j) (fun i => by unfold qj; split_ifs <;> simp) γ
  set g := UnitaryLift.mH a * UnitaryLift.nH b * γ
  refine ⟨g, by simpa [g] using mul_mem (siegelLevi_mem_siegelParabolicOverRing a) (siegelUnipotent_mem_siegelParabolicOverRing b), ?_⟩
  by_cases nc : ∃ x y, l y < l x
  · obtain ⟨x, y, hxy⟩ := nc
    set s := Finset.univ.filter fun a => l x ≤ l a
    have hs : s.Nonempty := ⟨x, by simp [s]⟩
    have m : l x ≤ l (s.max' hs) := by simpa [s] using s.max'_mem hs
    refine .inl ⟨l, s.max' hs, ⟨⟨y, not_le.1 fun h => by have := an h; omega⟩, fun u v hu hv => ?_⟩, fil⟩
    have := an hu
    have : ¬ l x ≤ l v := fun h => not_le.2 hv (s.le_max' v (by simp [s, h]))
    omega
  push_neg at nc
  let o : Fin n := ⟨0, by omega⟩
  have cst : ∀ i, l i = l o := fun i => le_antisymm (nc _ _) (nc _ _)
  have nz : ∀ i : Fin n, ¬ ((∀ k, star (mat g (.inl k) (.inl i)) * mat g (.inr k) (.inr i) = 0) ∧
      ∀ k, star (mat g (.inr k) (.inl i)) * mat g (.inl k) (.inr i) = 0) := fun i h => by
    have := cols_apply g (.inl i) (.inr i)
    simp [h.1, h.2, EvenFormMatrix] at this
  have mid : j < n → ∃ i : Fin n, qj n j i = 0 := fun h => ⟨⟨j, h⟩, by simp [qj]⟩
  have top : j = n → ∀ i : Fin n, qj n j i = 1 := fun h i => by simp [qj, h]
  rcases vals o with v | v | v
  · have e : j = n := by
      by_contra e
      obtain ⟨i, hi⟩ := mid (by omega)
      exact nz i ⟨fun k => by rw [fil (.inr k) (.inr i) (by simp [wl, cst k, v, hi]), mul_zero],
        fun k => by rw [fil (.inr k) (.inl i) (by simp [wl, cst k, v, hi]), star_zero, zero_mul]⟩
    exact .inr ⟨e, .inl fun x y => fil (.inr x) (.inl y) (by simp [wl, cst x, v, top e])⟩
  · have q : qj n j o = 1 := by simp [qj, o]; omega
    exact absurd ⟨fun k => by rw [fil (.inl k) (.inl o) (by simp [wl, cst k, v, q]), star_zero, zero_mul],
      fun k => by rw [fil (.inr k) (.inl o) (by simp [wl, cst k, v, q]), star_zero, zero_mul]⟩ (nz o)
  · have e : j = n := by
      by_contra e
      obtain ⟨i, hi⟩ := mid (by omega)
      exact nz i ⟨fun k => by rw [fil (.inl k) (.inl i) (by simp [wl, cst k, v, hi]), star_zero, zero_mul],
        fun k => by rw [fil (.inl k) (.inr i) (by simp [wl, cst k, v, hi]), mul_zero]⟩
    have z : (mat g).toBlocks₁₁ = 0 := by
      ext x y; exact fil (.inl x) (.inl y) (by simp [wl, cst x, v, top e])
    set B := (mat g).toBlocks₁₂
    set C := (mat g).toBlocks₂₁
    set D := (mat g).toBlocks₂₂
    have hg : mat g = fromBlocks 0 B C D := by rw [← z, fromBlocks_toBlocks]
    have cl := cols g
    rw [hg] at cl
    simp only [EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, zero_add, add_zero, fromBlocks_inj] at cl
    obtain ⟨-, -, c3, c4⟩ := cl
    have cb : C * Bᴴ = 1 := mul_eq_one_comm.1 c3
    have sk : -(Bᴴ * D) ∈ skewAdjoint (Matrix (Fin n) (Fin n) K) := by
      rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_neg, conjTranspose_mul,
        conjTranspose_conjTranspose, neg_neg]
      exact neg_eq_of_add_eq_zero_right c4
    refine .inr ⟨e, .inr ⟨⟨_, sk⟩, fun i k => ?_⟩⟩
    have e1 : mat (g * UnitaryLift.nH ⟨_, sk⟩) = fromBlocks 0 B C 0 := by
      rw [mat_mul, hg, mat_siegelUnipotent₂, fromBlocks_multiply]
      simp only [Matrix.mul_one, Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.mul_neg,
        ← Matrix.mul_assoc, cb, Matrix.one_mul, neg_add_cancel]
      simp
    rw [mat_mul, e1, mat_w0, fromBlocks_multiply]
    simp
end field
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
section ring
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem mat_siegelLevi_inv (a : GL (Fin n) A) : mat (UnitaryLift.mH a)⁻¹ = fromBlocks (a⁻¹).val 0 0 a.valᴴ := by
  rw [← map_inv, mat_siegelLevi, inv_inv]
theorem siegelParabolicOverRing_levi_decomposition {p : EvenUnitaryGroup n A} (hp : p ∈ SiegelParabolicOverRing n A) : ∃ a : GL (Fin n) A, a.val = (mat p).toBlocks₁₁ ∧
    (UnitaryLift.mH a)⁻¹ * p ∈ unitaryUnipotentRadical (EvenFormMatrix n A) (maximalParabolicWeight n n) := by
  have hp' : p⁻¹ ∈ SiegelParabolicOverRing n A := inv_mem hp
  have k1 : (mat p).toBlocks₁₁ * (mat p⁻¹).toBlocks₁₁ = 1 := by
    ext i k
    have := congrFun₂ (mat_mul_inv p) (.inl i) (.inl k)
    simpa [mul_apply, Fintype.sum_sum_type, hp' _ _, one_apply, toBlocks₁₁] using this
  have k2 : (mat p⁻¹).toBlocks₁₁ * (mat p).toBlocks₁₁ = 1 := mul_eq_one_comm.1 k1
  refine ⟨⟨_, _, k1, k2⟩, rfl, ?_⟩
  set q := (UnitaryLift.mH ⟨_, _, k1, k2⟩)⁻¹ * p with hq
  have qv : mat q = fromBlocks (mat p⁻¹).toBlocks₁₁ 0 0 (mat p).toBlocks₁₁ᴴ * mat p := by
    rw [hq, mat_mul, mat_siegelLevi_inv]; rfl
  have q11 : ∀ i k, mat q (.inl i) (.inl k) = (1 : Matrix (Fin n) (Fin n) A) i k := fun i k => by
    rw [qv, ← k2]; simp [mul_apply, Fintype.sum_sum_type, hp _ _, toBlocks₁₁]
  have q21 : ∀ i k, mat q (.inr i) (.inl k) = 0 := (mul_mem (inv_mem (siegelLevi_mem_siegelParabolicOverRing _)) hp : q ∈ SiegelParabolicOverRing n A)
  have u := congrFun₂ (show mat q * EvenFormMatrix n A * (mat q)ᴴ = EvenFormMatrix n A from q.2)
  refine mem_unipotentRadical_iff_rad.2 fun a b h => ?_
  rcases a with i | i <;> rcases b with k | k <;> simp only [maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr] at h
  · rw [q11]; simp [one_apply]
  · split_ifs at h <;> omega
  · rw [q21]; simp [one_apply]
  · have := u (.inr i) (.inl k)
    simp only [mul_apply, EvenFormMatrix, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, conjTranspose_apply, q11, q21, Matrix.zero_apply, one_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, star_one, star_zero, mul_one] at this
    simp only [apply_ite star, star_one, star_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at this
    simpa [one_apply] using this
theorem mH_mem_radU_iff {l : Fin n → ℤ} {a : GL (Fin n) A} : UnitaryLift.mH a ∈ unitaryUnipotentRadical (EvenFormMatrix n A) (wl l) ↔ Rad l a.val := by
  rw [mem_unipotentRadical_iff_rad]
  refine ⟨fun h i j e => by simpa [mat_siegelLevi, one_apply] using h (.inl i) (.inl j) e, fun h => ?_⟩
  have h' : Rad l (a⁻¹).val := h.inv (Units.inv_mul a)
  rintro (i | i) (j | j) e
  · simpa [mat_siegelLevi, one_apply] using h i j e
  · simp [mat_siegelLevi]
  · simp [mat_siegelLevi]
  · have := h' j i (by simp only [wl, Sum.elim_inr] at e; omega)
    simp only [mat_siegelLevi, fromBlocks_apply₂₂, conjTranspose_apply, this, one_apply, Sum.inr.injEq, eq_comm]
    split_ifs <;> simp
theorem nH_mem_radU_iff {l : Fin n → ℤ} {b : Skew n A} : UnitaryLift.nH b ∈ unitaryUnipotentRadical (EvenFormMatrix n A) (wl l) ↔ ∀ i j, l i ≤ -l j → b.1 i j = 0 := by
  rw [mem_unipotentRadical_iff_rad]
  refine ⟨fun h i j e => by simpa [mat_siegelUnipotent₂] using h (.inl i) (.inr j) e, fun h => ?_⟩
  rintro (i | i) (j | j) e
  · simp [mat_siegelUnipotent₂, one_apply]
  · simpa [mat_siegelUnipotent₂] using h i j e
  · simp [mat_siegelUnipotent₂]
  · simp [mat_siegelUnipotent₂, one_apply]
theorem siegelUnipotent_mul₂ (b b' : Skew n A) : UnitaryLift.nH b * UnitaryLift.nH b' = UnitaryLift.nH (b + b') :=
  Subtype.ext (Units.ext (by
    show mat (UnitaryLift.nH b) * mat (UnitaryLift.nH b') = mat (UnitaryLift.nH (b + b'))
    simp [mat_siegelUnipotent₂, fromBlocks_multiply, add_comm]))
theorem Cut.preserves_filtration_of_mem_radical {l : Fin n → ℤ} {c} (h : Cut l c) {p : EvenUnitaryGroup n A} (hp : p ∈ SiegelParabolicOverRing n A) (hr : p ∈ unitaryUnipotentRadical (EvenFormMatrix n A) (wl l)) :
    Fil (wl (m1 c)) (wl (m1 c)) (mat p) := by
  have r := mem_unipotentRadical_iff_rad.1 hr
  have k : ∀ a b, m0 c a < m0 c b → l a < l b := fun a b e => by
    unfold m0 at e; split_ifs at e with h1 h2 h2 <;> try simp at e
    exact h.2 b a h2 (not_le.1 h1)
  rintro (a | a) (b | b) e <;> simp only [wl, m1, Sum.elim_inl, Sum.elim_inr] at e
  · have := k a b (by omega)
    rw [r _ _ (show wl l (.inl a) ≤ wl l (.inl b) from this.le), one_apply_ne]
    rintro ⟨⟩; omega
  · have := m0_bd c a; have := m0_bd c b; omega
  · exact hp a b
  · have := k b a (by omega)
    rw [r _ _ (show wl l (.inr a) ≤ wl l (.inr b) from neg_le_neg this.le), one_apply_ne]
    rintro ⟨⟩; omega
end ring
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def iH : EvenUnitaryGroup n E →* AdelicUnitaryNN E n := mapH (φK E) φK_star
theorem mat_iH (g : EvenUnitaryGroup n E) : mat (iH g) = (mat g).map (φK E) := rfl
theorem φK_inj : Function.Injective (φK E) := (φK E).injective
theorem iH_inj : Function.Injective (iH (E := E) (n := n)) := fun g h e => Subtype.ext (Units.ext (by
  ext a b; exact φK_inj (congrFun₂ (congrArg (fun g => mat g) e) a b)))
theorem iH_mem (g : EvenUnitaryGroup n E) : iH g ∈ ΓH E n := mem_ΓU.2 ⟨g.1, rfl⟩
theorem mem_ΓH {g : AdelicUnitaryNN E n} : g ∈ ΓH E n ↔ ∃ h, iH h = g := by
  refine ⟨fun hg => ?_, fun ⟨h, e⟩ => e ▸ iH_mem h⟩
  obtain ⟨γ, e⟩ := mem_ΓU.1 hg
  have hm : γ.val * EvenFormMatrix n E * γ.valᴴ = EvenFormMatrix n E := by
    have h2 : g.1.val * EvenFormMatrix n (AdeleRingProduct E) * g.1.valᴴ = EvenFormMatrix n (AdeleRingProduct E) := g.2
    rw [← e] at h2
    refine Matrix.ext fun a b => φK_inj ?_
    have := congrFun₂ h2 a b
    rw [show (GeneralLinearGroup.map (φK E) γ).val = γ.val.map (φK E) from rfl, ← conjTranspose_map _ φK_star,
      ← evenFormMatrix_map (φK E), ← Matrix.map_mul, ← Matrix.map_mul] at this
    simpa using this
  exact ⟨⟨γ, hm⟩, Subtype.ext e⟩
theorem rationalEmbedding_mem_siegelParabolic_iff {h : EvenUnitaryGroup n E} : iH h ∈ SiegelParabolicOverRing n (AdeleRingProduct E) ↔ h ∈ SiegelParabolicOverRing n E := by
  simp only [mem_siegelParabolicOverRing_iff, mat_iH, map_apply]
  exact forall₂_congr fun i k => ⟨fun e => φK_inj (by rw [e, map_zero]), fun e => by rw [e, map_zero]⟩
theorem mem_PΓ {γ : ΓH E n} : γ ∈ PΓ E n ↔ γ.1 ∈ SiegelParabolicOverRing n (AdeleRingProduct E) := by
  have : {γ : ΓH E n | (mat γ.1).toBlocks₂₁ = 0} = ((SiegelParabolicOverRing n (AdeleRingProduct E)).comap (ΓH E n).subtype : Set (ΓH E n)) := by
    ext γ
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, Subgroup.mem_comap, Subgroup.coe_subtype, mem_siegelParabolicOverRing_iff]
    constructor
    · intro h i k; exact congrFun₂ h i k
    · intro h; exact Matrix.ext fun i k => h i k
  rw [PΓ, this, Subgroup.closure_eq]; rfl
theorem iH_w0 : iH (w0 n E) = w0 n (AdeleRingProduct E) := Subtype.ext (Units.ext (by
  show mat (iH (w0 n E)) = mat (w0 n (AdeleRingProduct E))
  rw [mat_iH, mat_w0, mat_w0, fromBlocks_map, Matrix.map_zero _ (map_zero _), ← map_antidiagonalMatrix (φK E)]; rfl))
theorem rationalEmbedding_siegelUnipotent (b : Skew n E) : iH (UnitaryLift.nH b) = UnitaryLift.nH ⟨b.1.map (φK E), by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose, ← conjTranspose_map _ φK_star, ← Matrix.map_neg _ (map_neg _),
      show b.1ᴴ = -b.1 from b.2]⟩ := Subtype.ext (Units.ext (by
  show mat (iH _) = mat _
  rw [mat_iH, mat_siegelUnipotent₂, mat_siegelUnipotent₂, fromBlocks_map]; simp))
theorem rationalEmbedding_siegelLevi (a : GL (Fin n) E) : iH (UnitaryLift.mH a) = UnitaryLift.mH (GeneralLinearGroup.map (φK E) a) :=
  Subtype.ext (Units.ext (by
    show mat (iH _) = mat _
    rw [mat_iH, mat_siegelLevi, mat_siegelLevi, fromBlocks_map, Matrix.map_zero _ (map_zero _), conjTranspose_map _ φK_star,
      ← map_inv]; rfl))
theorem mem_radical_iff_rational_conj_mem {l l' : Fin n → ℤ} {g : EvenUnitaryGroup n E} (h : Fil (wl l') (wl l) (mat g)) (x : AdelicUnitaryNN E n) :
    x ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl l) ↔ iH g * x * (iH g)⁻¹ ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl l') :=
  conj_iff (g := iH g) (by rw [mat_iH]; exact h.map _) x
theorem rad_iff_mem_adelicRadical {ι : Type} [Fintype ι] [DecidableEq ι] {wt : ι → ℤ} {g : AutomorphicRepresentationsGL.GA E ι} :
    Rad wt (jG g).val ↔ g ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E ι wt := by
  rw [AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  constructor
  · intro h
    exact ⟨fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eC w), h.map (RingHom.snd _ _)⟩
  · rintro ⟨h1, h2, h3⟩ a b e
    refine LocalHarmonicAnalysis.FlathNumberField.adele_ext_of_components (fun w => ?_) (fun w => ?_) (fun v => ?_)
    · have := h1 w a b e
      change (g.1.1 w).val a b = _
      rw [this, one_apply, one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eR w), map_one, map_zero]
    · have := h2 w a b e
      change (g.1.2 w).val a b = _
      rw [this, one_apply, one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eC w), map_one, map_zero]
    · have := h3 a b e
      change AutomorphicRepresentationsGL.ev v (g.2.val a b) = _
      rw [this, one_apply, one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eV v), apply_ite (AutomorphicRepresentationsGL.ev v), map_one, map_zero, map_one,
        map_zero]
theorem adelicSiegelLevi_mem_radical_iff {l : Fin n → ℤ} {a : LA E n} : mA a ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl l) ↔ a ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) l :=
  mH_mem_radU_iff.trans rad_iff_mem_adelicRadical
theorem mA_eq_mH_jG (a : LA E n) : (mA a : AdelicUnitaryNN E n) = UnitaryLift.mH (jG a) := rfl
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def MaximalParabolicRadical₃ (c : Fin n) : Subgroup (AutomorphicRepresentationsGL.G1 E (Fin n)) := (AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) (m0 c)).subgroupOf _
theorem Rc_eq (c : Fin n) : MaximalParabolicRadical₃ (E := E) c = LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ n E (m0 c) := by
  ext u; exact (Subgroup.mem_subgroupOf.trans rad_iff_mem_adelicRadical.symm).trans LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL.symm
theorem exists_quotientMeasure_maximalParabolicRadical (c : Fin n) : ∃ ν F, IsQ (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (MaximalParabolicRadical₃ (E := E) c) ν F := by
  rw [Rc_eq]; exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.quot _
theorem Rc_mem_𝒩 {c : Fin n} (h : ∃ b, c < b) : MaximalParabolicRadical₃ (E := E) c ∈ AutomorphicRepresentationsGL.𝒩 E (Fin n) := ⟨c, h, rfl⟩
theorem cut_mono {l : Fin n → ℤ} {c} (h : Cut l c) : ∀ a b, l a ≤ l b → m0 c a ≤ m0 c b := fun a b e => by
  unfold m0; split_ifs with h1 h2 <;> try simp
  exact absurd (h.2 a b h1 (not_le.1 h2)) (not_lt.2 e)
theorem rad_m1 {A : Type} [CommRing A] {c : Fin n} {x : Matrix (Fin n) (Fin n) A} : Rad (m1 c) x ↔ Rad (m0 c) x :=
  ⟨fun h a b e => h a b (by simp [m1]; omega), fun h a b e => h a b (by simp [m1] at e; omega)⟩
theorem U_le (c : Fin n) : SiegelUnipotentRadical n (AdeleRingProduct E) ≤ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl (m1 c)) := fun g hg =>
  mem_unipotentRadical_iff_rad.2 (EisensteinContinuation.L.UnipotentRadical.mono' (mem_unipotentRadical_iff_rad.1 hg) (by
    rintro (a | a) (b | b) h <;> simp [maximalParabolicWeight, wl, m1] at h ⊢
    have := m0_bd c a; have := m0_bd c b; omega))
theorem mem_siegelParabolicOverRing_of_mem_radical {c : Fin n} {v : AdelicUnitaryNN E n} (h : v ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl (m1 c))) : v ∈ SiegelParabolicOverRing n (AdeleRingProduct E) := fun i k => by
  have := mem_unipotentRadical_iff_rad.1 h (.inr i) (.inl k) (by
    simp only [wl, m1, Sum.elim_inl, Sum.elim_inr]; have := m0_bd c i; have := m0_bd c k; omega)
  simpa using this
theorem dec {c : Fin n} {v : AdelicUnitaryNN E n} (h : v ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl (m1 c))) :
    ∃ x : GL (Fin n) (AdeleRingProduct E), Rad (m0 c) x.val ∧ ∃ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), v = UnitaryLift.mH x * u := by
  obtain ⟨a, ha, hu⟩ := siegelParabolicOverRing_levi_decomposition (mem_siegelParabolicOverRing_of_mem_radical h)
  refine ⟨a, fun i k e => ?_, _, hu, by group⟩
  rw [ha]
  simpa [one_apply, toBlocks₁₁] using mem_unipotentRadical_iff_rad.1 h (.inl i) (.inl k) (by simp only [wl, m1, Sum.elim_inl]; omega)
theorem mH_conj_mem_UH (a : GL (Fin n) (AdeleRingProduct E)) {u : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) :
    UnitaryLift.mH a * u * (UnitaryLift.mH a)⁻¹ ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
  obtain ⟨b, hb⟩ := rad_maximalParabolicWeight_iff.1 (mem_unipotentRadical_iff_rad.1 hu)
  have ai : a.val * (a⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have ai' : (a⁻¹).valᴴ * a.valᴴ = 1 := by rw [← conjTranspose_mul, ai, conjTranspose_one]
  refine mem_unipotentRadical_iff_rad.2 (rad_maximalParabolicWeight_iff.2 ⟨a.val * b * a.valᴴ, ?_⟩)
  rw [mat_mul, mat_mul, mat_siegelLevi, mat_siegelLevi_inv, hb, fromBlocks_multiply, fromBlocks_multiply]
  rw [Matrix.coe_units_inv] at ai ai'
  simp [ai, ai', Matrix.mul_assoc]
theorem exists_isCompact_rational_mul_radical_GL (wt : Fin n → ℤ) : ∃ K1 : Set (GL (Fin n) (AdeleRingProduct E)), IsCompact K1 ∧
    ∀ x : GL (Fin n) (AdeleRingProduct E), Rad wt x.val → ∃ ρ : GL (Fin n) E, Rad wt ρ.val ∧
      GeneralLinearGroup.map (φK E) ρ * x ∈ K1 := by
  obtain ⟨C, c1, c3⟩ := LocalHarmonicAnalysis.FlathNumberField.cocompact_field_in_adeles (K := E)
  obtain ⟨K1, k1, l1⟩ := WhittakerFunctionals.cpt_GL (ι := Fin n) ((c1.insert 0).insert 1)
  refine ⟨K1, k1, fun x rg => ?_⟩
  obtain ⟨γ, h1, h2⟩ := WhittakerFunctionals.rad_reduce (φK E) c3 wt rg (∑ a, ∑ b, (wt a - wt b).toNat)
  let γ' : GL (Fin n) E := GeneralLinearGroup.mkOfDetNeZero γ (by rw [h1.det]; exact one_ne_zero)
  refine ⟨γ', h1, l1 _ ((h1.map _).mul rg).det fun a b => ?_⟩
  show (γ.map (φK E) * x.val) a b ∈ _
  by_cases h : wt b < wt a
  · refine .inr (.inr (h2 a b h ((Int.self_le_toNat _).trans (Int.ofNat_le.2 ?_))))
    exact (Finset.single_le_sum (f := fun b => (wt a - wt b).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, (wt a - wt b).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
  · rw [((h1.map _).mul rg) a b (not_lt.1 h), one_apply]; split_ifs <;> simp
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem φK_half : φK E 2⁻¹ * 2 = 1 := by
  rw [← map_ofNat (φK E) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
theorem skew_closed : IsClosed {M : Matrix (Fin n) (Fin n) (AdeleRingProduct E) | Mᴴ = -M} :=
  isClosed_eq continuous_id.matrix_conjTranspose continuous_neg
theorem U_cocpt : ∃ K2 : Set (AdelicUnitaryNN E n), IsCompact K2 ∧ ∀ l : Fin n → ℤ, ∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E),
    u ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl l) → ∃ β : Skew n E, UnitaryLift.nH β ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (wl l) ∧ iH (UnitaryLift.nH β) * u ∈ K2 := by
  classical
  obtain ⟨C, c1, c3⟩ := LocalHarmonicAnalysis.FlathNumberField.cocompact_field_in_adeles (K := E)
  have hq : ∀ x : AdeleRingProduct E, ∃ q : E, x + φK E q ∈ insert 0 C ∧ (x = 0 → q = 0) := fun x => by
    by_cases h : x = 0
    · exact ⟨0, by simp [h], fun _ => rfl⟩
    · obtain ⟨q, hq⟩ := c3 x; exact ⟨q, .inr hq, fun e => absurd e h⟩
  choose q hq q0 using hq
  have c0 := c1.insert 0
  set C' := insert 0 C ∪ ((fun x : AdeleRingProduct E => -star x) '' insert 0 C) ∪
    ((fun x : AdeleRingProduct E => φK E 2⁻¹ * (x - star x)) '' insert 0 C) with hC'
  have cc : IsCompact C' := (c0.union (c0.image (by fun_prop))).union (c0.image (by fun_prop))
  set S := {b : Skew n (AdeleRingProduct E) | ∀ i j, b.1 i j ∈ C'}
  have Sc : IsCompact S := by
    have e : Topology.IsClosedEmbedding (fun b : Skew n (AdeleRingProduct E) => b.1) := by
      refine IsClosed.isClosedEmbedding_subtypeVal ?_
      convert skew_closed (E := E) (n := n) using 1
      ext M; simp [skewAdjoint.mem_iff, star_eq_conjTranspose]
    refine e.isCompact_preimage (isCompact_pi_infinite (s := fun _ : Fin n => {r : Fin n → AdeleRingProduct E | ∀ b, r b ∈ C'})
      fun _ => isCompact_pi_infinite fun _ => cc) |>.of_isClosed_subset ?_ ?_
    · simp only [S, Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        cc.isClosed.preimage ((continuous_apply j).comp ((continuous_apply i).comp e.continuous))
    all_goals intro b hb; exact fun i j => hb i j
  refine ⟨_, Sc.image continuous_siegelUnipotent₂, fun l u hu hl => ?_⟩
  obtain ⟨b, rfl⟩ := mem_siegelRadical_iff₂.1 hu
  have pat := nH_mem_radU_iff.1 hl
  have bs : ∀ i j, star (b.1 i j) = -b.1 j i := fun i j => by
    have := congrFun₂ (show b.1ᴴ = -b.1 from b.2) j i
    simpa using this
  let M : Matrix (Fin n) (Fin n) E := fun i j => if i < j then q (b.1 i j) else if i = j then
    2⁻¹ * (q (b.1 i i) - star (q (b.1 i i))) else -star (q (b.1 j i))
  have hs2 : star (2⁻¹ : E) = 2⁻¹ := by rw [star_inv₀, star_ofNat]
  have Msk : M ∈ skewAdjoint (Matrix (Fin n) (Fin n) E) := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose]
    ext i j
    rw [conjTranspose_apply, Matrix.neg_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [M, h, h.not_gt, h.ne']
    · simp only [M, lt_irrefl, if_false, if_true, star_mul', star_sub, star_star, hs2]; ring
    · simp [M, h, h.not_gt, h.ne']
  have Msk' : M.map (φK E) + b.1 ∈ skewAdjoint (Matrix (Fin n) (Fin n) (AdeleRingProduct E)) := by
    rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_add, ← conjTranspose_map _ φK_star,
      ← star_eq_conjTranspose, skewAdjoint.mem_iff.1 Msk, show b.1ᴴ = -b.1 from b.2, Matrix.map_neg _ (map_neg _), neg_add]
  refine ⟨⟨M, Msk⟩, nH_mem_radU_iff.2 fun i j e => ?_, ?_⟩
  · rcases lt_trichotomy i j with h | rfl | h
    · simp [M, h, q0 _ (pat i j e)]
    · simp [M, q0 _ (pat i i e)]
    · simp [M, h.not_gt, h.ne', q0 _ (pat j i (by omega))]
  refine ⟨⟨_, Msk'⟩, fun i j => ?_, by rw [rationalEmbedding_siegelUnipotent, siegelUnipotent_mul₂]; rfl⟩
  show φK E (M i j) + b.1 i j ∈ C'
  rcases lt_trichotomy i j with h | rfl | h
  · refine .inl (.inl ?_)
    rw [add_comm]; simpa [M, h] using hq (b.1 i j)
  · refine .inr ⟨_, hq (b.1 i i), ?_⟩
    simp only [M, lt_irrefl, if_false, if_true, map_mul, map_sub, φK_star, star_add, bs i i]
    linear_combination (b.1 i i) * (φK_half (E := E))
  · refine .inl (.inr ⟨_, hq (b.1 j i), ?_⟩)
    have e1 : b.1 i j = -star (b.1 j i) := by rw [bs j i, neg_neg]
    simp only [M, h.not_gt, h.ne', if_false, map_neg, φK_star, star_add, e1]
    ring
def RadicalIntersection (l : Fin n → ℤ) (c : Fin n) : Subgroup (AdelicUnitaryNN E n) :=
  unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl l) ⊓ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl (m1 c))
theorem levi_mem_radicalIntersection {l : Fin n → ℤ} {c} (h : Cut l c) {x : GL (Fin n) (AdeleRingProduct E)} (hx : Rad (m0 c) x.val) :
    (UnitaryLift.mH x : AdelicUnitaryNN E n) ∈ RadicalIntersection l c :=
  ⟨mH_mem_radU_iff.2 (EisensteinContinuation.L.UnipotentRadical.mono' hx (cut_mono h)), mH_mem_radU_iff.2 (rad_m1.2 hx)⟩
theorem iH_rad {wt : EvenUnitaryIndex n → ℤ} {p : EvenUnitaryGroup n E} (h : p ∈ unitaryUnipotentRadical (EvenFormMatrix n E) wt) : iH p ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) wt :=
  mem_unipotentRadical_iff_rad.2 (by rw [mat_iH]; exact (mem_unipotentRadical_iff_rad.1 h).map _)
theorem radicalIntersection_cocompact {l : Fin n → ℤ} {c} (h : Cut l c) : ∃ K : Set (AdelicUnitaryNN E n), IsCompact K ∧ ∀ v ∈ RadicalIntersection l c,
    ∃ p ∈ SiegelParabolicOverRing n E, iH p ∈ RadicalIntersection l c ∧ iH p * v ∈ K := by
  obtain ⟨K1, k1, h1⟩ := exists_isCompact_rational_mul_radical_GL (E := E) (n := n) (m0 c)
  obtain ⟨K2, k2, h2⟩ := U_cocpt (E := E) (n := n)
  refine ⟨K2 * UnitaryLift.mH '' K1, k2.mul (k1.image continuous_siegelLevi₃), fun v hv => ?_⟩
  obtain ⟨x, hx, u, hu, rfl⟩ := dec hv.2
  obtain ⟨ρ, p1, p2⟩ := h1 x hx
  set y := GeneralLinearGroup.map (φK E) ρ * x with hy
  have ry : Rad (m0 c) y.val := (p1.map _).mul hx
  have mu : u ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl l) := (Subgroup.mul_mem_cancel_left _ (levi_mem_radicalIntersection h hx).1).1 hv.1
  have hu1 := mH_conj_mem_UH y hu
  have hu2 : UnitaryLift.mH y * u * (UnitaryLift.mH y)⁻¹ ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl l) :=
    mul_mem (mul_mem (levi_mem_radicalIntersection h ry).1 mu) (inv_mem (levi_mem_radicalIntersection h ry).1)
  obtain ⟨β, q1, q2⟩ := h2 l _ hu1 hu2
  refine ⟨UnitaryLift.nH β * UnitaryLift.mH ρ, mul_mem (siegelUnipotent_mem_siegelParabolicOverRing β) (siegelLevi_mem_siegelParabolicOverRing ρ), ?_, ?_⟩
  · rw [map_mul, rationalEmbedding_siegelLevi]
    refine mul_mem ⟨iH_rad q1, U_le c (by rw [rationalEmbedding_siegelUnipotent]; exact mem_siegelRadical_iff₂.2 ⟨_, rfl⟩)⟩ (levi_mem_radicalIntersection h (p1.map _))
  · rw [map_mul, rationalEmbedding_siegelLevi]
    refine ⟨_, q2, _, ⟨y, p2, rfl⟩, ?_⟩
    simp only [hy, map_mul]
    group
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n j : ℕ}
abbrev AdelicUnipotentRadical₃ (E : Type) [Field E] [NumberField E] [IsCMField E] (n j : ℕ) := unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (maximalParabolicWeight n j)
theorem iH_rad_iff {wt : EvenUnitaryIndex n → ℤ} {p : EvenUnitaryGroup n E} : iH p ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) wt ↔ p ∈ unitaryUnipotentRadical (EvenFormMatrix n E) wt := by
  refine ⟨fun h => mem_unipotentRadical_iff_rad.2 fun a b e => φK_inj ?_, iH_rad⟩
  have := mem_unipotentRadical_iff_rad.1 h a b e
  rw [mat_iH, map_apply] at this
  rw [this, one_apply, one_apply]; split_ifs <;> simp
def Orb {R : Type} (j : ℕ) (r : R → EvenUnitaryGroup n E) (g : EvenUnitaryGroup n E) : Set R :=
  {i | ∃ η ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n j), g * η * (r i)⁻¹ ∈ SiegelParabolicOverRing n E}
theorem Orb_eq {R : Type} {r : R → EvenUnitaryGroup n E} {g g' η : EvenUnitaryGroup n E} (hη : η ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n j))
    (h : g * η * g'⁻¹ ∈ SiegelParabolicOverRing n E) : Orb j r g = Orb j r g' := by
  ext γ
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨η⁻¹ * a, mul_mem (inv_mem hη) ha, by convert mul_mem (inv_mem h) e using 1; group⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨η * a, mul_mem hη ha, by convert mul_mem h e using 1; group⟩
def Stab (j : ℕ) (g : EvenUnitaryGroup n E) : Subgroup (AdelicUnipotentRadical₃ E n j) :=
  (((SiegelParabolicOverRing n E).comap (MulAut.conj g).toMonoidHom).map iH).subgroupOf _
theorem mem_Stab {g : EvenUnitaryGroup n E} {u : AdelicUnipotentRadical₃ E n j} : u ∈ Stab j g ↔ ∃ η, g * η * g⁻¹ ∈ SiegelParabolicOverRing n E ∧ iH η = u.1 :=
  Iff.rfl
theorem Stab_le (g : EvenUnitaryGroup n E) : Stab j g ≤ (ΓH E n).subgroupOf _ := fun x ⟨η, _, e⟩ =>
  Subgroup.mem_subgroupOf.2 (show x.1 ∈ ΓH E n by rw [show x.1 = iH η from e.symm]; exact iH_mem η)
instance (g : EvenUnitaryGroup n E) : Countable (Stab j g) := (Subgroup.inclusion_injective (Stab_le g)).countable
instance [DiscreteTopology (ΓH E n)] : DiscreteTopology ((ΓH E n).subgroupOf (AdelicUnipotentRadical₃ E n j)) :=
  DiscreteTopology.of_continuous_injective (f := fun x : (ΓH E n).subgroupOf (AdelicUnipotentRadical₃ E n j) => (⟨x.1.1, x.2⟩ : ΓH E n))
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) fun x y h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : ΓH E n => z.1) h))
instance [DiscreteTopology (ΓH E n)] (g : EvenUnitaryGroup n E) : DiscreteTopology (Stab j g) :=
  DiscreteTopology.of_continuous_injective (f := Subgroup.inclusion (Stab_le g))
    (continuous_subtype_val.subtype_mk _) (Subgroup.inclusion_injective _)
theorem reps_unique {R : Type} {r : R → EvenUnitaryGroup n E} (hR : ∀ γ, ∃! i, γ * (r i)⁻¹ ∈ SiegelParabolicOverRing n E) {i i' : R}
    (h : r i * (r i')⁻¹ ∈ SiegelParabolicOverRing n E) : i = i' :=
  (hR (r i)).unique (by simp [one_mem]) h
theorem orb_reps {R : Type} {r : R → EvenUnitaryGroup n E} (hR : ∀ γ, ∃! i, γ * (r i)⁻¹ ∈ SiegelParabolicOverRing n E) (g : EvenUnitaryGroup n E) :
    ∃ η : Orb j r g → AdelicUnipotentRadical₃ E n j, RepsOf ((ΓH E n).subgroupOf _) (Stab j g) η ∧
      ∀ i, ∃ η' ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n j), (η i).1 = iH η' ∧ g * η' * (r i.1)⁻¹ ∈ SiegelParabolicOverRing n E := by
  choose η h1 h2 using fun i : Orb j r g => i.2
  refine ⟨fun i => ⟨_, iH_rad (h1 i)⟩, ⟨fun i => iH_mem _, fun γ hγ => ?_⟩, fun i => ⟨_, h1 i, rfl, h2 i⟩⟩
  obtain ⟨η', e⟩ := mem_ΓH.1 hγ
  have m : η' ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n j) := iH_rad_iff.1 (e ▸ γ.2)
  obtain ⟨i0, k, -⟩ := hR (g * η')
  have oi : i0 ∈ Orb j r g := ⟨η', m, k⟩
  refine ⟨⟨i0, oi⟩, ⟨η' * (η ⟨i0, oi⟩)⁻¹, ?_, ?_⟩, fun i ⟨x, x1, x2⟩ => ?_⟩
  · change g * (η' * (η ⟨i0, oi⟩)⁻¹) * g⁻¹ ∈ SiegelParabolicOverRing n E
    convert mul_mem k (inv_mem (h2 ⟨i0, oi⟩)) using 1; group
  · simp [map_mul, map_inv, e]
  · have : x = η' * (η i)⁻¹ := iH_inj (x2.trans (by simp [map_mul, map_inv, e]))
    subst this
    refine Subtype.ext (reps_unique hR ?_)
    have x1' : g * (η' * (η i)⁻¹) * g⁻¹ ∈ SiegelParabolicOverRing n E := x1
    convert mul_mem (mul_mem (inv_mem (h2 i)) (inv_mem x1')) k using 1; group
def cjN (j : ℕ) (g : EvenUnitaryGroup n E) : AdelicUnipotentRadical₃ E n j →* AdelicUnitaryNN E n :=
  (MulAut.conj (iH g)).toMonoidHom.comp (Subgroup.subtype _)
theorem conjRadical_apply (g : EvenUnitaryGroup n E) (u : AdelicUnipotentRadical₃ E n j) : cjN j g u = iH g * u.1 * (iH g)⁻¹ := rfl
theorem isClosedEmbedding_conjRadical (g : EvenUnitaryGroup n E) : Topology.IsClosedEmbedding (cjN j g) :=
  ((Homeomorph.mulLeft (iH g)).trans (Homeomorph.mulRight (iH g)⁻¹)).isClosedEmbedding.comp
    (isClosed_unipotentRadical _).isClosedEmbedding_subtypeVal
theorem adelicRadical_mul_comm {c : Fin n} {x y : LA E n} (hx : x ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) (m0 c))
    (hy : y ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) (m0 c)) : x * y = y * x :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (Units.ext (by
    rw [map_mul, map_mul, Units.val_mul, Units.val_mul]
    exact rad_comm (rad_iff_mem_adelicRadical.2 hx) (rad_iff_mem_adelicRadical.2 hy)))
theorem adelicRadical_mem_normOne {c : Fin n} {x : LA E n} (hx : x ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) (m0 c)) : x ∈ AutomorphicRepresentationsGL.G1 E (Fin n) :=
  Subgroup.subset_closure (show AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet x) = 1 by rw [AutomorphicRepresentationsGL.adelicDet_eq_one_of_mem_unipotentRadical hx]; exact AutomorphicRepresentationsGL.ideleNorm_one₂)
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n j : ℕ}
abbrev IsCuspidalNormOne (c : AutomorphicRepresentationsGL.G1 E (Fin n) → ℂ) : Prop := SymplecticTransfer.Cuspidal (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) c
set_option synthInstance.maxHeartbeats 400000 in
theorem vanish [DiscreteTopology (ΓH E n)] {lam : Fin n → ℤ} {c : Fin n} (hc : Cut lam c) {g : EvenUnitaryGroup n E}
    (fil : Fil (wl lam) (wl (qj n j)) (mat g)) {ν : Measure (AdelicUnipotentRadical₃ E n j)} {F : Set (AdelicUnipotentRadical₃ E n j)}
    (hq : IsQ (ΓH E n) (AdelicUnipotentRadical₃ E n j) ν F) {f : AdelicUnipotentRadical₃ E n j → ℂ} (cf : Continuous f)
    (hf : ∀ δ ∈ Stab j g, ∀ z, f (δ * z) = f z)
    (cu : ∀ u, ∃ cc : AutomorphicRepresentationsGL.G1 E (Fin n) → ℂ, IsCuspidalNormOne cc ∧ ∀ (v : AdelicUnipotentRadical₃ E n j) (a : AutomorphicRepresentationsGL.G1 E (Fin n)),
      ∀ u' ∈ SiegelUnipotentRadical n (AdeleRingProduct E), iH g * v.1 * (iH g)⁻¹ = mA a.1 * u' → f (v * u) = cc a)
    {ι : Type} {η : ι → AdelicUnipotentRadical₃ E n j} (hr : RepsOf ((ΓH E n).subgroupOf _) (Stab j g) η)
    (hi : ∑' i, ∫⁻ z in F, ‖f (η i * z)‖ₑ ∂ν ≠ ∞) : ∑' i, ∫ z in F, f (η i * z) ∂ν = 0 := by
  have := hq.1
  have : SFinite ν := inferInstance
  set V := (RadicalIntersection lam c).comap (cjN j g) with hV
  have Vc : IsClosed (V : Set (AdelicUnipotentRadical₃ E n j)) :=
    ((isClosed_unipotentRadical _).inter (isClosed_unipotentRadical _)).preimage (isClosedEmbedding_conjRadical g).continuous
  have : LocallyCompactSpace V := locallyCompactSpace_closed_subgroup Vc
  have back : ∀ x ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl lam), (iH g)⁻¹ * x * iH g ∈ AdelicUnipotentRadical₃ E n j := fun x hx => by
    rw [AdelicUnipotentRadical₃, maximalParabolicWeight_eq_wl, mem_radical_iff_rational_conj_mem fil]; simpa [mul_assoc] using hx
  have fw : ∀ u : AdelicUnipotentRadical₃ E n j, cjN j g u ∈ unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (wl lam) := fun u =>
    (mem_radical_iff_rational_conj_mem fil _).1 (maximalParabolicWeight_eq_wl n j ▸ u.2)
  obtain ⟨K, k1, k2⟩ := radicalIntersection_cocompact (E := E) hc
  obtain ⟨νV, EV, q⟩ := WhittakerFunctionals.exists_quotient_measure_of_cocompact (Γ := Stab j g) (U := V)
    (((isClosedEmbedding_conjRadical g).comp Vc.isClosedEmbedding_subtypeVal).isCompact_preimage k1) fun u => by
      obtain ⟨p, p1, p2, p3⟩ := k2 _ u.2
      have e : cjN j g ⟨_, back _ p2.1⟩ = iH p := by simp [conjRadical_apply, mul_assoc]
      refine ⟨⟨⟨_, back _ p2.1⟩, show cjN j g _ ∈ _ from e ▸ p2⟩,
        mem_Stab.2 ⟨g⁻¹ * p * g, by simpa [mul_assoc] using p1, by simp [map_mul, map_inv]⟩, ?_⟩
      change cjN j g (_ * u.1) ∈ K
      rw [map_mul, e]; exact p3
  refine orbit_zero hq.2.1 (Stab_le g) hr q (fun δ hδ u => ?_) cf.measurable hf hi fun y => ?_
  · obtain ⟨x, x1, x2⟩ := mem_Stab.1 hδ
    have e : cjN j g δ = iH (g * x * g⁻¹) := by simp [conjRadical_apply, map_mul, map_inv, x2]
    have fl := Cut.preserves_filtration_of_mem_radical hc x1 (iH_rad_iff.1 (e ▸ fw δ))
    simp only [hV, Subgroup.mem_comap, RadicalIntersection, Subgroup.mem_inf, fw, true_and]
    rw [map_mul, map_mul, map_inv, e]
    exact mem_radical_iff_rational_conj_mem fl _
  · obtain ⟨cc, c1, c2⟩ := cu y
    obtain ⟨νR, ER, qR⟩ := exists_quotientMeasure_maximalParabolicRadical (E := E) c
    have : LocallyCompactSpace (MaximalParabolicRadical₃ (E := E) c) := by rw [Rc_eq]; infer_instance
    have := q.1; have := qR.1; have := qR.prob
    have mR : ∀ r : MaximalParabolicRadical₃ (E := E) c, (mA r.1.1 : AdelicUnitaryNN E n) ∈ RadicalIntersection lam c := fun r => levi_mem_radicalIntersection hc (rad_iff_mem_adelicRadical.2 r.2)
    let i : MaximalParabolicRadical₃ (E := E) c → V := fun r => ⟨⟨_, back _ (mR r).1⟩, by
      change cjN j g _ ∈ RadicalIntersection lam c
      simpa [conjRadical_apply, mul_assoc] using mR r⟩
    have ic : Continuous i := (((continuous_const.mul (continuous_adelicSiegelLevi₂.comp
      (continuous_subtype_val.comp continuous_subtype_val))).mul continuous_const).subtype_mk _).subtype_mk _
    have s1 : ∀ r, ∫ e in EV, f ((e * i r).1 * y) ∂νV = ∫ e in EV, f (e.1 * y) ∂νV := fun r =>
      q.integral_mul_right (f := fun e => f (e.1 * y)) (fun γ hγ u => by
        rw [Subgroup.coe_mul, mul_assoc, hf _ hγ]) (i r)
    have s2 : ∀ e : V, ∫ r in ER, f ((e * i r).1 * y) ∂νR = 0 := fun e => by
      obtain ⟨x, hx, u0, hu0, e1⟩ := dec e.2.2
      have ha : tG x ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical E (Fin n) (m0 c) := rad_iff_mem_adelicRadical.1 (by rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]; exact hx)
      rw [← c1 _ (Rc_mem_𝒩 hc.1) νR ER qR ⟨tG x, adelicRadical_mem_normOne ha⟩]
      refine integral_congr_ae (ae_of_all _ fun r => c2 _ _ _ (mH_conj_mem_UH (jG r.1.1)⁻¹ hu0) ?_)
      have cm : r.1.1 * tG x = tG x * r.1.1 := adelicRadical_mul_comm r.2 ha
      change cjN j g (e.1 * (i r).1) = mA (r.1.1 * tG x) * _
      have ei : cjN j g (i r).1 = mA r.1.1 := by simp [i, conjRadical_apply, mul_assoc]
      rw [map_mul, e1, ei, cm, map_mul, mA_eq_mH_jG (tG x), LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, mA_eq_mH_jG]
      simp only [map_inv, inv_inv]
      group
    obtain ⟨K1, a1, a2⟩ := q.2.2.2
    obtain ⟨K2, b1, b2⟩ := qR.2.2.2
    exact swap_zero (g := fun r e => f ((e * i r).1 * y)) (cf.comp ((continuous_subtype_val.comp
      (continuous_snd.mul (ic.comp continuous_fst))).mul continuous_const)) b1 b2 a1 a2 s1 s2
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
section ring
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem siegelRadical_iff_fromBlocks {M : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) A} : Rad (maximalParabolicWeight n n) M ↔ ∃ b, M = fromBlocks 1 b 0 1 := by
  have e : ∀ i : Fin n, (if (i : ℕ) < n then (1 : ℤ) else 0) = 1 := fun i => if_pos i.2
  have e' : ∀ i : Fin n, (if (i : ℕ) < n then (-1 : ℤ) else 0) = -1 := fun i => if_pos i.2
  constructor
  · intro h
    refine ⟨M.toBlocks₁₂, Matrix.ext fun a b => ?_⟩
    rcases a with a | a <;> rcases b with b | b
    · simpa [one_apply] using h (.inl a) (.inl b) (by simp [maximalParabolicWeight, e])
    · rfl
    · simpa using h (.inr a) (.inl b) (by simp [maximalParabolicWeight, e, e'])
    · simpa [one_apply] using h (.inr a) (.inr b) (by simp [maximalParabolicWeight, e'])
  · rintro ⟨b, rfl⟩ a c h
    rcases a with a | a <;> rcases c with c | c
    · simp [one_apply]
    · simp [maximalParabolicWeight, e, e'] at h
    · simp
    · simp [one_apply]
theorem mem_U {g : EvenUnitaryGroup n A} : g ∈ unitaryUnipotentRadical (EvenFormMatrix n A) (maximalParabolicWeight n n) ↔ ∃ b, UnitaryLift.nH b = g := by
  rw [mem_unipotentRadical_iff_rad, siegelRadical_iff_fromBlocks]
  constructor
  · rintro ⟨b, e⟩
    have h : mat g * EvenFormMatrix n A * (mat g)ᴴ = EvenFormMatrix n A := g.2
    rw [e] at h
    have h2 : b + bᴴ = 0 := by
      have := congrArg Matrix.toBlocks₁₁ h
      simpa [EvenFormMatrix, fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₁₁] using this
    refine ⟨⟨b, ?_⟩, Subtype.ext (Units.ext e.symm)⟩
    show star b = -b
    exact (eq_neg_of_add_eq_zero_right h2)
  · rintro ⟨b, rfl⟩
    exact ⟨b.1, rfl⟩
theorem mem_siegelParabolic_of_mem_radical {g : EvenUnitaryGroup n A} (h : g ∈ unitaryUnipotentRadical (EvenFormMatrix n A) (maximalParabolicWeight n n)) : g ∈ SiegelParabolicOverRing n A := by
  obtain ⟨b, rfl⟩ := mem_U.1 h; exact siegelUnipotent_mem_siegelParabolicOverRing b
theorem weylElement_not_mem_siegelParabolic [Nontrivial A] (hn : 1 ≤ n) : w0 n A ∉ SiegelParabolicOverRing n A := fun h => by
  have := h ⟨0, hn⟩ (Fin.rev ⟨0, hn⟩)
  rw [mat_w0, fromBlocks_apply₂₁, Jn_val, if_pos rfl] at this
  exact one_ne_zero this
end ring
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n j : ℕ}
set_option synthInstance.maxHeartbeats 400000 in
theorem ctL [DiscreteTopology (ΓH E n)] (h1 : 1 ≤ j) (h2 : j ≤ n) {R : Type} [Countable R] {r : R → EvenUnitaryGroup n E}
    (hR : ∀ γ, ∃! i, γ * (r i)⁻¹ ∈ SiegelParabolicOverRing n E) {ν : Measure (AdelicUnipotentRadical₃ E n j)} {F : Set (AdelicUnipotentRadical₃ E n j)}
    (hq : IsQ (ΓH E n) (AdelicUnipotentRadical₃ E n j) ν F) (T : EvenUnitaryGroup n E → AdelicUnipotentRadical₃ E n j → ℂ) (cT : ∀ γ, Continuous (T γ))
    (TP : ∀ p ∈ SiegelParabolicOverRing n E, ∀ γ, T (p * γ) = T γ)
    (TN : ∀ γ η (u u' : AdelicUnipotentRadical₃ E n j), u'.1 = iH η * u.1 → η ∈ unitaryUnipotentRadical (EvenFormMatrix n E) (maximalParabolicWeight n j) → T (γ * η) u = T γ u')
    (hfin : ∫⁻ u in F, ∑' i, ‖T (r i) u‖ₑ ∂ν ≠ ⊤)
    (cu : ∀ γ u, ∃ c : AutomorphicRepresentationsGL.G1 E (Fin n) → ℂ, IsCuspidalNormOne c ∧ ∀ (v : AdelicUnipotentRadical₃ E n j) (a : AutomorphicRepresentationsGL.G1 E (Fin n)),
      ∀ u' ∈ SiegelUnipotentRadical n (AdeleRingProduct E), iH γ * v.1 * (iH γ)⁻¹ = mA a.1 * u' → T γ (v * u) = c a) :
    (j < n → ∫ u in F, ∑' i, T (r i) u ∂ν = 0) ∧
    (j = n → ∫ u in F, ∑' i, T (r i) u ∂ν = T 1 1 + ∫ u, T (w0 n E)⁻¹ u ∂ν) := by
  classical
  have := hq.1
  have := hq.prob
  have : SFinite ν := inferInstance
  have ms : ∀ i : R, AEMeasurable (fun u => ‖T (r i) u‖ₑ) (ν.restrict F) := fun i =>
    (cT _).measurable.enorm.aemeasurable
  rw [lintegral_tsum ms] at hfin
  rw [integral_tsum (fun i : R => (cT _).aestronglyMeasurable) hfin]
  set a : R → ℂ := fun i => ∫ u in F, T (r i) u ∂ν with ha
  have sa : Summable a := E6.summable_of_enorm (fun i => enorm_integral_le_lintegral_enorm _) hfin
  have inv : ∀ g, ∀ δ ∈ Stab j g, ∀ z, T g (δ * z) = T g z := fun g δ hδ z => by
    obtain ⟨x, x1, x2⟩ := mem_Stab.1 hδ
    rw [← TN g x z (δ * z) (by rw [x2]; rfl) (iH_rad_iff.1 (x2 ▸ δ.2)), ← TP _ x1 g, inv_mul_cancel_right]
  have orb : ∀ g, ∃ η : Orb j r g → AdelicUnipotentRadical₃ E n j, RepsOf ((ΓH E n).subgroupOf _) (Stab j g) η ∧
      ∑' i : Orb j r g, a i = ∑' i, ∫ z in F, T g (η i * z) ∂ν ∧
      ∑' i, ∫⁻ z in F, ‖T g (η i * z)‖ₑ ∂ν ≠ ∞ := fun g => by
    obtain ⟨η, r1, r2⟩ := orb_reps (j := j) hR g
    have e : ∀ i z, T g (η i * z) = T (r i.1) z := fun i z => by
      obtain ⟨η', m, e1, e2⟩ := r2 i
      rw [← TN g η' z _ (by rw [← e1]; rfl) m, ← TP _ e2 (r i.1), inv_mul_cancel_right]
    refine ⟨η, r1, by simp only [e, ha], ?_⟩
    simp only [e]
    exact ne_top_of_le_ne_top hfin (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun i : R => ∫⁻ z in F, ‖T (r i) z‖ₑ ∂ν)
  have self : ∀ i : R, i ∈ Orb j r (r i) := fun i => ⟨1, one_mem _, by simp [one_mem]⟩
  have fib : ∀ g, {i : R | Orb j r (r i) = Orb j r g} = Orb j r g := fun g => Set.ext fun i =>
    ⟨fun h => (show Orb j r (r i) = _ from h) ▸ self i, fun ⟨η, m, e⟩ => (Orb_eq m e).symm⟩
  set b : Set R → ℂ := fun S => ∑' i : {i : R | Orb j r (r i) = S}, a i with hb
  have tot : ∑' i, a i = ∑' S, b S := by
    set e := Equiv.sigmaFiberEquiv fun i : R => Orb j r (r i)
    rw [← e.tsum_eq]
    exact (e.summable_iff.2 sa).tsum_sigma
  have bO : ∀ g, b (Orb j r g) = ∑' i : Orb j r g, a i := fun g => tsum_congr_set_coe a (fib g)
  have cls : ∀ S, b S = 0 ∨ (j = n ∧ (S = Orb j r 1 ∨ S = Orb j r (w0 n E)⁻¹)) := fun S => by
    rcases isEmpty_or_nonempty {i : R | Orb j r (r i) = S} with h | ⟨⟨i, hi⟩⟩
    · exact .inl tsum_empty
    obtain ⟨g, g1, g2⟩ := classify h1 h2 (r i)
    have e : S = Orb j r g := (show _ = S from hi).symm.trans (Orb_eq (one_mem _) (by simpa using g1)).symm
    rcases g2 with ⟨lam, c, hc, fil⟩ | ⟨e1, g2 | ⟨β, g2⟩⟩
    · obtain ⟨η, r1, r2, r3⟩ := orb g
      exact .inl (by rw [e, bO, r2]; exact vanish hc fil hq (cT g) (inv g) (cu g) r1 r3)
    · exact .inr ⟨e1, .inl (e.trans (Orb_eq (one_mem _) (by simpa using g2)))⟩
    · subst e1
      exact .inr ⟨rfl, .inr (e.trans (Orb_eq (η := UnitaryLift.nH β) (mem_U.2 ⟨β, rfl⟩) (by simpa using g2)))⟩
  rw [tot]
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · simp only [fun S => (cls S).resolve_right fun h => hj.ne h.1, tsum_zero]
  subst hj
  have ne : Orb j r 1 ≠ Orb j r (w0 j E)⁻¹ := fun e => by
    obtain ⟨i0, k, -⟩ := hR 1
    obtain ⟨η, m, k'⟩ : i0 ∈ Orb j r (w0 j E)⁻¹ := e ▸ ⟨1, one_mem _, by simpa using k⟩
    have w : (w0 j E)⁻¹ ∈ SiegelParabolicOverRing j E := by
      have k2 : r i0 ∈ SiegelParabolicOverRing j E := by simpa using inv_mem k
      convert mul_mem (mul_mem k' k2) (inv_mem (mem_siegelParabolic_of_mem_radical m)) using 1
      group
    exact weylElement_not_mem_siegelParabolic h1 (by simpa using inv_mem w)
  rw [tsum_eq_sum (s := {Orb j r 1, Orb j r (w0 j E)⁻¹}) fun S hS => (cls S).resolve_right fun h =>
    hS (by simpa using h.2), Finset.sum_pair ne, bO, bO]
  congr 1
  · obtain ⟨η, r1, r2, -⟩ := orb 1
    obtain ⟨c, -, hc⟩ := cu 1 1
    have e : ∀ u, T 1 u = c 1 := fun u => by
      simpa using hc u 1 u.1 u.2 (by simp [map_one])
    obtain ⟨i, -, hi⟩ := r1.2 1 (one_mem _)
    rw [r2, tsum_eq_single i fun i' h => absurd (hi i' ?_) h]
    · simp [e]
    · obtain ⟨x, hx⟩ : ∃ x, iH x = (η i').1 := mem_ΓH.1 (r1.1 i')
      exact mem_Stab.2 ⟨x⁻¹, by simpa using inv_mem (mem_siegelParabolic_of_mem_radical (iH_rad_iff.1 (hx ▸ (η i').2))),
        by simp [map_inv, hx]⟩
  · obtain ⟨η, r1, r2, r3⟩ := orb (w0 j E)⁻¹
    have triv : ∀ u ∈ Stab j (w0 j E)⁻¹, u = 1 := fun u hu => by
      obtain ⟨x, x1, x2⟩ := mem_Stab.1 hu
      obtain ⟨β, rfl⟩ := mem_U.1 (iH_rad_iff.1 (x2 ▸ u.2))
      have := w0_triv (by simpa using x1)
      exact Subtype.ext (by rw [← x2, this, map_one]; rfl)
    let e : Orb j r (w0 j E)⁻¹ ≃ (ΓH E j).subgroupOf (AdelicUnipotentRadical₃ E j j) :=
      Equiv.ofBijective (fun i => ⟨η i, r1.1 i⟩) ⟨fun i i' h => (r1.2 _ (r1.1 i)).unique (by simp [one_mem])
        (by rw [show η i = η i' from congrArg Subtype.val h]; simp [one_mem]), fun γ => by
          obtain ⟨i, hi, -⟩ := r1.2 _ γ.2
          exact ⟨i, Subtype.ext (mul_inv_eq_one.1 (triv _ hi)).symm⟩⟩
    rw [r2, hq.2.1.integral_eq_tsum'' _ ⟨(cT _).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_enorm, hq.2.1.lintegral_eq_tsum'', ← e.tsum_eq]; exact r3.lt_top⟩, ← e.tsum_eq]
    rfl
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def IsCuspidalLeviFunction (c : LA E n → ℂ) : Prop :=
  Continuous c ∧ (∀ γ a, c (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ γ * a) = c a) ∧ IsCuspidalNormOne (fun a : AutomorphicRepresentationsGL.G1 E (Fin n) => c a.1)
theorem integrableOn_fundamentalDomain_of_continuous {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [IsTopologicalGroup H] [T2Space H] {Γ U : Subgroup H} {ν : Measure U} {F : Set U}
    (q : IsQ Γ U ν F) {f : U → ℂ} (hf : Continuous f) : IntegrableOn f F ν := by
  have := q.1
  obtain ⟨K, k1, k2⟩ := q.2.2.2
  exact (hf.continuousOn.integrableOn_compact k1).mono_set k2
theorem isCuspidalLeviFunction_zero : IsCuspidalLeviFunction (0 : LA E n → ℂ) :=
  ⟨continuous_const, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩
theorem IsCuspidalLeviFunction.add {c c' : LA E n → ℂ} (h : IsCuspidalLeviFunction c) (h' : IsCuspidalLeviFunction c') : IsCuspidalLeviFunction (c + c') :=
  ⟨h.1.add h'.1, fun γ a => by simp [h.2.1, h'.2.1], fun U hU ν F q g => by
    have i1 := integrableOn_fundamentalDomain_of_continuous q (f := fun u => c (u.1.1 * g.1)) (h.1.comp (by fun_prop))
    have i2 := integrableOn_fundamentalDomain_of_continuous q (f := fun u => c' (u.1.1 * g.1)) (h'.1.comp (by fun_prop))
    simp only [Pi.add_apply, Subgroup.coe_mul]
    rw [integral_add i1 i2]
    have e1 := h.2.2 U hU ν F q g
    have e2 := h'.2.2 U hU ν F q g
    simp only [Subgroup.coe_mul] at e1 e2
    rw [e1, e2, add_zero]⟩
theorem IsCuspidalLeviFunction.smul {c : LA E n → ℂ} (h : IsCuspidalLeviFunction c) (z : ℂ) : IsCuspidalLeviFunction (z • c) :=
  ⟨h.1.const_smul z, fun γ a => by simp [h.2.1], fun U hU ν F q g => by
    have e1 := h.2.2 U hU ν F q g
    simp only [Pi.smul_apply, smul_eq_mul, Subgroup.coe_mul] at e1 ⊢
    rw [integral_const_mul, e1, mul_zero]⟩
theorem isCuspidalLeviFunction_of_isCusp {V : Submodule ℂ (LA E n → ℂ)} (hV : AutomorphicRepresentationsGL.IsCusp V) (h0 : AutomorphicRepresentationsGL.Cen V 0) {φ} (hφ : φ ∈ V) :
    IsCuspidalLeviFunction φ := by
  obtain ⟨-, μ, D, -, -, hc⟩ := hV
  have m : AutomorphicRepresentationsGL.res1 φ ∈ SymplecticTransfer.C2 (AutomorphicRepresentationsGL.Γ1 E (Fin n)) (AutomorphicRepresentationsGL.𝒩 E (Fin n)) μ D := hc.1.1 ⟨φ, hφ, rfl⟩
  have eq : ∀ g, φ g = φ (AutomorphicRepresentationsGL.pj g).1 := fun g => by
    rw [AutomorphicRepresentationsGL.Cen.eq h0 hφ g]; simp
  refine ⟨?_, fun γ a => ?_, m.2.2.2⟩
  · rw [show φ = fun g => AutomorphicRepresentationsGL.res1 φ (AutomorphicRepresentationsGL.pj g) from funext eq]
    exact m.1.comp AutomorphicRepresentationsGL.continuous_normOneProj
  · rw [eq, eq a, AutomorphicRepresentationsGL.normOneProj_mul, AutomorphicRepresentationsGL.normOneProj_coe ⟨_, AutomorphicRepresentationsGL.rat_mem γ⟩]
    exact m.2.1 _ ⟨γ, rfl⟩ _
def IsCuspidalSiegelSection (w : AdelicUnitaryNN E n → ℂ) : Prop := Continuous w ∧ (∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ x, w (u * x) = w x) ∧
  ∀ x, ∃ c, IsCuspidalLeviFunction c ∧ ∀ a, w (mA a * x) = (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet a) ^ ((n : ℝ) / 2) : ℝ) * c a
theorem isCuspidalSiegelSection_zero : IsCuspidalSiegelSection (0 : AdelicUnitaryNN E n → ℂ) :=
  ⟨continuous_const, fun _ _ _ => rfl, fun _ => ⟨0, isCuspidalLeviFunction_zero, fun _ => by simp⟩⟩
theorem IsCuspidalSiegelSection.add {w w' : AdelicUnitaryNN E n → ℂ} (h : IsCuspidalSiegelSection w) (h' : IsCuspidalSiegelSection w') : IsCuspidalSiegelSection (w + w') :=
  ⟨h.1.add h'.1, fun u hu x => by simp [h.2.1 u hu, h'.2.1 u hu], fun x => by
    obtain ⟨c, c1, c2⟩ := h.2.2 x
    obtain ⟨c', c1', c2'⟩ := h'.2.2 x
    exact ⟨c + c', c1.add c1', fun a => by simp [c2, c2', mul_add]⟩⟩
theorem IsCuspidalSiegelSection.smul {w : AdelicUnitaryNN E n → ℂ} (h : IsCuspidalSiegelSection w) (z : ℂ) : IsCuspidalSiegelSection (z • w) :=
  ⟨h.1.const_smul z, fun u hu x => by simp [h.2.1 u hu], fun x => by
    obtain ⟨c, c1, c2⟩ := h.2.2 x
    exact ⟨z • c, c1.smul z, fun a => by simp [c2]; ring⟩⟩
theorem isCuspidalSiegelSection_of_mem_span {S : Set (AdelicUnitaryNN E n → ℂ)} (h : ∀ w ∈ S, IsCuspidalSiegelSection w) {w} (hw : w ∈ Submodule.span ℂ S) : IsCuspidalSiegelSection w := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact isCuspidalSiegelSection_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
section
open Matrix Module NumberField MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.SiegelBruhatDecomposition
open SymplecticTransfer UnitaryLift EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev σc (E : Type) [Field E] [NumberField E] [IsCMField E] : E ≃+* E := (IsCMField.complexConj E).toRingEquiv
theorem empty_case (w : AutomorphicRepresentationsGL.RP E) : False :=
  absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
def eSf (g : LA E n) : LA E n := ((fun w => g.1.1 w, fun w => GeneralLinearGroup.map (starRingEnd ℂ) (g.1.2 w)),
  GeneralLinearGroup.map (starRingEnd (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) g.2)
theorem eSf_eSf (g : LA E n) : eSf (eSf g) = g := by
  refine Prod.ext (Prod.ext rfl (funext fun w => Units.ext (Matrix.ext fun i j => ?_))) (Units.ext (Matrix.ext fun i j => ?_))
  · simp [eSf]
  · simp [eSf]
theorem eSf_cont : Continuous (eSf : LA E n → LA E n) :=
  ((continuous_fst.comp continuous_fst).prodMk (continuous_pi fun w => (AutomorphicRepresentationsGL.glmap_cont (f := starRingEnd ℂ) Complex.continuous_conj).comp
    ((continuous_apply w).comp (continuous_snd.comp continuous_fst)))).prodMk
    ((AutomorphicRepresentationsGL.glmap_cont (f := starRingEnd (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) continuous_star).comp continuous_snd)
def eS : LA E n ≃ₜ* LA E n where
  toFun := eSf
  invFun := eSf
  left_inv := eSf_eSf
  right_inv := eSf_eSf
  map_mul' a b := Prod.ext (Prod.ext rfl (funext fun w => map_mul _ _ _)) (map_mul _ _ _)
  continuous_toFun := eSf_cont
  continuous_invFun := eSf_cont
theorem along_leviConjugation : AutomorphicRepresentationsGL.Along (σc E) (eS : LA E n ≃ₜ* LA E n) := by
  refine ⟨fun γ => Prod.ext (Prod.ext (funext fun w => (empty_case w).elim) (funext fun w => Units.ext
    (Matrix.ext fun i j => ?_))) (Units.ext (Matrix.ext fun i j => ?_)), starRingAut, continuous_star, fun a => ?_,
    fun h => Prod.ext (Prod.ext (funext fun w => (empty_case w).elim) (funext fun w => Units.ext
    (Matrix.ext fun i j => ?_))) rfl⟩
  · show starRingEnd ℂ (AutomorphicRepresentationsGL.coE w (γ.val i j)) = AutomorphicRepresentationsGL.coE w (σc E (γ.val i j))
    exact (IsCMField.complexEmbedding_complexConj E _ _).symm
  · show starRingEnd (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((1 : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j) = (1 : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j
    rw [one_apply]; split_ifs <;> simp
  · exact (cA E).ext a
  · show starRingEnd ℂ ((1 : Matrix (Fin n) (Fin n) ℂ) i j) = (1 : Matrix (Fin n) (Fin n) ℂ) i j
    rw [one_apply]; split_ifs <;> simp
theorem leviConjugation_eq : (eS : LA E n ≃ₜ* LA E n) = AutomorphicRepresentationsGL.cjE (σc E) := along_leviConjugation.eq
theorem gl_map_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (x : GL ι A) :
    GeneralLinearGroup.map f (GeneralLinearGroup.map g x) = GeneralLinearGroup.map (f.comp g) x := Units.ext rfl
theorem leviInvolution_eq_star_conj (a : LA E n) : stA a = AutomorphicRepresentationsGL.adelicOuterInvolution (eS a) := by
  refine Prod.ext (Prod.ext (funext fun w => (empty_case w).elim) (funext fun w => ?_)) ?_
  · show GeneralLinearGroup.map (LocalHarmonicAnalysis.FlathNumberField.eC w) (GeneralLinearGroup.map (starRingEnd (AdeleRingProduct E)) (starGL (jG a))) =
      starGL (GeneralLinearGroup.map (starRingEnd ℂ) (a.1.2 w))
    rw [gl_map_map, show (LocalHarmonicAnalysis.FlathNumberField.eC w).comp (starRingEnd (AdeleRingProduct E)) = (starRingEnd ℂ).comp (LocalHarmonicAnalysis.FlathNumberField.eC w) from
      RingHom.ext fun x => eC_map_star w x, ← gl_map_map, map_starGL, map_starGL]; rfl
  · show GeneralLinearGroup.map (RingHom.snd _ _) (GeneralLinearGroup.map (starRingEnd (AdeleRingProduct E)) (starGL (jG a))) =
      starGL (GeneralLinearGroup.map (starRingEnd (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a.2)
    rw [gl_map_map, show (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comp (starRingEnd (AdeleRingProduct E)) =
      (starRingEnd (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).comp (RingHom.snd _ _) from RingHom.ext fun x => rfl, ← gl_map_map, map_starGL,
      map_starGL]; rfl
theorem eS_scA_aI_eq_self (t : ℝ) : (eS : LA E n ≃ₜ* LA E n) (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) := by
  show eSf _ = _
  refine Prod.ext (Prod.ext rfl (funext fun w => Units.ext (Matrix.ext fun i j => ?_))) (Units.ext (Matrix.ext fun i j => ?_))
  · simp only [eSf, AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI]
    simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, diagonal_apply]
    split_ifs <;> simp [← Complex.ofReal_exp]
  · simp only [eSf, AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI]
    simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, diagonal_apply]
theorem isCuspidalLeviFunction_comp_leviInvolution (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (h0 : AutomorphicRepresentationsGL.Cen π.1 0) {φ} (hφ : φ ∈ π.1) : IsCuspidalLeviFunction fun a => φ (stA a) := by
  set V' := (π.1.map (LinearMap.funLeft ℂ ℂ AutomorphicRepresentationsGL.adelicOuterInvolution)).map
    (LinearMap.funLeft ℂ ℂ (AutomorphicRepresentationsGL.cjE (σc E) : LA E n ≃ₜ* LA E n)) with hV'
  have hc : AutomorphicRepresentationsGL.IsCusp V' := AutomorphicRepresentationsGL.isCusp_map_adelicTransport (σc E) (AutomorphicRepresentationsGL.isCusp_star π.2)
  have c0 : AutomorphicRepresentationsGL.Cen V' 0 := by
    rintro _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩ t g
    simp only [LinearMap.funLeft_apply, map_mul]
    rw [← leviConjugation_eq, eS_scA_aI_eq_self, AutomorphicRepresentationsGL.adelicOuterInvolution_mul, AutomorphicRepresentationsGL.adelicOuterInvolution_adelicScalar, ← AutomorphicRepresentationsGL.aI_neg_eq_inv, h0 ψ hψ]
    simp
  refine isCuspidalLeviFunction_of_isCusp hc c0 ⟨_, ⟨φ, hφ, rfl⟩, ?_⟩
  funext a
  simp only [LinearMap.funLeft_apply]
  rw [leviInvolution_eq_star_conj, leviConjugation_eq]
end UnitaryWhittaker.SiegelBruhatDecomposition
end
end
