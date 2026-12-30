import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
open Gal Matrix IsLocalRing Module
variable {m N : ℕ} {R k : Type} [CommRing R] [Field k]

theorem wt_zero (a c : Fin (m + 1)) : wt (0 : Fin m → R) a c = if c < a then 0 else 1 := by
  split_ifs with h
  · exact Finset.prod_eq_zero (Finset.mem_univ (⟨c, by omega⟩ : Fin m)) (by simp [h])
  · exact wt_of_le _ (not_lt.1 h)

theorem det_zero (X : Mat m R) : (toMat 0 X).det = ∏ a, X a a := by
  rw [det_of_upperTriangular fun a c (h : c < a) => by simp [toMat_apply, wt_zero, h]]; simp [toMat_apply]

theorem isUnit_det [IsLocalRing R] {t : Fin m → R} (ht : residue R ∘ t = 0) {X : Mat m R} (h : ∀ a, residue R (X a a) ≠ 0) : IsUnit (toMat t X).det := by
  rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, ht, det_zero]
  exact Finset.prod_ne_zero_iff.2 fun a _ => h a

def Links (f : R → k) (X : Mat m R) (β : Fin (m + 1) → R) : Prop := ∀ u, u ᵥ* toMat 0 (X.map f) = 0 → u ⬝ᵥ f ∘ β = 0 → u = 0

theorem links_of_rank (f : R → k) (U : Mat N R) (l : m + 2 ≤ N + 1) (r : (toMat 0 (U.map f)).rank = N)
    (z : f (U ((Fin.last _).castLE l) ((Fin.last _).castLE l)) = 0) :
    Links f (of fun a c : Fin (m + 1) => U (a.castSucc.castLE l) (c.castSucc.castLE l)) fun a => U (a.castSucc.castLE l) ((Fin.last _).castLE l) := by
  intro u h1 h2
  set V := toMat 0 (U.map f)
  let B : Matrix (Fin (m + 1)) (Fin (m + 2)) k := of fun a c => V (a.castSucc.castLE l) (c.castLE l)
  let I := (1 : Mat N k).submatrix id (Fin.castLE l)
  have uB : u ᵥ* B = 0 := funext fun c => by
    induction c using Fin.lastCases with
    | last => exact (Finset.sum_congr rfl fun a _ => by simp [B, V, toMat_apply, wt_zero, Fin.lt_def, a.2.not_gt]).trans h2
    | cast c => simpa [B, V, toMat_apply, wt_zero, vecMul] using congrFun h1 c
  have maps (x) (h : x ∈ B.mulVecLin.ker) : I.mulVecLin x ∈ V.mulVecLin.ker := by
    show V *ᵥ I *ᵥ x = 0
    rw [mulVec_mulVec, show V * I = V.submatrix id (Fin.castLE l) by ext; simp [I, mul_apply, one_apply]]
    ext a
    by_cases lt : a.1 < m + 1
    · exact congrFun (show B *ᵥ x = 0 from h) ⟨a, lt⟩
    refine Finset.sum_eq_zero (M := k) (s := .univ) fun (c : Fin (m + 2)) _ => ?_
    by_cases e : c.1 < a.1
    · simp [V, toMat_apply, wt_zero, Fin.lt_def, e]
    obtain rfl : c = .last _ := Fin.ext (by simp; omega)
    obtain rfl : a = (Fin.last _).castLE l := Fin.ext (by simp at e ⊢; omega)
    simp [V, toMat_apply, z]
  have a1 := LinearMap.finrank_le_finrank_of_injective (f := I.mulVecLin.restrict maps) fun x y e => Subtype.ext <| funext fun c => by
    simpa [I, mulVec, dotProduct, one_apply] using congrArg (·.1 (c.castLE l)) e
  have a2 := V.mulVecLin.finrank_range_add_finrank_ker
  have a3 := B.mulVecLin.finrank_range_add_finrank_ker
  have top : B.mulVecLin.range = ⊤ := Submodule.eq_top_of_finrank_eq (by have := B.rank_le_height; simp only [finrank_fin_fun, Matrix.rank] at *; omega)
  refine dotProduct_eq_zero _ fun x => ?_
  obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.1 top x
  rw [mulVecLin_apply, dotProduct_mulVec, uB, zero_dotProduct]

theorem Links.of_le {y z : Point R} {X : Mat m R} {β} (h : Links z.f X β) (le : y.ker ≤ z.ker) : Links y.f X β := by
  have key (z : Point R) : Links z.f X β ↔ ∀ u ∈ Univ.sol z (insert β (Set.range fun c a => toMat 0 X a c)), u = 0 := by
    let e := (Pi.basisFun R (Fin (m + 1))).constr (M' := z.k) R
    have ap (u x) : e u x = u ⬝ᵥ z.f ∘ x := by simp [e, dotProduct, Algebra.smul_def, mul_comm]; rfl
    rw [e.surjective.forall]
    refine forall_congr' fun u => ?_
    show _ ↔ (∀ x ∈ (_ : Set _), _) → _
    rw [Set.forall_mem_insert, Set.forall_mem_range, e.map_eq_zero_iff, and_comm, and_imp, funext_iff,
      show toMat 0 (X.map z.f) = (toMat 0 X).map z.f by simp [map_toMat]]
    simp only [ap]; rfl
  exact (key y).2 ((Univ.open_sol_zero (I := ⊥) Module.Finite.fg_top (by simp)).of_le bot_le le ((key z).1 h))

theorem Links.ne {f : R → k} {X : Mat m R} {β i V} (h : Links f X β) (z : f (X i i) = 0) (e : triangularAlgebraMul 0 V (X.map f + single i i 1) = 1) :
    ∑ a, wt 0 i a * V i a * f (β a) ≠ 0 := fun n => by
  have one : V i i = 1 := by
    have := congrFun₂ e i i
    rw [orderMul_apply, Fintype.sum_eq_single i fun a ne => by rw [cst_zero, if_neg (by omega)]; simp] at this
    simpa [z] using this
  have := h (toMat 0 V i) (funext fun c => ?_) n
  · simpa [toMat_apply, one] using congrFun this i
  rw [orderMul_add, ← eq_sub_iff_add_eq] at e
  show (toMat 0 V * toMat 0 (X.map f)) i c = 0
  rw [← toMat_orderMul, e]
  simp [toMat_apply, orderMul_apply, single_apply, ite_and, one_apply, one]

theorem pole [IsLocalRing R] {t : Fin m → R} (ht : residue R ∘ t = 0) {X : Mat m R} {β γ i} (hX : ∀ a, residue R (X a a) = 0 ↔ a = i)
    (hβ : Links (residue R) X β) (hγ : Links (residue R) Xᵀ γ) {R' : Type} [CommRing R'] (f : R →+* R') {s} (hs : (toMat t X).map f *ᵥ s = f ∘ β) :
    ∃ Δ u r, (toMat t X).det ∣ Δ ∧ IsUnit u ∧ f Δ * (∑ a, f (wt t (.last m) a * γ a) * s a - f r) = f (wt t (.last m) i * u) := by
  have z := (hX i).2 rfl
  obtain ⟨V, r, l⟩ : ∃ V, triangularAlgebraMul t (X + single i i 1) V = 1 ∧ triangularAlgebraMul t V (X + single i i 1) = 1 :=
    isUnit_iff_exists.1 <| (Ot.isUnit_iff t (y := X + single i i 1)).2 <| isUnit_det ht fun a => by
      obtain rfl | n := eq_or_ne i a
      · simp [z]
      · simpa [n, hX, -residue_eq_zero_iff] using n.symm
  have u1 : IsUnit ((toMat t V *ᵥ β) i) := (residue_ne_zero_iff_isUnit _).1 <| by
    simpa [mulVec, dotProduct, toMat_apply, map_wt, ht] using hβ.ne z (V := V.map (residue R))
      (by simpa [map_orderMul, ht, Matrix.map_add] using congrArg (·.map (residue R)) l)
  have u2 : IsUnit (∑ a, cst t (.last m) a i * V a i * γ a) := (residue_ne_zero_iff_isUnit _).1 <| by
    refine ne_of_eq_of_ne ?_ (hγ.ne z (V := Vᵀ.map (residue R))
      (by simpa [map_orderMul, ht, Matrix.map_add, orderMul_transpose] using congrArg (·ᵀ.map (residue R)) r))
    have this (a) : cst (0 : Fin m → ResidueField R) (.last m) a i = wt 0 i a := by
      have := a.le_last; have := i.le_last
      rw [cst_zero, wt_zero]; split_ifs <;> first | rfl | omega
    simp [map_cst, ht, this]
  have e : toMat t V * toMat t X = 1 + vecMulVec (fun a => -toMat t V a i) (Pi.single i 1) := by
    rw [orderMul_add, ← eq_sub_iff_add_eq] at l
    rw [← toMat_orderMul, l, ← toMat_one t]; ext a c
    obtain rfl | n := eq_or_ne i c <;> simp +contextual [toMat_apply, orderMul_apply, single_apply, vecMulVec_apply, one_apply, mul_add, sub_eq_add_neg, *]
  have sol (a) : f ((toMat t V *ᵥ β) a) = s a - f (toMat t V a i) * s i := by
    rw [RingHom.map_mulVec, ← hs, mulVec_mulVec, ← Matrix.map_mul, e]
    simp [mulVec, dotProduct, one_apply, vecMulVec_apply, Pi.single_apply, add_mul, Finset.sum_add_distrib, apply_ite f, sub_eq_add_neg]
  refine ⟨1 - V i i, _, ∑ a, wt t (.last m) a * γ a * (toMat t V *ᵥ β) a, Dvd.intro_left (toMat t V).det ?_, u1.mul u2, ?_⟩
  · rw [← det_mul, e, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp [toMat_apply, sub_eq_add_neg]
  simp only [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := congrArg f (wt_mul t (.last m) a i)
  simp only [map_mul, sol, toMat_apply, wt_self, map_one, map_sub] at this ⊢
  linear_combination (1 - f (V i i)) * f (γ a) * f (V a i) * s i * this

end ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
