import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.CyclicCocycles
import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.Gal.Det
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module MatrixVectorAlgebra Finset
variable {n : ℕ} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R] {s : Bool}

def tail (j : Fin n) (y : Mat n R) : R := ∏ i : Fin (n + 1) with j.1 + 1 < i.1, y i i
theorem tail_mul (j) (x y : Mat n R) : tail j (triangularAlgebraMul 0 x y) = tail j x * tail j y := by simp only [tail, triangularAlgebraMul_zero_apply_diag, prod_mul_distrib]
@[simp] theorem tail_one (j) : tail j (1 : Mat n R) = 1 := by simp [tail]
@[simps] def toEl (a : MatrixVectorAlgebra n R) : El n R := ⟨a.y, fun j => a.u j * tail j a.y⟩
theorem toEl_mk_zero (k : Mat n R) : toEl (.mk k 0) = ⟨k, 0⟩ := by ext <;> simp
@[simp] theorem toEl_one_eq_one : toEl (1 : MatrixVectorAlgebra n R) = 1 := toEl_mk_zero 1
theorem toEl_map_comm (f : R →+* R') (a : MatrixVectorAlgebra n R) : toEl (a.map f) = (toEl a).map f := by ext <;> simp [tail]
theorem toEl_mul_eq_gmul (a c : MatrixVectorAlgebra n R) : toEl (a * c) = groupLaw₂ 0 (toEl a) (toEl c) := by
  refine El.ext rfl (funext fun j => ?_)
  have (y : Mat n R) : minor 0 j y = y j.succ j.succ * tail j y := by
    rw [minor_zero, tail, ← prod_insert (f := fun i => y i i) (by simp)]
    congr 1; ext i; simp [Fin.ext_iff]; omega
  simp only [groupLaw₂, toEl_e, toEl_y, mul_y, mul_u, tail_mul, this, defect_zero, prod_mul_distrib]
  simp only [tail, Pi.zero_apply]; ring
theorem eq_of_toEl_eq_of_isUnit_tail {a c : MatrixVectorAlgebra n R} (u : ∀ j, IsUnit (tail j c.y)) (e : toEl a = toEl c) : a = c := by
  have : a.y = c.y := congrArg El.y e
  exact MatrixVectorAlgebra.ext this fun j => (u j).mul_right_cancel (by simpa [this] using congrArg (·.e j) e)

def fl (k : Mat n R) : MatrixVectorAlgebra n R := .mk k 0
def fli (k : Mat n R) : MatrixVectorAlgebra n R := .mk (uinv 0 k) 0
theorem flagInv_mul_flag {k : Mat n R} (h : IsUni s k) :
    fli k * fl k = 1 ∧ fl k * fli k = 1 ∧ ∀ a, fli k * (fl k * a) = a ∧ fl k * (fli k * a) = a := by
  have : fli k * fl k = 1 ∧ fl k * fli k = 1 := by
    constructor <;> refine eq_of_toEl_eq_of_isUnit_tail (by simp) ?_ <;> simp only [toEl_mul_eq_gmul, fl, fli, toEl_mk_zero, toEl_one_eq_one, h.uinv 0]
  simp [← mul_assoc, this]
theorem uconj_toEl_eq_toEl_conj (k : Mat n R) (a) : unipotentConj 0 k (toEl a) = toEl (fli k * a * fl k) := by simp only [toEl_mul_eq_gmul, fl, fli, toEl_mk_zero, unipotentConj]
theorem flag_map₂ (f : R →+* R') (k : Mat n R) : fl (k.map f) = (fl k).map f := by ext <;> simp [fl]

theorem dualNumber_conj_flag {k : Mat n R} {k'} (h : IsUni s k) (h' : IsUni s k') {κ m M} (e : fl k' = du (fl k) κ) (hM : M = (κ + fl k * m) * fli k) (x H) :
    fli k' * du x H * fl k' =
      du (fli k * x * fl k) (m * (fli k * x * fl k) - fli k * x * fl k * m + fli k * (H - (M * x - x * M)) * fl k) := by
  refine .trans ?_ ((flagInv_mul_flag h').2.2 _).1
  rw [mul_assoc, e, dualElement_mul, dualElement_mul]
  congr 2 <;> simp only [hM, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, flagInv_mul_flag h, mul_one]
  abel

theorem commutator_u_eq_zero {a c : MatrixVectorAlgebra n R} (ha : a.y ∈ tri n R s) (hc : c.y ∈ tri n R s) (j) : (a * c - c * a).u j = 0 := by
  have := Fin.castSucc_lt_succ (i := j)
  cases s
  · simp [ha j.castSucc j.succ this, hc j.castSucc j.succ this]; ring
  · simp [ha j.succ j.castSucc this, hc j.succ j.castSucc this]; ring

theorem isCont_iff_components {T : Type} [TopologicalSpace T] {H : T → MatrixVectorAlgebra n R} :
    IsCont A H ↔ (∀ i l, IsCont A fun g => (H g).y i l) ∧ ∀ j, IsCont A fun g => (H g).u j :=
  ⟨fun h => ⟨fun i l => h.map ⟨⟨(·.y i l), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun j => h.map ⟨⟨(·.u j), fun _ _ => rfl⟩, fun _ _ => rfl⟩⟩,
    fun h => ((IsCont.sum univ fun i _ => IsCont.sum univ fun l _ => (h.1 i l).smul (.const (e i l : MatrixVectorAlgebra n R))).add
      (IsCont.sum univ fun j _ => (h.2 j).smul (.const (z j : MatrixVectorAlgebra n R)))).congr fun g => (H g).eq_sum.symm⟩

open Polynomial in
theorem exists_poly {k : Type} [Field k] (a : MatrixVectorAlgebra n k) (q : ℕ) (h : Function.Injective fun i => a.y i i ^ q) :
    ∃ η, (poly η (a ^ q)).y = a.y := by
  obtain ⟨η, e⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
    (Matrix.det_vandermonde_ne_zero_iff.2 ((sub_left_injective (b := 1)).comp h)).isUnit) fun i => a.y i i
  have : (toMat 0 a.y).charpoly ∣ ∑ i, η i • (X ^ q - 1) ^ i.1 - X := by
    rw [Matrix.charpoly_of_upperTriangular]
    · simp only [toMat_apply, wt_self, one_mul]
      refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C fun i l x => h (congrArg (· ^ q) x)) fun i => dvd_iff_isRoot.2 ?_
      simpa [eval_finset_sum, sub_eq_zero, Matrix.mulVec, dotProduct, mul_comm] using congrFun e i
    · intro i l (x : l < i)
      rw [toMat_apply, show wt (0 : Fin n → k) i l = 0 from prod_eq_zero (mem_univ ⟨l, by omega⟩) (if_pos ⟨le_rfl, x⟩), zero_mul]
  refine ⟨η, (Ot.of (0 : Fin n → k)).injective ?_⟩
  simpa [-sum_y, ← toOt_eq_of, poly, sub_eq_zero] using aeval_eq_zero_of_dvd_aeval_eq_zero this (Ot.aeval_charpoly 0 a.y)

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Frame F} {S T : F.Lev}

def alg (P : GPt F n R) (g : F.G) : MatrixVectorAlgebra n R := .mk (P.x g).y fun j => (P.x g).e j * tail j (P.x g⁻¹).y
theorem alg_map (P : GPt F n R) (f : R →+* R') (g) : alg (P.map f) g = (alg P g).map f := by ext <;> simp [alg, tail]

section
variable {P : GPt F n R}
theorem alg_one {g} (h : P.x g = 1) : alg P g = 1 := by ext1 <;> simp [alg, h]
variable (h : IsFlagged S A P) (t : P.t = 0)
include h
theorem alg_cont : IsCont A (alg P) :=
  isCont_iff_components.2 ⟨h.cont_y, fun j => (h.cont_e j).mul (IsCont.prod _ fun i _ => (h.cont_y i i).comp continuous_inv)⟩
include t
theorem tail_inv (j g) : tail j (P.x g⁻¹).y * tail j (P.x g).y = 1 := by
  rw [← tail_mul, ← groupMul_y_eq_algebraMul, ← t, ← h.mul]; simp [h.one]
theorem toEl_alg_eq_x (g) : toEl (alg P g) = P.x g := by ext <;> simp [alg, mul_assoc, tail_inv h t]
theorem alg_mul (g g') : alg P (g * g') = alg P g * alg P g' := .symm <|
  eq_of_toEl_eq_of_isUnit_tail (fun j => .of_mul_eq_one_right _ (tail_inv h t j _)) (by simp only [toEl_mul_eq_gmul, toEl_alg_eq_x h t, h.mul, t])
theorem loc_eq (v g) : P.loc v g = toEl (fli (P.k v) * alg P g * fl (P.k v)) := by rw [← uconj_toEl_eq_toEl_conj, toEl_alg_eq_x h t, GPt.loc, t]
theorem loc_u {v g} (hv : Wild v) (hg : g ∈ Tors v) (j) : (fli (P.k v) * alg P g * fl (P.k v)).u j = 0 := by
  obtain ⟨a, c⟩ := h.tors v hv g hg
  simp only [GPt.δ, loc_eq h t, toEl_y] at a c
  simpa only [toEl_e, tail, a, prod_const_one, mul_one, Pi.zero_apply] using congrFun c j
end

variable {z : Point (Y n b S)} (h0 : I0 n b S ≤ z.ker)
theorem universalPoint_map_comp_lower (l : S ≤ T) : (upt n b T).map (z.f.comp (lower n b l)) = z.pt := z.pt_at l
include h0
theorem t_zero : z.pt.t = 0 := (I0_le_iff.1 h0).2
theorem p_zero : (p : z.k) = 0 := by simpa using h0 p_mem_I0
def rep : F.G →* MatrixVectorAlgebra n z.k := ⟨⟨alg z.pt, alg_one z.isPt.one⟩, alg_mul z.isPt.1 (t_zero h0)⟩
theorem rep_apply (g) : rep h0 g = alg z.pt g := rfl
@[simp] theorem rep_y (g) : (rep h0 g).y = (z.pt.x g).y := rfl
theorem rep_cont : IsCont (Y n b S) (rep h0) := alg_cont z.isPt.1
theorem rep_unr (g) (h : g ∈ inertiaOff F.G S.set) : rep h0 g = 1 := alg_one (z.isPt.unr g h)

theorem rep_span (hs : z.pt.Spans) : Submodule.span z.k (Set.range fun g : F.ε.ker => rep h0 g) = ⊤ := by
  refine MatrixVectorAlgebra.eq_top ?_ (top_unique (hs.ge.trans (Submodule.span_le.2 ?_)))
  · rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
    exact ⟨g * h, by simp⟩
  · rintro _ ⟨g, h, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨⟨g, h⟩, rfl⟩, rfl⟩

theorem good_poly {w} (h : z.pt.Good w S) (c : z.k) : ∃ η, (poly η (rep h0 (frob w ^ b.deg w))).y = c • (z.pt.x (frob w)).y := by
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (p_zero h0)
  obtain ⟨η, e⟩ := exists_poly (rep h0 (frob w)) (b.deg w) (by
    unfold Frame.deg; split_ifs
    · exact (frobenius_inj z.k p).comp h.2
    · simp only [pow_one]; exact h.2)
  refine ⟨c • η, ?_⟩
  rw [← rep_y h0, ← e, map_pow]; simp [poly, smul_sum, mul_smul]

end ArtinAllFields.Gal.Det
