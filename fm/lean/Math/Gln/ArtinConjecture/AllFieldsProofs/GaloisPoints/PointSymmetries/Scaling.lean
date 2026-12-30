import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YSymm
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Finset
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (t u : Fin n → R)

def sc (y : Mat n R) : Mat n R := .of fun i l => wt u l i * y i l
def scaleElement (g : El n R) : El n R := ⟨sc u g.y, fun j => u j * g.e j⟩
def indexWeight (l : Fin (n + 1)) : R := ∏ j : Fin n, if l.1 ≤ j.1 then u j else 1

theorem scale_twistedMul (x y : Mat n R) : sc u (triangularAlgebraMul (u * t) x y) = triangularAlgebraMul t (sc u x) (sc u y) := by
  ext i k
  simp only [sc, Matrix.of_apply, orderMul_apply, Finset.mul_sum]
  refine sum_congr rfl fun m _ => ?_
  have : wt u k i * cst (u * t) i m k = cst t i m k * wt u m i * wt u k m := by
    simp only [cst, wt, ← prod_mul_distrib, Pi.mul_apply]
    refine prod_congr rfl fun j _ => ?_
    split_ifs <;> first | ring1 | omega
  linear_combination (x i m * y m k) * this
theorem sc_one : sc u (1 : Mat n R) = 1 := by
  ext i l; rcases eq_or_ne i l with rfl | h <;> simp [sc, *]
theorem sc_add (x y : Mat n R) : sc u (x + y) = sc u x + sc u y := by ext; simp [sc, mul_add]
theorem sc_smul (r : R) (y : Mat n R) : sc u (r • y) = r • sc u y := by ext; simp [sc, mul_left_comm]
theorem sc_sub_one (y : Mat n R) : sc u (y - 1) = sc u y - 1 := by
  have := sc_add u (y - 1) 1
  rw [sub_add_cancel, sc_one] at this
  exact eq_sub_of_add_eq this.symm
theorem sc_opow (y : Mat n R) (i : ℕ) : sc u (opow (u * t) y i) = opow t (sc u y) i := by
  induction i with
  | zero => simp [sc_one]
  | succ i ih => simp [opow_succ, scale_twistedMul, ih]
theorem sc_orderPolyShift (η : Fin (n + 1) → R) (y : Mat n R) : sc u (orderPolyShift (u * t) η y) = orderPolyShift t η (sc u y) := by
  let L : Mat n R →+ Mat n R := AddMonoidHom.mk' (sc u) (sc_add u)
  show L _ = _
  simp [orderPolyShift, L, map_sum, sc_smul, sc_opow, sc_sub_one]
theorem scale_unipotentInv (y : Mat n R) : sc u (uinv (u * t) y) = uinv t (sc u y) := sc_orderPolyShift ..
theorem sc_mem_tri {up : Bool} {y : Mat n R} (h : y ∈ tri n R up) : sc u y ∈ tri n R up :=
  fun i k o => by simp [sc, h i k o]
theorem sc_uni {up : Bool} {y : Mat n R} (h : IsUni up y) : IsUni up (sc u y) :=
  ⟨sc_mem_tri u h.1, fun i => by simp [sc, h.2]⟩

theorem toMat_sc (y : Mat n R) (i l : Fin (n + 1)) :
    toMat t (sc u y) i l * indexWeight u l = indexWeight u i * toMat (u * t) y i l := by
  have : wt t i l * wt u l i * indexWeight u l = indexWeight u i * wt (u * t) i l := by
    simp only [indexWeight, wt, ← prod_mul_distrib, Pi.mul_apply]
    refine prod_congr rfl fun j _ => ?_
    split_ifs <;> first | ring1 | omega
  simp only [toMat_apply, sc, Matrix.of_apply]
  linear_combination y i l * this
theorem toMat_sc_mul (y : Mat n R) :
    toMat t (sc u y) * Matrix.diagonal (indexWeight u) = Matrix.diagonal (indexWeight u) * toMat (u * t) y := by
  ext i l; simp [toMat_sc]
theorem charpoly_sc (hu : ∀ j, IsUnit (u j)) (y : Mat n R) :
    (toMat t (sc u y)).charpoly = (toMat (u * t) y).charpoly := by
  have hd : IsUnit (Matrix.diagonal (indexWeight u)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, IsUnit.prod_univ_iff]
    refine fun l => IsUnit.prod_univ_iff.2 fun j => ?_
    split_ifs
    exacts [hu j, isUnit_one]
  obtain ⟨d, hd⟩ := hd
  rw [← Matrix.charpoly_units_conj d (toMat (u * t) y)]
  congr 1
  rw [hd, ← toMat_sc_mul, ← hd, mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 d.isUnit), mul_one]

theorem map_sc (f : R →+* R') (y : Mat n R) : (sc u y).map f = sc (f ∘ u) (y.map f) := by
  ext; simp [sc, map_wt]
theorem map_scaleElement (f : R →+* R') (g : El n R) : (scaleElement u g).map f = scaleElement (f ∘ u) (g.map f) :=
  El.ext (map_sc ..) (funext fun j => by simp [scaleElement])
theorem minor_sc [IsDomain R] (hu : ∀ j, u j ≠ 0) (j : Fin n) (y : Mat n R) :
    minor t j (sc u y) = minor (u * t) j y := by
  have e : blk t j (sc u y) * Matrix.diagonal (fun l => indexWeight u l.1) = Matrix.diagonal (fun l => indexWeight u l.1) * blk (u * t) j y := by
    ext i l; simp [blk, toMat_sc]
  have := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at this
  refine mul_left_cancel₀ (prod_ne_zero_iff.2 fun l _ => prod_ne_zero_iff.2 fun i _ => ?_) this
  split_ifs
  exacts [hu i, one_ne_zero]
theorem scaleElement_gmul (g h : El n R) : scaleElement u (groupLaw₂ (u * t) g h) = groupLaw₂ t (scaleElement u g) (scaleElement u h) := by
  let f := MvPolynomial.counit R
  have X (r : R) : f (MvPolynomial.X r) = r := by simp [f]
  have Xg (g : El n R) : (g.map MvPolynomial.X).map f = g := El.ext (Matrix.ext fun _ _ => X _) (funext fun _ => X _)
  have key : scaleElement (fun j => MvPolynomial.X (u j)) (groupLaw₂ ((fun j => MvPolynomial.X (u j)) * fun j => MvPolynomial.X (t j))
      (g.map MvPolynomial.X) (h.map MvPolynomial.X)) = groupLaw₂ (fun j => (MvPolynomial.X (t j) : MvPolynomial R ℤ))
      (scaleElement (fun j => MvPolynomial.X (u j)) (g.map MvPolynomial.X)) (scaleElement (fun j => MvPolynomial.X (u j)) (h.map MvPolynomial.X)) := by
    refine El.ext_a _ (fun j => MvPolynomial.X_ne_zero (t j)) (scale_twistedMul ..) fun j => ?_
    have ha : ∀ k : El n (MvPolynomial R ℤ), (scaleElement (fun j => MvPolynomial.X (u j)) k).a (fun j => MvPolynomial.X (t j)) j =
        k.a ((fun j => MvPolynomial.X (u j)) * fun j => MvPolynomial.X (t j)) j := fun k => by
      simp only [El.a, scaleElement, minor_sc (R := MvPolynomial R ℤ) (fun j => MvPolynomial.X (t j)) (fun j => MvPolynomial.X (u j)) (fun j => MvPolynomial.X_ne_zero _), Pi.mul_apply]; ring
    simp [ha]
  have := congrArg (El.map f) key
  rw [map_scaleElement, map_groupMul, map_groupMul, map_scaleElement, map_scaleElement, Xg, Xg] at this
  have eu : (f ∘ fun j => MvPolynomial.X (u j)) = u := funext fun _ => X _
  have et : (f ∘ fun j => MvPolynomial.X (t j)) = t := funext fun _ => X _
  have em : (f ∘ ((fun j => MvPolynomial.X (u j)) * fun j => MvPolynomial.X (t j))) = u * t := funext fun _ => by simp [X]
  rwa [eu, et, em] at this
theorem scaleElement_one : scaleElement u (1 : El n R) = 1 := El.ext (sc_one u) (funext fun _ => by simp [scaleElement])
theorem scaleElement_mk (y : Mat n R) : scaleElement u ⟨y, 0⟩ = ⟨sc u y, 0⟩ := El.ext rfl (funext fun _ => by simp [scaleElement])
theorem scaleElement_uconj (k : Mat n R) (g : El n R) : scaleElement u (unipotentConj (u * t) k g) = unipotentConj t (sc u k) (scaleElement u g) := by
  simp [unipotentConj, scaleElement_gmul, scaleElement_mk, scale_unipotentInv]

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Frame F} {S : F.Lev}
  {A : Type} [CommRing A] [Algebra A R] {P : GPt F n R}

theorem isFlagged_scale (h : IsFlagged S A P) (w : Fin n → Rˣ) :
    let P' : GPt F n R := ⟨fun j => (w j)⁻¹.1 * P.t j, fun g => scaleElement (fun j => (w j).1) (P.x g),
      fun v => sc (fun j => (w j).1) (P.k v), P.η⟩
    IsFlagged S A P' ∧ P'.δ = P.δ ∧ ∀ g, (P'.mat g).charpoly = (P.mat g).charpoly := by
  intro P'
  have e : P.t = (fun j => (w j).1) * P'.t := funext fun j => by simp [P']
  have eloc : ∀ v g, P'.loc v g = scaleElement (fun j => (w j).1) (P.loc v g) := fun v g => by
    rw [GPt.loc, GPt.loc, e, scaleElement_uconj]
  have eδ : P'.δ = P.δ := by
    funext v i g; simp [GPt.δ, eloc, scaleElement, sc]
  refine ⟨{ one := ?_, mul := fun g g' => ?_, cont_y := fun i k => ?_, cont_e := fun j => ?_, unr := fun g m => ?_,
            uni := fun v => sc_uni _ (h.uni v), k_tame := fun v m => ?_, tri := fun v m g d => ?_, tors := fun v m g d => ?_ }, eδ,
    fun g => ?_⟩
  · simp [P', h.one, scaleElement_one]
  · show scaleElement _ _ = _
    rw [h.mul, e, scaleElement_gmul]
  · exact ((IsCont.const _).mul (h.cont_y i k))
  · exact ((IsCont.const _).mul (h.cont_e j))
  · simp [P', h.unr g m, scaleElement_one]
  · simp [P', h.k_tame v m, sc_one]
  · rw [eloc]; exact sc_mem_tri _ (h.tri v m g d)
  · rw [eδ, eloc]; exact ⟨(h.tors v m g d).1, funext fun j => by simp [scaleElement, (h.tors v m g d).2]⟩
  · rw [GPt.mat, GPt.mat, e]; exact charpoly_sc _ _ (fun j => (w j).isUnit) _
theorem pt_scale (h : IsPt b S A P) (w : Fin n → Rˣ) : IsPt b S A
    ⟨fun j => (w j)⁻¹.1 * P.t j, fun g => scaleElement (fun j => (w j).1) (P.x g),
      fun v => sc (fun j => (w j).1) (P.k v), P.η⟩ := by
  refine { toIsFlagged := (isFlagged_scale h.1 w).1, chart := fun v m => ?_, η_zero := h.η_zero }
  have e : P.t = (fun j => (w j).1) * fun j => (w j)⁻¹.1 * P.t j := funext fun j => by simp
  show sc _ _ = _
  rw [h.chart v m]
  generalize ht' : (fun j => (w j)⁻¹.1 * P.t j) = t' at e
  rw [e, sc_add, sc_one, sc_orderPolyShift]
  subst ht'; rfl

end ArtinAllFieldsProofs.YSymm
