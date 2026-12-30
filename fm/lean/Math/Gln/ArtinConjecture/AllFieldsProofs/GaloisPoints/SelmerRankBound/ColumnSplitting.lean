import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SelmerRankBound.Truncation
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.YCone
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module Matrix Polynomial
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {A R R' : Type} [CommRing A] [CommRing R] [Algebra A R] [CommRing R'] {P : GPt F (n + 1) R}

theorem map_trunc (P : GPt F (n + 1) R) (f : R →+* R') : (P.map f).trunc b = (P.trunc b).map f := by
  refine GPt.ext rfl (funext fun g => El.ext rfl (funext fun j => ?_)) rfl (funext fun w => funext fun i => ?_)
  · simp [GPt.trunc]
  · simp only [GPt.trunc, GPt.map_η, GPt.map_x, El.map_y, Function.comp_apply]
    rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f (charpoly_monic _)]
    congr 3
    · simp [Polynomial.map_sum]
    · rw [← charpoly_map]
      congr 1
      rw [Matrix.map_sub _ (_root_.map_sub f), Matrix.map_one _ (map_zero f) (map_one f), map_toMat]
      rfl

section
variable (h0 : P.t (.last n) = 0) (hone : P.x 1 = 1) (hm : ∀ g h, P.x (g * h) = groupLaw₂ P.t (P.x g) (P.x h))
include h0

include hm in
theorem chi_mul (g h : F.G) : P.χ (.last _) (g * h) = P.χ (.last _) g * P.χ (.last _) h := by
  simp [GPt.χ, hm, twistedMul_last_last h0]

include hone hm in
theorem chi_inv (g : F.G) : P.χ (.last _) g⁻¹ * P.χ (.last _) g = 1 := by
  rw [← chi_mul h0 hm, inv_mul_cancel]; simp [GPt.χ, hone]

include hone hm in
theorem loc_trunc (hu : ∀ v, IsUni (!up v) (P.k v)) (v : F.Prime) (g : F.G) :
    (P.trunc b).loc v g = T (P.χ (.last _) g⁻¹) (P.loc v g) ∧ P.δ v (.last _) g = P.χ (.last _) g := by
  obtain ⟨e, d⟩ := T_uconj h0 (hu v) (c := P.χ (.last _) g⁻¹) (g := P.x g) (chi_inv h0 hone hm g)
  exact ⟨e.symm, d⟩

theorem isFlagged_trunc (h : IsFlagged S A P) :
    IsFlagged S A (P.trunc b) ∧ ∀ v i g, (P.trunc b).δ v i g = P.δ v i.castSucc g := by
  have hx (g : F.G) : (P.trunc b).x g = T (P.χ (.last _) g⁻¹) (P.x g) := rfl
  have hi := chi_inv h0 h.one h.mul
  have hl (v g) := (loc_trunc (b := b) h0 h.one h.mul h.uni v g).1
  refine ⟨⟨?_, fun g g' => ?_, fun i k => h.cont_y _ _, fun j => (h.cont_e _).mul ((h.cont_y _ _).comp continuous_inv),
    fun g hg => ?_, fun v => IsUni.sub (h.uni v), fun v hv => ?_, fun v hv g hg => ?_, fun v hv g hg => ?_⟩, fun v i g => ?_⟩
  · rw [hx, inv_one, h.one, GPt.χ, h.one]; simp [T_one]
  · rw [hx, hx, hx, h.mul, _root_.mul_inv_rev, chi_mul h0 h.mul, mul_comm (P.χ _ g'⁻¹)]
    exact truncate_gmul h0 (hi g) (hi g')
  · have := hi g
    rw [hx, h.unr g hg]
    rw [show P.χ (.last _) g = 1 by simp [GPt.χ, h.unr g hg], mul_one] at this
    rw [this, T_one]
  · show sub (P.k v) = 1
    rw [h.k_tame v hv]; exact submatrix_one _ (Fin.castSucc_injective _)
  · rw [hl]; intro i k o
    exact h.tri v hv g hg i.castSucc k.castSucc (by cases hu : up v <;> simpa [Out, hu] using o)
  · obtain ⟨a, c⟩ := h.tors v hv g hg
    refine ⟨fun i => ?_, ?_⟩
    · rw [GPt.δ, hl]; exact a i.castSucc
    · rw [hl]; exact funext fun j => by simp [T, c]
  · rw [GPt.δ, hl]; rfl

theorem pt_trunc (h : IsPt b S A P) : IsPt b S A (P.trunc b) := by
  refine { (isFlagged_trunc h0 h.1).1 with chart := fun w hw => ?_, η_zero := fun w hw => ?_ }
  · show sub (P.x (tau w)).y = 1 + orderPolyShift (Fin.init P.t) _ (sub (P.x (frob w ^ b.deg w)).y)
    rw [h.chart w hw]
    exact (congrArg₂ (· + ·) (submatrix_one _ (Fin.castSucc_injective _)) (sub_orderPolyShift h0 _ _))
  · funext i
    simp [GPt.trunc, h.η_zero w hw]

theorem locPt_trunc [IsCNL R] (h : IsLocPt b S P) : IsLocPt b S (P.trunc b) := by
  refine ⟨pt_trunc h0 h.1, h.p_mem, fun c => ?_⟩
  have hπ {a a' : R} : a - a' ∈ nonunits R ↔ residue R a = residue R a' := by
    rw [← sub_eq_zero (a := residue R a), ← map_sub, residue_eq_zero_iff, mem_maximalIdeal]
  have e : P.map (residue R) = b.o (n + 1) (ResidueField R) :=
    Univ.ext_coord fun c => by rw [GPt.coord_map, hπ.1 (h.mem c), Univ.map_o]
  have o : (b.o (n + 1) (ResidueField R)).trunc b = b.o n (ResidueField R) := by
    refine GPt.ext (funext fun j => rfl) (funext fun g => El.ext ?_ (funext fun j => ?_)) (funext fun v => ?_) (funext fun w => funext fun i => ?_)
    · exact submatrix_one _ (Fin.castSucc_injective _)
    · simp [GPt.trunc, Frame.o]
    · ext i k
      simp only [GPt.trunc, Frame.o, submatrix_apply, of_apply]
      classical
      exact if_congr (by cases up v <;> simp [Out, Fin.ext_iff]) rfl rfl
    · simp [GPt.trunc, Frame.o]
  refine hπ.2 ?_
  rw [Univ.map_o, ← GPt.coord_map (P.trunc b) (residue R) c, ← map_trunc, e, o]

theorem last_char (h : IsFlagged S A P) :
    ∃ χ : F.G →* Rˣ, ∀ g, χ g = P.χ (.last _) g ∧ ∀ v, P.δ v (.last _) g = χ g := by
  let m : F.G →* R := { toFun := P.χ (.last _), map_one' := by simp [GPt.χ, h.one], map_mul' := chi_mul h0 h.mul }
  exact ⟨m.toHomUnits, fun g => ⟨rfl, fun v => (loc_trunc (b := ⟨∅, 0, ⟨S, zero_mem _⟩⟩) h0 h.one h.mul h.uni v g).2⟩⟩

include hm hone in
theorem col_mul (g h : F.G) : P.col (g * h) = P.col g + P.quot g *ᵥ P.col h ∧ P.quot (g * h) = P.quot g * P.quot h := by
  have i := chi_inv h0 hone hm
  have e : P.χ (.last _) (g * h)⁻¹ = P.χ (.last _) g⁻¹ * P.χ (.last _) h⁻¹ := by
    rw [_root_.mul_inv_rev, chi_mul h0 hm, mul_comm]
  refine ⟨funext fun m => ?_, ?_⟩
  · simp only [GPt.col, GPt.entry, GPt.quot, Pi.add_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, toMat_apply,
      submatrix_apply, e, hm, groupMul_y_eq_algebraMul, orderMul_apply, Fin.sum_univ_castSucc (n := n + 1), structureConstant_castSucc_castSucc_last, cst_right, one_mul, add_mul,
      Finset.sum_mul]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => by ring)
    have := i h
    simp only [GPt.χ] at this ⊢
    linear_combination ((P.x g).y m.castSucc (.last _) * (P.x g⁻¹).y (.last _) (.last _)) * this
  · rw [GPt.quot, GPt.quot, GPt.quot, e, hm, groupMul_y_eq_algebraMul, smul_mul_smul_comm, ← toMat_orderMul]
    exact congrArg (fun y => _ • toMat _ y) (sub_twistedMul h0 _ _)

end

omit [Algebra A R] in
theorem split_col {P : GPt F (n + 1) A} [IsCNL A] (h : IsLocPt b S P) (f : A →+* R) (h0 : f (P.t (.last n)) = 0) {w : F.Prime}
    (hw : Deep w) (hu : IsUnit ((P.map f).quot (frob w) - 1)) {g : F.G} (hg : g ∈ Dec w) :
    (P.map f).col g = ((P.map f).quot g) *ᵥ ((P.map f).colSplit w) - (P.map f).colSplit w := by
  set φ := frob w
  have hφ : (φ : 𝔾 p) ∈ w.place.D := frob_mem w
  have hc : g * φ = φ * g :=
    Subtype.ext (Place.IsDeep.commute hw ⟨hg, g.2⟩ ⟨hφ, φ.2⟩).eq
  set Q := P.map f
  have hone : Q.x 1 = 1 := by simp [Q, h.one]
  have hm (a c : F.G) : Q.x (a * c) = groupLaw₂ Q.t (Q.x a) (Q.x c) := by simp [Q, h.mul, map_groupMul]; rfl
  have h0' : Q.t (.last n) = 0 := h0
  obtain ⟨c1, q1⟩ := col_mul h0' hone hm g φ
  obtain ⟨c2, q2⟩ := col_mul h0' hone hm φ g
  rw [hc] at c1 q1
  set s := Q.colSplit w
  have hs : (Q.quot φ - 1) *ᵥ s = Q.col φ := by
    simp only [s, GPt.colSplit, if_neg (Deep.not_wild hw), mulVec_mulVec]
    rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]
  apply mulVec_injective_of_isUnit hu
  have key : (Q.quot φ - 1) *ᵥ Q.col g = (Q.quot g - 1) *ᵥ Q.col φ := by
    simp only [sub_mulVec, one_mulVec]
    linear_combination (norm := abel) c1 - c2
  show (Q.quot φ - 1) *ᵥ Q.col g = (Q.quot φ - 1) *ᵥ _
  rw [key, ← hs, mulVec_mulVec, show Q.quot g *ᵥ s - s = (Q.quot g - 1) *ᵥ s by simp [sub_mulVec], mulVec_mulVec]
  congr 1
  simp [sub_mul, mul_sub, ← q1, ← q2]
  abel

end ArtinAllFieldsProofs.YCone
