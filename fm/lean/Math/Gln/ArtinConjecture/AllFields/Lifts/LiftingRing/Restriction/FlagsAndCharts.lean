import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Representability
import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.NewtonIdentities
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.LiftRestriction
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {b : Base F} {b' : Base F'} {S T : F.Lev} {S' T' : F'.Lev} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R']
open Polynomial
variable {P : GPt F n R} {v : F.Prime} {w : Place p} {k k' : Mat n R}

variable (F) in
def placeMovingElement (w : Place p) : F.G := ⟨F.mover w, F.mover_mem w⟩
theorem inv_mov_smul_place (w : Place p) : (placeMovingElement F w)⁻¹.1 • (F.prime w).place = w := inv_smul_eq_iff.2 (F.mover_smul w).symm
theorem mov_conj_mem_Dec {g : F.G} (h : ↑g ∈ w.D) : placeMovingElement F w * g * (placeMovingElement F w)⁻¹ ∈ Dec (F.prime w) := by rw [Dec, ← F.mover_smul]; exact Place.conj_mem_D_smul.2 h
theorem mov_conj_mem_place_I {g : F.G} (h : ↑g ∈ w.I) : (placeMovingElement F w * g * (placeMovingElement F w)⁻¹).1 ∈ (F.prime w).place.I := by rw [← F.mover_smul]; exact Place.conj_mem_I_smul.2 h

def uni (t : Fin n → R) {s} (h : IsUni s k) : (TriangularMonoid t)ˣ := ⟨TriangularMonoid.of t ⟨k, 0⟩, TriangularMonoid.of t ⟨uinv t k, 0⟩, (h.uinv t).2.2, (h.uinv t).2.1⟩
def groupToOrderHom (t : Fin n → R) : TriangularMonoid t →* Ot t := ⟨⟨fun g => Ot.of t (El.y g), rfl⟩, fun _ _ => rfl⟩
theorem uni_unit (t : Fin n → R) {s} (h : IsUni s k) : IsUnit (Ot.of t k) := (uni t h).isUnit.map (groupToOrderHom t)

theorem flag_map (h : IsFlagAt P w k) (f : R →+* R') : IsFlagAt (P.map f) w (k.map f) :=
  ⟨⟨fun i j o => by simp [h.1.1 i j o], fun i => by simp [h.1.2 i]⟩, fun g e => let ⟨β, m, e⟩ := h.2 g e
    ⟨β.map f, fun i j o => by simp [m i j o], by simpa [map_orderMul, GPt.map] using congr(($e).map f)⟩⟩

theorem orderPolyShift_inj {t : Fin n → R} (s : (toMat t k).charpoly.Separable) {η η'} (e : orderPolyShift t η k = orderPolyShift t η' k) : η = η' := by
  nontriviality R
  obtain ⟨q, hq⟩ : ∃ q : R[X], q = ∑ i, C (η i - η' i) * X ^ i.1 := ⟨_, rfl⟩
  have z : aeval (toMat t k) (taylor (-1) q) = 0 := by
    have := congr(Ot.mat t (Ot.of t $e))
    simp only [ArtinAllFieldsProofs.YRes2.of_orderPolyShift] at this
    simpa [hq, sub_mul, sub_eq_zero, ← Algebra.smul_def, ← sub_eq_add_neg] using this
  generalize toMat t k = M at s z
  have D (q : R[X]) : M.charmatrix ∣ q • 1 - (C : R →+* R[X]).mapMatrix (aeval M q) := by
    have := _root_.map_dvd (aeval ((C : R →+* R[X]).mapMatrix M)) (X_sub_C_dvd_sub_C_eval (a := (X : R[X])) (p := q.map (algebraMap R R[X]))).neg_left.neg_right
    simp only [neg_sub, map_sub, aeval_C, aeval_X, eval_map_algebraMap, aeval_X_left_apply, aeval_map_algebraMap] at this
    rw [Algebra.algebraMap_eq_smul_one q] at this
    exact this.trans (congrArg _ (aeval_algHom_apply (Algebra.ofId R R[X]).mapMatrix M q)).dvd
  obtain ⟨B, hB⟩ := D (taylor (-1) q)
  have J : derivative M.charpoly = M.charmatrix.adjugate.trace := by
    rw [Matrix.charpoly, Newton.derivative_det, show M.charmatrix.map derivative = (1 : Mat n R[X]) from Matrix.ext fun i j => by by_cases h : i = j <;> simp [h, Matrix.one_apply], mul_one]
  have d : M.charpoly ∣ taylor (-1) q := s.dvd_of_dvd_mul_right ⟨B.trace, by
    rw [J, Matrix.charpoly]; simpa [z, ← mul_assoc, Matrix.adjugate_mul] using congr((M.charmatrix.adjugate * $hB).trace)⟩
  have : q = 0 := by_contra fun ne => M.charpoly_monic.not_dvd_of_degree_lt (by simpa) (by
    rw [degree_taylor, M.charpoly_degree_eq_dim, Fintype.card_fin, hq]; exact degree_sum_fin_lt _) d
  ext i
  simpa [-map_sub, Fin.val_inj, sub_eq_zero] using congr(($(hq.symm.trans this)).coeff i.1)

section
variable [Algebra A R] (h : IsLift b S A P)
def rep : F.G →* Ot P.t := ⟨⟨fun g => Ot.of P.t (P.x g).y, by simp [h.one]⟩, fun _ _ => by simp [h.mul_y]⟩
include h

theorem flag_unique (a : IsFlagAt P w k) (c : IsFlagAt P w k') : k = k' := by
  obtain ⟨β, m, e⟩ := a.2 _ (inv_mov_smul_place w)
  obtain ⟨β', m', e'⟩ := c.2 _ (inv_mov_smul_place w)
  refine luDecomposition_unique P.t a.1 c.1 m m' (((uni_unit P.t a.1).unit.isUnit_units_mul _).1 ?_) (e.symm.trans e')
  rw [IsUnit.unit_spec, ← Ot.of_algebraMul, ← e]; exact ((Group.isUnit _).map (rep h)).mul (uni_unit _ (h.uni _))

theorem flag_conj (hw : Wild (F.prime w)) (a : IsFlagAt P w k) (U : (TriangularMonoid P.t)ˣ) (hU : U.1 = TriangularMonoid.of _ (P.x (placeMovingElement F w)⁻¹)) {g} (m : g ∈ Dec (F.prime w)) :
    let y := unipotentConj P.t k ((TriangularMonoid.of P.t).symm (U.1 * TriangularMonoid.of _ (P.x g) * U⁻¹.1))
    y.y ∈ tri n R (up (F.prime w)) ∧ (∀ i, y.y i i = P.δ (F.prime w) i g) ∧ y.e = (P.loc (F.prime w) g).e := by
  intro y
  obtain ⟨β, hβ, e⟩ := a.2 _ (inv_mov_smul_place w)
  let V := uni P.t (h.uni (F.prime w))
  let K := uni P.t a.1
  let B := K⁻¹ * (U * V)
  obtain rfl : El.y B.1 = β := (Units.inv_mul_eq_iff_eq_mul (a := K.map (groupToOrderHom P.t)) (b := groupToOrderHom _ (U.1 * V.1)) (c := Ot.of _ β)).2 (by rw [hU]; exact e)
  rw [show y = groupLaw₂ P.t (groupLaw₂ P.t B.1 (P.loc (F.prime w) g)) B⁻¹.1 from
    show K⁻¹.1 * (U.1 * TriangularMonoid.of _ (P.x g) * U⁻¹.1) * K.1 = B.1 * (V⁻¹.1 * TriangularMonoid.of _ (P.x g) * V.1) * B⁻¹.1 by simp [B, mul_assoc]]
  exact ArtinAllFieldsProofs.YRes1.conj_tri (h.tri _ hw g m) hβ (ArtinAllFieldsProofs.YRes1.inv_mem_tri hβ (congrArg El.y B.mul_inv) (B.isUnit.map (groupToOrderHom _))) B.mul_inv
end

section
variable [IsCNL R] (h : IsLocLift b S P)
include h

theorem t_mem (j) : P.t j ∈ maximalIdeal R := by simpa [GPt.coord, Frame.o] using h.mem (.t j)
theorem η_mem (v i) : P.η v i ∈ maximalIdeal R := by simpa [GPt.coord, Frame.o] using h.mem (.η v i)
theorem resid : P.map (residue R) = b.frame.o n _ := by
  exact Univ.ext_coord fun c => by rw [GPt.coord_map, ← Univ.map_o (residue R)]; exact Ideal.Quotient.eq.2 (h.mem c)

theorem x_unit (g) : IsUnit (TriangularMonoid.of P.t (P.x g)) := by
  have : IsUnit (TriangularMonoid.of (P.map (residue R)).t ((P.map (residue R)).x g)) := by rw [resid h]; exact isUnit_one
  rw [TriangularMonoid.isUnit_iff] at this ⊢
  refine this.imp (fun a => .of_map (residue R) _ ?_) fun a j => .of_map (residue R) _ ?_
  · rwa [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat]
  · rw [El.a, map_sub, map_mul, map_minor]; exact a j

theorem exists_flag (hw : Wild (F.prime w)) : ∃ k, IsFlagAt P w k := by
  obtain ⟨k, hk, β, m, e⟩ := exists_luDecomposition P.t (y := triangularAlgebraMul P.t (P.x (placeMovingElement F w)⁻¹).y (P.k (F.prime w))) (by rw [ringJacobson_eq_maximalIdeal]; exact t_mem h) (up (F.prime w))
    (((Group.isUnit _).map (rep h.1)).mul (uni_unit _ (h.uni _)))
  refine ⟨k, hk, fun g hg => ⟨_, (triangularAlgebraMul_mem_triangular P.t m (h.tri _ hw (placeMovingElement F w * g) (Place.mem_D.2 ((mul_smul (F.mover w) g.1 _).trans (by rw [hg, F.mover_smul]))))).1, ?_⟩⟩
  have := congrArg El.y ((h.uni (F.prime w)).uinv P.t).2.2
  rw [← orderMul_assoc, ← e]
  simp only [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, orderMul_assoc, El.one_y] at this ⊢
  rw [← orderMul_assoc _ (P.k _), this, one_orderMul, ← orderMul_assoc, ← h.mul_y, inv_mul_cancel_left]

theorem aeval_eigen (hv : b.Chart v) {u} (hu : IsEigen b.frame v (P.mat (frob v)).charpoly (P.η v) u) {g} (hg : g ∈ Dec v) :
    aeval (rep h.1 (frob v)) (u g) = rep h.1 g := by
  have hm {q q'} (d : (P.mat (frob v)).charpoly ∣ q - q') : aeval (rep h.1 (frob v)) q = aeval (rep h.1 (frob v)) q' := by
    rw [← sub_eq_zero, ← map_sub]; exact aeval_eq_zero_of_dvd_aeval_eq_zero d (Ot.aeval_charpoly P.t _)
  have fr := (hm hu.frob).trans (aeval_X _)
  let U : Dec v →* Ot P.t := ⟨⟨fun g => aeval (rep h.1 (frob v)) (u g), ((Group.isUnit (frob v)).map (rep h.1)).mul_left_cancel (by
    simpa [fr] using (hm (hu.mul _ (frob_mem v) 1 (one_mem _))).symm)⟩, fun g g' => (hm (hu.mul g g.2 g' g'.2)).trans (map_mul _ _ _)⟩
  refine DFunLike.congr_fun (ArtinAllFieldsProofs.YRes1.ext_dec hv.1 U ((rep h.1).comp (Dec v).subtype)
    ((hu.cont.map (aeval (rep h.1 (frob v))).toLinearMap).congr fun g => hm (dvd_modByMonic_sub _ _))
    (((IsCont.pi fun i => IsCont.pi (h.cont_y i)).map (Ot.of P.t).toLinearMap).comp continuous_subtype_val) fr ((hm hu.tau).trans ?_)) ⟨g, hg⟩
  simp [rep, h.chart v hv, chartPolynomial, ArtinAllFieldsProofs.YRes2.of_orderPolyShift, ← Algebra.smul_def]

theorem chart_eq (hv : b.Chart (F.prime w)) {φ τ η} (a : ↑φ ∈ w.D) (c : ↑τ ∈ w.D) (H : IsChartAt b.frame (P.mat (frob (F.prime w))).charpoly (P.η (F.prime w)) w φ τ η) :
    (P.x τ).y = 1 + orderPolyShift P.t η (P.x φ).y := by
  obtain ⟨-, u, hu, d⟩ := H
  have e : aeval (rep h.1 (frob (F.prime w))) _ = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero (d _ (inv_mov_smul_place w)) (Ot.aeval_charpoly P.t _)
  simp only [inv_inv, map_sub, sub_eq_zero, chartPolynomial, map_add, map_one, map_sum, map_mul, map_pow, aeval_C, ← Algebra.smul_def, aeval_eigen h hv hu (mov_conj_mem_Dec a), aeval_eigen h hv hu (mov_conj_mem_Dec c)] at e
  apply (Ot.of P.t).injective
  rw [map_add, Ot.of_one, ArtinAllFieldsProofs.YRes2.of_orderPolyShift]
  exact ArtinAllFieldsProofs.YRes2.eq_one_add_sum_of_conj (by simp [← map_mul]) (by simp [← map_mul]) η e

theorem exists_chart (d : w.IsDeep F.G) {φ τ : F.G} (a : w.IsFrob F.G φ) (c : ↑τ ∈ w.I) :
    ∃! η, IsChartAt b.frame (P.mat (frob (F.prime w))).charpoly (P.η (F.prime w)) w φ τ η :=
  existsUnique_chartAt h.p_mem (Matrix.charpoly_monic _) (by
    rw [← Matrix.charpoly_map, ← GPt.mat_map, resid h]; simp [GPt.mat, Frame.o, Matrix.charpoly_one]) (η_mem h _) _ d a c
end

variable {K : Type} [Field K] {z : 𝒴 n b S →+* K} (ch : (p : K) = 0) (t : (pt z).t = 0)

theorem omul_zero_apply_diag (x y : Mat n R) (i) : triangularAlgebraMul 0 x y i i = x i i * y i i := by simp [orderMul_apply, cst_zero, ← le_antisymm_iff]

def χH (i : Fin (n + 1)) : F.G →* K := letI := z.toAlgebra
  ⟨⟨(pt z).χ i, by simp [GPt.χ, (isLift_pt z).one]⟩, fun _ _ => by simp [GPt.χ, (isLift_pt z).mul_y, t, omul_zero_apply_diag]⟩

include t in
theorem δ_eq (v i g) : (pt z).δ v i g = (pt z).χ i g := by
  let _ := z.toAlgebra
  have u := (isLift_pt z).uni v
  simp [GPt.δ, GPt.loc, unipotentConj, t, omul_zero_apply_diag, u.2, (u.uinv 0).1.2, GPt.χ]

include ch
theorem χ_of_pow {m : ℕ} (hm : m ≠ 0) {i l g} (e : (pt z).χ i g ^ m = (pt z).χ l g ^ m) : (pt z).χ i g = (pt z).χ l g :=
  have I (i) : residue _ ((universalLift n b S).χ i g) = 1 := by rw [← GPt.χ_map, resid (isLocLift_universalLift n b S)]; exact Matrix.one_apply_eq i
  Univ.eq_of_pow_eq (p := p) z ch (I i) (I l) hm e

include t
theorem regular_mem (h : (pt z).Spans) {U : Set F.G} (o : IsOpen U) {g} (m : g ∈ U) (e : F.ε g = 1) :
    ∃ g ∈ U, (Function.Injective fun i => (pt z).χ i g) ∧ F.ε g = 1 := by
  let _ := z.toAlgebra
  suffices ∀ s : Finset {a : Fin (n + 1) × Fin (n + 1) // a.1 ≠ a.2}, ∃ g ∈ U, F.ε g = 1 ∧ ∀ a ∈ s, (pt z).χ a.1.1 g ≠ (pt z).χ a.1.2 g from
    let ⟨g, m, e, H⟩ := this .univ; ⟨g, m, fun i l c => by_contra fun ne => H ⟨(i, l), ne⟩ (Finset.mem_univ _) c, e⟩
  intro s
  induction s using Finset.induction generalizing U g with
  | empty => exact ⟨g, m, e, by simp⟩
  | insert a s nm ih =>
    obtain ⟨⟨i, l⟩, ne : i ≠ l⟩ := a
    obtain ⟨g, m, e, c⟩ : ∃ g ∈ U, F.ε g = 1 ∧ (pt z).χ i g ≠ (pt z).χ l g := by
      by_contra! H
      have := LinearMap.ext_on (f := Matrix.entryLinearMap K K i i) (g := Matrix.entryLinearMap K K l l) h <| by
        rintro _ ⟨γ, hγ : _ = _, rfl⟩
        obtain ⟨r, a, c⟩ := (((mapClusterPt_one_atTop_pow γ).frequently ((o.preimage (continuous_const_mul g)).eventually_mem (by simpa))).and_eventually
          (Filter.eventually_ne_atTop 0)).exists
        let χ := χH t
        have : χ i (g * γ ^ r) = χ l (g * γ ^ r) := H _ a (by simp [e, hγ])
        simp only [map_mul, map_pow, show χ i g = χ l g from H g m e] at this
        exact χ_of_pow ch c (((Group.isUnit g).map (χ l)).mul_left_cancel this)
      simpa [ne] using LinearMap.congr_fun this (Matrix.single i i 1)
    obtain ⟨g, m, e, H⟩ := ih (o.sdiff (((isLift_pt z).cont_y i i).isClosed_eq ((isLift_pt z).cont_y l l))) ⟨m, c⟩ e
    exact ⟨g, m.1, e, (Finset.forall_mem_insert ..).2 ⟨m.2, H⟩⟩
theorem spans_open (h : (pt z).Spans) (H : OpenSubgroup F.G) :
    Submodule.span K ((fun g => ((pt z).x g).y) '' {g | F.ε g = 1 ∧ g ∈ H}) = ⊤ := by
  let _ := z.toAlgebra
  refine top_unique (h.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨g, e, rfl⟩
  by_contra m
  have c : IsCont (𝒴 n b S) fun g => ((pt z).x g).y := IsCont.pi fun i => .pi ((isLift_pt z).cont_y i)
  obtain ⟨g, m, inj, e⟩ := regular_mem ch t h (c.isClosed_mem
    ((Submodule.span K ((fun g => ((pt z).x g).y) '' {g | F.ε g = 1 ∧ g ∈ H})).restrictScalars _)).isOpen_compl m e
  obtain ⟨r, a, ne⟩ := (((mapClusterPt_one_atTop_pow g).frequently (H.isOpen.eventually_mem H.one_mem)).and_eventually (Filter.eventually_ne_atTop 0)).exists
  have := Univ.mem_adjoin_pow t ((pt z).x g).y (m := r) fun i l e => inj (χ_of_pow ch ne e)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at this
  refine m (Submodule.span_mono (M := Mat n K) (fun y hy => ?_) this)
  obtain ⟨j, rfl⟩ := (Submonoid.mem_closure_singleton (M := Ot (pt z).t)).1 hy
  let ρ : F.G →* Ot (pt z).t := ⟨⟨fun g => Ot.of _ ((pt z).x g).y, by simp [(isLift_pt z).one]⟩, fun _ _ => by simp [(isLift_pt z).mul_y]⟩
  exact ⟨(g ^ r) ^ j, ⟨by simp [e], H.1.pow_mem a j⟩, show ρ ((g ^ r) ^ j) = (ρ g ^ r) ^ j by simp only [map_pow]⟩

end ArtinAllFields.GaloisLifts.LiftingRing.LiftRestriction
