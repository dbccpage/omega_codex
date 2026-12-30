import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.HarmonicModules
import Gln.Functoriality.SmallRank.ClassFieldTheory.HasseNorm.FieldWithInvolution
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI coE)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.MatrixLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N)
def wI (i : A.I) : CP E := ⟨InfinitePlace.mk (A.φ i), IsTotallyComplex.isComplex _⟩
def ix (w : CP E) : A.I := (A.bij.2 w.1).choose
theorem archIndex_archPlace (i : A.I) : ix A (wI A i) = i := A.bij.1 ((A.bij.2 (wI A i).1).choose_spec)
theorem archPlace_archIndex (w : CP E) : wI A (ix A w) = w := Subtype.ext (A.bij.2 w.1).choose_spec
def cj : GL (Fin N) ℂ →* GL (Fin N) ℂ := GeneralLinearGroup.map (starRingEnd ℂ)
theorem conjGL_conjGL₅ (g : GL (Fin N) ℂ) : cj (cj g) = g := Units.ext (by ext i j; simp [cj])
theorem continuous_conjGL₂ : Continuous (cj (N := N)) := AutomorphicRepresentationsGL.glmap_cont Complex.continuous_conj
def sw (i : A.I) : GL (Fin N) ℂ →* GL (Fin N) ℂ := if A.φ i = coE (wI A i) then MonoidHom.id _ else cj
theorem archSwap_archSwap (i : A.I) (g : GL (Fin N) ℂ) : sw A i (sw A i g) = g := by
  unfold sw; split_ifs <;> simp [conjGL_conjGL₅]
theorem continuous_archSwap (i : A.I) : Continuous (sw A i (N := N)) := by
  unfold sw; split_ifs; exacts [continuous_id, continuous_conjGL₂]
theorem archSwap_map_embedding (i : A.I) (γ : GL (Fin N) E) :
    sw A i (GeneralLinearGroup.map (coE (wI A i)) γ) = GeneralLinearGroup.map (A.φ i) γ := by
  unfold sw
  split_ifs with h
  · rw [h]; rfl
  · have e : InfinitePlace.mk (A.φ i) = InfinitePlace.mk (coE (wI A i)) := by
      rw [coE, InfinitePlace.mk_embedding]; rfl
    rcases InfinitePlace.mk_eq_iff.1 e with h' | h'
    · exact absurd h' h
    · have h2 : A.φ i = ComplexEmbedding.conjugate (coE (wI A i)) := by
        rw [← h']; exact (star_star _).symm
      exact Units.ext (Matrix.ext fun a b => by
        simp only [cj, GeneralLinearGroup.map_apply, h2]
        rfl)
def eI (gi : A.I → GL (Fin N) ℂ) : SimpleTraceFormula.ArchimedeanGL₄ E N ≃ₜ* A.ArchimedeanGLProduct where
  toFun x i := gi i * sw A i (x.2 (wI A i)) * (gi i)⁻¹
  invFun y := (fun w => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2),
    fun w => sw A (ix A w) ((gi (ix A w))⁻¹ * y (ix A w) * gi (ix A w)))
  left_inv x := by
    refine Prod.ext (funext fun w => absurd (IsTotallyComplex.isComplex w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2))
      (funext fun w => ?_)
    simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, archSwap_archSwap, archPlace_archIndex]
  right_inv y := by
    funext i
    simp only [archIndex_archPlace, archSwap_archSwap, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  map_mul' x y := by
    funext i
    simp only [Prod.snd_mul, Pi.mul_apply, map_mul, mul_assoc, inv_mul_cancel_left]
  continuous_toFun := continuous_pi fun i => (continuous_const.mul ((continuous_archSwap A i).comp
    ((continuous_apply _).comp continuous_snd))).mul continuous_const
  continuous_invFun := Continuous.prodMk (continuous_pi fun w => absurd (IsTotallyComplex.isComplex w.1)
    (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (continuous_pi fun w => (continuous_archSwap A _).comp
      ((continuous_const.mul (continuous_apply _)).mul continuous_const))
theorem archCoordinates_apply (gi : A.I → GL (Fin N) ℂ) (x : SimpleTraceFormula.ArchimedeanGL₄ E N) (i : A.I) :
    eI A gi x i = gi i * sw A i (x.2 (wI A i)) * (gi i)⁻¹ := rfl
theorem archCoordinates_rational (gi : A.I → GL (Fin N) ℂ) (γ : GL (Fin N) E) (i : A.I) :
    eI A gi (rationalToAdelicGL₄ E _ γ).1 i = gi i * GeneralLinearGroup.map (A.φ i) γ * (gi i)⁻¹ := by
  rw [archCoordinates_apply, ← archSwap_map_embedding]; rfl
theorem archCoordinates_scalar_two_zpow (gi : A.I → GL (Fin N) ℂ) (k : ℤ) (i : A.I) :
    eI A gi ((scA (aI (Real.log 2)) : GA E (Fin N)) ^ k).1 i =
      GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) ^ k := by
  set t : GL (Fin N) ℂ := GeneralLinearGroup.scalar _ (Units.mk0 (2 : ℂ) two_ne_zero) with ht
  have h1 : ((scA (aI (Real.log 2)) : GA E (Fin N)) ^ k).1 = (scA (aI (Real.log 2)) : GA E (Fin N)).1 ^ k := rfl
  have hs : sw A i t = t := by
    unfold sw
    split_ifs
    · rfl
    · refine Units.ext (Matrix.ext fun a b => ?_)
      by_cases e : a = b
      · subst e; simp [cj, ht, GeneralLinearGroup.scalar]; exact map_ofNat _ 2
      · simp [cj, ht, GeneralLinearGroup.scalar, Matrix.diagonal_apply_ne _ e]
  have hc : gi i * t * (gi i)⁻¹ = t := by
    rw [mul_inv_eq_iff_eq_mul]
    refine Units.ext ?_
    simp only [ht, GeneralLinearGroup.scalar, Units.val_mul]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Units.map, MonoidHom.mk'_apply]
    simp [← Matrix.smul_one_eq_diagonal]
  have h2 : eI A gi (scA (aI (Real.log 2)) : GA E (Fin N)).1 i = t := by
    rw [archCoordinates_apply]
    have : (scA (aI (Real.log 2)) : GA E (Fin N)).1.2 (wI A i) = t := by
      refine Units.ext ?_
      have : Complex.exp ((Real.log 2 : ℝ) : ℂ) = 2 := by
        rw [← Complex.ofReal_exp, Real.exp_log two_pos]; norm_num
      simp [scA, aI, ht, GeneralLinearGroup.scalar]
      intro _; exact Complex.exp_log two_ne_zero
    rw [this, hs, hc]
  rw [h1, map_zpow, Pi.pow_apply, h2]
end UnitaryBaseChange.MatrixLatticeDatum
end
end
section
open scoped NumberField Matrix Topology Classical TensorProduct
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI coE)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.MatrixLatticeDatum
section ph
variable {E : Type} [Field E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] {N : ℕ}
  (α : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E)
def BaseChangeMatrixAlgHom (R : Type) [CommRing R] [Algebra E R] : R ⊗[E] 𝔅 →ₐ[R] Matrix (Fin N) (Fin N) R :=
  Algebra.TensorProduct.lift (Algebra.ofId R _)
    (((Algebra.ofId E R).mapMatrix (m := Fin N)).comp α.toAlgHom) fun a b => by
      show Commute (algebraMap R _ a) _
      exact Algebra.commutes _ _
theorem Ph_tmul_eq_smul_map (R : Type) [CommRing R] [Algebra E R] (a : R) (b : 𝔅) :
    BaseChangeMatrixAlgHom α R (a ⊗ₜ b) = a • (α b).map (algebraMap E R) := by
  simp only [BaseChangeMatrixAlgHom, Algebra.TensorProduct.lift_tmul]
  rw [Algebra.ofId_apply, ← Algebra.smul_def' ]
  rfl
theorem Ph_tensorProduct_map {R R' : Type} [CommRing R] [Algebra E R] [CommRing R'] [Algebra E R'] (f : R →ₐ[E] R') (t : R ⊗[E] 𝔅) :
    BaseChangeMatrixAlgHom α R' (Algebra.TensorProduct.map f (AlgHom.id E 𝔅) t) = (BaseChangeMatrixAlgHom α R t).map f := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.map_add _ (map_add f)]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ph_tmul_eq_smul_map]
    ext i j
    simp
theorem exists_sub [Infinite E] (X : Matrix (Fin N) (Fin N) E) :
    ∃ u v : (Matrix (Fin N) (Fin N) E)ˣ, X = v.val - u.val := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert 0 X.charpoly.roots.toFinset)
  simp only [Finset.mem_insert, not_or, Multiset.mem_toFinset] at ht
  have hd : IsUnit (Matrix.scalar (Fin N) t - X).det := by
    have h0 : X.charpoly ≠ 0 := (Matrix.charpoly_monic X).ne_zero
    have : X.charpoly.eval t ≠ 0 := fun h => ht.2 ((Polynomial.mem_roots h0).2 h)
    rw [Matrix.eval_charpoly] at this
    exact isUnit_iff_ne_zero.2 this
  exact ⟨((Matrix.isUnit_iff_isUnit_det _).2 hd).unit,
    Units.map (Matrix.scalar (Fin N)).toMonoidHom (Units.mk0 t ht.1), by simp⟩
end ph
section fr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (q : MatFr A Z)
def Lw (w : Pl E) (hw : w ∉ Z.SB) (t : LocalisedAlgebra 𝔅 w) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (Fv E w) :=
  ((q.g w)⁻¹).val * Z.ψ w hw t * (q.g w).val
theorem Lw_prW_val_eq_cp (w : Pl E) (hw : w ∉ Z.SB) (x : FiniteAdelicUnits₃ E 𝔅) : Lw q w hw (prW w x).val = (SimpleTraceFormula.cp w (q.e x)).val := by
  have h := q.loc w hw x
  have h2 : (q.g w)⁻¹ * Z.gl hw (prW w x) * q.g w = SimpleTraceFormula.cp w (q.e x) := by rw [h]; group
  exact congrArg Units.val h2
theorem Lw_one_tmul_unit_val (w : Pl E) (hw : w ∉ Z.SB) (b : 𝔅ˣ) :
    Lw q w hw (1 ⊗ₜ b.val) = (q.α b.val).map (algebraMap E (Fv E w)) := by
  have h := Lw_prW_val_eq_cp q w hw (rat b)
  have e1 : (prW w (rat (E := E) b)).val = (1 : Fv E w) ⊗ₜ[E] b.val := by
    simp [prW, rat]
  rw [e1] at h
  rw [h]
  show ((q.e (rat b)).val).map (AutomorphicRepresentationsGL.ev w) = _
  rw [q.rat_e]
  refine Matrix.ext fun a c => ?_
  simp only [Matrix.map_apply]
  exact (DefiniteUnitaryGroup.ev w).commutes _
theorem Lw_one_tmul (w : Pl E) (hw : w ∉ Z.SB) (b : 𝔅) :
    Lw q w hw (1 ⊗ₜ b) = (q.α b).map (algebraMap E (Fv E w)) := by
  obtain ⟨u, v, e⟩ := exists_sub (q.α b)
  have hb : b = (Units.map q.α.symm.toRingEquiv.toRingHom.toMonoidHom v).val -
      (Units.map q.α.symm.toRingEquiv.toRingHom.toMonoidHom u).val := q.α.injective (by simp [e])
  have add : ∀ x y : 𝔅, Lw q w hw (1 ⊗ₜ (x - y)) = Lw q w hw (1 ⊗ₜ x) - Lw q w hw (1 ⊗ₜ y) := fun x y => by
    simp [Lw, TensorProduct.tmul_sub, Matrix.mul_sub, Matrix.sub_mul]
  conv_lhs => rw [hb]
  rw [add, Lw_one_tmul_unit_val, Lw_one_tmul_unit_val, ← Matrix.map_sub _ (map_sub _), ← map_sub, ← hb]
theorem Lw_eq_Ph (w : Pl E) (hw : w ∉ Z.SB) (t : LocalisedAlgebra 𝔅 w) : Lw q w hw t = BaseChangeMatrixAlgHom q.α (Fv E w) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp [Lw]
  | add x y hx hy => rw [map_add, ← hx, ← hy]; simp [Lw, Matrix.mul_add, Matrix.add_mul]
  | tmul a b =>
    rw [Ph_tmul_eq_smul_map, ← Lw_one_tmul q w hw b]
    have : a ⊗ₜ[E] b = a • ((1 : Fv E w) ⊗ₜ[E] b) := by simp [TensorProduct.smul_tmul']
    rw [this]
    simp [Lw, map_smul]
theorem e_val (hS : SimpleTraceFormula.Soft E (2 * n + 1)) (x : FiniteAdelicUnits₃ E 𝔅) : (q.e x).val = BaseChangeMatrixAlgHom q.α (AutomorphicRepresentationsGL.FiniteAdeles₄ E) x.val := by
  let f : FiniteAdelicUnits₃ E 𝔅 →* GL (Fin (2 * n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := Units.map (BaseChangeMatrixAlgHom q.α (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).toRingHom.toMonoidHom
  have : q.e x = f x := hS.ext _ _ fun w => Units.ext (by
    have hw : w ∉ Z.SB := by rw [q.SB]; simp
    rw [← Lw_prW_val_eq_cp q w hw, Lw_eq_Ph]
    exact (Ph_tensorProduct_map q.α (DefiniteUnitaryGroup.ev w) x.val))
  rw [this]; rfl
end fr
end UnitaryBaseChange.MatrixLatticeDatum
end
end
section
open scoped NumberField Matrix Topology Classical TensorProduct
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI coE)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.MatrixLatticeDatum
section w
variable {R : Type} [CommRing R] {N : ℕ}
def ReversalMatrix₆ (R : Type) [CommRing R] (N : ℕ) : Matrix (Fin N) (Fin N) R := (1 : Matrix (Fin N) (Fin N) R).submatrix Fin.rev id
theorem Wm_mul_eq_submatrix_rev (M : Matrix (Fin N) (Fin N) R) : ReversalMatrix₆ R N * M = M.submatrix Fin.rev id := by
  ext a b; simp [ReversalMatrix₆, Matrix.mul_apply, Matrix.one_apply]
theorem mul_antidiagonal_eq_submatrix (M : Matrix (Fin N) (Fin N) R) : M * ReversalMatrix₆ R N = M.submatrix id Fin.rev := by
  ext a b
  simp only [ReversalMatrix₆, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, id]
  rw [Finset.sum_eq_single (Fin.rev b)] <;> simp [Fin.rev_eq_iff, eq_comm]
  intro c h h'; exact absurd (by rw [h', Fin.rev_rev]) h
theorem Wm_mul_self : ReversalMatrix₆ R N * ReversalMatrix₆ R N = 1 := by
  rw [Wm_mul_eq_submatrix_rev]; ext a b; simp [ReversalMatrix₆, Matrix.one_apply]
def w0 (R : Type) [CommRing R] (N : ℕ) : GL (Fin N) R := ⟨ReversalMatrix₆ R N, ReversalMatrix₆ R N, Wm_mul_self, Wm_mul_self⟩
theorem w0_inv : (w0 R N)⁻¹ = w0 R N := rfl
theorem w0_mul_self : w0 R N * w0 R N = 1 := Units.ext Wm_mul_self
theorem w0_map {R' : Type} [CommRing R'] (f : R →+* R') : GeneralLinearGroup.map f (w0 R N) = w0 R' N :=
  Units.ext (by ext a b; simp [w0, ReversalMatrix₆, Matrix.one_apply, apply_ite f])
theorem starGL_val (a : GL (Fin N) R) : (SymplecticTransfer.starGL a).val = ReversalMatrix₆ R N * (a⁻¹).valᵀ * ReversalMatrix₆ R N := by
  rw [Wm_mul_eq_submatrix_rev, mul_antidiagonal_eq_submatrix]; rfl
theorem starGL_inv_val (a : GL (Fin N) R) : ((SymplecticTransfer.starGL a)⁻¹).val = ReversalMatrix₆ R N * a.valᵀ * ReversalMatrix₆ R N := by
  rw [Wm_mul_eq_submatrix_rev, mul_antidiagonal_eq_submatrix]; rfl
theorem antidiagonal_conj_conj (T : Matrix (Fin N) (Fin N) R) : ReversalMatrix₆ R N * (ReversalMatrix₆ R N * T * ReversalMatrix₆ R N) * ReversalMatrix₆ R N = T := by
  simp only [← Matrix.mul_assoc, Wm_mul_self, Matrix.one_mul]
  rw [Matrix.mul_assoc, Wm_mul_self, Matrix.mul_one]
theorem mul_Wm_conj_cancel (a e T : Matrix (Fin N) (Fin N) R) :
    a * ReversalMatrix₆ R N * (ReversalMatrix₆ R N * T * ReversalMatrix₆ R N) * (ReversalMatrix₆ R N * e) = a * T * e := by
  calc a * ReversalMatrix₆ R N * (ReversalMatrix₆ R N * T * ReversalMatrix₆ R N) * (ReversalMatrix₆ R N * e) = a * (ReversalMatrix₆ R N * (ReversalMatrix₆ R N * T * ReversalMatrix₆ R N) * ReversalMatrix₆ R N) * e := by
        simp only [Matrix.mul_assoc]
    _ = a * T * e := by rw [antidiagonal_conj_conj]
end w
section st
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (q : MatFr A Z)
variable (E) in
abbrev sg : E ≃+* E := (IsCMField.complexConj E).toRingEquiv
theorem finiteAdeleConj_eq_star : (AutomorphicRepresentationsGL.afH (sg E) : AutomorphicRepresentationsGL.FiniteAdeles₄ E → AutomorphicRepresentationsGL.FiniteAdeles₄ E) = star :=
  AutomorphicRepresentationsGL.ring_ext AutomorphicRepresentationsGL.continuous_finiteAdeleTransport continuous_star fun a => by
    rw [AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap]; exact (algebraMap_star_comm a).trans rfl
theorem map_finiteAdeleConj_val (g : GL (Fin (2 * n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    (GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH (sg E)) g).val = g.val.map star := by
  show g.val.map (AutomorphicRepresentationsGL.afH (sg E)) = _
  rw [finiteAdeleConj_eq_star]
def gam : GL (Fin (2 * n + 1)) E := (Sf.exists_star_eq_conj_conjTranspose (Nat.succ_pos _) q.α).choose
theorem gam_spec (X : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) E) :
    q.α (star (q.α.symm X)) = (gam q).val * (X.map (starRingEnd E))ᵀ * (gam q)⁻¹.val :=
  (Sf.exists_star_eq_conj_conjTranspose (Nat.succ_pos _) q.α).choose_spec X
theorem Ph_star_eq_conj_transpose (t : FiniteAdelicAlgebra E 𝔅) : BaseChangeMatrixAlgHom q.α (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (star t) = (gam q).val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) *
    ((BaseChangeMatrixAlgHom q.α (AutomorphicRepresentationsGL.FiniteAdeles₄ E) t).map star)ᵀ * ((gam q)⁻¹).val.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [star_add, map_add, hx, hy, map_add, Matrix.map_add _ (star_add), Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  | tmul a b =>
    rw [TensorProduct.star_tmul, Ph_tmul_eq_smul_map, Ph_tmul_eq_smul_map]
    have h := gam_spec q (q.α b)
    rw [AlgEquiv.symm_apply_apply] at h
    rw [h, Matrix.map_mul, Matrix.map_mul]
    have e : ((a • (q.α b).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))).map star)ᵀ =
        star a • ((q.α b).map (starRingEnd E))ᵀ.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := Matrix.ext fun c d => by
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', starRingEnd_apply,
        algebraMap_star_comm]
    rw [e, Matrix.mul_smul, Matrix.smul_mul]
def rr : GA E (Fin (2 * n + 1)) := rationalToAdelicGL₄ E _ (gam q * w0 E (2 * n + 1))
def adH {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (r : H) : H ≃ₜ* H where
  toFun x := r * x * r⁻¹
  invFun x := r⁻¹ * x * r
  left_inv x := by group
  right_inv x := by group
  map_mul' x y := by group
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
def thH : GA E (Fin (2 * n + 1)) ≃ₜ* GA E (Fin (2 * n + 1)) := (AutomorphicRepresentationsGL.cjE (sg E)).trans (AutomorphicRepresentationsGL.adelicOuterInvolutionEquiv.trans (adH (rr q)))
theorem twistingAut_apply (x : GA E (Fin (2 * n + 1))) : thH q x = rr q * AutomorphicRepresentationsGL.adelicOuterInvolution (AutomorphicRepresentationsGL.cjG (sg E) x) * (rr q)⁻¹ := rfl
theorem twistingAut_finite (hS : SimpleTraceFormula.Soft E (2 * n + 1)) (x : GA E (Fin (2 * n + 1))) :
    q.e.symm (thH q x).2 = (star (q.e.symm x.2))⁻¹ := by
  set z := q.e.symm x.2 with hz
  have hz' : q.e z = x.2 := by rw [hz]; simp
  have h2 : (thH q x).2 = (rr q).2 * SymplecticTransfer.starGL (GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH (sg E)) x.2) * ((rr q).2)⁻¹ := rfl
  have hr : (rr q).2 = GeneralLinearGroup.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (gam q) * w0 (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (2 * n + 1) := by
    rw [← w0_map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), ← map_mul]; rfl
  suffices h : ((thH q x).2)⁻¹ = q.e (star z) by
    rw [ContinuousMulEquiv.symm_apply_eq, map_inv, ← h, inv_inv]
  refine Units.ext ?_
  have h3 : ∀ a b : GL (Fin (2 * n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), (a * b * a⁻¹)⁻¹ = a * b⁻¹ * a⁻¹ := fun a b => by group
  rw [h2, h3, hr, _root_.mul_inv_rev, w0_inv, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, starGL_inv_val,
    e_val q hS, Units.coe_star, Ph_star_eq_conj_transpose, ← e_val q hS, hz', map_finiteAdeleConj_val]
  exact mul_Wm_conj_cancel _ _ _
end st
end UnitaryBaseChange.MatrixLatticeDatum
end
end
section
open scoped NumberField Matrix Topology Classical TensorProduct ComplexConjugate
open NumberField MeasureTheory Matrix
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ scA aI coE)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.MatrixLatticeDatum
section st
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (q : MatFr A Z)
theorem complexConj_infinitePlace_eq (w : CP E) : AutomorphicRepresentationsGL.cpE (sg E) w = w := by
  refine Subtype.ext ?_
  show (w.1).comap ((sg E : E ≃+* E) : E →+* E) = w.1
  rw [← InfinitePlace.mk_embedding w.1, InfinitePlace.comap_mk]
  refine InfinitePlace.mk_eq_iff.2 (Or.inr ?_)
  ext a
  simp [ComplexEmbedding.conjugate_coe_eq, IsCMField.complexEmbedding_complexConj]
theorem localConj_eq_starRingEnd (w : CP E) : AutomorphicRepresentationsGL.tau (sg E) w = starRingEnd ℂ := by
  rcases AutomorphicRepresentationsGL.tau_or (sg E) w with h | h
  · exfalso
    have : ∀ a, coE w a = conj (coE w a) := fun a => by
      have := AutomorphicRepresentationsGL.complexEmbedding_transport (sg E) w a
      rw [h, complexConj_infinitePlace_eq] at this
      simpa [IsCMField.complexEmbedding_complexConj] using this
    have hr : ComplexEmbedding.IsReal (coE w) := by
      ext a
      exact (this a).symm
    exact (InfinitePlace.not_isReal_iff_isComplex.2 w.2) ((InfinitePlace.isReal_iff).2 (by
      rw [show coE w = (w.1).embedding from rfl] at hr; exact hr))
  · exact h
theorem adelicConj_infinite (x : GA E (Fin (2 * n + 1))) (w : CP E) : (AutomorphicRepresentationsGL.cjG (sg E) x).1.2 w = cj (x.1.2 w) := by
  show GeneralLinearGroup.map (AutomorphicRepresentationsGL.tau (sg E) w) (x.1.2 (AutomorphicRepresentationsGL.cpE (sg E) w)) = _
  rw [complexConj_infinitePlace_eq, localConj_eq_starRingEnd]; rfl
theorem ad_gam (i : A.I) (Y : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) :
    (q.gi i).val * (gam q).val.map (A.φ i) * Y * ((gam q)⁻¹).val.map (A.φ i) * ((q.gi i)⁻¹).val =
      A.S i * (q.gi i).val * Y * ((q.gi i)⁻¹).val * A.S i := by
  have hG : ((q.gi i)⁻¹).val = (q.gi i).valᴴ := by
    have h := q.gi_unit i
    calc ((q.gi i)⁻¹).val = ((q.gi i).valᴴ * (q.gi i).val) * ((q.gi i)⁻¹).val := by rw [h, Matrix.one_mul]
      _ = (q.gi i).valᴴ := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  have key : ∀ X : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) E,
      (q.gi i).val * (gam q).val.map (A.φ i) * (X.map (A.φ i))ᴴ * ((gam q)⁻¹).val.map (A.φ i) * ((q.gi i)⁻¹).val =
      A.S i * (q.gi i).val * (X.map (A.φ i))ᴴ * ((q.gi i)⁻¹).val * A.S i := fun X => by
    have h1 := q.arc i (star (q.α.symm X))
    rw [gam_spec, Matrix.map_mul, Matrix.map_mul] at h1
    have h2 := A.adj i (q.α.symm X)
    have h3 := q.arc i (q.α.symm X)
    rw [AlgEquiv.apply_symm_apply] at h3
    have h4 : ((X.map (starRingEnd E))ᵀ).map (A.φ i) = (X.map (A.φ i))ᴴ := Matrix.ext fun a b => by
      simp only [Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply]
      exact IsCMField.complexEmbedding_complexConj _ _ _
    rw [h4] at h1
    rw [h3, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hG, Matrix.conjTranspose_conjTranspose] at h2
    rw [h1] at h2
    rw [hG]
    simpa only [Arc.S, Matrix.mul_assoc, hG] using h2
  induction Y using Matrix.induction_on' with
  | h_zero => simp
  | h_add p r hp hr =>
    simp only [Matrix.mul_add, Matrix.add_mul, hp, hr]
  | h_std_basis a c z =>
    have e : Matrix.single a c z = z • ((Matrix.single c a (1 : E)).map (A.φ i))ᴴ := Matrix.ext fun u v => by
      by_cases h : a = u ∧ c = v
      · obtain ⟨rfl, rfl⟩ := h; simp
      · have h' : ¬ (c = v ∧ a = u) := fun k => h k.symm
        simp [Matrix.single_apply, h, h']
    rw [e]
    simp only [Matrix.mul_smul, Matrix.smul_mul, key]
end st
end UnitaryBaseChange.MatrixLatticeDatum
end
end
