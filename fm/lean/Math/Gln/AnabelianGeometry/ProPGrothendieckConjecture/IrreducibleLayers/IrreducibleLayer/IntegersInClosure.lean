import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open Matrix Multiplicative
variable {p : ℕ} [Fact p.Prime]
def padicIntToAlgCl : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom
theorem comp_mulAut_mem_Zc_one {Q : Type} [Group Q] [TopologicalSpace Q] {l} (m : l ∈ IR.ContinuousTwistedCocycles (1 : Q →* PadicAlgCl p)) (c : MulAut Q) (o : Continuous c) : l ∘ c ∈ IR.ContinuousTwistedCocycles (1 : Q →* PadicAlgCl p) :=
  mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp o, fun u v => (congrArg l (map_mul c u v)).trans ((mem_continuousTwistedCocycles_iff₂.1 m).2 _ _)⟩
theorem exists_cohomology_coordinates_det_sq (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : ∃ L : (Fin Y.g ⊕ Fin Y.g → PadicAlgCl p) →ₗ[PadicAlgCl p] Y.Q → PadicAlgCl p, (∀ v, L v ∘ Sum.elim Y.a Y.b = v) ∧ (∀ v, L v ∈ IR.ContinuousTwistedCocycles (1 : Y.Q →* PadicAlgCl p)) ∧
    (∀ l ∈ IR.ContinuousTwistedCocycles (1 : Y.Q →* PadicAlgCl p), L (l ∘ Sum.elim Y.a Y.b) = l) ∧ ∃ n ≠ 0, ∀ c u, MapActsOnSecondHomologyBy p Y.a Y.b c u → LinearMap.det (LinearMap.funLeft _ _ (c ∘ Sum.elim Y.a Y.b) ∘ₗ L) ^ 2 = padicIntToAlgCl u ^ n := by
  choose f f1 f2 f3 using fun k : Fin Y.g ⊕ Fin Y.g => FinitelyGeneratedFields.et_ex Y.sf (fun i => (1 : Matrix (Fin Y.g ⊕ Fin Y.g) _ ℤ_[p]) (.inl i) k) fun i => (1 : Matrix (Fin Y.g ⊕ Fin Y.g) _ ℤ_[p]) (.inr i) k
  let M : (Y.Q → Y.Q) → Matrix _ _ ℤ_[p] := fun c => of fun j k => (f k (c (Sum.elim Y.a Y.b j))).toAdd
  have m1 : M id = 1 := Matrix.ext (Sum.forall.2 ⟨fun i k => f2 k i, fun i k => f3 k i⟩)
  have h : ∀ c k m, ((M c)ᵀ * J (Fin Y.g) ℤ_[p] * M c) k m = -om p (c ∘ Y.a) (c ∘ Y.b) (f k) (f m) := fun c k m => by
    simp [M, Matrix.mul_apply, J, Matrix.one_apply, om, sub_eq_add_neg, Finset.sum_add_distrib]
  let L := mulVecLin (of fun y k => padicIntToAlgCl (f k y).toAdd)
  have l0 : ∀ c v, L v ∘ c ∘ Sum.elim Y.a Y.b = (M c).map padicIntToAlgCl *ᵥ v := fun _ _ => rfl
  have l1 : ∀ v, L v ∘ Sum.elim Y.a Y.b = v := fun v => (l0 id v).trans (by rw [m1, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec])
  have l2 : ∀ v, L v ∈ IR.ContinuousTwistedCocycles (1 : Y.Q →* PadicAlgCl p) := fun v => mem_continuousTwistedCocycles_iff₂.2 ⟨show Continuous fun y => ∑ k, padicIntToAlgCl (f k y).toAdd * v k from continuous_finsetSum _ fun k _ => (((continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val).comp (f1 k)).mul continuous_const,
    fun x y => by simp [L, mulVec, dotProduct, add_mul, Finset.sum_add_distrib]⟩
  let t : IR.ContinuousTwistedCocycles (1 : Y.Q →* PadicAlgCl p) → Y.Q →* Multiplicative (PadicAlgCl p) := fun l => .mk' (fun y => ofAdd (l.1 y)) fun x y => congrArg ofAdd (((mem_continuousTwistedCocycles_iff₂.1 l.2).2 x y).trans (by simp))
  refine ⟨L, l1, l2, fun l m => funext (SurfaceGroupOuterActions.M.mk_dense (fun N o _ => Y.pro ⟨N, o⟩) Y.sf ((t ⟨_, l2 _⟩).eqLocus (t ⟨l, m⟩)) (isClosed_eq (mem_continuousTwistedCocycles_iff₂.1 (l2 (l ∘ Sum.elim Y.a Y.b))).1 (mem_continuousTwistedCocycles_iff₂.1 m).1 :) ?_), Fintype.card (Fin Y.g ⊕ Fin Y.g),
    by have := Y.sf.1; simp; omega, fun c u o => ?_⟩
  · rintro (i | i)
    exacts [congrFun (l1 _) (.inl i), congrFun (l1 _) (.inr i)]
  have e : (M c)ᵀ * J _ ℤ_[p] * M c = u.1 • J _ ℤ_[p] := Matrix.ext fun k m => by
    have := h id k m
    rw [m1, transpose_one, one_mul, mul_one] at this
    rw [h, o _ _ (f1 k) (f1 m), Matrix.smul_apply, this, smul_eq_mul, mul_neg]
    rfl
  replace e := congrArg det e
  rw [det_mul, det_mul, det_transpose, det_smul, mul_right_comm, (isUnit_det_J _ _).mul_left_inj, ← sq] at e
  rw [show LinearMap.funLeft _ _ (c ∘ Sum.elim Y.a Y.b) ∘ₗ L = toLin' ((M c).map padicIntToAlgCl) from LinearMap.ext (l0 c), LinearMap.det_toLin', ← map_pow, ← e, map_pow, RingHom.map_det]
  rfl
theorem largeEigenvaluesLargeMultiplier_holds : LargeEigenvaluesLargeMultiplier := by
  intro p _ Y c ι cc
  obtain ⟨l, m, cl, cm, o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  have ci : Continuous c.symm := (cc.homeoOfEquivCompactToT2 (f := c.toEquiv)).continuous_symm
  have s := fun l' m' a b => FinitelyGeneratedFields.et_scale Y.sf l' m' l m a b cl cm o c.toMonoidHom
  refine ⟨⟨Units.mkOfMulEqOne _ _ ((s (l.comp c.symm.toMonoidHom) (m.comp c.symm.toMonoidHom) (cl.comp ci) (cm.comp ci)).symm.trans (by simpa [om] using o)), s, fun u h => Units.ext ?_⟩, fun u h a f => ?_⟩
  · exact ((h l m cl cm).trans (by rw [o, mul_one])).symm
  obtain ⟨L, l1, l2, l3, n, -, k⟩ := exists_cohomology_coordinates_det_sq Y
  have e := congrArg (‖ι ·‖) (k c u h)
  simp only [map_pow, norm_pow] at e
  rw [show ‖ι (padicIntToAlgCl u)‖ = 1 from (((ι.comp padicIntToAlgCl).toMonoidHom.comp (Units.coeHom _)).isOfFinOrder f).norm_eq_one, one_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at e
  have : ∀ α, Module.End.HasEigenvalue (LinearMap.funLeft _ _ (c ∘ Sum.elim Y.a Y.b) ∘ₗ L) α → 1 < ‖ι α‖ := fun α w => by
    obtain ⟨v, w⟩ := w.exists_hasEigenvector
    exact a α _ (l2 v) (fun z => w.2 ((l1 v).symm.trans (by rw [z]; rfl))) ((l3 _ (comp_mulAut_mem_Zc_one (l2 v) c cc)).symm.trans ((congrArg L w.apply_eq_smul).trans (map_smul L α v)))
  generalize LinearMap.funLeft _ _ (c ∘ Sum.elim Y.a Y.b) ∘ₗ L = A at e this
  have _ : Nonempty (Fin Y.g) := ⟨⟨0, by have := Y.sf.1; omega⟩⟩
  obtain ⟨α, w⟩ := Module.End.exists_eigenvalue A
  have r : ∀ β, β ∈ A.charpoly.roots ↔ Module.End.HasEigenvalue A β := fun β => by rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Module.End.hasEigenvalue_iff_isRoot_charpoly]
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ((r α).2 w)
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), ht, Multiset.prod_cons, map_mul, norm_mul] at e
  exact (one_lt_mul_of_lt_of_le (this α w) (Multiset.prod_induction (1 ≤ ‖ι ·‖) t (fun x y a b => by rw [map_mul, norm_mul]; exact one_le_mul_of_one_le_of_one_le a b) (by simp)
    fun β b => (this β ((r β).1 (ht ▸ Multiset.mem_cons_of_mem b))).le)).ne' e
end ProPGrothendieck.IR.SingleIrreducibleLayer
