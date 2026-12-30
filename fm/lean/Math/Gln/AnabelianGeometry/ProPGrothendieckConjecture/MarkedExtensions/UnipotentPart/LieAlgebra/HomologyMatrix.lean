import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Matrix
section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
theorem transvection_mem_symplecticGroup (w : I ⊕ I → K) : 1 + vecMulVec w (J I K *ᵥ w) ∈ symplecticGroup I K := by
  have a : J I K *ᵥ (J I K *ᵥ w) = -w := by rw [mulVec_mulVec, J_squared, neg_mulVec, one_mulVec]
  have b : (J I K *ᵥ w) ᵥ* J I K = w := by rw [← mulVec_transpose, J_transpose, neg_mulVec, a, neg_neg]
  have c : w ⬝ᵥ (J I K *ᵥ w) = 0 := by simp [J, dotProduct, mulVec, Matrix.one_apply, mul_comm]
  rw [SymplecticGroup.mem_iff, transpose_add, transpose_one, transpose_vecMulVec, add_mul, one_mul, vecMulVec_mul, b, mul_add, mul_one, add_mul, mul_vecMulVec, a,
    vecMulVec_mul_vecMulVec, c]
  simp
theorem diagonal_mem_symplecticGroup (t : K) (h : t ≠ 0) : diagonal (Sum.elim (fun _ => t) fun _ => t⁻¹) ∈ symplecticGroup I K := by
  rw [SymplecticGroup.mem_iff, diagonal_transpose]
  ext (i | i) (k | k) <;> simp [J, Matrix.one_apply, h]
theorem eq_bot_or_eq_top_of_symplecticGroup_invariant {L : Type} [Field L] [Algebra K L] (A : Submodule L (I ⊕ I → L)) (h : ∀ B ∈ symplecticGroup I K, ∀ v ∈ A, B.map (algebraMap K L) *ᵥ v ∈ A) : A = ⊥ ∨ A = ⊤ := by
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨v, m, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  let c (w : I ⊕ I → K) : L := (algebraMap K L ∘ (J I K *ᵥ w)) ⬝ᵥ v
  have k : ∀ w, c w ≠ 0 → algebraMap K L ∘ w ∈ A := fun w e => by
    have := A.sub_mem (h _ (transvection_mem_symplecticGroup w) v m) m
    refine (A.smul_mem_iff e).1 (by
      convert this using 1
      ext i
      simp [c, mulVec, dotProduct, vecMulVec_apply, Matrix.one_apply, Finset.sum_add_distrib, Finset.mul_sum, -Fintype.sum_sum_type, apply_ite (algebraMap K L), mul_comm, mul_left_comm, mul_add])
  obtain ⟨w, hw⟩ : ∃ w, c w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 z
    refine ⟨J I K *ᵥ Pi.single i 1, ?_⟩
    simp only [c, mulVec_mulVec, J_squared, neg_mulVec, one_mulVec]
    simpa [dotProduct, Pi.single_apply, apply_ite (algebraMap K L), -Fintype.sum_sum_type] using hi
  have k' : ∀ u, algebraMap K L ∘ u ∈ A := fun u => by
    by_cases e : c u = 0
    · have := A.sub_mem (k (u + w) (by
        have : c (u + w) = c u + c w := by simp [c, mulVec_add, dotProduct, add_mul, Finset.sum_add_distrib, -Fintype.sum_sum_type]
        rwa [this, e, zero_add])) (k w hw)
      convert this using 1
      ext; simp
    · exact k u e
  refine eq_top_iff.2 fun u _ => ?_
  rw [← Finset.univ_sum_single u]
  refine A.sum_mem fun i _ => ?_
  convert A.smul_mem (u i) (k' (Pi.single i 1)) using 1
  ext j; simp [Pi.single_apply, apply_ite (algebraMap K L)]
theorem l0_lin {D : Set (Matrix I I K)} (S : Submodule K (Matrix I I K)) (B : Matrix I I K)
    (h : ∀ f : MvPolynomial (I × I) K, (∀ A ∈ D, f.eval (fun x => A x.1 x.2) = 0) → f.eval (fun x => B x.1 x.2) = 0) (hS : ∀ A ∈ D, A ∈ S) : B ∈ S := by
  by_contra n
  obtain ⟨f, a, b⟩ := S.exists_le_ker_of_notMem n
  have e : ∀ A : Matrix I I K, (∑ x : I × I, MvPolynomial.C (f (single x.1 x.2 1)) * MvPolynomial.X x).eval (fun x : I × I => A x.1 x.2) = f A := fun A => by
    conv_rhs => rw [matrix_eq_sum_single A]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  exact a (e B ▸ h _ fun A m => (e A).trans (b (hS A m)))
theorem vecMul_pow_sub_one_pow_eq_zero_of_zariski_dense {D : Set (Matrix I I K)} (B : Matrix I I K) (v : I → K) (m k : ℕ)
    (h : ∀ f : MvPolynomial (I × I) K, (∀ A ∈ D, f.eval (fun x => A x.1 x.2) = 0) → f.eval (fun x => B x.1 x.2) = 0) (hS : ∀ A ∈ D, v ᵥ* (A ^ m - 1) ^ k = 0) : v ᵥ* (B ^ m - 1) ^ k = 0 := by
  have e : ∀ (A : Matrix I I K) i, (((MvPolynomial.C ∘ v) ᵥ* (mvPolynomialX I I K ^ m - 1) ^ k) i).eval (fun x => A x.1 x.2) = (v ᵥ* (A ^ m - 1) ^ k) i := fun A i => by
    rw [RingHom.map_vecMul, ← RingHom.mapMatrix_apply, map_pow, map_sub, map_pow, map_one, mvPolynomialX_mapMatrix_eval]
    congr 1; ext; simp
  funext i
  exact (e B i).symm.trans (h _ fun A a => (e A i).trans (congrFun (hS A a) i))
end
section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} (X : HyperbolicMarkedExtension p g 0) (l : Fin g ⊕ Fin g → X.F →ₜ* Multiplicative ℤ_[p])
def l0_M (e : X.E) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p] := .of fun i k => (l k (KernelConj X.M e (Sum.elim X.M.S.a X.M.S.b i))).toAdd
theorem continuous_homologyMatrix : Continuous (l0_M X l) := continuous_pi fun _ => continuous_pi fun k => continuous_toAdd.comp ((l k).continuous.comp (continuous_kernelConj_apply X.M continuous_id continuous_const))
variable {l} (hl : ∀ k i, (l k (Sum.elim X.M.S.a X.M.S.b i)).toAdd = if i = k then 1 else 0)
include hl
theorem l0_ex {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (c : ℤ_[p] →+* R) (hc : Continuous c) (z : X.F → R) (hz : Continuous z)
    (h : ∀ x y, z (x * y) = z x + z y) (q : X.F) : z q = ∑ k, c (l k q).toAdd * z (Sum.elim X.M.S.a X.M.S.b k) := by
  let u : X.F →* Multiplicative R := MonoidHom.mk' (fun x => ofAdd (z x)) fun x y => congrArg ofAdd (h x y)
  let v : X.F →* Multiplicative R := MonoidHom.mk' (fun x => ofAdd (∑ k, c (l k x).toAdd * z (Sum.elim X.M.S.a X.M.S.b k))) fun x y => by
    simp only [map_mul, toAdd_mul, map_add, add_mul, Finset.sum_add_distrib, ofAdd_add]
  have e : ∀ i, u (Sum.elim X.M.S.a X.M.S.b i) = v (Sum.elim X.M.S.a X.M.S.b i) := fun i => congrArg ofAdd (by simp [hl, apply_ite c, -Fintype.sum_sum_type])
  refine congrFun (Continuous.ext_on (g := fun x => ∑ k, c (l k x).toAdd * z (Sum.elim X.M.S.a X.M.S.b k)) X.M.S.dense hz (continuous_finsetSum _ fun k _ => (hc.comp (continuous_toAdd.comp (l k).continuous)).mul continuous_const)
    (MonoidHom.eqOn_closure (f := u) (g := v) ?_)) q
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, _⟩)
  exacts [e (.inl i), e (.inr i), i.elim0]
theorem l0_ac (e : X.E) (q : X.F) : (fun k => (l k (KernelConj X.M e q)).toAdd) = (fun k => (l k q).toAdd) ᵥ* l0_M X l e := funext fun k =>
  l0_ex X hl (RingHom.id _) continuous_id (fun q => (l k (KernelConj X.M e q)).toAdd) (continuous_toAdd.comp ((l k).continuous.comp (continuous_kernelConj_apply X.M continuous_const continuous_id))) (by simp) q
theorem l0_j (q : X.F) : l0_M X l (X.M.j q) = 1 := Matrix.ext fun i k => by simp [l0_M, kernelConj_j_eq_conj, hl, Matrix.one_apply]
def l0_r : X.E →* Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p] where
  toFun e := l0_M X l e⁻¹
  map_one' := by simpa using l0_j X hl 1
  map_mul' a b := Matrix.ext fun i k => by
    have := congrFun (l0_ac X hl b⁻¹ (KernelConj X.M a⁻¹ (Sum.elim X.M.S.a X.M.S.b i))) k
    rw [← MulAut.mul_apply, ← map_mul, ← _root_.mul_inv_rev] at this
    exact this
theorem l0_pow (e : X.E) (m : ℕ) : l0_M X l (e ^ m) = l0_M X l e ^ m := by
  simpa [l0_r] using map_pow (l0_r X hl) e⁻¹ m
theorem l0_det (e : X.E) : (l0_M X l e).det ^ 2 = (X.χ (X.M.π e) : ℤ_[p]) ^ (g + g) := by
  have : (l0_M X l e)ᵀ * J (Fin g) ℤ_[p] * l0_M X l e = (X.χ (X.M.π e) : ℤ_[p]) • J (Fin g) ℤ_[p] := Matrix.ext fun i k => by
    have := (X.M.mark e _ (j_kernelConj X.M e)).2 (l k) (l i) (fun i => i.elim0) fun i => i.elim0
    have h1 := fun k i => hl k (.inl i)
    have h2 := fun k i => hl k (.inr i)
    simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    simp only [ProPSurfaceGroup.om, h1, h2, Function.comp] at this
    refine Eq.trans ?_ (this.trans ?_)
    · simp [Matrix.mul_apply, J, l0_M, Matrix.one_apply, mul_comm, sub_eq_add_neg, Finset.sum_add_distrib]
    · rcases i with i | i <;> rcases k with k | k <;> simp [J, Matrix.one_apply, eq_comm]
  have := congrArg det this
  rw [det_mul, det_mul, det_transpose, det_smul, Fintype.card_sum, Fintype.card_fin] at this
  exact (isUnit_det_J (Fin g) ℤ_[p]).mul_right_cancel (by rw [← this]; ring)
theorem l0_on (v : Fin g ⊕ Fin g → ℤ_[p]) : ∃ q, ∀ k, (l k q).toAdd = v k := by
  have c : IsClosed (Set.range fun q k => (l k q).toAdd) := (isCompact_range (continuous_pi fun k => continuous_toAdd.comp (l k).continuous)).isClosed
  have d : DenseRange (Pi.map fun (_ : Fin g ⊕ Fin g) (n : ℕ) => (n : ℤ_[p])) := DenseRange.piMap fun _ => PadicInt.denseRange_natCast
  obtain ⟨q, h⟩ : v ∈ Set.range fun q k => (l k q).toAdd := d.induction_on v c fun n => ⟨(Finset.univ.toList.map fun i => Sum.elim X.M.S.a X.M.S.b i ^ n i).prod, funext fun k => by
    beta_reduce
    rw [map_list_prod, List.map_map, Finset.prod_map_toList]
    simp [toAdd_prod, hl, -Fintype.sum_sum_type, -Fintype.prod_sum_type]⟩
  exact ⟨q, congrFun h⟩
end
theorem l0_w2 (w2 : W2) : L0 := by
  intro p _ g X W hp hW hZ hχ ⟨l, hl, hD⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 2 := ⟨g - 2, by have := X.hy; omega⟩
  let K := PadicAlgCl p
  let D := (fun e => (l0_M X l e).map (algebraMap ℤ_[p] ℚ_[p])) '' W.G
  have dn : ∀ B ∈ symplecticGroup (Fin (h + 2)) ℚ_[p], ∀ f : MvPolynomial _ ℚ_[p], (∀ A ∈ D, f.eval (fun x : _ × _ => A x.1 x.2) = 0) → f.eval (fun x => B x.1 x.2) = 0 :=
    fun B b f a => hD f (fun e m c k => by
      rw [show c = KernelConj X.M e from funext fun x => X.M.inj ((k x).trans (j_kernelConj X.M e x).symm)]
      have := a _ ⟨e, m, rfl⟩
      exact (congrArg (MvPolynomial.eval · f) (funext fun _ => rfl)).trans this) B b
  have rg : Set.range X.M.j = W.Z := Set.ext fun z => by rw [hZ]; exact (X.M.ex z).symm
  let L : X.F →ₜ* Multiplicative (Fin (h + 2 + (h + 2)) → ℤ_[p]) := ⟨MonoidHom.mk' (fun x => ofAdd fun i => (l (finSumFinEquiv.symm i) x).toAdd) fun x y => by
    simp only [map_mul]; rfl, continuous_ofAdd.comp (continuous_pi fun i => continuous_toAdd.comp (l _).continuous)⟩
  have k1 : ∀ x, L x = 1 → ∀ m : X.F →ₜ* Multiplicative ℤ_[p], m x = 1 := fun x e m => by
    refine (l0_ex X hl (RingHom.id _) continuous_id (fun q => (m q).toAdd) (continuous_toAdd.comp m.continuous) (by simp) x).trans (Finset.sum_eq_zero fun k _ => ?_)
    have : (l (finSumFinEquiv.symm (finSumFinEquiv k)) x).toAdd = 0 := congrFun e _
    rw [Equiv.symm_apply_apply] at this
    simp [this]
  have k2 : ∀ x, IsInUnipotentPart W (KernelConj X.M) x → L x = 1 := fun x ⟨U, k, u⟩ => by
    have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
    have := U.toSubgroup.finiteIndex_of_finite_quotient
    let m := U.toSubgroup.normalCore.index
    have f : ∀ y n, (fun k => (l k ((List.replicate n y).foldr (fun y z => KernelConj X.M y z * z⁻¹) x)).toAdd) = (fun k => (l k x).toAdd) ᵥ* (l0_M X l y - 1) ^ n := fun y n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← vecMul_vecMul, ← ih, vecMul_sub, vecMul_one, ← l0_ac X hl]; ext; simp [List.replicate_succ, sub_eq_add_neg]
    have z := vecMul_pow_sub_one_pow_eq_zero_of_zariski_dense _ (fun k => ((l k x).toAdd : ℚ_[p])) m k (dn _ (diagonal_mem_symplecticGroup 2 two_ne_zero)) (by
      rintro _ ⟨e, a, rfl⟩
      funext i
      have := congrArg (algebraMap ℤ_[p] ℚ_[p]) (congrFun (f (e ^ m) k) i)
      rw [u _ (List.length_replicate ..) fun y b => List.eq_of_mem_replicate b ▸ ⟨U.toSubgroup.normalCore_le (Subgroup.pow_index_mem _ e), pow_mem a m⟩, toAdd_one, RingHom.map_vecMul,
        ← RingHom.mapMatrix_apply, l0_pow X hl, map_pow, map_sub, map_pow, map_one] at this
      exact this.symm.trans (map_zero _))
    have n : (2 : ℚ_[p]) ^ m ≠ 1 := by exact_mod_cast (Nat.one_lt_two_pow Subgroup.FiniteIndex.index_ne_zero).ne'
    rw [diagonal_pow, ← diagonal_one, diagonal_sub, diagonal_pow] at z
    refine congrArg ofAdd (funext fun i => ?_)
    have := congrFun z (finSumFinEquiv.symm i)
    rw [vecMul_diagonal] at this
    refine PadicInt.coe_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero _ ?_))
    rcases finSumFinEquiv.symm i with i | i <;> simpa [sub_eq_zero] using n
  refine ⟨{ O := X.F, h := h, d := _, S := X.M.S, j := X.M.j, κ := KernelConj X.M, l := L, inj := X.M.inj, act := j_kernelConj X.M
            ex := fun e => by rw [hχ]; exact X.M.mark e _ (j_kernelConj X.M e)
            fib := ⟨fun x => rg.le ⟨x, rfl⟩, .of_forall fun z m => rg.ge m⟩
            onto := fun v => (l0_on X hl (v.toAdd ∘ finSumFinEquiv)).imp fun q e => congrArg ofAdd (funext fun i => (e _).trans (congrArg v.toAdd (Equiv.apply_symm_apply _ i)))
            ker := fun x => ⟨fun e => ⟨⊤, 0, fun u a _ => by rw [List.length_eq_zero_iff.1 a]; exact k1 x e⟩, k2 x⟩
            four := by omega }, rg, ?_, k1⟩
  let c : ℤ_[p] →+* K := (algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])
  have hc : Continuous c := (continuous_algebraMap ℚ_[p] K).comp continuous_subtype_val
  let ρ : (⊤ : Subgroup X.E) →* Module.End K (Fin (h + 2) ⊕ Fin (h + 2) → K) :=
    (Matrix.toLinAlgEquiv' (R := K)).toMonoidHom.comp (c.mapMatrix.toMonoidHom.comp ((l0_r X hl).comp (Subgroup.subtype ⊤)))
  have hρ : ∀ x, ρ x = toLin' ((l0_M X l x.1⁻¹).map c) := fun _ => rfl
  have sh : W.IsSheafRepresentation ρ := ⟨isOpen_univ, inferInstance, fun v => ⟨fun φ => φ.continuous_on_pi.comp
    (((((continuous_homologyMatrix X l).comp continuous_subtype_val.inv).matrix_map hc).matrix_mulVec continuous_const).sub continuous_const), .of_forall fun x m => by
      obtain ⟨q, e⟩ := rg.ge (W.Z.inv_mem m)
      simp [hρ, ← e, l0_j X hl]⟩⟩
  have ir : HasNoProperStableSubspace ρ := fun A a => eq_bot_or_eq_top_of_symplecticGroup_invariant (K := ℚ_[p]) A fun B b => l0_lin
    ⟨⟨⟨{B | ∀ v ∈ A, B.map (algebraMap ℚ_[p] K) *ᵥ v ∈ A}, fun s t v m => by rw [Matrix.map_add _ (map_add _), add_mulVec]; exact add_mem (s v m) (t v m)⟩, fun v m => by simp⟩,
      fun s B t v m => by
        rw [show (s • B).map (algebraMap ℚ_[p] K) = algebraMap ℚ_[p] K s • B.map (algebraMap ℚ_[p] K) from Matrix.ext fun _ _ => map_mul (algebraMap ℚ_[p] K) s _, smul_mulVec]
        exact A.smul_mem _ (t v m)⟩ B (dn B b) (by
      rintro _ ⟨e, -, rfl⟩ v m
      have := a ⟨e⁻¹, trivial⟩ v m
      rwa [hρ, inv_inv] at this)
  have wt := (w2 p _ W hp hW ⊤ _ ρ sh).2 (fun x q m => by
    rw [hρ, LinearMap.det_toLin', ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← norm_pow, ← map_pow, ← map_pow, Subgroup.coe_inv, inv_inv, l0_det X hl, map_pow, map_pow, norm_pow,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, ← (hW.2.2.2.2.2.2.2.2.1 _ _ m).2.1, hχ]
    rfl) (.inl ir)
  intro x q z α m _ hz n b
  have bs : ∀ y : X.F → K, y ∈ CoboundarySpan (1 : X.F →* K) (RingHom.id _) ↔ y = 0 := fun y => by
    simp [CoboundarySpan, show (fun _ : X.F => (0 : K)) = 0 from rfl]
  have ex := l0_ex X hl c hc z hz.1 fun x y => (hz.2 x y).trans (by simp)
  obtain ⟨w, rfl, e⟩ := wt ⟨x, trivial⟩ q α m (Module.End.hasEigenvalue_of_hasEigenvector (x := z ∘ Sum.elim X.M.S.a X.M.S.b) ⟨Module.End.mem_eigenspace_iff.2 (by
    rw [hρ, Subgroup.coe_inv, inv_inv]
    funext i
    exact (ex _).symm.trans (sub_eq_zero.1 (congrFun ((bs _).1 b) _))), fun e => n ((bs _).2 (funext fun y => (ex y).trans (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (congrFun e k))))⟩)
  rw [e, Real.rpow_one]
theorem l0_of (w2 : W2) (_fe : UniversalCharacterExists) (_hs : HS) : L0 := l0_w2 w2
end ProPGrothendieck.MarkedExtensions₂.B
