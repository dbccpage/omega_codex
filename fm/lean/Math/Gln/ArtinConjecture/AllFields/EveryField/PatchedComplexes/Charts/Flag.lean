import Gln.ArtinConjecture.AllFields.Assembly.GenericInitialPoint
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.ChartCharacters
open _root_.ArtinAllFields.Gal Polynomial IsLocalRing ArtinSoluble.CA
variable {p n N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {Λ Z R O : Type} [CommRing Λ] [CommRing Z] [CommRing R] [CommRing O]
variable {t : Fin n → R} {y k : Mat n R} {q r : R[X]}

variable (t y) in
def pol : R[X] →ₗ[R] Mat n R := (Ot.of t).symm.toLinearMap ∘ₗ (aeval (Ot.of t y)).toLinearMap
@[simp] theorem pol_one : pol t y 1 = 1 := map_one (aeval (R := R) (Ot.of t y))
@[simp] theorem pol_X : pol t y X = y := aeval_X (R := R) (Ot.of t y)
theorem pol_mul : pol t y (q * r) = triangularAlgebraMul t (pol t y q) (pol t y r) := map_mul (aeval (Ot.of t y)) q r

theorem poly_ind {M : R[X] → Prop} (c : ∀ a : R, M (a • 1)) (add : ∀ q r, M q → M r → M (q + r)) (x : ∀ q, M q → M (X * q)) (q) : M q :=
  q.induction_on (fun a => by simpa [smul_eq_C_mul] using c a) add fun _ _ h => by convert x _ h using 1; ring

theorem map_pol (f : R →+* Z) : (pol t y q).map f = pol (f ∘ t) (y.map f) (q.map f) := by
  induction q using poly_ind with
  | c a => ext; simp [Matrix.one_apply, apply_ite f]
  | add q r a b => simp [Matrix.map_add, a, b]
  | x q h => simp [pol_mul, map_orderMul, h]

theorem map_orderMul_diag {f : R →+* Z} (h : ∀ j, f (t j) = 0) (i) : f (triangularAlgebraMul t y k i i) = f (y i i) * f (k i i) := by
  have := congrFun₂ (map_orderMul t f y k) i i
  rwa [show f ∘ t = 0 from funext h, triangularAlgebraMul_zero_diag] at this

theorem diag_pol {f : R →+* Z} (h : ∀ j, f (t j) = 0) (i) : f (pol t y q i i) = q.eval₂ f (f (y i i)) := by
  induction q using poly_ind <;> simp [pol_mul, map_orderMul_diag h, *]

theorem mul_uconj {u} (h : IsUni u k) (g : El n R) : triangularAlgebraMul t k (unipotentConj t k g).y = triangularAlgebraMul t g.y k := by
  have : triangularAlgebraMul t k (uinv t k) = 1 := congrArg El.y (h.uinv t).2.2
  simp [unipotentConj, ← orderMul_assoc, this]

theorem uconj_of_one {u} (h : IsUni u k) {g : El n R} (e : g.y = 1) : (unipotentConj t k g).y = 1 := by
  simpa [unipotentConj, e] using congrArg El.y (h.uinv t).2.1

theorem unit_uni {u} (h : IsUni u k) : IsUnit (Ot.of t k) :=
  ⟨⟨Ot.of t k, Ot.of t (uinv t k), congrArg El.y (h.uinv t).2.2, congrArg El.y (h.uinv t).2.1⟩, rfl⟩

theorem charpoly_conj {z} (u : IsUnit (Ot.of t k)) (e : triangularAlgebraMul t k z = triangularAlgebraMul t y k) : (toMat t y).charpoly = (toMat t z).charpoly := by
  obtain ⟨U, h⟩ := u.map (Ot.mat t)
  have := congrArg (toMat t) e
  rw [toMat_orderMul, toMat_orderMul, ← Ot.mat_of t k, ← h] at this
  rw [← U.mul_inv_eq_iff_eq_mul.2 this, Matrix.charpoly_mul_comm, U.inv_mul_cancel_left]

variable (t y) in
structure Split (r : Fin (n + 1) → R) : Prop where
  roots : (toMat t y).charpoly = ∏ i, (X - C (r i))
  flag : ∃ k, IsUni false k ∧ ∀ q (g : El n R), pol t y q = g.y → (unipotentConj t k g).y ∈ tri n R true ∧ ∀ i, (unipotentConj t k g).y i i = q.eval (r i)

theorem exists_split [IsCNL R] (ht : ∀ j, residue R (t j) = 0) (inj : Function.Injective fun i => residue R (y i i)) :
    ∃ r, Split t y r ∧ ∀ i, residue R (r i) = residue R (y i i) := by
  have tr (z : Mat n R) : ((toMat t z).map (residue R)).BlockTriangular id := fun i l (h : l < i) => by
    rw [Matrix.map_apply, toMat_apply, map_mul, map_wt, Gal.wt, Finset.prod_eq_zero (Finset.mem_univ (⟨l, by omega⟩ : Fin n)) (by simp [h, ht]), zero_mul]
  have cp : (toMat t y).charpoly.map (residue R) = ∏ i, (X - C (residue R (y i i))) := by
    rw [← Matrix.charpoly_map, Matrix.charpoly_of_upperTriangular _ (tr y)]; simp [toMat_apply]
  have H (i) : ∃ r Q, residue R r = residue R (y i i) ∧ pol t y (X * Q) = r • pol t y Q ∧ residue R (pol t y Q i i) ≠ 0 := by
    have z : ((toMat t y).charpoly.map (residue R)).eval (residue R (y i i)) = 0 := by
      rw [cp, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have d := Separable.eval₂_derivative_ne_zero (.id _) (cp ▸ separable_prod_X_sub_C_iff.2 inj) (eval₂_id.trans z)
    rw [eval₂_id, derivative_map] at d
    obtain ⟨r, a, b⟩ := HenselianRing.is_henselian (I := maximalIdeal R) _ (toMat t y).charpoly_monic (y i i)
      (by rwa [eval_map_apply, residue_eq_zero_iff] at z) (by rw [eval_map_apply] at d; exact d.isUnit)
    replace b : residue R r = residue R (y i i) := Ideal.Quotient.eq.2 b
    obtain ⟨Q, e⟩ := dvd_iff_isRoot.2 a
    refine ⟨r, Q, b, ?_, ?_⟩
    · rw [← sub_eq_zero, ← LinearMap.map_smul, ← LinearMap.map_sub, smul_eq_C_mul, ← sub_mul, ← e]; exact Ot.aeval_charpoly t y
    · rw [diag_pol ht]; simpa [e, b, eval_map] using d
  choose r Q res eig nz using H
  obtain ⟨u, un, e⟩ : ∃ u, IsUnit (Ot.of t u) ∧ ∀ q, triangularAlgebraMul t (pol t y q) u = triangularAlgebraMul t u (.diagonal fun i => q.eval (r i)) := by
    refine ⟨.of fun a i => pol t y (Q i) a i, ?_, fun q => Matrix.ext fun a i => ?_⟩
    · rw [Ot.isUnit_iff, ← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.det_of_upperTriangular (tr _)]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa [toMat_apply] using nz i
    have : pol t y (q * Q i) = q.eval (r i) • pol t y (Q i) := by
      induction q using poly_ind with
      | c a => simp
      | add q r a b => simp [add_mul, add_smul, a, b]
      | x q h => rw [mul_assoc, pol_mul, h, orderMul_smul, ← pol_mul, eig, smul_smul, mul_comm, eval_mul, eval_X]
    rw [pol_mul] at this
    exact (congrFun₂ this a i).trans (by simp [orderMul_apply, Matrix.diagonal_apply, mul_comm])
  refine ⟨r, ⟨?_, ?_⟩, res⟩
  · have := e X
    rw [pol_X] at this
    rw [charpoly_conj un this.symm, charpoly_tri (up := true) t fun i l (h : l < i) => Matrix.diagonal_apply_ne _ h.ne']; simp
  obtain ⟨k, hk, b, hb, rfl⟩ := exists_luDecomposition t (fun j => by rw [ringJacobson_eq_maximalIdeal, ← residue_eq_zero_iff, ht]) true un
  have ub (i) : IsUnit (b i i) := by
    have := (EisensteinLadder.FlagFilling.unit_diag (fun j => (residue_eq_zero_iff _).1 (ht j)) un i).map (residue R)
    rw [map_orderMul_diag ht] at this; exact .of_map (residue R) _ (isUnit_of_mul_isUnit_right this)
  refine ⟨k, hk, fun q g h => ?_⟩
  have : triangularAlgebraMul t (unipotentConj t k g).y b = triangularAlgebraMul t b (.diagonal fun i => q.eval (r i)) := (Ot.of t).injective <| (unit_uni hk).mul_left_cancel <| by
    rw [← Ot.of_algebraMul, ← Ot.of_algebraMul, ← orderMul_assoc, mul_uconj hk, ← h, orderMul_assoc, e, orderMul_assoc]
  generalize (unipotentConj t k g).y = z at this
  have H (i) : ∀ a, i ≤ a → z a i * b i i = b a i * q.eval (r i) := by
    induction i using WellFoundedLT.induction with | _ i ih
    intro a le
    have := congrFun₂ this a i
    rw [orderMul_apply, Fintype.sum_eq_single i] at this
    · simpa [orderMul_apply, Matrix.diagonal_apply] using this
    intro m ne
    obtain l | l := ne.lt_or_gt
    · have := ih m l a (l.le.trans le)
      rw [hb a m (l.trans_le le), zero_mul, (ub m).mul_left_eq_zero] at this; simp [this]
    · simp [hb m i l]
  exact ⟨fun a i (l : i < a) => (ub i).mul_left_eq_zero.1 (by rw [H i a l.le, hb a i l, zero_mul]),
    fun i => (ub i).mul_right_cancel ((H i i le_rfl).trans (mul_comm ..))⟩

theorem amalgam {L L' : Type} [Field L] [Field L'] (f : Λ →+* L) (g : Λ →+* L') (e : RingHom.ker f = RingHom.ker g) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (a : L →+* K) (b : L' →+* K), a.comp f = b.comp g := by
  have := RingHom.ker_isPrime f
  obtain ⟨k, _, c, a, b, ef, eg⟩ : ∃ (k : Type) (_ : Field k) (c : Λ →+* k) (a : k →+* L) (b : k →+* L'), (∀ x, a (c x) = f x) ∧ ∀ x, b (c x) = g x :=
    ⟨(RingHom.ker f).ResidueField, inferInstance, algebraMap _ _, _, _, (Ideal.ResidueField.lift_algebraMap (RingHom.ker f) f le_rfl fun x h => Ne.isUnit (a := f x) h),
      (Ideal.ResidueField.lift_algebraMap (RingHom.ker f) g e.le fun x h => Ne.isUnit (a := g x) fun z => h (e.ge z))⟩
  obtain rfl : a.comp c = f := RingHom.ext ef
  obtain rfl : b.comp c = g := RingHom.ext eg
  algebraize [a, b]
  obtain ⟨T, _, _, u, v, h⟩ : ∃ (T : Type) (_ : CommRing T) (_ : Nontrivial T) (u : L →+* T) (v : L' →+* T), u.comp a = v.comp b :=
    ⟨TensorProduct k L L', inferInstance, inferInstance, _, _, Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap⟩
  obtain ⟨M, _⟩ := Ideal.exists_maximal T
  let _ := Ideal.Quotient.field M
  have w := algebraMap T (AlgebraicClosure (T ⧸ M))
  exact ⟨AlgebraicClosure (T ⧸ M), inferInstance, inferInstance, w.comp u, w.comp v, RingHom.ext fun x => congrArg w (RingHom.congr_fun h (c x))⟩

variable (O) in
open Top.Gen in
theorem exists_stalk [IsCoef p O] [IsCNL Λ] [FFinite p Λ] (P : Ideal Λ) [hP : P.IsPrime] (hp : (p : Λ) ∈ P) :
    ∃ (B R : Type) (_ : CommRing B) (_ : IsCNL B) (_ : CommRing R) (_ : IsCNL R) (φ : Λ →+* B) (ι : O →+* B) (f : B →+* R),
      IsLocalHom φ ∧ IsLocalHom ι ∧ (f.comp φ).Flat ∧ (maximalIdeal R).comap (f.comp φ) = P := by
  have := charP_residue (le_maximalIdeal hP.ne_top hp)
  have := charP_residue (R := O) (IsCoef.maximalIdeal_eq.ge (Ideal.mem_span_singleton_self _))
  obtain ⟨K, _, _, a, b, -⟩ := amalgam (Int.castRingHom (ResidueField Λ)) (Int.castRingHom (ResidueField O))
    (by ext; simp [CharP.intCast_eq_zero_iff _ p])
  have := charP_of_injective_ringHom a.injective p
  obtain ⟨B, _, φ, r, h, e⟩ := exists_isStalk p (a.comp (residue Λ))
  have := h.cnl
  have := Stalk.isFFinite p h.surj
  obtain ⟨ι, ⟨-, e'⟩, -⟩ := Stalk.lift (etale_coef O) h.surj (Int.castRingHom B) (b.comp (residue O)) (Subsingleton.elim _ _)
  have : IsLocalHom (r.comp φ) := e ▸ RingHom.isLocalHom_comp _ _
  have : IsLocalHom (r.comp ι) := e' ▸ RingHom.isLocalHom_comp _ _
  have fl := h.flat
  obtain ⟨Q, _, hQ⟩ : ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap φ = P := by
    algebraize [φ]
    have : IsLocalHom (algebraMap Λ B) := isLocalHom_of_comp φ r
    have : Module.FaithfullyFlat Λ B := .of_flat_of_isLocalHom
    obtain ⟨Q, h, e⟩ := P.exists_isPrime_liesOver_of_faithfullyFlat (B := B)
    exact ⟨Q, h, e.over.symm⟩
  obtain ⟨R, _, _, _, f, fl', -, rfl⟩ := exists_at (p := p) Q (by simpa [← hQ] using hp)
  exact ⟨B, R, _, ‹_›, _, ‹_›, φ, ι, f, isLocalHom_of_comp _ r, isLocalHom_of_comp _ r, fl.comp fl', hQ⟩

theorem exists_adjoin [IsCNL Λ] [Nontrivial R] (f : Λ →+* R) {ι : Type} [Finite ι] (r : ι → R)
    (h : ∀ i, ∃ q : Λ[X], q.Monic ∧ q.eval₂ f (r i) = 0 ∧ q.map (residue Λ) = (X - 1) ^ N) :
    ∃ (Z : Type) (_ : CommRing Z) (_ : IsCNL Z) (j : Λ →+* Z) (g : Z →+* R) (s : ι → Z), IsLocalHom j ∧ Function.Injective g ∧ g.comp j = f ∧
      ∀ i, g (s i) = r i ∧ residue Z (s i) = 1 := by
  algebraize [f]
  let Z := Algebra.adjoin Λ (.range r)
  have fin : Module.Finite Λ Z := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range r) (Set.forall_mem_range.2 fun i => (h i).imp fun _ a => ⟨a.1, a.2.1⟩)
  let s (i) : Z := ⟨r i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have one (i) (M : Ideal Z) (_ : M.IsMaximal) : Ideal.Quotient.mk M (s i) = 1 := by
    obtain ⟨q, -, z, e⟩ := h i
    obtain ⟨c, k⟩ : ∃ c : ResidueField Λ →+* Z ⧸ M, c.comp (residue Λ) = (Ideal.Quotient.mk M).comp (algebraMap Λ Z) :=
      ⟨Ideal.quotientMap M _ (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := Λ) M)).ge, rfl⟩
    have := congrArg (eval₂ c (Ideal.Quotient.mk M (s i))) e
    rw [eval₂_map, k, ← hom_eval₂, show q.eval₂ (algebraMap Λ Z) (s i) = 0 from Subtype.ext ((hom_eval₂ q _ Z.val.toRingHom _).trans z), map_zero, eval₂_pow] at this
    simpa [sub_eq_zero] using eq_zero_of_pow_eq_zero this.symm
  have H (z : Z) : ∃ a, ∀ M : Ideal Z, M.IsMaximal → Ideal.Quotient.mk M z = Ideal.Quotient.mk M (algebraMap Λ Z a) := by
    obtain ⟨z, m⟩ := z
    induction m using Algebra.adjoin_induction with
    | mem z m => obtain ⟨i, rfl⟩ := m; exact ⟨1, by simpa only [map_one] using one i⟩
    | algebraMap a => exact ⟨a, fun _ _ => rfl⟩
    | add _ _ _ _ u v => obtain ⟨a, u⟩ := u; obtain ⟨b, v⟩ := v; exact ⟨a + b, fun M m => by rw [map_add, map_add, ← u M m, ← v M m]; rfl⟩
    | mul _ _ _ _ u v => obtain ⟨a, u⟩ := u; obtain ⟨b, v⟩ := v; exact ⟨a * b, fun M m => by rw [map_mul, map_mul, ← u M m, ← v M m]; rfl⟩
  have : IsLocalRing Z := .of_unique_max_ideal <| existsUnique_of_exists_of_unique (Ideal.exists_maximal Z) fun M M' m m' => Ideal.ext fun z => by
    obtain ⟨a, e⟩ := H z
    have (M : Ideal Z) (m : M.IsMaximal) : z ∈ M ↔ a ∈ maximalIdeal Λ := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, e M m, Ideal.Quotient.eq_zero_iff_mem, ← eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := Λ) M)]; rfl
    rw [this M m, this M' m']
  have fi := RingHom.finite_algebraMap.2 fin
  exact ⟨Z, inferInstance, isCNL_of_finite_of_isLocalRing _ fi, _, Z.val, s, Top.Gen.local_of_finite fi, Subtype.val_injective, rfl, fun i => ⟨rfl, one i (maximalIdeal Z) inferInstance⟩⟩

end ArtinAllFields.EF.Sh.ChartCharacters
