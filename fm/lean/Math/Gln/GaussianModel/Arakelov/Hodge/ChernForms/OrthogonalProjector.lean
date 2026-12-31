import Gln.GaussianModel.Arakelov.Hodge.ChernForms.ProjectorForms
import Gln.GaussianModel.Arakelov.FlagBundles.ImagesAndKernels
import Gln.GaussianModel.Arakelov.IntegralModels.MultihomogeneousForms
import Mathlib.Analysis.Matrix.Spectrum

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open ComplexConjugate Filter Topology GaussianVarieties GaussianVarieties.Weil Arakelov.Statement Matrix Finset Module
open MvPolynomial (aeval eval)
open scoped ContDiff ComplexOrder
variable {X : Factor} {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {x : AmbientAffineSpace X.blocks} {r : ℕ}

theorem exists_inverse [DecidableEq I] {S} {A : AmbientAffineSpace S → Matrix I I ℂ} (s : HasSmoothEntries A) (herm : ∀ x, (A x).IsHermitian) (rank : ∀ x ∈ locus S, (A x).rank = r) :
    ∃ B : AmbientAffineSpace S → Matrix I I ℂ, HasSmoothEntries B ∧ ∀ x ∈ locus S, A x * (A x * B x) = A x := by
  let M : Matrix I I (smooths S) := .of fun i j => ⟨_, s i j⟩
  let φ (x) : smooths S →+* ℂ := (Pi.evalRingHom _ x).comp (smooths S).val.toRingHom
  obtain ⟨Q, h⟩ : ∃ Q : Polynomial (smooths S), ∀ x ∈ locus S, φ x (Q.coeff 0) ≠ 0 ∧ A x * (Q.map (φ x)).aeval (A x) = 0 := by
    refine ⟨M.charpoly /ₘ .X ^ (Fintype.card I - r), fun x m => ?_⟩
    have : (A x).charpoly.rootMultiplicity 0 = Fintype.card I - r := by
      rw [← rank x m, (herm x).rank_eq_card_non_zero_eigs, ← Fintype.card_subtype_compl, ← Polynomial.count_roots, (herm x).roots_charpoly_eq_eigenvalues, Multiset.count_map, Fintype.card_subtype]
      exact congrArg _ (Multiset.filter_congr fun _ _ => eq_comm.trans (by simp))
    have e : (M.charpoly /ₘ .X ^ (Fintype.card I - r)).map (φ x) = (A x).charpoly /ₘ (.X - .C 0) ^ (A x).charpoly.rootMultiplicity 0 := by
      rw [Polynomial.map_divByMonic _ (Polynomial.monic_X_pow _), ← charpoly_map, this]; simp; rfl
    rw [← Polynomial.coeff_map, e, Polynomial.coeff_zero_eq_eval_zero]
    refine ⟨Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero _ (charpoly_monic _).ne_zero, ?_⟩
    have z := congr(($((A x).charpoly.pow_mul_divByMonic_rootMultiplicity_eq 0)).aeval (A x))
    generalize (A x).charpoly /ₘ _ = P at z ⊢
    simp only [map_mul, map_pow, map_zero, sub_zero, Polynomial.aeval_X, aeval_self_charpoly] at z
    generalize (A x).charpoly.rootMultiplicity 0 = k, P.aeval (A x) = Y at z ⊢
    induction k generalizing Y with
    | zero => simp_all
    | succ k ih => exact (conjTranspose_mul_self_mul_eq_zero ..).1 (by rw [herm x, mul_assoc, ih _ (by rwa [← mul_assoc])])
  refine ⟨fun x => -(φ x (Q.coeff 0))⁻¹ • (φ x).mapMatrix (Q.divX.aeval M), fun i j =>
    Smooth.mul (neg_mem (s := smooths S) (Smooth.inv (Q.coeff 0).2 fun x m => (h x m).1)) (Q.divX.aeval M i j).2, fun x m => ?_⟩
  obtain ⟨n, z⟩ := h x m
  rw [← show (φ x).mapMatrix (Q.aeval M) = (Q.map (φ x)).aeval (A x) from
    Polynomial.map_aeval_eq_aeval_map (by ext; simp [algebraMap_matrix_apply, apply_ite (φ x)]) .., ← Q.X_mul_divX_add, map_add, map_add, map_mul, map_mul, Polynomial.aeval_X,
    show (φ x).mapMatrix ((Polynomial.C (Q.coeff 0)).aeval M) = φ x (Q.coeff 0) • 1 by ext; simp [algebraMap_matrix_apply, apply_ite (φ x), one_apply], mul_add] at z
  rw [mul_smul_comm, mul_smul_comm, show A x * (A x * _) = _ from eq_neg_of_add_eq_zero_left z]; simp [n]

structure Weight (a : ℤ) (M : AmbientAffineSpace X.blocks → Matrix I J ℂ) : Prop where
  near : ∀ x ∈ locus _, ∀ᶠ y in 𝓝 x, ∀ i j, ContDiffAt ℝ ∞ (M · i j) y
  scale {t : ℂ} : t ≠ 0 → ∀ x, M (t • x) = t ^ a • M x

variable {a b : ℤ} {u : AmbientAffineSpace X.blocks → Matrix I J ℂ} {v : AmbientAffineSpace X.blocks → Matrix J K ℂ}

theorem weight_zero : Weight 0 u ↔ HasSmoothEntries u :=
  ⟨fun h i j => ⟨fun x m => (h.1 x m).mono fun _ h => h i j, fun n x => congrFun₂ ((h.2 (n ()) x).trans (one_smul ..)) i j⟩,
    fun h => ⟨fun x m => eventually_all.2 fun i => eventually_all.2 fun j => (h i j).1 x m, fun n x => .trans (Matrix.ext fun i j => (h i j).2 (fun _ => n) x) (one_smul ..).symm⟩⟩

theorem Weight.mul (h : Weight a u) (k : Weight b v) : Weight (a + b) fun x => u x * v x :=
  ⟨fun x m => ((h.1 x m).and (k.1 x m)).mono fun _ h i l => .sum fun j _ => (h.1 i j).mul (h.2 j l), fun n x => by simp [h.2 n, k.2 n, zpow_add₀ n, smul_smul, mul_comm]⟩

theorem Weight.smooths (h : Weight a u) (k : Weight b v) (e : a + b = 0 := by omega) : HasSmoothEntries fun x => u x * v x := weight_zero.1 (e ▸ h.mul k)

theorem square_smul (t : ℂ) : square (t • x) () = t * conj t * square x () := by simp [square, mul_mul_mul_comm t, mul_sum]

theorem Weight.adjoint {a : ℕ} (h : Weight a u) : Weight (-a) fun x => (square x () ^ a)⁻¹ • (u x)ᴴ :=
  ⟨fun x m => ((h.1 x m).and (isOpen_opens.eventually_mem m.1)).mono fun y h i j =>
    .mul (.inv (by unfold square; fun_prop) (pow_ne_zero _ (square_ne h.2 _))) (contDiff_conj.comp_contDiffAt y (h.1 j i)), fun {t} n x => by
      have : conj t ≠ 0 := by simpa
      simp [h.2 n, square_smul, smul_smul, mul_pow]; congr 1; field_simp⟩

theorem Weight.exists_inverse {a : ℕ} (h : Weight a u) (rank : ∀ x ∈ locus _, (u x).rank = r) :
    ∃ v : AmbientAffineSpace X.blocks → Matrix J I ℂ, Weight (-a) v ∧ ∀ x ∈ locus _, (u x * v x).IsHermitian ∧ u x * v x * u x = u x := by
  classical
  obtain ⟨B, s, e⟩ := Hodge.exists_inverse (r := r) (h.smooths h.adjoint) (fun x => by simp [IsHermitian, square_eq]) fun x m => by
    rw [Matrix.mul_smul, smul_eq_diagonal_mul, rank_mul_eq_right_of_isUnit_det _ _ (by simp [square_ne m.1]), rank_self_mul_conjTranspose, rank x m]
  refine ⟨_, add_zero (-a : ℤ) ▸ h.adjoint.mul (weight_zero.2 s), fun x m => ?_⟩
  specialize e x m
  rw [← Matrix.mul_assoc]
  generalize hp : u x * ((square x () ^ a)⁻¹ • (u x)ᴴ) * B x = p at e ⊢
  have key : pᴴ * u x = u x := by
    have := (self_mul_conjTranspose_mul_eq_zero (u x) (p - 1)).1 (by simpa [square_ne m.1, mul_sub, sub_eq_zero] using e)
    simpa [Matrix.sub_mul, sub_eq_zero] using congr(($this)ᴴ)
  have self : pᴴ * p = p := by conv_lhs => arg 2; rw [← hp]
                               rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, key, hp]
  have herm : p.IsHermitian := self ▸ isHermitian_conjTranspose_mul_self p
  exact ⟨herm, by rwa [herm] at key⟩

theorem proj_mul {p : Matrix I I ℂ} {M : Matrix I J ℂ} (i : p * p = p) (le : M.mulVecLin.range ≤ p.mulVecLin.range) : p * M = M :=
  mulVec_injective (funext fun v => (le ⟨v, rfl⟩).elim fun w (e : p *ᵥ w = M *ᵥ v) => by rw [← mulVec_mulVec, ← e, mulVec_mulVec, i])

theorem range_mul_le (M : Matrix I J ℂ) (N : Matrix J K ℂ) : (M * N).mulVecLin.range ≤ M.mulVecLin.range := mulVecLin_mul M N ▸ LinearMap.range_comp_le_range ..

theorem range_proj {M : Matrix I J ℂ} {N : Matrix J I ℂ} (h : M * N * M = M) : (M * N).mulVecLin.range = M.mulVecLin.range :=
  (range_mul_le ..).antisymm (by simpa only [h] using range_mul_le (M * N) M)

def complex (M : Flag.Arrow X I J) (x : AmbientAffineSpace X.blocks) : Matrix J I ℂ := M.val.map (aeval (up.symm x))

theorem diff_complex (M : Flag.Arrow X I J) (j i) : ContDiff ℂ ∞ (complex M · j i) :=
  (AnalyticOnNhd.aeval_mvPolynomial (f := fun (x : AmbientAffineSpace X.blocks) j => x ⟨(), j⟩) (fun _ x _ => analyticAt_pi_iff.1 (analyticAt_id (z := x)) _) _).contDiff

theorem weight_complex (M : Flag.Arrow X I J) : Weight M.deg (complex M) :=
  ⟨fun _ _ => .of_forall fun _ _ _ => ((diff_complex M _ _).restrict_scalars ℝ).contDiffAt, fun {t} _ x => Matrix.ext fun j i => aeval_smul (M.homogeneous j i) t (up.symm x)⟩

variable [Algebra Qbar ℂ] {E : Flag.Family X J}

def fibre (E : Flag.Family X J) (x : AmbientAffineSpace X.blocks) : Submodule ℂ (J → ℂ) :=
  .span ℂ {(aeval (up.symm x) <| s ·) | (s : J → MvPolynomial X.Var Qbar) (_ : ∀ v y, LiesOnLine₂ v y → (eval v <| s ·) ∈ E y)}

theorem exists_rank (m : x ∈ locus _) (M : Matrix J I (MvPolynomial X.Var Qbar)) : ∃ v y, LiesOnLine₂ (P := X) v y ∧ (∃ j, v j ≠ 0) ∧ (M.map (aeval (up.symm x))).rank = (M.map (eval v)).rank := by
  have le {k : Type} [Field k] {M : Matrix J I k} {r} {p : Fin r → J} {q} (h : (M.submatrix p q).det ≠ 0) : r ≤ M.rank := by
    simpa [rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 h.isUnit)] using M.rank_submatrix_le p q
  obtain ⟨p, q, n⟩ := exists_minor (M.map (aeval (up.symm x))) rfl
  obtain ⟨v, y, o, nz, n, z⟩ := exists_special m (p := (M.submatrix p q).det) (by rwa [AlgHom.map_det])
  obtain ⟨p', q', n'⟩ := exists_minor (M.map (eval v)) rfl
  exact ⟨v, y, o, nz, (le (p := p) (q := q) (by rwa [RingHom.map_det] at n)).antisymm
    (le (p := p') (q := q') fun e => n' (((eval v).map_det _).symm.trans (z (M.submatrix p' q').det (by rwa [AlgHom.map_det]))))⟩

theorem value_on (M : Flag.Arrow X I J) {v y c} (e : ∀ j, v j = c * y.1.rep j) : ((M.val.map (MvPolynomial.map (algebraMap ℤ Qbar))).map (eval v)).mulVecLin = c ^ M.deg • M.at y :=
  .trans (congrArg _ (Matrix.ext fun j i => (MvPolynomial.eval_map ..).trans (funext e ▸ aeval_smul (M.homogeneous j i) c y.1.rep))) (map_smul (mulVecBilin Qbar Qbar) _ (M.val.map (aeval y.1.rep)))

theorem complex_eq (M : Flag.Arrow X I J) : (M.val.map (MvPolynomial.map (algebraMap ℤ Qbar))).map (aeval (up.symm x)) = complex M x :=
  Matrix.ext fun _ _ => MvPolynomial.aeval_map_algebraMap ..

theorem fibre_mono {E' : Flag.Family X J} (h : E ≤ E') : fibre E x ≤ fibre E' x := Submodule.span_mono fun _ ⟨s, k, e⟩ => ⟨s, fun v y o => h y (k v y o), e⟩

theorem map_fibre {E : Flag.Family X I} (M : Flag.Arrow X I J) : (fibre E x).map (complex M x).mulVecLin ≤ fibre (fun y => (E y).map (M.at y)) x := by
  rw [fibre, Submodule.map_span_le]
  rintro _ ⟨s, h, rfl⟩
  refine Submodule.subset_span ⟨M.val.map (MvPolynomial.map (algebraMap ℤ Qbar)) *ᵥ s, fun v y ⟨c, e⟩ => ?_, complex_eq (x := x) M ▸ funext (RingHom.map_mulVec (aeval _).toRingHom _ s)⟩
  exact Set.mem_of_eq_of_mem ((funext ((eval v).map_mulVec _ s)).trans (LinearMap.congr_fun (value_on M e) _)) (Submodule.smul_mem _ _ ⟨_, h v y ⟨c, e⟩, rfl⟩)

theorem fibre_top : fibre (⊤ : Flag.Family X J) x = ⊤ := by
  classical exact top_unique ((Pi.basisFun ℂ J).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun j => ⟨Pi.single j 1, by simp, by ext; simp [Pi.single_apply]⟩)))

theorem fibre_eq (m : x ∈ locus _) (rank : ∀ y, finrank Qbar (E y) = r) {M : Flag.Arrow X I J} (span : ∀ y, (M.at y).range = E y) :
    fibre E x = (complex M x).mulVecLin.range ∧ (complex M x).rank = r := by
  have key (s : J → MvPolynomial X.Var Qbar) (h : ∀ v y, LiesOnLine₂ v y → (eval v <| s ·) ∈ E y) : finrank ℂ ↥(ℂ ∙ (aeval (up.symm x) <| s ·) ⊔ (complex M x).mulVecLin.range) = r := by
    let N := M.val.map (MvPolynomial.map (algebraMap ℤ Qbar))
    have split {k : Type} [Field k] (φ : _ → k) : ((Matrix.of fun j i => Option.elim i (s j) (N j)).map φ).mulVecLin.range = k ∙ (φ <| s ·) ⊔ (N.map φ).mulVecLin.range := by
      rw [range_mulVecLin, range_mulVecLin, Option.range_eq, Submodule.span_insert]; rfl
    obtain ⟨v, y, ⟨c, o⟩, ⟨j, n⟩, e⟩ := exists_rank m (.of fun j i => Option.elim i (s j) (N j))
    rwa [Matrix.rank, Matrix.rank, split, split, complex_eq, value_on M o, LinearMap.range_smul _ _ (pow_ne_zero _ (left_ne_zero_of_mul (o j ▸ n))), span,
      sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem ..).2 (h v y ⟨c, o⟩)), rank] at e
  have zero := key 0 fun _ y _ => Set.mem_of_eq_of_mem (funext (by simp)) (E y).zero_mem
  rw [Submodule.span_singleton_eq_bot.2 (funext (by simp)), bot_sup_eq] at zero
  refine ⟨le_antisymm (Submodule.span_le.2 fun _ ⟨s, h, e⟩ => e ▸
    (Submodule.eq_of_le_of_finrank_eq le_sup_right (zero.trans (key s h).symm)).ge (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))) ?_, zero⟩
  simpa [fibre_top, span] using map_fibre (x := x) (E := ⊤) M

theorem finrank_fibre (m : x ∈ locus _) (h : Flag.IsSub E r) : finrank ℂ (fibre E x) = r := let ⟨a, _, _, _, b⟩ := h; (fibre_eq m a b).1 ▸ (fibre_eq m a b).2

structure Projects (E : Flag.Family X J) (p : AmbientAffineSpace X.blocks → Matrix J J ℂ) : Prop where
  smooth : HasSmoothEntries p
  idem : ∀ x ∈ locus _, p x * p x = p x
  herm : ∀ x ∈ locus _, (p x).IsHermitian
  range : ∀ x ∈ locus _, (p x).mulVecLin.range = fibre E x

theorem exists_projects (h : Flag.IsSub E r) : ∃ p, Projects E p ∧ ∀ [DecidableEq J] k, chern k p ∈ type _ k k := by
  obtain ⟨rank, I, _, M, span⟩ := h
  obtain ⟨v, w, e⟩ := (weight_complex M).exists_inverse fun x m => (fibre_eq m rank span).2
  have h : Projects E _ := ⟨(weight_complex M).smooths w, fun x m => by rw [← Matrix.mul_assoc, (e x m).2], fun x m => (e x m).1,
    fun x m => (range_proj (e x m).2).trans (fibre_eq m rank span).1.symm⟩
  exact ⟨_, h, h.1.type h.2 h.3 (fun _ _ => (diff_complex M _ _).differentiable (by simp)) fun x m => ⟨(e x m).2, _, rfl⟩⟩

theorem Projects.le {E' p q} (h : Projects E p) (k : Projects E' q) (le : E ≤ E') (m : x ∈ locus _) : q x * p x = p x ∧ p x * q x = p x := by
  have := proj_mul (k.2 x m) ((h.4 x m).trans_le ((fibre_mono le).trans (k.4 x m).ge))
  exact ⟨this, by simpa [(h.3 x m).eq, (k.3 x m).eq] using congr(($this)ᴴ)⟩

end Arakelov.Hodge
