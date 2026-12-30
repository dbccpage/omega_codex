import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TameConstantTerm.BlockTriangular
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.CyclotomicFactorContinuity
import Gln.ArtinConjecture.AllFieldsProofs.Operators.ConstantTermLift.BigCell
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function
namespace ArtinAllFields.EF.Op.ConstantTermRatio.OneFunction
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsDist IsTest)

theorem eventually_right {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Zero B] {f : G → B}
    (h1 : IsLocallyConstant f) (h2 : HasCompactSupport f) : ∀ᶠ u in 𝓝 (1 : G), ∀ x, f (x * u) = f x := by
  have A : ∀ᶠ u in 𝓝 (1 : G), ∀ x ∈ tsupport f, f (x * u) = f x := h2.eventually_forall_of_forall_eventually fun x _ => by
    filter_upwards [(h1.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq (1, x),
      (h1.comp_continuous continuous_snd).eventually_eq ((1 : G), x)] with z a b
    exact a.trans ((congrArg f (mul_one x)).trans b.symm)
  filter_upwards [A, (continuous_inv.tendsto' (1 : G) 1 inv_one).eventually A] with u hu hu' x
  by_cases a : f x = 0
  · by_cases b : f (x * u) = 0
    · rw [a, b]
    · have := hu' (x * u) (subset_tsupport _ b)
      rw [mul_inv_cancel_right] at this
      rw [this] at a
      exact absurd a b
  · exact hu x (subset_tsupport _ a)

variable {p : ℕ} [Fact p.Prime] {K : ArtinSoluble.L.PField p} {a b : ℕ}

theorem levi_val (l : GL (Fin a) K × GL (Fin b) K) : (levi l).val = tri (l.1.val, l.2.val) 0 := rfl

theorem rad_levi_val (m : Matrix (Fin a) (Fin b) K) (l : GL (Fin a) K × GL (Fin b) K) :
    (rad m * levi l).val = tri (l.1.val, l.2.val) (m * l.2.val) := by
  rw [Units.val_mul, levi_val]
  show tri 1 m * tri _ 0 = _
  rw [tri_mul]; simp

theorem rad_levi_inv_val (m : Matrix (Fin a) (Fin b) K) (l : GL (Fin a) K × GL (Fin b) K) :
    ((rad m * levi l)⁻¹).val = tri ((l.1⁻¹).val, (l.2⁻¹).val) ((l.1⁻¹).val * -m) := by
  rw [mul_inv_rev, Units.val_mul, ← map_inv, levi_val]
  show tri _ 0 * tri 1 (-m) = _
  rw [tri_mul]; simp

theorem compact_coset {B : Type} [AddCommGroup B] {f : GL (Fin (a + b)) K → B} (hf : HasCompactSupport f) :
    HasCompactSupport fun l : GL (Fin a) K × GL (Fin b) K => cosetSum (radInt K a b) fun m => f (rad m * levi l) := by
  let ψ : GL (Fin (a + b)) K → (Matrix (Fin a) (Fin a) K × (Matrix (Fin a) (Fin a) K)ᵐᵒᵖ) × (Matrix (Fin b) (Fin b) K × (Matrix (Fin b) (Fin b) K)ᵐᵒᵖ) :=
    fun g => (((Tm.dg K a b g.val).1, MulOpposite.op (Tm.dg K a b (g⁻¹).val).1), ((Tm.dg K a b g.val).2, MulOpposite.op (Tm.dg K a b (g⁻¹).val).2))
  have c1 : Continuous fun x : Matrix (Fin (a + b)) (Fin (a + b)) K => (Tm.dg K a b x).1 := continuous_id.matrix_submatrix _ _
  have c2 : Continuous fun x : Matrix (Fin (a + b)) (Fin (a + b)) K => (Tm.dg K a b x).2 := continuous_id.matrix_submatrix _ _
  have cψ : Continuous ψ := ((c1.comp Units.continuous_val).prodMk (MulOpposite.continuous_op.comp (c1.comp Units.continuous_coe_inv))).prodMk
    ((c2.comp Units.continuous_val).prodMk (MulOpposite.continuous_op.comp (c2.comp Units.continuous_coe_inv)))
  have cE := (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin a) (Fin a) K)).prodMap
    (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin b) (Fin b) K))
  have Kc := cE.isCompact_preimage (hf.image cψ)
  have Kcl := (hf.image cψ).isClosed.preimage cE.continuous
  refine Kc.of_isClosed_subset isClosed_closure (closure_minimal (fun l c => ?_) Kcl)
  obtain ⟨y, hy⟩ : ∃ y : Matrix (Fin a) (Fin b) K ⧸ AddSubgroup.closure (radInt K a b), f (rad (Quotient.out y) * levi l) ≠ 0 := by
    by_contra h; push Not at h; exact c (finsum_eq_zero_of_forall_eq_zero h)
  refine ⟨_, subset_tsupport _ hy, ?_⟩
  simp only [ψ, rad_levi_val, rad_levi_inv_val, Tm.diagonalBlocks_blockTriangular]
  rfl

theorem finite_coset [FiniteDimensional ℚ_[p] K] {B : Type} [Zero B] {g : GL (Fin (a + b)) K → B} (hg : HasCompactSupport g) (l : GL (Fin a) K × GL (Fin b) K) :
    (support fun y : Matrix (Fin a) (Fin b) K ⧸ AddSubgroup.closure (radInt K a b) => g (rad (Quotient.out y) * levi l)).Finite := by
  have z : (0 : Matrix (Fin a) (Fin b) K) ∈ radInt K a b := by simp [radInt]
  have o : IsOpen (AddSubgroup.closure (radInt K a b) : Set (Matrix (Fin a) (Fin b) K)) :=
    AddSubgroup.isOpen_of_mem_nhds _ (g := 0) (Filter.mem_of_superset ((ArtinAllFieldsProofs.BigCellConstantTerm.isClopen_radInt (K := K) a b).2.mem_nhds z) AddSubgroup.subset_closure)
  have := QuotientAddGroup.discreteTopology o
  have c : Continuous fun x : GL (Fin (a + b)) K =>
      (QuotientAddGroup.mk (Tm.ur K a b (x * (levi l)⁻¹).val) : Matrix (Fin a) (Fin b) K ⧸ AddSubgroup.closure (radInt K a b)) :=
    QuotientAddGroup.continuous_mk.comp ((Units.continuous_val.comp (continuous_mul_const _)).matrix_submatrix _ _)
  refine ((hg.isCompact.image c).finite_of_discrete).subset fun y hy => ⟨_, subset_tsupport _ hy, ?_⟩
  simp only [mul_inv_cancel_right]
  show (QuotientAddGroup.mk (Tm.ur K a b (tri 1 (Quotient.out y))) : Matrix (Fin a) (Fin b) K ⧸ AddSubgroup.closure (radInt K a b)) = y
  rw [Tm.ur_tri_eq_self]
  exact Quotient.out_eq y

theorem smooth_right {G B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup B] {f : G → B} (h : IsSch .univ f) :
    IsLocallyConstant fun u x => f (x * u) := (IsLocallyConstant.iff_eventually_eq _).2 fun u =>
  (((continuous_const_mul u⁻¹).tendsto' u 1 (by simp)).eventually (eventually_right h.1 h.2)).mono fun v e => funext fun x => by simpa [mul_assoc] using e (x * u)

open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
variable [FiniteDimensional ℚ_[p] K] {B B' ι : Type} [CommRing B] [CommRing B'] {I : Ideal B} {f : GL (Fin (a + b)) K → B} {N : ℕ}

theorem isSch_parabolicConstantTerm (h : IsSch .univ f) : IsSch .univ (parabolicConstantTerm f) :=
  ⟨((smooth_right h).comp_continuous ArtinAllFieldsProofs.BigCellConstantTerm.continuous_levi).comp fun g => cosetSum (radInt K a b) fun m => g (rad m), compact_coset h.2, Set.subset_univ _⟩

theorem map_parabolicConstantTerm (h : HasCompactSupport f) (φ : B →+* B') (l) : φ (parabolicConstantTerm f l) = parabolicConstantTerm (fun g => φ (f g)) l := φ.toAddMonoidHom.map_finsum (finite_coset h l)

theorem mul_parabolicConstantTerm (h : HasCompactSupport f) (c : B) (l) : c * parabolicConstantTerm f l = parabolicConstantTerm (fun g => c * f g) l := (AddMonoidHom.mulLeft c).map_finsum (finite_coset h l)

theorem sum_parabolicConstantTerm {g : ι → GL (Fin (a + b)) K → B} (h : ∀ i, HasCompactSupport (g i)) (t : Finset ι) (l) : ∑ i ∈ t, parabolicConstantTerm (g i) l = parabolicConstantTerm (fun x => ∑ i ∈ t, g i x) l :=
  sum_finsum_comm _ _ fun i _ => finite_coset (h i) l

theorem isCont_parabolicConstantTerm (h : IsCont I f) : IsCont I (parabolicConstantTerm f) := ⟨compact_coset h.1, fun e => by
  rw [show _ ∘ _ = _ from funext (map_parabolicConstantTerm h.1 (Ideal.Quotient.mk (I ^ e)))]; exact (isSch_parabolicConstantTerm (h.isSchwartz_quotient_pow e)).1⟩

theorem parabolicConstantTerm_steps [Fintype ι] (h : HasCompactSupport f) {g : ι → GL (Fin (a + b)) K → B} (k : ∀ i, HasCompactSupport (g i)) {c : ι → B}
    (s : ∀ x, f x - ∑ i, c i * g i x ∈ I) (l) : parabolicConstantTerm f l - ∑ i, c i * parabolicConstantTerm (g i) l ∈ I := by
  have u (i) : HasCompactSupport fun x => c i * g i x := (k i).comp_left (mul_zero _)
  simp only [← Ideal.Quotient.eq, map_sum] at s ⊢
  simp only [map_parabolicConstantTerm h, mul_parabolicConstantTerm (k _), map_parabolicConstantTerm (u _), s]
  exact (sum_parabolicConstantTerm (fun i => (u i).comp_left (map_zero (Ideal.Quotient.mk I))) _ l).symm

theorem det_rad_levi (m) (l : GL (Fin a) K × GL (Fin b) K) : (rad m * levi l).det = l.1.det * l.2.det :=
  Units.ext ((congrArg Matrix.det (rad_levi_val m l)).trans (Tm.det_tri ..))

theorem parabolicConstantTerm_det (h : HasCompactSupport f) (δ : Kˣ →* B) (l) : parabolicConstantTerm (fun g => δ g.det * f g) l = δ l.1.det * δ l.2.det * parabolicConstantTerm f l := by
  rw [mul_parabolicConstantTerm h]; simp only [parabolicConstantTerm, det_rad_levi, δ.map_mul]

variable {𝔈 : Curve p} (F : Model 𝔈 K)

theorem cont_cen (N) : Continuous (cen N F) := Continuous.units_map _ (ArtinSoluble.L.Vec.OverconvergentVectorExistence.continuous_scalar (N := N) F)

theorem norm_cen (z) : ‖(cen N F z).det.val‖ = 1 := by
  show ‖(Matrix.diagonal fun _ : Fin N => ofUnramifiedQuadraticIntegers F z).det‖ = 1
  rw [Matrix.det_diagonal, norm_prod, FarTwistSite.norm_ofUnramifiedQuadraticIntegers, Finset.prod_const_one]

theorem smooth_cen {f : GL (Fin N) K → B} (h : IsSch .univ f) : IsLocallyConstant fun z g => f (cen N F z * g) := by
  have this (z g) : cen N F z * g = g * cen N F z := Units.ext (Algebra.commutes (ofUnramifiedQuadraticIntegers F z) g.val)
  simp only [this]; exact (smooth_right h).comp_continuous (cont_cen F N)

variable [Algebra (Z2 p) B] (hI : (p : B) ∈ I)

variable (B) in
def cycDet (j : ℕ) : GL (Fin N) K →* B where
  toFun g := algebraMap (Z2 p) B (toUnramifiedQuadraticIntegers (cyc g.val.det ^ j))
  map_one' := by simp [KappaUniqueness.cyc_one]
  map_mul' g h := by simp [KappaUniqueness.cyc_mul (KappaUniqueness.det_ne_zero g) (KappaUniqueness.det_ne_zero h), mul_pow]

theorem cterm_eq (l) : cterm f l = cycDet B a l.2 * parabolicConstantTerm f l := Algebra.smul_def ..

theorem cycDet_zero (g : GL (Fin N) K) : cycDet B 0 g = 1 := by simp [cycDet]

theorem cterm_steps [Fintype ι] (h : HasCompactSupport f) {g : ι → GL (Fin (a + b)) K → B} (k : ∀ i, HasCompactSupport (g i)) {c : ι → B}
    (s : ∀ x, f x - ∑ i, c i * g i x ∈ I) (l) : cterm f l - ∑ i, c i * cterm (g i) l ∈ I := by
  simpa only [cterm_eq, mul_sub, Finset.mul_sum, mul_left_comm] using I.mul_mem_left (cycDet B a l.2) (parabolicConstantTerm_steps h k s l)

theorem map_cterm [Algebra (Z2 p) B'] (h : HasCompactSupport f) (φ : B →+* B') (e : ∀ x : Z2 p, φ (algebraMap _ _ x) = algebraMap _ _ x) (δ : Kˣ →* B') (l) :
    cterm (fun g => δ g.det * φ (f g)) l = δ l.1.det * δ l.2.det * φ (cterm f l) := by
  rw [cterm_eq, cterm_eq, parabolicConstantTerm_det (f := fun g => φ (f g)) (h.comp_left φ.map_zero), φ.map_mul, map_parabolicConstantTerm h, show φ (cycDet B a l.2) = cycDet B' a l.2 from e _, mul_left_comm]

include hI
theorem smooth_cycDet (j e : ℕ) : IsLocallyConstant (Ideal.Quotient.mk (I ^ e) ∘ cycDet (K := K) (N := N) B j) :=
  LocalMeasure.smooth_iff.2 fun g => (KappaUniqueness.cyc_det_near g e).mono fun _ h => KappaUniqueness.map_toQuadraticIntegers_sub_mem_pow _ hI (KappaUniqueness.pow_dvd_pow_sub h j)

theorem isCont_cterm (h : IsCont I f) : IsCont I fun y : (((Z2 p)ˣ × (Z2 p)ˣ) × GL (Fin a) K) × GL (Fin b) K => cterm f (cen a F y.1.1.1 * y.1.2, cen b F y.1.1.2 * y.2) := by
  have c : IsCont I (cterm f) := by
    rw [funext (cterm_eq (f := f))]; exact (isCont_parabolicConstantTerm h).mul_left fun e => (smooth_cycDet hI a e).comp_continuous continuous_snd
  generalize cterm f = g at c
  have := cont_cen F a
  have := cont_cen F b
  refine ⟨.intro (((isCompact_univ (X := (Z2 p)ˣ × (Z2 p)ˣ)).prod c.1).image (f := fun x => ((x.1, (cen a F x.1.1)⁻¹ * x.2.1), (cen b F x.1.2)⁻¹ * x.2.2)) (by fun_prop))
    fun y n => not_not.1 fun k => n ⟨(y.1.1, _), ⟨trivial, subset_tsupport _ k⟩, by simp⟩, fun e => (c.2 e).comp_continuous (by fun_prop)⟩

end ArtinAllFields.EF.Op.ConstantTermRatio.OneFunction
