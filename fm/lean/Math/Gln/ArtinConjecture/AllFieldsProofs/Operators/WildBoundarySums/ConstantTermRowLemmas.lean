import Gln.ArtinConjecture.AllFieldsProofs.Operators.WildBoundarySums.OneWildPlace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.WildPlaceContraction
open ArtinAllFields.EF.Op
open ArtinSoluble.C.Rec (Pole)
open ArtinSoluble.L.Loc (Curve Model Z2)
open scoped Weak
set_option linter.unusedSectionVars false

section basic
variable {p : ℕ} [Fact p.Prime]

theorem ringHom_eq_of_nil {R : Type} [CommRing R] {e : ℕ} (h : (p : R) ^ e = 0) (f g : ℤ_[p] →+* R) : f = g := by
  ext x
  obtain ⟨y, hy⟩ : ∃ y : ℤ_[p], x - (PadicInt.appr x e : ℤ_[p]) = (p : ℤ_[p]) ^ e * y :=
    Ideal.mem_span_singleton'.1 (PadicInt.appr_spec e x) |>.imp fun y h => by rw [← h, mul_comm]
  rw [show x = (PadicInt.appr x e : ℤ_[p]) + (p : ℤ_[p]) ^ e * y by rw [← hy]; ring]
  simp only [map_add, map_mul, map_pow, map_natCast, h, zero_mul]

theorem isSch_comp {X B B' : Type} [TopologicalSpace X] [CommRing B] [CommRing B'] {I : Ideal B} {F : X → B}
    (h : IsCont I F) (φ : B →+* B') {e : ℕ} (le : I ^ e ≤ RingHom.ker φ) : ArtinAllFields.Cx.Lc.IsSch Set.univ fun x => φ (F x) := by
  refine ⟨?_, h.compact.comp_left (map_zero φ), by simp⟩
  have : (fun x => φ (F x)) = Ideal.Quotient.lift (I ^ e) φ (fun a m => le m) ∘ (Ideal.Quotient.mk (I ^ e) ∘ F) := by
    funext x; exact (Ideal.Quotient.lift_mk _ _ _).symm
  rw [this]
  exact (h.smooth e).comp _

end basic

section loc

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

theorem continuous_levi : Continuous (levi : GL (Fin a) K × GL (Fin b) K → GL (Fin (a + b)) K) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Tm.continuous_tri.comp (((Units.continuous_val.comp continuous_fst).prodMk (Units.continuous_val.comp continuous_snd)).prodMk continuous_const)
  · have e : (fun l : GL (Fin a) K × GL (Fin b) K => ((levi l)⁻¹ : GL (Fin (a + b)) K).val) = fun l => tri ((l.1⁻¹).val, (l.2⁻¹).val) 0 := by
      funext l; rw [← map_inv]; rfl
    rw [e]
    exact Tm.continuous_tri.comp (((Units.continuous_coe_inv.comp continuous_fst).prodMk (Units.continuous_coe_inv.comp continuous_snd)).prodMk continuous_const)

theorem smooth_coset {B : Type} [AddCommGroup B] {f : GL (Fin (a + b)) K → B}
    (hf : ∀ᶠ u in 𝓝 (1 : GL (Fin (a + b)) K), ∀ x, f (x * u) = f x) :
    IsLocallyConstant fun l : GL (Fin a) K × GL (Fin b) K => cosetSum (radInt K a b) fun m => f (rad m * levi l) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun l₀ => ?_
  have t : Tendsto (fun l => levi (l₀⁻¹ * l)) (𝓝 l₀) (𝓝 1) := by
    have := (continuous_levi.comp ((continuous_const : Continuous fun _ : GL (Fin a) K × GL (Fin b) K => l₀⁻¹).mul continuous_id)).tendsto l₀
    simpa only [Function.comp_def, Pi.mul_apply, id, inv_mul_cancel, map_one] using this
  filter_upwards [t.eventually hf] with l e
  refine congrArg _ (funext fun m => ?_)
  rw [← e (rad m * levi l₀), mul_assoc, ← map_mul, mul_inv_cancel_left]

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
    AddSubgroup.isOpen_of_mem_nhds _ (g := 0) (Filter.mem_of_superset ((Tm.radicalIntAddSubgroup_test K a b).1.mem_nhds z) AddSubgroup.subset_closure)
  have := QuotientAddGroup.discreteTopology o
  have c : Continuous fun x : GL (Fin (a + b)) K =>
      (QuotientAddGroup.mk (Tm.ur K a b (x * (levi l)⁻¹).val) : Matrix (Fin a) (Fin b) K ⧸ AddSubgroup.closure (radInt K a b)) :=
    QuotientAddGroup.continuous_mk.comp ((Units.continuous_val.comp (continuous_mul_const _)).matrix_submatrix _ _)
  refine ((hg.isCompact.image c).finite_of_discrete).subset fun y hy => ⟨_, subset_tsupport _ hy, ?_⟩
  simp only [mul_inv_cancel_right]
  show (QuotientAddGroup.mk (Tm.ur K a b (tri 1 (Quotient.out y))) : Matrix (Fin a) (Fin b) K ⧸ AddSubgroup.closure (radInt K a b)) = y
  rw [Tm.ur_tri_eq_self]
  exact Quotient.out_eq y

end loc

section cyc
variable {p : ℕ} [Fact p.Prime] {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K]

theorem continuous_algNorm : Continuous (Algebra.norm ℚ_[p] (S := K)) :=
  (Algebra.leftMulMatrix (Module.finBasis ℚ_[p] K)).toLinearMap.continuous_of_finiteDimensional.matrix_det.congr
    fun x => (Algebra.norm_eq_matrix_det (Module.finBasis ℚ_[p] K) x).symm

theorem coe_cyc {x : K} (hx : x ≠ 0) :
    ((cyc x : ℤ_[p]) : ℚ_[p]) = Algebra.norm ℚ_[p] x / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] x).valuation := by
  have n0 : Algebra.norm ℚ_[p] x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx
  have h : ‖Algebra.norm ℚ_[p] x / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] x).valuation‖ ≤ 1 := by
    rw [norm_div, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation n0,
      div_self (zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  exact Function.invFun_eq ⟨⟨_, h⟩, rfl⟩

theorem continuousAt_cyc {x : K} (hx : x ≠ 0) : ContinuousAt (fun y : K => ((cyc y : ℤ_[p]) : ℚ_[p])) x := by
  have n0 : Algebra.norm ℚ_[p] x ≠ 0 := Algebra.norm_ne_zero_iff.2 hx
  have near : ∀ᶠ q in 𝓝 (Algebra.norm ℚ_[p] x), q.valuation = (Algebra.norm ℚ_[p] x).valuation := by
    filter_upwards [Metric.ball_mem_nhds (Algebra.norm ℚ_[p] x) (norm_pos_iff.2 n0)] with q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have e : ‖q‖ = ‖Algebra.norm ℚ_[p] x‖ := by
      exact (Padic.norm_eq_of_norm_sub_lt_left (by rwa [norm_sub_rev])).symm
    have q0 : q ≠ 0 := fun h => n0 (norm_eq_zero.1 (e ▸ (by rw [h, norm_zero])))
    rw [Padic.norm_eq_zpow_neg_valuation q0, Padic.norm_eq_zpow_neg_valuation n0] at e
    have := zpow_right_injective₀ (a := (p : ℝ)) (by exact_mod_cast (Fact.out : p.Prime).pos) (by exact_mod_cast (Fact.out : p.Prime).ne_one) e
    linarith
  refine ContinuousAt.congr (f := fun y => Algebra.norm ℚ_[p] y / (p : ℚ_[p]) ^ (Algebra.norm ℚ_[p] x).valuation)
    ((continuous_algNorm.div_const _).continuousAt) ?_
  filter_upwards [(continuous_algNorm.tendsto x).eventually near, isOpen_ne.mem_nhds hx] with y h1 h2
  rw [coe_cyc h2, h1]

theorem continuous_cyc_det {N : ℕ} : Continuous fun g : GL (Fin N) K => cyc g.val.det := by
  refine Topology.IsEmbedding.subtypeVal.continuous_iff.2 (continuous_iff_continuousAt.2 fun g => ?_)
  have d0 : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero
  exact ContinuousAt.comp (f := fun g : GL (Fin N) K => g.val.det) (continuousAt_cyc d0) (Units.continuous_val.matrix_det).continuousAt

theorem smooth_of_nil {R : Type} [CommRing R] (ρ : ℤ_[p] →+* R) {e : ℕ} (h : ρ (p : ℤ_[p]) ^ e = 0) : IsLocallyConstant ρ := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos : (0 : ℝ) < p) (-(e : ℤ)))] with y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((PadicInt.norm_le_pow_iff_mem_span_pow (y - x) e).1 hy)
  have : y = x + c * (p : ℤ_[p]) ^ e := by rw [hc]; ring
  rw [this, map_add, map_mul, map_pow, h, mul_zero, add_zero]

end cyc

section joint
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) {a b : ℕ}

theorem continuous_cen (N : ℕ) : Continuous (ArtinSoluble.L.Vec.cen N F) := by
  refine Units.continuous_iff.2 ⟨(ArtinSoluble.L.Vec.OverconvergentVectorExistence.continuous_scalar (N := N) F).comp Units.continuous_val, ?_⟩
  have e : (fun z : (Z2 p)ˣ => ((ArtinSoluble.L.Vec.cen N F z)⁻¹ : GL (Fin N) K).val) =
      fun z => algebraMap K (Matrix (Fin N) (Fin N) K) (ArtinSoluble.L.Vec.ofUnramifiedQuadraticIntegers F (z⁻¹ : (Z2 p)ˣ).val) := by
    funext z; rw [← map_inv]; rfl
  rw [e]
  exact (ArtinSoluble.L.Vec.OverconvergentVectorExistence.continuous_scalar (N := N) F).comp Units.continuous_coe_inv

theorem isCompact_units : IsCompact (Set.univ : Set (Z2 p)ˣ) := by
  simpa using (Units.isClosedEmbedding_embedProduct (α := Z2 p)).isCompact_preimage (isCompact_univ.prod isCompact_univ)

variable {B : Type} [CommRing B] [Algebra (Z2 p) B] {I : Ideal B}

theorem isCont_cterm (hpI : (p : B) ∈ I) {f : GL (Fin (a + b)) K → B} (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    IsCont I fun y : (((Z2 p)ˣ × (Z2 p)ˣ) × GL (Fin a) K) × GL (Fin b) K =>
      cterm f (ArtinSoluble.L.Vec.cen a F y.1.1.1 * y.1.2, ArtinSoluble.L.Vec.cen b F y.1.1.2 * y.2) := by
  set C : GL (Fin a) K × GL (Fin b) K → B := fun l => cosetSum (radInt K a b) fun m => f (rad m * levi l) with hC
  let ψ : (((Z2 p)ˣ × (Z2 p)ˣ) × GL (Fin a) K) × GL (Fin b) K → GL (Fin a) K × GL (Fin b) K :=
    fun y => (ArtinSoluble.L.Vec.cen a F y.1.1.1 * y.1.2, ArtinSoluble.L.Vec.cen b F y.1.1.2 * y.2)
  have cψ : Continuous ψ := (((continuous_cen F a).comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).mul
    (continuous_snd.comp continuous_fst)).prodMk (((continuous_cen F b).comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).mul continuous_snd)
  have eq : (fun y => cterm f (ψ y)) = fun y => algebraMap (Z2 p) B (ArtinSoluble.L.Vec.toUnramifiedQuadraticIntegers (cyc ((ψ y).2.val.det) ^ a)) * C (ψ y) := by
    funext y; exact Algebra.smul_def _ _
  refine ⟨?_, fun e => ?_⟩
  · have Kc := compact_coset (a := a) (b := b) hc
    let θ : ((Z2 p)ˣ × (Z2 p)ˣ) × (GL (Fin a) K × GL (Fin b) K) → (((Z2 p)ˣ × (Z2 p)ˣ) × GL (Fin a) K) × GL (Fin b) K :=
      fun x => ((x.1, (ArtinSoluble.L.Vec.cen a F x.1.1)⁻¹ * x.2.1), (ArtinSoluble.L.Vec.cen b F x.1.2)⁻¹ * x.2.2)
    have cθ : Continuous θ := (continuous_fst.prodMk (((continuous_cen F a).comp (continuous_fst.comp continuous_fst)).inv.mul
      (continuous_fst.comp continuous_snd))).prodMk (((continuous_cen F b).comp (continuous_snd.comp continuous_fst)).inv.mul
      (continuous_snd.comp continuous_snd))
    have T := ((isCompact_units.prod isCompact_units).prod Kc).image cθ
    refine T.of_isClosed_subset isClosed_closure (closure_minimal (fun y hy => ?_) T.isClosed)
    refine ⟨((y.1.1), ψ y), ⟨⟨trivial, trivial⟩, subset_tsupport _ fun h => hy ?_⟩, ?_⟩
    · show cterm f (ψ y) = 0
      rw [congrFun eq y]
      exact (congrArg _ h).trans (mul_zero _)
    · simp [θ, ψ]
  · have ρ0 : ((Ideal.Quotient.mk (I ^ e)).comp ((algebraMap (Z2 p) B).comp ArtinSoluble.L.Vec.toUnramifiedQuadraticIntegers)) (p : ℤ_[p]) ^ e = 0 := by
      have h1 : (Ideal.Quotient.mk (I ^ e)) ((p : B) ^ e) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hpI e)
      simpa using h1
    have s1 := (smooth_of_nil _ ρ0).comp_continuous ((continuous_cyc_det.comp (continuous_snd.comp cψ)).pow a)
    have s2 := ((smooth_coset (eventually_right hf hc)).comp_continuous cψ).comp (Ideal.Quotient.mk (I ^ e))
    convert s1.mul s2 using 1
    funext y
    have := congrFun eq y
    simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, RingHom.comp_apply] at this ⊢
    rw [show cterm f (ArtinSoluble.L.Vec.cen a F y.1.1.1 * y.1.2, ArtinSoluble.L.Vec.cen b F y.1.1.2 * y.2) = cterm f (ψ y) from rfl, this,
      map_mul, map_pow, map_pow, map_pow]

end joint

section gen

theorem isCont_slice {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [CommRing B] {I : Ideal B}
    {Φ : Y × X → B} (h : IsCont I Φ) (y : Y) : IsCont I fun x => Φ (y, x) := by
  refine ⟨?_, fun e => (h.smooth e).comp_continuous (Continuous.prodMk_right y)⟩
  have K := h.compact.isCompact.image continuous_snd
  refine K.of_isClosed_subset isClosed_closure (closure_minimal (fun x hx => ⟨(y, x), subset_tsupport _ hx, rfl⟩) K.isClosed)

theorem integ_sum_mul {X R : Type} [TopologicalSpace X] [CommRing R] {μ : Set X → R} (d : ArtinAllFields.Kron.IsDist Set.univ μ)
    {ι : Type} (S : Finset ι) (w : ι → R) {g : ι → X → R} (hg : ∀ i ∈ S, ArtinAllFields.Cx.Lc.IsSch Set.univ (g i)) :
    ∑ i ∈ S, ArtinAllFields.Cx.integ μ (g i) * w i = ArtinAllFields.Cx.integ μ fun x => ∑ i ∈ S, g i x * w i := by
  rw [ArtinAllFields.Cx.Lc.integ_sum d fun i m => (hg i m).comp (· * w i) (zero_mul _)]
  refine Finset.sum_congr rfl fun i m => ?_
  have := ArtinAllFields.Cx.Lc.integ_map d (hg i m) (LinearMap.mulRight R (w i))
  simpa only [LinearMap.mulRight_apply] using this.symm

end gen

section Bd
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L]
  {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] (𝔟 : Bd Λ A L)

theorem p_mem : (p : ArtinSoluble.L.Edge.𝔸 𝔟.Λ₀ 𝔟.E) ∈ ArtinSoluble.L.Edge.𝕀 𝔟.Λ₀ 𝔟.E := by
  have : (p : ArtinSoluble.Iwasawa 𝔟.Λ₀ 𝔟.G) ∈ ArtinSoluble.L.Edge.I 𝔟.Λ₀ 𝔟.E := Ideal.mem_sup_left (by
    rw [← map_natCast (algebraMap 𝔟.Λ₀ (ArtinSoluble.Iwasawa 𝔟.Λ₀ 𝔟.G))]
    exact Ideal.mem_map_of_mem _ (ArtinSoluble.PComplete.mem_maximalIdeal p 𝔟.Λ₀))
  have := Ideal.mem_map_of_mem (algebraMap (ArtinSoluble.Iwasawa 𝔟.Λ₀ 𝔟.G) (ArtinSoluble.L.Edge.𝔸 𝔟.Λ₀ 𝔟.E)) this
  rwa [map_natCast] at this

theorem p_nil : ∃ e : ℕ, (p : A) ^ e = 0 ∧ ArtinSoluble.L.Edge.𝕀 𝔟.Λ₀ 𝔟.E ^ e ≤ RingHom.ker 𝔟.φ := by
  obtain ⟨e, he⟩ := 𝔟.nil
  refine ⟨e, ?_, he⟩
  have := he (Ideal.pow_mem_pow (p_mem 𝔟) e)
  rwa [RingHom.mem_ker, map_pow, map_natCast] at this

theorem boundary_map_toQuadraticIntegers [Algebra ℤ_[p] A] (c : ℤ_[p]) :
    𝔟.φ (algebraMap (Z2 p) (ArtinSoluble.L.Edge.𝔸 𝔟.Λ₀ 𝔟.E) (ArtinSoluble.L.Vec.toUnramifiedQuadraticIntegers c)) = algebraMap ℤ_[p] A c := by
  obtain ⟨e, h, -⟩ := p_nil 𝔟
  exact congrArg (· c) (ringHom_eq_of_nil h (𝔟.φ.comp ((algebraMap (Z2 p) _).comp ArtinSoluble.L.Vec.toUnramifiedQuadraticIntegers)) (algebraMap ℤ_[p] A))

end Bd

end ArtinAllFieldsProofs.WildPlaceContraction
