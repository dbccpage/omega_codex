import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Tamagawa
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Adeles
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.StandardTests
open Classical

section group
variable {G R : Type} [Group G] [AddCommMonoid R] {U : Subgroup G} {a y : G}

theorem out_eq {X : Sort*} (f : G → X) (h : ∀ a, ∀ u ∈ U, f (a * u) = f a) (a : G) : f (a : G ⧸ U).out = f a := by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U a
  rw [e, h _ _ u.2]

variable (U y a) in
def MemDoubleCoset₃ : Prop := ∃ u ∈ U, ∃ v ∈ U, a = u * y * v

theorem MemDoubleCoset₃.symm : MemDoubleCoset₃ U a y → MemDoubleCoset₃ U y a := fun ⟨_, u, _, v, e⟩ => ⟨_, inv_mem u, _, inv_mem v, by rw [e]; group⟩
theorem MemDoubleCoset₃.inv : MemDoubleCoset₃ U a y → MemDoubleCoset₃ U a⁻¹ y⁻¹ := fun ⟨_, u, _, v, e⟩ => ⟨_, inv_mem v, _, inv_mem u, by rw [e]; group⟩
theorem MemDoubleCoset₃.trans {b} : MemDoubleCoset₃ U a b → MemDoubleCoset₃ U b y → MemDoubleCoset₃ U a y := fun ⟨_, u, _, v, e⟩ ⟨_, u', _, v', f⟩ => ⟨_, mul_mem u u', _, mul_mem v' v, by rw [e, f]; group⟩
theorem MemDoubleCoset₃.iff {b} (h : MemDoubleCoset₃ U a b) : MemDoubleCoset₃ U a y ↔ MemDoubleCoset₃ U b y := ⟨h.symm.trans, h.trans⟩

theorem mem_orbit : (a : G ⧸ U) ∈ MulAction.orbit U (y : G ⧸ U) ↔ MemDoubleCoset₃ U a y :=
  ⟨fun ⟨u, h⟩ => ⟨u, u.2, _, QuotientGroup.eq.1 h, (mul_inv_cancel_left _ _).symm⟩, fun ⟨u, h, _, v, e⟩ => ⟨⟨u, h⟩, e ▸ (QuotientGroup.mk_mul_of_mem _ v).symm⟩⟩

theorem sum_quot {s t : Finset (G ⧸ U)} (θ : G ≃ G) (h : ∀ a b, a⁻¹ * b ∈ U ↔ (θ a)⁻¹ * θ b ∈ U) (m : ∀ a : G, ↑a ∈ s ↔ ↑(θ a) ∈ t)
    (f : G → R) (hf : ∀ a, ∀ u ∈ U, f (a * u) = f a) : ∑ x ∈ t, f x.out = ∑ x ∈ s, f (θ x.out) := by
  let e : G ⧸ U ≃ G ⧸ U := Quotient.congr θ fun a b => by simpa only [QuotientGroup.leftRel_apply] using h a b
  refine (Finset.sum_equiv e (QuotientGroup.mk_surjective.forall.2 m) fun x _ => ?_).symm
  exact (out_eq f hf (θ x.out)).symm.trans (congrArg (fun x => f (e x).out) x.out_eq)
end group

theorem smith {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] {N : ℕ} {A : Matrix (Fin N) (Fin N) O} (h : A.det ≠ 0) :
    ∃ u v : GL (Fin N) O, (u.val * A * v.val).IsSymm := by
  have i : Function.Injective A.mulVecLin := (injective_iff_map_eq_zero _).2 fun _ => eq_zero_of_mulVec_eq_zero h
  let e := LinearEquiv.ofInjective _ i
  obtain ⟨b, a, c, H⟩ := Submodule.exists_smith_normal_form_of_rank_eq (Pi.basisFun O (Fin N)) e.symm.finrank_eq
  have ex (b : Module.Basis (Fin N) O (Fin N → O)) : ∃ u : GL (Fin N) O, u.val = .of fun i j => b j i :=
    @isUnit_of_invertible _ _ _ ((Pi.basisFun O (Fin N)).invertibleToMatrix b)
  obtain ⟨u, hu⟩ := ex b
  obtain ⟨v, hv⟩ := ex (c.map e.symm)
  have : A * v.val = u.val * diagonal a := Matrix.ext fun i j => by
    rw [mul_diagonal, hu, hv, mul_comm _ (a j)]; exact congrFun ((congrArg Subtype.val (e.apply_symm_apply (c j))).trans (H j)) i
  exact ⟨u⁻¹, v, by rw [mul_assoc, this, u.inv_mul_cancel_left]; exact isSymm_diagonal _⟩

theorem cartan {E : Type} [Field E] (O : ValuationSubring E) [IsPrincipalIdealRing O] {N : ℕ} (g : GL (Fin N) E) :
    ∃ t : GL (Fin N) E, t.val.IsSymm ∧ MemDoubleCoset₃ (GeneralLinearGroup.map O.subtype).range g t := by
  obtain ⟨c, A, c0, e⟩ : ∃ (c : E) (A : Matrix (Fin N) (Fin N) O), c ≠ 0 ∧ A.map O.subtype = c • g.val := by
    obtain ⟨c, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) fun i : Fin N × Fin N => g.val i.1 i.2
    choose A h using h
    exact ⟨c.1, .of A.curry, by simp, Matrix.ext fun i j => h (i, j)⟩
  obtain ⟨u, v, s⟩ := smith (A := A) (ne_zero_of_map (f := O.subtype) (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, e, det_smul]; exact mul_ne_zero (pow_ne_zero _ c0) g.det_ne_zero))
  refine ⟨_, ?_, .symm ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩⟩
  have s := (s.map O.subtype).smul c⁻¹
  rwa [Matrix.map_mul, Matrix.map_mul, e, Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ c0] at s

section field
variable {E : Type} [NontriviallyNormedField E] {N : ℕ}

theorem dense_gl : DenseRange (Units.val : GL (Fin N) E → _) := fun x => by
  have c : Continuous fun t : E => algebraMap E (Matrix (Fin N) (Fin N) E) t - -x := (continuous_algebraMap _ _).sub continuous_const
  simpa using map_mem_closure (t := .range (Units.val : GL (Fin N) E → _)) c (dense_univ.diff_finite (-x).finite_spectrum 0) fun t h => spectrum.notMem_iff.1 h.2

open scoped Matrix.Norms.Operator in
theorem isOpenMap_gl [CompleteSpace E] : IsOpenMap (Units.val : GL (Fin N) E → _) :=
  @Units.isOpenMap_val _ Matrix.linftyOpNormedRing (@instHasSummableGeomSeriesOfCompleteSpace _ _ (inferInstanceAs (CompleteSpace (Fin N → Fin N → E))))
end field

section field
variable {E : Type} [NormedField E] {N : ℕ}

def it : GL (Fin N) E ≃* GL (Fin N) E :=
  let f (a : GL (Fin N) E) : GL (Fin N) E := ⟨a⁻¹.valᵀ, a.valᵀ, by rw [← transpose_mul, a.mul_inv, transpose_one], by rw [← transpose_mul, a.inv_mul, transpose_one]⟩
  ⟨⟨f, f, fun _ => rfl, fun _ => rfl⟩, fun _ _ => Units.ext (transpose_mul _ _)⟩

variable [IsUltrametricDist E]
variable (E) in
def int : Subring E where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' h k := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)
  mul_mem' h k := (norm_mul_le _ _).trans (mul_le_one₀ h (norm_nonneg _) k)

variable (E N) in
def IntegralMatrixRing : Subring (Matrix (Fin N) (Fin N) E) := (int E).matrix
theorem mem_integralMatrixRing_iff {x} : x ∈ IntegralMatrixRing E N ↔ ∀ i j, ‖x i j‖ ≤ 1 := Iff.rfl

theorem isOpen_integralMatrixRing : IsOpen (SetLike.coe (IntegralMatrixRing E N)) := IsOpen.matrix (S := {x : E | ‖x‖ ≤ 1}) (by
  simpa [Metric.closedBall] using IsUltrametricDist.isOpen_closedBall (0 : E) one_ne_zero)

theorem range_eq {O : Type} [CommRing O] (f : O →+* E) (i : Function.Injective f) (h : ∀ x, ‖x‖ ≤ 1 ↔ ∃ a, f a = x) :
    (GeneralLinearGroup.map f).range = (IntegralMatrixRing E N).toSubmonoid.units := by
  refine le_antisymm ?_ fun v hv => ?_
  · rintro _ ⟨u, rfl⟩; exact ⟨fun _ _ => (h _).2 ⟨_, rfl⟩, fun _ _ => (h _).2 ⟨_, rfl⟩⟩
  have ex {x} (m : x ∈ IntegralMatrixRing E N) : ∃ a, f.mapMatrix a = x := by choose a e using fun i j => (h _).1 (m i j); exact ⟨.of a, Matrix.ext e⟩
  obtain ⟨a, ea⟩ := ex hv.1
  obtain ⟨b, eb⟩ := ex hv.2
  exact ⟨.mkOfMulEqOne a b (map_injective i (show f.mapMatrix _ = f.mapMatrix _ by rw [RingHom.map_mul, RingHom.map_one, ea, eb]; exact v.mul_inv)), Units.ext ea⟩

theorem Dc_scalar_mul_dia_inv (ϖ : Eˣ) {i} (h : i ≤ N) : MemDoubleCoset₃ (IntegralMatrixRing E N).toSubmonoid.units (GeneralLinearGroup.scalar _ ϖ * (RamanujanSelberg.blockScalarDiagonal i ϖ)⁻¹) (RamanujanSelberg.blockScalarDiagonal (N - i) ϖ) := by
  let J : Matrix (Fin N) (Fin N) E := .of fun a b => if a.rev = b then 1 else 0
  have e : J * J = 1 := by ext a b; simp [J, mul_apply, -mul_ite, one_apply]
  have m : J ∈ IntegralMatrixRing E N := mem_integralMatrixRing_iff.2 fun a b => by dsimp [J]; split_ifs <;> simp
  refine ⟨⟨J, J, e, e⟩, ⟨m, m⟩, ⟨J, J, e, e⟩, ⟨m, m⟩, Units.ext (?_ : diagonal (fun _ => ϖ.val) * diagonal _ = J * diagonal _ * J)⟩
  ext a b
  rw [diagonal_mul_diagonal, mul_apply]
  simp only [mul_diagonal, J, of_apply, ite_mul (a.rev = _), zero_mul, Fintype.sum_ite_eq, Fin.rev_rev, diagonal_apply, Fin.val_rev]
  split_ifs <;> first | omega | simp

theorem mul_iff {u : GL (Fin N) E} (h : u ∈ (IntegralMatrixRing E N).toSubmonoid.units) (x) : (u.val * x ∈ IntegralMatrixRing E N ↔ x ∈ IntegralMatrixRing E N) ∧ (x * u.val ∈ IntegralMatrixRing E N ↔ x ∈ IntegralMatrixRing E N) :=
  ⟨⟨fun m => u.inv_mul_cancel_left x ▸ (IntegralMatrixRing E N).mul_mem h.2 m, (IntegralMatrixRing E N).mul_mem h.1⟩, fun m => u.mul_inv_cancel_right x ▸ (IntegralMatrixRing E N).mul_mem m h.2, ((IntegralMatrixRing E N).mul_mem · h.1)⟩

theorem smul_mem {ϖ : Eˣ} (l : ‖ϖ.val‖ ≤ 1) {i y x} (d : MemDoubleCoset₃ (IntegralMatrixRing E N).toSubmonoid.units y (RamanujanSelberg.blockScalarDiagonal i ϖ)) (m : y.val * x ∈ IntegralMatrixRing E N) : ϖ.val • x ∈ IntegralMatrixRing E N := by
  obtain ⟨u, hu, v, hv, rfl⟩ := d
  rw [Units.val_mul, Units.val_mul, mul_assoc, mul_assoc, (mul_iff hu _).1] at m
  rw [← (mul_iff hv _).1, Matrix.mul_smul]
  refine mem_integralMatrixRing_iff.2 fun a b => le_trans ?_ (mem_integralMatrixRing_iff.1 m a b)
  simp only [RamanujanSelberg.blockScalarDiagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, norm_mul]
  gcongr; split_ifs <;> simp [l]

theorem count {B : Type} [CommRing B] [Fintype B] (ρ : int E →+* B) {ℓ : B → int E} (hℓ : ∀ b, ρ (ℓ b) = b) {ϖ : Eˣ} (ker : ∀ x, ρ x = 0 ↔ ϖ.val⁻¹ * x ∈ int E)
    {i y} (hi : i ≤ N) (d : MemDoubleCoset₃ (IntegralMatrixRing E N).toSubmonoid.units y (RamanujanSelberg.blockScalarDiagonal i ϖ)) {x : Matrix (Fin N) (Fin N) E} {r : Fin N → E} {j} (x0 : ∀ a, x a j = 0) (r1 : r j = 1)
    (hr : ∀ b, r b ∈ int E) (z : Fin N → int E) :
    (∑ a : Fin N → B, if y.val * (x + vecMulVec (ϖ.val⁻¹ • (int E).subtype ∘ (z + ℓ ∘ a)) r) ∈ IntegralMatrixRing E N then 1 else 0) =
      Fintype.card B ^ i * if y.val * x ∈ IntegralMatrixRing E N then 1 else 0 := by
  have sp (y : Matrix (Fin N) (Fin N) E) (v) : y * (x + vecMulVec v r) ∈ IntegralMatrixRing E N ↔ y * x ∈ IntegralMatrixRing E N ∧ ∀ a, (y *ᵥ v) a ∈ int E := by
    rw [mul_add, mul_vecMulVec]
    generalize y *ᵥ v = v
    by_cases h : ∀ a, v a ∈ int E
    · rw [and_iff_left h]; exact add_mem_cancel_right fun a b => (int E).mul_mem (h a) (hr b)
    · exact iff_of_false (fun m => h fun a => by simpa [mul_apply, vecMulVec_apply, x0, r1] using m a j) (h ·.2)
  obtain ⟨u, hu, v, hv, rfl⟩ := d
  simp only [mul_assoc u, Units.val_mul, mul_assoc u.val, (mul_iff hu _).1, sp, ite_and]
  split_ifs
  swap; simp
  obtain ⟨V, e⟩ : ∃ V : GL (Fin N) (int E), V.val.map (int E).subtype = v.val :=
    ⟨.mkOfMulEqOne (.of fun a b => ⟨_, hv.1 a b⟩) (.of fun a b => ⟨_, hv.2 a b⟩) (map_injective (int E).subtype_injective
      (Matrix.map_mul.trans (v.mul_inv.trans (Matrix.map_one _ rfl rfl).symm))), rfl⟩
  let S := Fintype.piFinset fun b : Fin N => if b.1 < i then (.univ : Finset B) else {0}
  refine (Fintype.sum_bijective _ ((mulVec_injective_of_isUnit (V.isUnit.map ρ.mapMatrix)).comp (add_right_injective (ρ ∘ z))).bijective_of_finite _
    (fun a => if a ∈ S then 1 else 0) fun a => if_congr (.trans (forall_congr' fun b => ?_) Fintype.mem_piFinset.symm) rfl rfl).trans ?_
  · rw [Function.comp_apply, show ρ ∘ z + a = ρ ∘ (z + ℓ ∘ a) by ext; simp [hℓ], RingHom.mapMatrix_apply, ← ρ.map_mulVec, ← mulVec_mulVec, mulVec_smul, ← e]
    simp only [RamanujanSelberg.blockScalarDiagonal, mulVec_diagonal, Pi.smul_apply, ← RingHom.map_mulVec]
    split_ifs <;> simp [ker]
  · rw [Finset.sum_ite_mem]; simp [S, apply_ite Finset.card, Finset.prod_ite, Fin.card_filter_val_lt, hi]
end field

variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {w : RamanujanSelberg.Pl K} {R : Type}
local notation "𝕜" => HeightOneSpectrum.adicCompletion K w
local notation "𝕄" => Matrix (Fin N) (Fin N) 𝕜

theorem maximalCompact_eq_units_integralMatrixRing : RamanujanSelberg.KO w N = (IntegralMatrixRing 𝕜 N).toSubmonoid.units := range_eq _ Subtype.val_injective fun x =>
  Valued.toNormedField.norm_le_one_iff.trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, e⟩ => e ▸ a.2⟩
theorem mem_maximalCompact_iff_val_and_inv_mem {u} : u ∈ RamanujanSelberg.KO w N ↔ u.val ∈ IntegralMatrixRing 𝕜 N ∧ u⁻¹.val ∈ IntegralMatrixRing 𝕜 N := SetLike.ext_iff.1 maximalCompact_eq_units_integralMatrixRing u

theorem mem_integralAdeles_iff {x : ArtinGalois.Z.FiniteAdeles₈ K} : x ∈ Z.K.Ad.integralFiniteAdeles₈ K ↔ ∀ w, ‖AdelicRules.ev w x‖ ≤ 1 := forall_congr' fun _ => by
  rw [Valued.toNormedField.norm_le_one_iff]; rfl
theorem auxElement_mem {x : 𝕜} (h : ‖x‖ ≤ 1) : AdelicRules.sg w x ∈ Z.K.Ad.integralFiniteAdeles₈ K := mem_integralAdeles_iff.2 fun v => by
  obtain rfl | n := eq_or_ne v w
  · rwa [AdelicRules.ev_adeleSingle_self]
  · simp [AdelicRules.ev_adeleSingle_of_ne n]

theorem isCompact_maximalCompact₄ : IsCompact (SetLike.coe (RamanujanSelberg.KO w N)) := by
  have : IsCompact {x : 𝕜 | ‖x‖ ≤ 1} := (Z.K.Ad.isCompact_integral_finiteAdeles.image (AdelicRules.continuous_ev w)).of_isClosed_subset
    (isClosed_le continuous_norm continuous_const) fun x h => ⟨_, auxElement_mem h, AdelicRules.ev_adeleSingle_self x⟩
  rw [maximalCompact_eq_units_integralMatrixRing]; exact Submonoid.units_isCompact this.matrix

theorem finite_orb (y : GL (Fin N) 𝕜) : (MulAction.orbit (RamanujanSelberg.KO w N) (y : _ ⧸ RamanujanSelberg.KO w N)).Finite :=
  have : DiscreteTopology (_ ⧸ RamanujanSelberg.KO w N) := QuotientGroup.discreteTopology (by rw [maximalCompact_eq_units_integralMatrixRing]; exact Submonoid.isOpen_units isOpen_integralMatrixRing)
  (isCompact_maximalCompact₄.image ((QuotientGroup.continuous_mk (N := RamanujanSelberg.KO w N)).comp (continuous_mul_const y))).finite_of_discrete.subset fun _ ⟨u, h⟩ => ⟨u, u.2, h⟩

def orb (y : GL (Fin N) 𝕜) : Finset (_ ⧸ RamanujanSelberg.KO w N) := (finite_orb y).toFinset
theorem mem_orb {a y : GL (Fin N) 𝕜} : (a : _ ⧸ RamanujanSelberg.KO w N) ∈ orb y ↔ MemDoubleCoset₃ (RamanujanSelberg.KO w N) a y := (Set.Finite.mem_toFinset _).trans mem_orbit
theorem memDoubleCoset_out_of_mem_orbit {y : GL (Fin N) 𝕜} {h} (m : h ∈ orb y) : MemDoubleCoset₃ (RamanujanSelberg.KO w N) h.out y := mem_orb.1 (by rwa [QuotientGroup.out_eq'])

structure IsBiInvariant (φ : 𝕄 → R) : Prop where
  smooth : IsLocallyConstant φ
  left : ∀ u ∈ RamanujanSelberg.KO w N, ∀ x, φ (u.val * x) = φ x
  right : ∀ u ∈ RamanujanSelberg.KO w N, ∀ x, φ (x * u.val) = φ x

theorem inverseTranspose_mem_maximalCompact {u} (h : u ∈ RamanujanSelberg.KO w N) : it u ∈ RamanujanSelberg.KO w N := mem_maximalCompact_iff_val_and_inv_mem.2 ⟨fun i j => (mem_maximalCompact_iff_val_and_inv_mem.1 h).2 j i, fun i j => (mem_maximalCompact_iff_val_and_inv_mem.1 h).1 j i⟩

theorem memDoubleCoset_inverseTranspose_inv (g : GL (Fin N) 𝕜) : MemDoubleCoset₃ (RamanujanSelberg.KO w N) (it g) g⁻¹ := by
  obtain ⟨t, s, u, a, v, b, e⟩ := cartan (w.adicCompletionIntegers K) g
  refine .trans ⟨_, inverseTranspose_mem_maximalCompact a, _, inverseTranspose_mem_maximalCompact b, ?_⟩ (MemDoubleCoset₃.inv ⟨u, a, v, b, e⟩).symm
  rw [e, it.map_mul, it.map_mul, mul_left_inj, mul_right_inj]; exact inv_injective (Units.ext s)

theorem IsBiInvariant.transpose {φ : 𝕄 → R} (b : IsBiInvariant φ) (x : 𝕄) : φ xᵀ = φ x := by
  obtain ⟨g, e, f⟩ := (@dense_gl 𝕜 (Valued.toNontriviallyNormedField _ _) N).mem_nhds
    ((b.smooth.eventually_eq x).and ((b.smooth.comp_continuous continuous_id.matrix_transpose).eventually_eq x))
  obtain ⟨u, hu, v, hv, h⟩ := memDoubleCoset_inverseTranspose_inv g⁻¹
  refine f.symm.trans (?_ : φ (it g⁻¹).val = _)
  rw [h, inv_inv, Units.val_mul, b.right v hv, Units.val_mul, b.left u hu, e]

theorem IsBiInvariant.inv {φ : 𝕄 → R} (b : IsBiInvariant φ) (x a u) (h : u ∈ RamanujanSelberg.KO w N) : φ ((a * u)⁻¹.val * x) = φ (Units.val a⁻¹ * x) := by
  rw [_root_.mul_inv_rev, Units.val_mul, mul_assoc, b.left _ (inv_mem h)]

def T [AddCommMonoid R] (y : GL (Fin N) 𝕜) (φ : 𝕄 → R) (x : 𝕄) : R := ∑ h ∈ orb y, φ (h.out⁻¹.val * x)

theorem lc_sum [AddCommMonoid R] {X I : Type} [TopologicalSpace X] {f : I → X → R} (s : Finset I) (h : ∀ i, IsLocallyConstant (f i)) :
    IsLocallyConstant fun x => ∑ i ∈ s, f i x :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => (s.eventually_all.2 fun i _ => (h i).eventually_eq x).mono fun _ => Finset.sum_congr rfl

theorem IsBiInvariant.conv [AddCommMonoid R] {φ : 𝕄 → R} (b : IsBiInvariant φ) (y) : IsBiInvariant (T y φ) where
  smooth := lc_sum _ fun _ => b.smooth.comp_continuous (continuous_const.mul continuous_id)
  right u h x := by simp only [T, ← mul_assoc, b.right u h]
  left u h x := (sum_quot (s := orb y) (.mulLeft u) (by simp [mul_assoc])
    (fun a => by rw [mem_orb, mem_orb]; exact (MemDoubleCoset₃.iff ⟨u, h, 1, one_mem _, (mul_one _).symm⟩).symm) (fun a => φ (a⁻¹.val * (u.val * x))) (b.inv _)).trans
    (by simp only [T, Equiv.coe_mulLeft, _root_.mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left])

theorem IsBiInvariant.gelfand [AddCommMonoid R] {φ : 𝕄 → R} (b : IsBiInvariant φ) (y x) : T y φ x = ∑ h ∈ orb y⁻¹, φ (x * h.out.val) := by
  rw [← (b.conv y).transpose, sum_quot (s := orb y) it.toEquiv (fun a c => ?_) (fun a => mem_orb.trans (.trans ⟨.inv, .inv⟩ (mem_orb.trans (memDoubleCoset_inverseTranspose_inv a).iff).symm))
    (fun a => φ (x * a.val)) fun a u h => by rw [Units.val_mul, ← mul_assoc, b.right u h]]
  · exact Finset.sum_congr rfl fun h _ => by rw [← b.transpose, transpose_mul]; rfl
  · change _ ↔ (it a)⁻¹ * it c ∈ _
    rw [← it.map_inv, ← it.map_mul]; exact ⟨inverseTranspose_mem_maximalCompact, inverseTranspose_mem_maximalCompact⟩

def one (x : 𝕄) : ℕ := if x ∈ IntegralMatrixRing 𝕜 N then 1 else 0

theorem bi_one : IsBiInvariant (one : 𝕄 → ℕ) where
  smooth := (LocallyConstant.indicator 1 ⟨(IntegralMatrixRing 𝕜 N).toAddSubgroup.isClosed_of_isOpen isOpen_integralMatrixRing, isOpen_integralMatrixRing⟩).2
  left _ h x := if_congr (mul_iff (mem_maximalCompact_iff_val_and_inv_mem.1 h) x).1 rfl rfl
  right _ h x := if_congr (mul_iff (mem_maximalCompact_iff_val_and_inv_mem.1 h) x).2 rfl rfl

theorem ncard_eq (y : GL (Fin N) 𝕜) (x : 𝕄) :
    {h ∈ MulAction.orbit (RamanujanSelberg.KO w N) (y : _ ⧸ RamanujanSelberg.KO w N) | ∀ a b, ‖(h.out⁻¹.val * x) a b‖ ≤ 1}.ncard = T y one x := by
  simp only [T, one, ← Finset.card_filter]
  simp only [← Set.ncard_coe_finset, Finset.coe_filter, orb, Set.Finite.mem_toFinset, mem_integralMatrixRing_iff]

variable (w) in
def pi : 𝕜ˣ := Classical.epsilon (RamanujanSelberg.Unif w)

theorem unif : RamanujanSelberg.Unif w (pi w) := Classical.epsilon_spec <|
  let ⟨x, h⟩ := w.valuedAdicCompletion_surjective K (WithZero.exp (-1 : ℤ))
  ⟨.mk0 x (Valued.v.ne_zero_iff.1 (h.trans_ne WithZero.exp_ne_zero)), h⟩

theorem lt_iff {x : 𝕜} : ‖x‖ < 1 ↔ ‖x‖ ≤ ‖(pi w).val‖ := by
  rw [Valued.toNormedField.norm_lt_one_iff, Valued.toNormedField.norm_le_iff, unif, ← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]; rfl

theorem alg_lt {a : 𝓞 K} : ‖algebraMap K 𝕜 a‖ < 1 ↔ a ∈ w.asIdeal := by
  rw [Valued.toNormedField.norm_lt_one_iff, Z.K.Ad.v_alg]; exact w.valuation_lt_one_iff_mem a

variable (w) in
theorem exists_res : ∃ ρ : int 𝕜 →+* 𝓞 K ⧸ w.asIdeal, Function.Surjective ρ ∧ ∀ x, ρ x = 0 ↔ ‖x.1‖ < 1 := by
  obtain ⟨I, m⟩ : ∃ I : Ideal (int 𝕜), ∀ x, x ∈ I ↔ ‖x.1‖ < 1 :=
    ⟨⟨⟨⟨{x | ‖x.1‖ < 1}, fun {a b} h k => (IsUltrametricDist.norm_add_le_max a.1 b.1).trans_lt (max_lt h k)⟩, by simp⟩,
      fun c x h => (norm_mul c.1 x.1).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right c.2 (norm_nonneg _) h)⟩, fun _ => .rfl⟩
  let f := (Ideal.Quotient.mk I).comp (((algebraMap K 𝕜).comp (algebraMap (𝓞 K) K)).codRestrict (int 𝕜) fun a => mem_integralAdeles_iff.1 (Z.K.Ad.alg_mem a) w)
  have e := f.quotientKerEquivOfSurjective (Ideal.Quotient.mk_surjective.forall.2 fun x => by
    obtain ⟨a, h, l⟩ := Z.K.Ad.denseRange_algebraMap.exists_mem_open (Z.K.Ad.isOpen_integral_finiteAdeles₂.inter ((Metric.isOpen_ball (x := x.1) (ε := 1)).preimage (AdelicRules.continuous_ev w)))
      ⟨_, auxElement_mem x.2, by simp⟩
    obtain ⟨a, rfl⟩ := Z.K.Ad.of_alg_mem h
    exact ⟨a, Ideal.Quotient.eq.2 ((m _).2 (mem_ball_iff_norm.1 l))⟩)
  have z (x) := Ideal.Quotient.eq_zero_iff_mem.trans (m x)
  have e := (Ideal.quotEquivOfEq (show RingHom.ker f = w.asIdeal from Ideal.ext fun a => (z _).trans alg_lt)).symm.trans e
  exact ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk I), e.symm.surjective.comp Ideal.Quotient.mk_surjective, fun x => e.symm.map_eq_zero_iff.trans (z x)⟩

variable [CommRing R]

theorem smoothing_eq : smoothing w = fun x : 𝕄 => ∑ i ∈ .range (N + 1),
    (-1) ^ i * Ring.inverse (Ideal.absNorm w.asIdeal : R) ^ (N * i - i.choose 2) * (T (RamanujanSelberg.blockScalarDiagonal i (pi w))⁻¹ one x : ℕ) := funext fun x => by
  simp only [smoothing, ncard_eq, pi]

theorem bi_smoothing : IsBiInvariant (smoothing w : 𝕄 → R) := by
  rw [smoothing_eq]
  exact ⟨lc_sum _ fun i => (bi_one.conv _).smooth.comp fun n : ℕ => _ * (n : R), fun u h x => by simp only [(bi_one.conv _).left u h],
    fun u h x => by simp only [(bi_one.conv _).right u h]⟩

theorem memDoubleCoset_out_inv_of_mem_orbit_inv {y : GL (Fin N) 𝕜} {h} (m : h ∈ orb y⁻¹) : MemDoubleCoset₃ (IntegralMatrixRing 𝕜 N).toSubmonoid.units h.out⁻¹ y := by rw [← maximalCompact_eq_units_integralMatrixRing]; exact (memDoubleCoset_out_of_mem_orbit m).inv

theorem smoothing_zero {x : 𝕄} (n : (pi w).val • x ∉ IntegralMatrixRing 𝕜 N) : (smoothing w x : R) = 0 := by
  have (i : ℕ) : T (RamanujanSelberg.blockScalarDiagonal i (pi w))⁻¹ one x = 0 := Finset.sum_eq_zero fun h m => by
    have d := memDoubleCoset_out_inv_of_mem_orbit_inv m
    rw [one, if_neg (mt (smul_mem (ϖ := pi w) (lt_iff.2 le_rfl).le d) n)]
  simp [smoothing_eq, this]

theorem T_reflect {i} (h : i ≤ N) (ϖ : 𝕜ˣ) (x : 𝕄) : T (RamanujanSelberg.blockScalarDiagonal (N - i) ϖ) one (ϖ.val • x) = T (RamanujanSelberg.blockScalarDiagonal i ϖ)⁻¹ one x := by
  have d := Dc_scalar_mul_dia_inv ϖ h
  rw [← maximalCompact_eq_units_integralMatrixRing] at d
  rw [show ϖ.val • x = (GeneralLinearGroup.scalar (Fin N) ϖ).val * x from smul_eq_diagonal_mul _ _]
  have c (a) : Commute a (GeneralLinearGroup.scalar (Fin N) ϖ) := Units.ext (Algebra.commutes ϖ.val a.val).symm
  generalize GeneralLinearGroup.scalar (Fin N) ϖ = u at c d
  refine (sum_quot (s := orb (RamanujanSelberg.blockScalarDiagonal i ϖ)⁻¹) (.mulLeft u) (by simp [mul_assoc]) (fun a => ?_) (fun a => one (a⁻¹.val * (u.val * x))) (bi_one.inv _)).trans
    (by simp only [T, Equiv.coe_mulLeft, _root_.mul_inv_rev, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left])
  rw [mem_orb, mem_orb]
  refine .trans ?_ ⟨(MemDoubleCoset₃.trans · d), (MemDoubleCoset₃.trans · d.symm)⟩
  simp only [MemDoubleCoset₃, Equiv.coe_mulLeft, (c _).left_comm, mul_assoc, mul_right_inj]

theorem coef_eq {q : R} (hq : IsUnit q) {i} (h : i ≤ N) :
    (-1) ^ i * Ring.inverse q ^ (N * i - i.choose 2) * q ^ i = (-1) ^ N * Ring.inverse q ^ N.choose 2 * ((-1) ^ (N - i) * q ^ (N - i).choose 2) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  have a : (i + j) * i - i.choose 2 = i.choose 2 + i * j + i := Nat.sub_eq_of_eq_add (Nat.cast_injective (R := ℚ) (by push_cast [Nat.cast_choose_two]; ring))
  have b : (i + j).choose 2 = i.choose 2 + i * j + j.choose 2 := Nat.cast_injective (R := ℚ) (by push_cast [Nat.cast_choose_two]; ring)
  have c (m n) : Ring.inverse q ^ (m + n) * q ^ n = Ring.inverse q ^ (m : ℕ) := by rw [pow_add, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hq, one_pow, mul_one]
  rw [a, b, Nat.add_sub_cancel_left, mul_mul_mul_comm, c, mul_assoc, c, pow_add (-1 : R), mul_assoc _ _ ((-1 : R) ^ j), ← mul_pow]; simp

theorem smoothing_kill (hq : IsUnit (Ideal.absNorm w.asIdeal : R)) {r : Fin N → 𝕜} (r0 : r ≠ 0) :
    ∃ (I : Type) (_ : Fintype I) (v : I → Fin N → 𝕜), Fintype.card I = Ideal.absNorm w.asIdeal ^ N ∧ ∀ x, ∑ a, (smoothing w (x + vecMulVec (v a) r) : R) = 0 := by
  obtain ⟨c, j, r1, hr⟩ : ∃ (c : 𝕜) (j : _), (c • r) j = 1 ∧ ∀ b, ‖(c • r) b‖ ≤ 1 := by
    obtain ⟨i, n⟩ := Function.ne_iff.1 r0
    have : Nonempty (Fin N) := ⟨i⟩
    obtain ⟨j, h⟩ := Finite.exists_max (‖r ·‖)
    have l := (norm_pos_iff.2 n).trans_le (h i)
    exact ⟨(r j)⁻¹, j, inv_mul_cancel₀ (norm_pos_iff.1 l), fun b => by rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_one₀ l]; exact h b⟩
  obtain ⟨B, _, _, card, ρ, su, ker⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Fintype B), Nat.card B = Ideal.absNorm w.asIdeal ∧
    ∃ ρ : int 𝕜 →+* B, Function.Surjective ρ ∧ ∀ x, ρ x = 0 ↔ ‖x.1‖ < 1 := ⟨𝓞 K ⧸ w.asIdeal, inferInstance, .ofFinite _, rfl, exists_res w⟩
  rw [Nat.card_eq_fintype_card] at card
  choose ℓ hℓ using su
  have ker (x) : ρ x = 0 ↔ ‖(pi w).val⁻¹ * x‖ ≤ 1 := by rw [ker, lt_iff, norm_mul, norm_inv, inv_mul_le_one₀ (Units.norm_pos _)]
  refine ⟨Fin N → B, inferInstance, fun a => c • fun b => (pi w).val⁻¹ * ℓ (a b), by simp [card], fun x => ?_⟩
  simp only [smul_vecMulVec, ← vecMulVec_smul]
  generalize c • r = r at r1 hr
  by_cases h : ∀ b, (pi w).val * x b j ∈ int 𝕜
  swap
  · exact Finset.sum_eq_zero fun a _ => smoothing_zero fun m => h fun b => by
      simpa [vecMulVec_apply, r1, mul_add] using (int 𝕜).sub_mem (m b j) (ℓ (a b)).2
  obtain ⟨y, z, y0, e⟩ : ∃ (y : 𝕄) (z : Fin N → int 𝕜), (∀ a, y a j = 0) ∧
      ∀ a : Fin N → B, x + vecMulVec (fun b => (pi w).val⁻¹ * ℓ (a b)) r = y + vecMulVec ((pi w).val⁻¹ • (int 𝕜).subtype ∘ (z + ℓ ∘ a)) r :=
    ⟨x - vecMulVec (x · j) r, fun b => ⟨_, h b⟩, by simp [vecMulVec_apply, r1], fun a => Matrix.ext fun _ _ => by simp [vecMulVec_apply, mul_add, add_mul, mul_assoc]; ring⟩
  have t := tamagawa unif ((pi w).val • y)
  rw [if_neg fun ⟨g, _, e⟩ => g.det_ne_zero (det_eq_zero_of_column_eq_zero j (by simp [e, y0])), ← Finset.sum_flip] at t
  simp only [ncard_eq] at t
  have t := congrArg (fun n : ℤ => (-1) ^ N * Ring.inverse (Ideal.absNorm w.asIdeal : R) ^ N.choose 2 * n) t
  simp only [e, smoothing_eq]
  simp only [Int.cast_sum, Int.cast_zero, mul_zero, Finset.mul_sum] at t
  refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun i hi => ?_).trans t)
  rw [Finset.mem_range_succ_iff] at hi
  have : ∑ a : Fin N → B, T (RamanujanSelberg.blockScalarDiagonal i (pi w))⁻¹ one (y + vecMulVec ((pi w).val⁻¹ • (int 𝕜).subtype ∘ (z + ℓ ∘ a)) r) = _ * T (RamanujanSelberg.blockScalarDiagonal i (pi w))⁻¹ one y :=
    Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ m => count ρ hℓ ker hi (memDoubleCoset_out_inv_of_mem_orbit_inv m) y0 r1 hr z).trans (Finset.mul_sum ..).symm)
  rw [← Finset.mul_sum, ← Nat.cast_sum, this, T_reflect hi, card]; push_cast
  rw [← mul_assoc, coef_eq hq hi, mul_assoc]

end ArtinSoluble.L.Op.StandardTests
