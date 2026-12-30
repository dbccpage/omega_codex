import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.Transposition
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.CyclotomicCharacter
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ConstantTermRatio
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open scoped ArtinAllFields.EF.Op.LocalMeasure
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {χ : Kˣ →ₜ* ℂ_[p]ˣ} {Φ Φ' : GL (Fin N) K → ℂ_[p]}

theorem norm_unit_ne_zero (u : Kˣ) : Algebra.norm ℚ_[p] u.val ≠ 0 := (u.isUnit.map _).ne_zero

theorem algebraMap_norm_eq_prod_embIn (z : K) : algebraMap _ ℂ_[p] (Algebra.norm ℚ_[p] z) = ∏ σ, embIn ℂ_[p] σ z := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, map_prod]; rfl

theorem isLocallyConstant_valuation_norm : IsLocallyConstant fun u : Kˣ => (Algebra.norm ℚ_[p] u.val).valuation := (IsLocallyConstant.iff_eventually_eq _).2 fun u => by
  have o := (IsUltrametricDist.isOpen_sphere (0 : ℚ_[p]) (norm_ne_zero_iff.2 (norm_unit_ne_zero u))).preimage (KappaUniqueness.continuous_norm_alg.comp (Units.continuous_val (M := K)))
  filter_upwards [o.mem_nhds (x := u) (by simp)] with v h
  have h : ‖Algebra.norm ℚ_[p] v.val‖ = _ := mem_sphere_zero_iff_norm.1 h
  have l : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  rwa [Padic.norm_eq_zpow_neg_valuation (norm_unit_ne_zero u), Padic.norm_eq_zpow_neg_valuation (norm_unit_ne_zero v), zpow_right_inj₀ (one_pos.trans l) l.ne', neg_inj] at h

def ur (j : ℕ) : Kˣ →ₜ* ℂ_[p]ˣ := ⟨.mk' (fun u => Units.mk0 (p : ℂ_[p]) (NeZero.ne _) ^ (j * (Algebra.norm ℚ_[p] u.val).valuation)) fun u v => by
  simp only [Units.val_mul, map_mul, Padic.valuation_mul (norm_unit_ne_zero u) (norm_unit_ne_zero v), mul_add, _root_.zpow_add],
  (isLocallyConstant_valuation_norm.comp fun n => Units.mk0 (p : ℂ_[p]) (NeZero.ne _) ^ (j * n)).continuous⟩

theorem ur_eq_pow_valuation_norm (j) (u : Kˣ) : (ur j u).val = (p : ℂ_[p]) ^ (j * (Algebra.norm ℚ_[p] u.val).valuation) := Units.val_zpow_eq_zpow_val _ _

def lower (j : ℕ) (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Kˣ →ₜ* ℂ_[p]ˣ := χ * algHom (fun _ => -j) * ur j

theorem lower_apply (j u) : (lower j χ u).val = χ u / inc (toUnramifiedQuadraticIntegers (cyc u.val ^ j)) := by
  have : inc (toUnramifiedQuadraticIntegers (cyc u.val)) = algebraMap ℚ_[p] ℂ_[p] (cyc u.val) := (IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) _ _).symm
  show (χ u).val * algHom (fun _ => -j) u * ur j u = _
  rw [map_pow, map_pow, this, KappaUniqueness.coe_cyc u.ne_zero, map_div₀, algebraMap_norm_eq_prod_embIn, algHom_apply, Finset.prod_zpow, ur_eq_pow_valuation_norm, map_zpow₀, map_natCast, _root_.zpow_mul',
    _root_.zpow_neg, zpow_natCast, zpow_natCast, div_pow, div_div_eq_mul_div]
  ring

theorem lower_zero : lower 0 χ = χ := by ext; simp [lower_apply]

theorem alg_lower (h : IsAlg χ) (j) : IsAlg (lower j χ) ∧ integerWeights (lower j χ) = fun σ => integerWeights χ σ - j := by
  have a := isAlg_algHom (K := K) fun _ => -j
  have b := isAlg_of_smooth (χ := ur (K := K) j) (isLocallyConstant_valuation_norm.comp fun n => Units.mk0 (p : ℂ_[p]) (NeZero.ne _) ^ (j * n))
  refine ((h.mul a.1).1.mul b.1).imp_right fun e => e.trans ?_
  rw [b.2, (h.mul a.1).2, a.2, add_zero]; rfl

theorem smoothPart_apply (u) : (sm χ u).val = χ u / algHom (integerWeights χ) u := Units.val_div_eq_div_val (χ u) _

theorem sm_lower_eq_mul_ur (h : IsAlg χ) (j u) : (sm (lower j χ) u).val = sm χ u * ur j u := by
  have : (algHom (fun σ => integerWeights χ σ - j) u).val = algHom (integerWeights χ) u * algHom (fun _ => -j) u := by
    simp only [algHom_apply, ← Finset.prod_mul_distrib]
    exact Fintype.prod_congr _ _ fun σ => zpow_add₀ (u.isUnit.map _).ne_zero _ _
  rw [smoothPart_apply, smoothPart_apply, (alg_lower h j).2, this, show (lower j χ u).val = (χ u).val * algHom (fun _ => -j) u * ur j u from rfl]
  field_simp

variable (K) in
def primeUnit₇ : Kˣ := .mk0 (p : K) (NeZero.ne _)

theorem lower_p (j) : lower j χ (primeUnit₇ K) = χ (primeUnit₇ K) := by
  have : cyc (primeUnit₇ K).val = 1 := PadicInt.ext <| by
    rw [KappaUniqueness.coe_cyc (primeUnit₇ K).ne_zero, show (primeUnit₇ K).val = algebraMap ℚ_[p] K p from (map_natCast _ p).symm, Algebra.norm_algebraMap]
    simp [NeZero.ne]
  ext; simp [lower_apply, this]

def tv (χ : Kˣ →ₜ* ℂ_[p]ˣ) (Φ : GL (Fin N) K → ℂ_[p]) := F.pol s (fun g => Φ g / sm χ g.det) (fun _ => 1) (integerWeights χ)

theorem tM_triv_eq_tv (u v) : F.tM s (triv N) χ Φ u v = tv F s χ Φ := by
  simp [Model.tM, tv, LocalMeasure.shift_triv, LocalMeasure.poly_triv, Subsingleton.elim u v]

theorem posOn_iff : F.PosOn s (triv N) χ ↔ IsAlg χ ∧ ∀ i, N ≤ integerWeights χ (F.emb (s, i)) := by
  have (k : ℤ) : 1 ≤ (triv N).low + k ↔ N ≤ k := by dsimp only [triv]; omega
  simp only [← this]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem classicalVector_const_mul (h : IsAlg χ) (cc : IsCc Φ) (c) : tv F s χ (c * Φ ·) = c • tv F s χ Φ := by
  simp only [tv, mul_div_assoc]; exact Model.pol_smul (LocalModelProperties.isCc_div cc h) c _ _

theorem classicalVector_add (h : IsAlg χ) (cc : IsCc Φ) (cc' : IsCc Φ') : tv F s χ (fun g => Φ g + Φ' g) = tv F s χ Φ + tv F s χ Φ' := by
  simp only [tv, add_div]; exact Model.pol_add (LocalModelProperties.isCc_div cc h) (LocalModelProperties.isCc_div cc' h) _ _

variable {F s} in
theorem tv_translate_eq_det_mul_pull (h : F.PosOn s (triv N) χ) (cc : IsCc Φ) (g k : GL (Fin N) K) (α) :
    tv F s χ (fun x => Φ (g * x * k)) α = χ (g * k).det * F.pull g k (tv F s χ Φ) α := by
  have r (g : GL (Fin N) ℂ_[p]) : (triv N).rep g = 1 := by simp [Weight.rep, LocalMeasure.shift_triv, Weight.ρ, LocalMeasure.poly_triv]
  have l (g : GL (Fin N) K) : (triv N).loc χ g = (χ g.det).val • 1 := by simp [Weight.twist, r, ← Pi.one_def]
  have := congrFun₂ (h.act_t cc g k α) default default
  rw [l, l, smul_one_mul, mul_smul_one, Matrix.smul_apply, Matrix.smul_apply, Model.act_t_apply, Model.t, of_apply, tM_triv_eq_tv, tM_triv_eq_tv] at this
  simp only [← this, map_mul, Units.val_mul, smul_eq_mul]; ring

theorem cc_comp {X A B : Type} [TopologicalSpace X] [Zero A] [Zero B] {f : X → A} (h : IsCc f) (φ : A → B) (z : φ 0 = 0) : IsCc fun x => φ (f x) :=
  ⟨h.1.comp φ, h.2.comp_left z⟩

theorem cc_right {A : Type} [Zero A] {f : GL (Fin N) K → A} (h : IsCc f) (k) : IsCc fun x => f (x * k) := by simpa using LocalModelProperties.isCc_translate h 1 k

theorem val_scalar (u : Kˣ) : (GeneralLinearGroup.scalar (Fin N) u).val = u.val • 1 := (smul_one_eq_diagonal _).symm

def dl (χ : Kˣ →ₜ* ℂ_[p]ˣ) (n : ℕ) (Φ : GL (Fin N) K → ℂ_[p]) (g : GL (Fin N) K) : ℂ_[p] :=
  ((χ (primeUnit₇ K)).val⁻¹ ^ n) ^ N * Φ (g * GeneralLinearGroup.scalar (Fin N) (primeUnit₇ K ^ n))

theorem isCc_dilate (h : IsCc Φ) (n) : IsCc (dl χ n Φ) := cc_comp (cc_right h _) (_ * ·) (mul_zero _)

variable {F s} in
theorem dilate_classicalVector (h : F.PosOn s (triv N) χ) (cc : IsCc Φ) (n : ℕ) : dilate n (tv F s χ Φ) = tv F s χ (dl χ n Φ) := funext fun α => by
  have m := tv_translate_eq_det_mul_pull h cc (GeneralLinearGroup.scalar (Fin N) (primeUnit₇ K ^ n)) 1 α
  simp only [mul_one, GeneralLinearGroup.scalar_commute] at m
  unfold dl
  rw [classicalVector_const_mul F s h.1 (cc_right cc _)]
  refine .trans ?_ (congrArg (_ * ·) m.symm)
  rw [← mul_assoc, GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow χ, map_pow χ, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← mul_pow, ← mul_pow,
    inv_mul_cancel₀ (Units.ne_zero _), one_pow, one_pow, one_mul, Model.pull, ← 𝔈.op_eq_pull (F.isUnit_mulMat _ _), ← 𝔈.op_zpow, ← F.mulMat_zpow, val_scalar, zpow_natCast]
  rfl

theorem evalAt_dop_eq_prod_det_pow (k) (u : Fin F.a → SquareMatrix₁₃ N ℂ_[p]) : evalAt (F.weightDetPolynomial s (fun _ => 1) k) u = ∏ i, (u i).det ^ (k (F.emb (s, i)) - N).toNat := by
  rw [evalAt, Model.weightDetPolynomial, map_prod]
  refine Fintype.prod_congr _ _ fun i => ?_
  rw [MvPolynomial.eval_rename, one_mul, map_pow, RingHom.map_det, ← (u i).det_transpose]
  congr 2; ext; simp

def cl (h : IsAlg χ) (cc : IsCc Φ) : DominantFunction F N := ⟨_, LocalModelProperties.isCc_div cc h, F.weightDetPolynomial s (fun _ => 1) (integerWeights χ), F.weightDetPolynomial (!s) (fun _ => 1) (-integerWeights χ · + N)⟩

theorem vec_cl (h : IsAlg χ) (cc : IsCc Φ) (neg : ∀ i, integerWeights χ (F.emb (!s, i)) ≤ 0) : (cl F s h cc).vec s = tv F s χ Φ := by
  have : F.num (N := N) s (fun _ => 1) (integerWeights χ) = fun x => evalAt (cl F s h cc).R fun i => F.coord s (F.emb (!s, i)) x := funext fun x => by
    rw [cl, evalAt_dop_eq_prod_det_pow]
    exact Fintype.prod_congr _ _ fun i => by rw [map_one, one_mul, add_sub_cancel_right, ← zpow_natCast, Int.toNat_of_nonneg (neg_nonneg.2 (neg i))]
  rw [tv, Model.pol, this]; rfl

theorem det_tri {B : Type} [CommRing B] (l : SquareMatrix₁₃ a B × SquareMatrix₁₃ b B) (y) : (tri l y).det = l.1.det * l.2.det := by simp [tri, blk]

structure Splits {I : Type} [Fintype I] (Φ : GL (Fin (a + b)) K → ℂ_[p]) (Φ₁ : I → GL (Fin a) K → ℂ_[p]) (Φ₂ : I → GL (Fin b) K → ℂ_[p]) : Prop where
  cc : IsCc Φ
  inv : RadInv Φ
  fst : ∀ i, IsCc (Φ₁ i)
  snd : ∀ i, IsCc (Φ₂ i)
  eq : ∀ l, parabolicConstantTerm Φ l = ∑ i, Φ₁ i l.1 * Φ₂ i l.2

variable {F s}

theorem posOn_blocks (h : F.PosOn s (triv (a + b)) χ) : F.PosOn s (triv a) χ ∧ F.PosOn s (triv b) (lower a χ) := by
  have l := alg_lower h.1 a
  simp only [posOn_iff, l.2] at h ⊢
  exact ⟨⟨h.1, fun i => by have := h.2 i; omega⟩, l.1, fun i => by have := h.2 i; omega⟩

variable {I : Type} [Fintype I] {Φ : GL (Fin (a + b)) K → ℂ_[p]} {Φ₁ : I → GL (Fin a) K → ℂ_[p]} {Φ₂ : I → GL (Fin b) K → ℂ_[p]}

theorem Splits.isTerm₀ (H : Splits Φ Φ₁ Φ₂) (h : F.PosOn s (triv (a + b)) χ) (neg : ∀ i, integerWeights χ (F.emb (!s, i)) ≤ 0) :
    IsTerm F s (tv F s χ Φ) fun β => ∑ i, tv F s χ (Φ₁ i) β.1 * tv F s (lower a χ) (Φ₂ i) β.2 := by
  obtain ⟨h, pos⟩ := (posOn_iff F s).1 h
  obtain ⟨h', w⟩ := alg_lower h a
  refine ⟨cl F s h H.cc, I, ‹_›, fun i => cl F s h (H.fst i), fun i => cl F s h' (H.snd i), ⟨fun m i g => ?_, fun m u => ?_, fun m u => ?_⟩,
    (vec_cl F s h _ neg).symm, fun β => Fintype.sum_congr _ _ fun i => ?_, fun l u x => ?_⟩
  · have : (rad m).det = 1 := Units.ext ((det_tri 1 m).trans (by simp))
    simp only [cl, H.inv m i, map_mul GeneralLinearGroup.det, this, one_mul]
  · simp [cl, evalAt_dop_eq_prod_det_pow, det_tri]
  · simp [cl, evalAt_dop_eq_prod_det_pow, det_tri]
  · rw [vec_cl F s h _ neg, vec_cl F s h' _ fun i => by have := neg i; simp only [w]; omega]
  have d (m) : (rad m * levi l).det = l.1.det * l.2.det := Units.ext (show (tri 1 m * tri (l.1.val, l.2.val) 0).det = _ by simp [det_tri])
  simp only [cl, ← Finset.sum_mul, evalAt_dop_eq_prod_det_pow, ← Finset.prod_mul_distrib, det_tri, mul_pow, Function.comp_apply, w]
  refine congrArg₂ _ (congrArg₂ _ ?_ (Fintype.prod_congr _ _ fun i => ?_)) (Fintype.prod_congr _ _ fun i => ?_)
  · simp only [d, div_mul_div_comm, ← Finset.sum_div, ← H.eq, sm_lower_eq_mul_ur h, ur_eq_pow_valuation_norm]
    simp only [parabolicConstantTerm, cosetSum, div_eq_mul_inv, ← finsum_mul, map_mul, Units.val_mul, GeneralLinearGroup.val_det_apply]
    ring
  · rw [mul_right_comm, ← pow_add]; have := pos i; congr 2 <;> omega
  · rw [mul_assoc, ← pow_add]; have := neg i; congr 2 <;> omega

theorem Splits.isTerm (H : Splits Φ Φ₁ Φ₂) (h : F.PosOn s (triv (a + b)) χ) (neg : ∀ i, integerWeights χ (F.emb (!s, i)) ≤ 0) (n : ℕ) :
    IsTerm F s (dilate n (tv F s χ Φ)) fun β => ∑ i, dilate n (tv F s χ (Φ₁ i)) β.1 * dilate n (tv F s (lower a χ) (Φ₂ i)) β.2 := by
  simp only [dilate_classicalVector h H.cc, dilate_classicalVector (posOn_blocks h).1 (H.fst _), dilate_classicalVector (posOn_blocks h).2 (H.snd _)]
  refine Splits.isTerm₀ ⟨isCc_dilate H.cc n, fun m i g => by simp only [dl, mul_assoc, H.inv m i], fun i => isCc_dilate (H.fst i) n, fun i => isCc_dilate (H.snd i) n, fun l => ?_⟩ h neg
  have (u : Kˣ) : GeneralLinearGroup.scalar (Fin (a + b)) u = levi (GeneralLinearGroup.scalar _ u, GeneralLinearGroup.scalar _ u) := Units.ext <| by
    show _ = tri (Units.val _, Units.val _) 0
    simp only [val_scalar]
    rw [← tri_one, tri, ← map_smul, fromBlocks_smul, smul_zero, smul_zero]; rfl
  simp only [parabolicConstantTerm, cosetSum, dl, this, mul_assoc (rad _), ← map_mul, ← mul_finsum, lower_p]
  refine (congrArg (_ * ·) (H.eq _)).trans ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun i => by rw [pow_add, mul_mul_mul_comm]; rfl

theorem continuous_row {ι : Type} (D : Pole p ι → Witt p) (n : ℤ) : Continuous fun t : ArtinSoluble.C.Rec.M p ι => ∑' α, D α * dilate n t α := by
  have le (α) (x : ℂ_[p]) : ‖D α * x‖ ≤ ‖x‖ := (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (WittRing.norm_le _))
  have inj (l) : Injective (scalePole (p := p) (ι := ι) l) := LeftInverse.injective (g := scalePole (-l)) fun a => Pole.ext (funext fun i => by
    simp only [scalePole, ← mul_assoc, ← LocalModelAction.ppow_add, neg_add_cancel, LocalModelAction.ppow_zero, one_mul])
  have su (t : ArtinSoluble.C.Rec.M p ι) : Summable fun α => D α * dilate n t α := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    squeeze_zero_norm (fun α => le α _) (tendsto_zero_iff_norm_tendsto_zero.1 ((cocompact_eq_cofinite (Pole p ι) ▸ zero_at_infty t).comp (inj _).tendsto_cofinite))
  refine (LipschitzWith.mk_one fun t u => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← (su t).tsum_sub (su u)]
  exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) fun α => by rw [← mul_sub]; exact (le _ _).trans ((t - u).toBCF.norm_coe_le_norm _)

variable (F s) in
theorem exists_neg (h : IsAlg χ) : ∃ (l : Ultrafilter ℕ) (ψ : ℕ → Kˣ →ₜ* ℂ_[p]ˣ), (∀ n, IsAlg (ψ n) ∧ ∀ σ, side σ = s → integerWeights (ψ n) σ = integerWeights χ σ) ∧
    (∀ u : Kˣ, ‖u.val‖ = 1 → Tendsto (fun n => (ψ n u).val) l (𝓝 (χ u))) ∧ ∀ᶠ n in l, ∀ i, integerWeights (ψ n) (F.emb (!s, i)) ≤ 0 := by
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  obtain ⟨l, le, t⟩ := mapClusterPt_iff_ultrafilter.1 (mapClusterPt_one_atTop_pow (id : Metric.sphere (0 : K) 1 → _))
  let k (n : ℕ) (σ : Emb p K) : ℤ := n * if side σ = s then 0 else -1
  have A n := h.mul (isAlg_algHom (k n)).1
  simp only [(isAlg_algHom _).2] at A
  refine ⟨l, fun n => χ * algHom (k n), fun n => ⟨(A n).1, fun σ e => by rw [(A n).2]; simp [k, e]⟩, fun u o => ?_, eventually_all.2 fun i => le ?_⟩
  · have t : Tendsto (fun n : ℕ => u ^ n) l (𝓝 1) := Units.isEmbedding_val₀.tendsto_nhds_iff.2
      ((continuous_subtype_val.tendsto _).comp (t.apply_nhds ⟨u.val, mem_sphere_zero_iff_norm.2 o⟩))
    have t := (((Units.continuous_val.comp (map_continuous (algHom (k 1)))).tendsto 1).comp t).const_mul (χ u).val
    simp only [Function.comp_apply, map_one, Units.val_one, mul_one] at t
    refine t.congr fun n => congrArg ((χ u).val * ·) (show _ = (algHom (k n) u).val from ?_)
    rw [algHom_apply, algHom_apply]
    simp only [k, Units.val_pow_eq_pow_val, map_pow, _root_.zpow_mul, zpow_natCast, pow_one]
  · filter_upwards [eventually_ge_atTop (integerWeights χ (F.emb (!s, i))).toNat] with n g
    rw [(A n).2]; simpa [k] using g

theorem Splits.row (H : Splits Φ Φ₁ Φ₂) (h : F.PosOn s (triv (a + b)) χ) (o : ∀ g, Φ g ≠ 0 → ‖g.det.val‖ = 1) (o₁ : ∀ i g, Φ₁ i g ≠ 0 → ‖g.det.val‖ = 1)
    (o₂ : ∀ i g, Φ₂ i g ≠ 0 → ‖g.det.val‖ = 1) {β D} (r : IsRow F s β D) (n : ℕ) :
    ∑' α, D α * dilate n (tv F s χ Φ) α = ∑ i, dilate n (tv F s χ (Φ₁ i)) β.1 * dilate n (tv F s (lower a χ) (Φ₂ i)) β.2 := by
  obtain ⟨l, ψ, al, t, neg⟩ := exists_neg F s h.1
  have T := h.tendsto_vectorEntries H.cc o (.of_forall al) t default default
  have T₁ i := (posOn_blocks h).1.tendsto_vectorEntries (H.fst i) (o₁ i) (.of_forall al) t default default
  have T₂ i := (posOn_blocks h).2.tendsto_vectorEntries (H.snd i) (o₂ i) (l := (l : Filter ℕ)) (ψ := fun n => lower a (ψ n))
    (.of_forall fun n => (alg_lower (al n).1 a).imp_right fun e σ k => by simp only [e, (alg_lower h.1 a).2, (al n).2 σ k])
    (fun u k => by simp only [lower_apply]; exact (t u k).div_const _) default default
  simp only [tM_triv_eq_tv] at T T₁ T₂
  have c {ι : Type} (α) : Continuous fun t : ArtinSoluble.C.Rec.M p ι => dilate n t α :=
    (continuous_eval_const (F := BoundedContinuousFunction (Pole p ι) ℂ_[p]) _).comp ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  refine tendsto_nhds_unique_of_eventuallyEq (((continuous_row D n).tendsto _).comp T)
    (tendsto_finset_sum _ fun i _ => (((c β.1).tendsto _).comp (T₁ i)).mul (((c β.2).tendsto _).comp (T₂ i))) (neg.mono fun m k => ?_)
  exact r _ _ (H.isTerm ⟨(al m).1, fun i => by rw [(al m).2 _ (F.side_emb s i)]; exact h.2 i⟩ k n)

end ArtinAllFields.EF.Op.ConstantTermRatio
