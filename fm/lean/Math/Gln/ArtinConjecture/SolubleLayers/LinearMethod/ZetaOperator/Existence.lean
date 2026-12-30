import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.StandardTestsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Kernel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.CuspidalClasses
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Adeles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ExistenceLemmas
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']

theorem exists_quad (seven : 7 ≤ p) (j : ℂ ≃+* PadicAlgCl p) (ζ : ∀ n : ℕ, 𝔈.ζ n = j (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) ^ n)))
    (σ : k →+* ℂ) (rank : Module.finrank ℚ k = 2) {x : k} {d : ℕ} (hx : x ^ 2 = -(d : k)) (two : d % 8 = 7) (inert : ¬ IsSquare (-(d : ZMod p))) :
    ∃ Q : Quad p k 𝔈, Q.j = j ∧ Q.σ = σ := by
  have d0 : 0 < d := by omega
  have E := unramifiedQuadratic_eq_adjoin (x := j (σ x)) (d := -d) (by rw [← map_pow, ← map_pow, hx]; simp) (by simpa using inert)
  have m (y) : j (σ y) ∈ Q2 p := by
    obtain ⟨a, b, rfl⟩ := ZetaOperatorExistence.exists_coords rank hx d0 y
    simp only [map_add, map_mul, map_ratCast, E]
    exact add_mem (SubfieldClass.ratCast_mem _ a) (mul_mem (SubfieldClass.ratCast_mem _ b) (IntermediateField.mem_adjoin_simple_self _ _))
  refine ⟨⟨seven, rank, σ, fun r => ?_, ⟨x, d, two, hx⟩, j, (j.toRingHom.comp σ).codRestrict _ m, fun _ => rfl,
    ZetaOperatorExistence.dense_of (p := p) _ fun a b e => IntermediateField.algHom_ext_of_eq_adjoin _ E ?_, ζ⟩, rfl, rfl⟩
  · have := sq_nonneg (r.embedding x)
    simp [← map_pow, hx, d0.ne'] at this
  · rintro _ rfl; exact RingHom.congr_fun e x

theorem exists_frame (g : ∀ v, K →+* 𝒦 v) (base : ∀ v (x : k), (g v (algebraMap k K x) : PadicAlgCl p) = Q.j (Q.σ x))
    (bij : Function.Bijective fun σ : AllEmbeddings 𝒦 => σ.2.toRingHom.comp (g σ.1)) :
    ∃ X : Frame Q K 𝒦, ∀ v x, X.π v (algebraMap K _ x) = g v x := by
  obtain ⟨emb, H⟩ : ∃ emb : AllEmbeddings 𝒦 ≃ (K →+* ℂ), ∀ σ x, Q.j (emb σ x) = σ.2 (g σ.1 x) :=
    ⟨(Equiv.ofBijective _ bij).trans ⟨Q.j.symm.toRingHom.comp, Q.j.toRingHom.comp, fun _ => RingHom.ext fun _ => Q.j.apply_symm_apply _,
      fun _ => RingHom.ext fun _ => Q.j.symm_apply_apply _⟩, fun _ _ => Q.j.apply_symm_apply _⟩
  obtain ⟨pl, r, h⟩ := ZetaOperatorExistence.exists_places (L := fun v => 𝒦 v) g Q.j emb H
  choose f ho fx using h
  exact ⟨⟨fun v => (f v).toRingHom.comp (AdelicRules.ev (pl v)), fun v => (ho v).continuous.comp (AdelicRules.continuous_ev _),
    fun v x => (congrArg Subtype.val (fx v _)).trans (base v x), emb, fun σ x => (H σ x).trans (congrArg σ.2 (fx _ x).symm), pl,
    Set.ext fun w => (r w).trans not_not.symm, f, ho, fun _ _ => rfl,
    fun v => ⟨(MonoidHom.mk' (idele (pl v)) AdelicRules.idele_mul).comp (Units.map (f v).symm.toMonoidHom),
      (AdelicRules.continuous_idele _).comp (.units_map _ ((f v).toEquiv.continuous_symm_iff.2 (ho v).isOpenMap))⟩, fun _ _ => rfl⟩, fx⟩

theorem Frame.finrank_eq (X : Frame Q K 𝒦) (F : ∀ v, Model 𝔈 (𝒦 v)) : Module.finrank ℚ K = 2 * ∑ v, (F v).a := by
  refine (Embeddings.card K ℂ).symm.trans ?_
  rw [← Fintype.card_congr ((Equiv.sigmaCongrRight fun v => (F v).emb).trans X.emb)]; simp [Finset.mul_sum]

theorem tendsto_up (b : (FiniteAdeles₈ k)ˣ) :
    Tendsto (fun x : k => algebraMap K (FiniteAdeles₈ K) (algebraMap k K x)) ((𝓝 b.val).comap (algebraMap k _)) (𝓝 (up K b).val) := 
  let f := (algebraMap K (FiniteAdeles₈ K)).comp (algebraMap k K)
  Classical.epsilon_spec (ZetaOperatorExistence.exists_unit (algebraMap k (FiniteAdeles₈ k)) f (fun a =>
    let ⟨c, h⟩ := ZetaOperatorExistence.exists_lim ((Pi.constRingHom Unit _).comp f).toAddMonoidHom a; ⟨c (), h.apply_nhds ()⟩) b)

instance : IsRing p ℂ_[p] := ⟨inferInstance, inferInstance, .mk_of_hasBasis (Witt p) (S := Submodule (Witt p) ℂ_[p]) (p := fun _ => True)
  (s := fun r : {r : ℝ // 0 < r} => ⟨(IsUltrametricDist.ball_openAddSubgroup ℂ_[p] r.2).toAddSubmonoid, fun c x h =>
    mem_ball_zero_iff.2 (((norm_mul c.1 x).trans_le (mul_le_of_le_one_left (norm_nonneg x) (Ker.witt_le c.2))).trans_lt (mem_ball_zero_iff.1 h))⟩)
  (Metric.nhds_basis_ball.to_hasBasis (fun r h => ⟨⟨r, h⟩, trivial, subset_rfl⟩) fun r _ => ⟨r, r.2, subset_rfl⟩), fun _ _ h => h⟩

theorem mem_witt (x : Z2 p) : ((x : PadicAlgCl p) : ℂ_[p]) ∈ Witt p := Ker.W2_le_witt ⟨x, x.2, rfl⟩

theorem isUnit_witt {n : ℕ} (h : ¬ p ∣ n) : IsUnit (n : Witt p) := Ker.isUnit_witt h

namespace Frame
variable (X : Frame Q K 𝒦)

theorem emb_comp (σ : AllEmbeddings 𝒦) : (X.emb σ).comp (algebraMap k K) = Q.emb (side σ.2) := by
  have le : Q2 p ≤ 𝒦 σ.1 := fun x h => Q.dense.induction_on (p := fun x => x.1 ∈ 𝒦 σ.1) ⟨x, h⟩
    ((@Submodule.closed_of_finiteDimensional ℚ_[p] _ _ _ _ _ _ _ _ _ (𝒦 σ.1).toSubmodule (inferInstanceAs (FiniteDimensional ℚ_[p] (𝒦 σ.1)))).preimage continuous_subtype_val)
    fun x => by rw [Q.coe_e, ← X.base σ.1]; exact Subtype.prop _
  refine RingHom.ext fun x => Q.ι.injective ?_
  rw [EllipticFunctions.ι_emb, ← embIn_inclusion le]
  exact congrArg (algebraMap _ ℂ_[p]) ((X.j_emb σ _).trans (congrArg σ.2 (Subtype.ext ((X.base _ x).trans (Q.coe_e x).symm))))

include X in
theorem totallyComplex : IsTotallyComplex K := ⟨fun w => InfinitePlace.isComplex_iff.2 fun r => by
  obtain ⟨σ, e⟩ := X.emb.surjective w.embedding
  have r := r.comp (algebraMap k K)
  rw [← e, emb_comp] at r
  generalize side σ.2 = s at r
  cases s; exacts [Q.imag (ComplexEmbedding.isReal_conjugate_iff.1 r), Q.imag r]⟩

include X in
theorem card_idx : Fintype.card (Idx F N) = top K N := by
  rw [top, X.finrank_eq F, Nat.mul_div_cancel_left _ two_pos, mul_comm]; simp [Finset.sum_mul]

theorem mulMat_one : X.mulMat F (1 : FiniteAdelicGeneralLinear₂ K N) 1 = 1 := 
  (congrArg blockDiagonal' (funext fun v => by rw [Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]; exact (F v).mulMat_one)).trans blockDiagonal'_one

theorem mulMat_mul (a a' b b' : FiniteAdelicGeneralLinear₂ K N) : X.mulMat F (a * b) (b' * a') = X.mulMat F a a' * X.mulMat F b b' := by
  simp only [mulMat, ← blockDiagonal'_mul, Model.mulMat_mul, Units.val_mul, Matrix.map_mul]

theorem isUnit_mulMat (a a' : FiniteAdelicGeneralLinear₂ K N) : IsUnit (X.mulMat F a a') := 
  .of_mul_eq_one (X.mulMat F a⁻¹ a'⁻¹) (by rw [← mulMat_mul, mul_inv_cancel, inv_mul_cancel, mulMat_one])

theorem map_part (a : FiniteAdelicGeneralLinear₂ K N) (v) : (part (tame p K)ᶜ a).val.map (X.π v) = a.val.map (X.π v) := Matrix.ext fun i j => by
  rw [map_apply, map_apply, X.π_eq, X.π_eq]
  exact congrArg _ (congrFun₂ ((AdelicRules.map_pr a.val).trans (if_pos (X.range_place.le ⟨v, rfl⟩))) i j)

theorem mulMat_part (a a' : FiniteAdelicGeneralLinear₂ K N) : X.mulMat F (part (tame p K)ᶜ a) (part (tame p K)ᶜ a') = X.mulMat F a a' := by
  simp only [mulMat, map_part]

variable [Algebra (Witt p) R] [Algebra (Z2 p) R] [TopologicalSpace R] [IsRing p R] {𝒱 : Weight N} {t : ∀ v, Pole p ((F v).Idx N) → 𝒱.End (𝒦 v) R}

theorem _root_.ArtinSoluble.L.Op.null_tprod (h : ∀ v, Null (t v)) : Null (Op.tprod t) := 
  have := IsRing.ring (p := p) (R := R)
  tendsto_pi_nhds.2 fun x => tendsto_pi_nhds.2 fun y =>
    (ZetaOperatorExistence.null_pi fun v => ((h v).apply_nhds fun σ => x ⟨v, σ⟩).apply_nhds fun σ => y ⟨v, σ⟩).comp ZetaOperatorExistence.poles.injective.tendsto_cofinite

theorem act_tprod (h : ∀ v, Null (t v)) (a a' : FiniteAdelicGeneralLinear₂ K N) :
    X.act a a' (Op.tprod t) = Op.tprod fun v => 𝔈.op ((F v).mulMat (a.val.map (X.π v)) (a'.val.map (X.π v))) (t v) := by
  have n := null_tprod h
  obtain ⟨_, c, -⟩ := ‹IsRing p R›
  have := c.t2
  ext b x y
  refine ZetaOperatorExistence.sum_pi (fun v => Pi.hasSum.1 (Pi.hasSum.1 (𝔈.hasSum_op (h v) _ _) fun σ => x ⟨v, σ⟩) fun σ => y ⟨v, σ⟩)
    (ZetaOperatorExistence.poles.hasSum_iff.1 ((Pi.hasSum.1 (Pi.hasSum.1 (𝔈.hasSum_op n (X.mulMat F a a') b) x) y).congr_fun fun α => ?_))
  rw [mulMat, 𝔈.mat_blockDiagonal]
  exacts [Finset.prod_smul _ _ _, fun v => (F v).isUnit_mulMat (a.map (X.π v)) (a'.map (X.π v))]

set_option maxHeartbeats 600000 in
theorem isVec_tprod {U : ∀ v, Subgroup (GL (Fin N) (𝒦 v))} {σ : ∀ v, U v →* 𝒱.End (𝒦 v) R} (h : ∀ v, (F v).IsTest (U v) (σ v) (t v))
    {L : Level K N R (AllEmbeddings 𝒦 → 𝒱.d)} {χ : (FiniteAdeles₈ K)ˣ →* R} (hU : ∀ (u : L.U) v, u.1.map (X.π v) ∈ U v)
    (hσ : ∀ u : L.U, part (tame p K) u.1 = 1 → ∀ x y,
      χ u.1.det * L.σ u x y = ∏ v, σ v ⟨_, hU u v⟩ (fun τ => x ⟨v, τ⟩) fun τ => y ⟨v, τ⟩) : X.IsVec L L χ (Op.tprod t) := by
  refine ⟨null_tprod fun v => (h v).null, fun u u' a b α => ?_⟩
  have e (u : L.U) (h) : χ u.1.det • L.σ u = ZetaOperatorExistence.sigmaTensorMatrix fun v => σ v ⟨_, hU u v⟩ := Matrix.ext (hσ u h)
  rw [X.act_tprod fun v => (h v).null, MonoidHom.map_mul, χ.map_mul, mul_smul, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.smul_mul, e u a, e u' b]
  have T (t : ∀ v, Pole p ((F v).Idx N) → 𝒱.End (𝒦 v) R) : Op.tprod t α = ZetaOperatorExistence.sigmaTensorMatrix fun v => t v (ZetaOperatorExistence.poles α v) := rfl
  rw [T, T, ZetaOperatorExistence.sigmaTensorMatrix_mul, ZetaOperatorExistence.sigmaTensorMatrix_mul]
  refine congrArg _ (funext fun v => ?_)
  have m (a : FiniteAdelicGeneralLinear₂ K N) : a.val.map (X.π v) = (a.map (X.π v)).val := rfl
  rw [m, m, ← (h v).act ⟨_, hU u v⟩ ⟨_, hU u' v⟩ (ZetaOperatorExistence.poles α v), Model.act]

end Frame

variable {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X)

theorem Zeta.chart_mulVec (l : Matrix (Fin N) (Fin N) K) (i : Idx F N) :
    (Z.chart *ᵥ Q.e ∘ Z.basis.equivFun l) i = (F i.1).vec (l.map fun x => X.π i.1 (algebraMap K _ x)) i.2 := by
  obtain ⟨c, rfl⟩ := Z.basis.equivFun.symm.surjective l
  have e (x) : X.π i.1 (algebraMap K _ (algebraMap k K x)) = IntermediateField.inclusion (F i.1).le (Q.e x) := Subtype.ext ((X.base _ x).trans (Q.coe_e x).symm)
  rw [LinearEquiv.apply_symm_apply, Z.basis.equivFun_symm_apply, Model.vec, map_apply, Matrix.sum_apply, map_sum, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, Algebra.smul_def, RingHom.map_mul, RingHom.map_mul, e, Model.repr_inclusion_mul]; exact mul_comm _ _

theorem Zeta.isUnit_chart : IsUnit Z.chart := by
  refine (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun d => ?_)
  obtain ⟨y, y0, e⟩ := exists_vecMul_eq_zero_iff.2 d
  refine y0 (funext fun ⟨v, i, r, c⟩ => ?_)
  have := ZetaOperatorExistence.forms_eq_zero (L := fun v => 𝒦 v) (fun v => (X.π v).comp (algebraMap K _)) Q.j X.emb X.j_emb
    (fun v => ∑ i, (y ⟨v, i, r, c⟩).1 • (Q2 p).val.toLinearMap ∘ₗ LinearMap.proj i ∘ₗ (F v).repr.toLinearMap) (fun x => by
      have h : y ⬝ᵥ Z.chart *ᵥ Q.e ∘ Z.basis.equivFun (single r c x) = 0 := by rw [dotProduct_mulVec, e, zero_dotProduct]
      have k (v i) : ∑ s, y ⟨v, i, s⟩ * (F v).vec ((single r c x).map fun x => X.π v (algebraMap K _ x)) (i, s) =
          y ⟨v, i, r, c⟩ * (F v).repr (X.π v (algebraMap K _ x)) i := by
        rw [Fintype.sum_eq_single (r, c) fun s n => ?_] <;> simp only [Model.vec, map_apply, single_apply_same]
        rw [single_apply_of_ne _ _ _ _ _ fun h => n (Prod.ext h.1 h.2 : (r, c) = s).symm, RingHom.map_zero, RingHom.map_zero, LinearEquiv.map_zero]; exact mul_zero _
      simp only [dotProduct, Z.chart_mulVec, Fintype.sum_sigma, Fintype.sum_prod_type (α₂ := Fin N × Fin N), k] at h
      simpa using congrArg (Q2 p).val h) v
  simpa [Model.repr_b, apply_ite Subtype.val] using LinearMap.congr_fun this ((F v).b i)

theorem Zeta.chart_mul (γ) : Z.chart * (Z.ρ γ).val.map Q.e = X.mulMat F (iK K N γ.1) (iK K N γ.2)⁻¹ * Z.chart := by
  refine Matrix.ext fun ⟨v, i⟩ j => ?_
  have e : (fun i => (Z.ρ γ).val i j) = Z.basis.equivFun (γ.1.val * Z.basis j * γ.2⁻¹.val) := by
    rw [← Z.ρ_eq]; ext; simp [Finsupp.single_eq_pi_single]
  refine ((congrArg (fun c => (Z.chart *ᵥ Q.e ∘ c) ⟨v, i⟩) e).trans (Z.chart_mulVec _ _)).trans ?_
  rw [Matrix.mul_apply, Fintype.sum_sigma, Frame.mulMat, Fintype.sum_eq_single v fun w n =>
    Finset.sum_eq_zero fun _ _ => by rw [blockDiagonal'_apply_ne _ _ _ n.symm, zero_mul]]
  simp only [blockDiagonal'_apply_eq]
  change (F v).vec (Matrix.map _ ((X.π v).comp (algebraMap K _))) i = _
  rw [Matrix.map_mul, Matrix.map_mul, ← Model.mulMat_vec]; rfl

end ArtinSoluble.L.Op
