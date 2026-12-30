import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Operator.Coefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ChainMap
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
  {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X) {𝔠 : Cut p} {S : Set (RamanujanSelberg.Pl K)} {φ φ₁ : AdelicMatrix K N → R} {f f₁ : (FiniteAdeles₈ K)ˣ → R} {χ : (FiniteAdeles₈ K)ˣ →* R}
  {δ'' : Type} [Fintype δ''] [DecidableEq δ''] {L : Level K N R δ} {L' : Level K N R δ'} {L'' : Level K N R δ''}
  {t : Pole p (Idx F N) → Matrix δ' δ R}

theorem IsReg.translate (h : IsReg 𝔠 S φ) (a a' : FiniteAdelicGeneralLinear₂ K N) : IsReg 𝔠 S fun x => φ (a.val * x * a'.val) := ZetaOperatorConstruction.translate h a a'

theorem IsReg.twist (h : IsReg 𝔠 S φ) (hf : IsRay S f) (c : (FiniteAdeles₈ K)ˣ) :
    IsReg 𝔠 S fun x => ext0 (fun y : FiniteAdelicGeneralLinear₂ K N => f (c / y.det)) (pr S x) * φ x := ZetaOperatorConstruction.twist h hf c

theorem IsReg.good (h : IsReg 𝔠 S φ) :
    Good 𝔠 (insert ⊥ (.range fun γ => (Z.vx γ).U)) fun l => φ ((Z.basis.equivFun.symm l).map (algebraMap K (FiniteAdeles₈ K))) := ZetaOperatorConstruction.good_rational_of_isReg Z h

namespace Zeta
variable [Algebra (Witt p) R]

theorem exists_coef_eq (h : IsReg 𝔠 S φ) (V : OpenSubgroup (FiniteAdeles₈ K)ˣ) (a a' : FiniteAdelicGeneralLinear₂ K N) :
    ∃ (n : ℕ) (y : Fin n → (FiniteAdeles₈ K)ˣ) (m : Fin n → List (GL (Fin N) K × GL (Fin N) K) → Pole p (Idx F N) → R),
      ∀ (R' : Type) [CommRing R'] [Algebra (Witt p) R'] (j : R →ₐ[Witt p] R') (f : (FiniteAdeles₈ K)ˣ → R'), (∀ u ∈ V, ∀ x, f (x * part S u) = f x) →
        ∀ τ α, Z.coef 𝔠 S f (j ∘ φ) τ a a' α = ∑ i, f (y i) * j (m i τ α) := by
  classical
  let q : (FiniteAdeles₈ K)ˣ → _ ⧸ V.toSubgroup.map (part S) := QuotientGroup.mk
  have ray : IsRay S q := mem_of_superset V.mem_nhds_one fun u m y => QuotientGroup.mk_mul_of_mem y ⟨u, m, rfl⟩
  obtain ⟨n, y, hy⟩ := (ZetaOperatorConstruction.finite_image h ray (a'.det / a.det)).fin_embedding
  refine ⟨n, fun i => (y i).out, fun i τ => Z.coef 𝔠 S (fun z => if q z = y i then 1 else 0) φ τ a a', fun R' _ _ j f hf =>
    ZetaOperatorConstruction.coef_comb Z (fun _ => h) (fun i => ray.mono fun u e z => by simp only [e]) j _ fun x u e => ?_⟩
  by_cases z : φ x = 0
  · simp [z]
  obtain ⟨i, hi⟩ := hy.ge ⟨x, z, rfl⟩
  rw [show u.det = ZetaOperatorConstruction.dS S x from Units.ext (by rw [ZetaOperatorConstruction.val_det_eq_proj_det ⟨u, e⟩, ← AdelicRules.det_proj, ← e]; rfl)]
  beta_reduce at hi
  obtain ⟨v, m, e⟩ := QuotientGroup.eq.1 ((y i).out_eq'.trans hi)
  simp [← hi, apply_ite j, ← hf v m (y i).out, e]

theorem coef_sum {I : Type} [Fintype I] {φ : I → AdelicMatrix K N → R} (h : ∀ i, IsReg 𝔠 S (φ i)) (hf : IsRay S f) (c : I → R) :
    Z.coef 𝔠 S f (∑ i, c i • φ i) = ∑ i, c i • Z.coef 𝔠 S f (φ i) := by
  ext τ a a' α
  rw [ZetaOperatorConstruction.coef_comb Z h (fun _ => hf) (.id _ _) c (by simp [Finset.mul_sum, mul_left_comm])]; simp

variable [Algebra (Z2 p) R] [TopologicalSpace R] [IsRing p R]

theorem hasSum_ker (h : IsReg 𝔠 S φ) (hf : IsRay S f) (ht : Null t) (τ a a') :
    HasSum (fun α => Z.coef 𝔠 S f φ τ a a' α • t α) (Z.ker 𝔠 S f φ t τ a a') := by
  obtain ⟨s, -, H⟩ := ZetaOperatorConstruction.fubini_ex (Z.isKernel 𝔠).toIsCochain isUnit_one (ZetaOperatorConstruction.unit Z a⁻¹ a') (ZetaOperatorConstruction.good_fn Z h hf τ a a') ht
  simp only [𝔈.op_one, ← ZetaOperatorConstruction.coef_def] at H
  exact H.summable.hasSum

theorem map_ker {R' : Type} [CommRing R'] [Algebra (Witt p) R'] [TopologicalSpace R'] [T2Space R'] (j : R →ₐ[Witt p] R') (hj : Continuous j)
    (h : IsReg 𝔠 S φ) (hf : IsRay S f) (ht : Null t) (τ a a') :
    Z.ker 𝔠 S (j ∘ f) (j ∘ φ) (fun α => (t α).map j) τ a a' = (Z.ker 𝔠 S f φ t τ a a').map j := by
  refine .trans (tsum_congr fun α => ?_) ((Z.hasSum_ker h hf ht τ a a').map j.toAddMonoidHom.mapMatrix (continuous_id.matrix_map hj)).tsum_eq
  rw [ZetaOperatorConstruction.coef_mul Z h hf j 1 (by simp)]; ext; simp

theorem map_op {R' : Type} [CommRing R'] [Algebra (Witt p) R'] [TopologicalSpace R'] [T2Space R'] (j : R →ₐ[Witt p] R') (hj : Continuous j)
    (h : IsReg 𝔠 S φ) (hf : IsRay S f) (ht : Null t) (U η s a i) :
    j (Z.op 𝔠 S f φ t U η s a i) = Z.op 𝔠 S (j ∘ f) (j ∘ φ) (fun α => (t α).map j) U (fun s a i => j (η s a i)) s a i := by
  obtain ⟨n, m, s', τ, a', -, e⟩ := exists_cap_eq (Z.fund U) s
  simp [op, e, Z.map_ker j hj h hf ht, vecMul, dotProduct]

theorem ker_translate (h : IsReg 𝔠 S φ) (hf : IsRay S f) (ht : Null t) (τ) (a a' g g' : FiniteAdelicGeneralLinear₂ K N) :
    Z.ker 𝔠 S f φ t τ (a * g) (a' * g') =
      Z.ker 𝔠 S (fun y => f (y * part Sᶜ (g'.det / g.det))) (fun x => φ (g⁻¹.val * x * g'.val)) (X.act g⁻¹ g' t) τ a a' := by
  have := (IsRing.coeff (p := p) (R := R)).t2
  obtain ⟨s, A, B⟩ := ZetaOperatorConstruction.fubini_ex (Z.isKernel 𝔠).toIsCochain (X.isUnit_mulMat g⁻¹ g') (ZetaOperatorConstruction.unit Z a⁻¹ a') (ZetaOperatorConstruction.good_fn Z h hf τ (a * g) (a' * g')) ht
  rw [← mul_assoc] at A
  simp only [ker, ZetaOperatorConstruction.coef_def, ← ZetaOperatorConstruction.fn_translate Z h, _root_.mul_inv_rev, X.mulMat_mul, Frame.act, A.tsum_eq, B.tsum_eq]

theorem sum_ker {I : Type} [Fintype I] {φ : I → AdelicMatrix K N → R} {t : I → Pole p (Idx F N) → Matrix δ' δ R} (h : ∀ i, IsReg 𝔠 S (φ i))
    (hf : IsRay S f) (ht : ∀ i, Null (t i)) (e : ∀ x α, ∑ i, φ i x • t i α = 0) : ∑ i, Z.ker 𝔠 S f (φ i) (t i) = 0 := by
  have := (IsRing.coeff (p := p) (R := R)).t2; have := IsRing.ring (p := p) (R := R)
  funext τ a a'
  simp only [Finset.sum_apply]
  refine (hasSum_sum fun i _ => Z.hasSum_ker (h i) hf (ht i) τ a a').unique (hasSum_zero.congr_fun fun α => Matrix.ext fun u v => ?_)
  have z : Z.coef 𝔠 S f 0 = 0 := by simpa using Z.coef_sum (𝔠 := 𝔠) (I := Empty) (φ := 0) (by simp) hf 0
  have := Z.coef_sum h hf (t · α u v)
  rw [show ∑ i, t i α u v • φ i = 0 from funext fun x => by simpa [Matrix.sum_apply, mul_comm] using congrFun₂ (e x α) u v, z] at this
  simpa [Matrix.sum_apply, mul_comm] using congrArg (· τ a a' α) this.symm

theorem ker_conv {I ε ε' : Type} [Fintype ε] [DecidableEq ε] [Fintype ε'] [DecidableEq ε'] {t₁ : Pole p (Idx F N) → Matrix ε' ε R}
    (h : IsReg 𝔠 S φ) (hf : IsRay S χ) (ht : Null t) (h₁ : IsReg 𝔠 S φ₁) (ht₁ : Null t₁) (g g' : I → FiniteAdelicGeneralLinear₂ K N) (A : I → Matrix ε' δ' R)
    (B : I → Matrix δ ε R) (T : Finset I) (hT : ∀ i ∉ T, A i = 0 ∨ B i = 0)
    (e : ∀ x α, ∑ᶠ i, (χ (part Sᶜ ((g i)⁻¹ * g' i).det) * φ ((g i)⁻¹.val * x * (g' i).val)) • (A i * X.act (g i)⁻¹ (g' i) t α * B i) = φ₁ x • t₁ α)
    (τ a a') : ∑ᶠ i, A i * Z.ker 𝔠 S χ φ t τ (a * g i) (a' * g' i) * B i = Z.ker 𝔠 S χ φ₁ t₁ τ a a' := by
  have := IsRing.coeff (p := p) (R := R); have := this.t2; have := IsRing.ring (p := p) (R := R)
  let m (i) : Matrix δ' δ R →ₗ[R] Matrix ε' ε R := χ (part Sᶜ ((g i)⁻¹ * g' i).det) • mulRightLinearMap _ R (B i) ∘ₗ mulLeftLinearMap _ R (A i)
  have c (i) : Continuous (m i) := ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul (χ _)
  have n (i) : Null (X.act (g i)⁻¹ (g' i) t) := 𝔈.null_op (X.isUnit_mulMat _ _) ht
  have fin (c : I → R) (x : I → Matrix δ' δ R) : ∑ᶠ i, c i • (A i * x i * B i) = ∑ i : T, c i • (A i * x i * B i) :=
    (finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun i m => by obtain e | e := hT i m <;> simp [e])).trans (T.sum_coe_sort _).symm
  have r (i) := h.translate (g i)⁻¹ (g' i)
  have key := congrArg (· τ a a') <| Z.sum_ker (𝔠 := 𝔠) (I := Option T) (φ := (·.elim φ₁ fun i x => φ ((g i)⁻¹.val * x * (g' i).val)))
    (t := (·.elim (-t₁) fun i α => m i (X.act (g i)⁻¹ (g' i) t α))) (Option.forall.2 ⟨h₁, fun i => r i⟩) hf
    (Option.forall.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).comp ht₁, fun i => ((c i).tendsto' 0 0 (map_zero _)).comp (n i)⟩) fun x α => by
      simp only [Fintype.sum_option, Option.elim, Pi.neg_apply, smul_neg, ← e, fin, neg_add_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, mul_smul]; rfl
  simp only [Fintype.sum_option, Option.elim, Pi.add_apply, Finset.sum_apply, Pi.zero_apply] at key
  rw [show Z.ker 𝔠 S χ φ₁ (-t₁) τ a a' = -Z.ker 𝔠 S χ φ₁ t₁ τ a a' by simp [ker, tsum_neg], neg_add_eq_zero] at key
  have fin := fin fun _ => 1
  simp only [one_smul] at fin
  rw [fin, key]
  refine Finset.sum_congr rfl fun i _ => ?_
  have H := Z.hasSum_ker (r i) hf (n i) τ a a'
  refine .trans ?_ ((H.map (m i) (c i)).tsum_eq.symm.trans (tsum_congr fun α => (m i).map_smul _ _))
  rw [Z.ker_translate h hf ht, ker, show (g' i).det / (g i).det = ((g i)⁻¹ * g' i).det by rw [map_mul, map_inv, inv_mul_eq_div]]
  have mul (d : (FiniteAdeles₈ K)ˣ) := ZetaOperatorConstruction.coef_mul Z (r i) hf (.id _ _) (χ d) (f' := fun y => χ (y * d)) (φ' := fun x => φ ((g i)⁻¹.val * x * (g' i).val))
    fun x y => by simp only [map_mul, AlgHom.id_apply]; ring
  simp only [mul, AlgHom.id_apply, mul_smul, (H.const_smul (_ : R)).tsum_eq, Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem cob_ker (h : IsReg 𝔠 S φ) (hf : IsRay S f) (ht : Null t) : cob (Z.ker 𝔠 S f φ t) = 0 := by
  have := (IsRing.coeff (p := p) (R := R)).t2; have := IsRing.ring (p := p) (R := R)
  funext τ a a'
  rw [ArtinSoluble.Z.K.cob_apply, ArtinSoluble.Z.K.cob_apply]
  refine (ZetaOperatorConstruction.hasSum_cob (Z.hasSum_ker h hf ht · a a') τ).unique (hasSum_zero.congr_fun fun α => ?_)
  have := congrArg (LinearMap.toSpanSingleton R _ (t α)) (ZetaOperatorConstruction.cob_ex (Z.isKernel 𝔠) (ZetaOperatorConstruction.unit Z a⁻¹ a') (ZetaOperatorConstruction.good_fn Z h hf τ a a') α)
  rwa [ArtinSoluble.Z.K.cob_map, ArtinSoluble.Z.K.map_cob, map_zero] at this

theorem isKer (h : X.IsTest L L' 𝔠 S χ φ t) : IsKer L L' (top K N) (Z.ker 𝔠 S χ φ t) := by
  have zero (τ : List _) (e : Z.κ 𝔠 (τ.map Z.vx) = 0) : Z.ker 𝔠 S χ φ t τ = 0 := funext₂ fun a a' => by
    simp [ker, ZetaOperatorConstruction.coef_def, ZetaOperatorConstruction.ex_zero (Z.isKernel 𝔠).toIsCochain (ZetaOperatorConstruction.unit Z a⁻¹ a') (ZetaOperatorConstruction.good_fn Z h.reg h.twist.ray τ a a') e]
  refine ⟨fun τ n => zero τ ((Z.isKernel 𝔠).deg _ (by rwa [X.card_idx, List.length_map])),
    fun τ n => zero τ ((Z.isKernel 𝔠).rel _ (ZetaOperatorConstruction.not_spans Z n)), fun γ τ a a' => by simp only [ker, ZetaOperatorConstruction.coef_left Z h.reg h.twist],
    fun u u' τ a a' => ?_⟩
  rw [← Z.ker_conv h.reg h.twist.ray h.null h.reg h.null (fun _ : Unit => u) (fun _ => u') (fun _ => L'.σ u') (fun _ => L.σ u⁻¹) .univ (by simp)
    (fun x α => (finsum_unique _).trans (h.eqv u⁻¹ u' x α)) τ a a', finsum_unique, Matrix.mul_assoc _ (L.σ _), ← map_mul, inv_mul_cancel, map_one,
    Matrix.mul_one]

theorem isCo_op (h : X.IsTest L L' 𝔠 S χ φ t) (η) : L.IsCo (Z.op 𝔠 S χ φ t L'.U η) := (Z.isKer h).isCo_cap _ _

theorem cob_op (h : X.IsTest L L' 𝔠 S χ φ t) {η} (hη : L'.IsCo η) : cob (Z.op 𝔠 S χ φ t L'.U η) = Z.op 𝔠 S χ φ t L'.U (cob η) :=
  (Z.isKer h).cob_cap (Z.cob_ker h.reg h.twist.ray h.null) Z.isFund hη

theorem hecke_op {c} {t₁ : Pole p (Idx F N) → Matrix δ' δ'' R} (h : X.IsTest L L' 𝔠 S χ φ t) (hc : IsCor L'' L c) (hφ : IsReg 𝔠 S φ₁) (ht : Null t₁)
    (e : ∀ x α, ∑ᶠ y : FiniteAdelicGeneralLinear₂ K N ⧸ L.U, (χ (part Sᶜ y.out⁻¹.det) * φ (y.out⁻¹.val * x)) • (X.act y.out⁻¹ 1 t α * c y.out) = φ₁ x • t₁ α) (η) :
    hecke L.U c (Z.op 𝔠 S χ φ t L'.U η) = Z.op 𝔠 S χ φ₁ t₁ L'.U η := by
  obtain ⟨T, hT⟩ := ZetaOperatorConstruction.finite_out L.neat.isOpen hc.compact
  have := Z.ker_conv (I := FiniteAdelicGeneralLinear₂ K N ⧸ L.U) h.reg h.twist.ray h.null hφ ht Quotient.out (fun _ => 1) (fun _ => 1) (c ·.out) T fun y m => .inr (hT y m)
  simp only [Units.val_one, mul_one, Matrix.one_mul] at this
  simp only [op, hc.hecke_cap, this e]

theorem op_hecke {c} {t₁ : Pole p (Idx F N) → Matrix δ'' δ R} (h : X.IsTest L L' 𝔠 S χ φ t) (hc : IsCor L' L'' c) (hφ : IsReg 𝔠 S φ₁) (ht : Null t₁)
    (e : ∀ x α, ∑ᶠ y : FiniteAdelicGeneralLinear₂ K N ⧸ L'.U, (χ (part Sᶜ y.out.det) * φ (x * y.out.val)) • (c y.out⁻¹ * X.act 1 y.out t α) = φ₁ x • t₁ α) :
    NullHtpy L L'' fun η => Z.op 𝔠 S χ φ t L'.U (hecke L''.U c η) - Z.op 𝔠 S χ φ₁ t₁ L''.U η := by
  obtain ⟨T, hT⟩ := ZetaOperatorConstruction.finite_out L'.neat.isOpen (hc.compact.comp_homeomorph (.inv _))
  have := Z.ker_conv (I := FiniteAdelicGeneralLinear₂ K N ⧸ L'.U) h.reg h.twist.ray h.null hφ ht (fun _ => 1) Quotient.out (c ·.out⁻¹) (fun _ => 1) T fun y m => .inl (hT y m)
  simp only [inv_one, Units.val_one, mul_one, one_mul, Matrix.mul_one] at this
  simpa only [op, this e] using hc.cap_hecke (Z.isKer h) (Z.cob_ker h.reg h.twist.ray h.null) Z.isFund

end Zeta
end ArtinSoluble.L.Op
