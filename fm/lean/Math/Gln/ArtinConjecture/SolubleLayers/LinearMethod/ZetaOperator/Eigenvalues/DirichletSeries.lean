import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.PeriodFactor
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.ZetaEigenvalues
open Z.K (cob cob_add cob_smul cob_zero cob_apply map_cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] (X : Frame Q K 𝒦) (𝒱 : Weight N) (χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ) {s : Bool} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U}
  {S : Set (RamanujanSelberg.Pl K)} {χ₀ : (FiniteAdeles₈ K)ˣ →* ℂ} {𝔠 : Cut p}
open AdelicRules
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

def HasZeta (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (Ψ : FiniteAdelicGeneralLinear₂ K N → ℂ) (θ θ' : AdelicCochain K N ℂ δ) : Prop :=
  ∀ ξ : AdelicCochain K N ℂ δ →ₗ[ℂ] ℂ, (∀ θ, IsComplexCochain V U θ → ξ (cob θ) = 0) → ∀ (F : ℂ → ℂ) (r : ℝ), Differentiable ℂ F →
    (∀ s : ℂ, r < s.re → HasSum (fun d : DoubleCoset.Quotient (U : Set (FiniteAdelicGeneralLinear₂ K N)) U => (adet d.out : ℂ) ^ s * Ψ d.out *
      ξ fun t a => ∑ᶠ (x : FiniteAdelicGeneralLinear₂ K N ⧸ U) (_ : DoubleCoset.mk U U x.out = d), θ t (a * x.out)) (F s)) → F 0 = ξ θ'

abbrev ws (σ : AllEmbeddings 𝒦) : ℤ := integerWeights (χ.comp (X.inc σ.1)) σ.2

def T (χ₀ : (FiniteAdeles₈ K)ˣ →* ℂ) : FiniteAdelicGeneralLinear₂ K N →* Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p] where
  toFun a := (Q.ι (χ₀ a.det))⁻¹ • X.rep 𝒱 a
  map_one' := by simp
  map_mul' a b := by rw [smul_mul_smul_comm]; simp only [map_mul, mul_inv]

def ofComplexCochain (χ₀ : (FiniteAdeles₈ K)ˣ →* ℂ) (θ : AdelicCochain K N ℂ (AllEmbeddings 𝒦 → 𝒱.d)) : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d) := fun t a => Q.ι ∘ θ t a ᵥ* T X 𝒱 χ₀ a

variable {X 𝒱 χ}

theorem T_apply (a : FiniteAdelicGeneralLinear₂ K N) : T X 𝒱 χ₀ a = (Q.ι (χ₀ a.det))⁻¹ • X.rep 𝒱 a := rfl

theorem χ0 (y) : Q.ι (χ₀ y) ≠ 0 := (((Group.isUnit y).map χ₀).map Q.ι).ne_zero

theorem repTw_eq (h : X.IsSmoothHeckeCharacter χ χ₀) (a : FiniteAdelicGeneralLinear₂ K N) : X.repTw 𝒱 (ws X χ) a = (χ a.det : ℂ_[p]) • T X 𝒱 χ₀ a := by
  rw [T_apply, smul_smul, h.eq, mul_right_comm, mul_inv_cancel₀ (χ0 _), one_mul]; rfl

theorem toComplexCochain_eq_vecMul (h : X.IsSmoothHeckeCharacter χ χ₀) (ℓ η t) (a : FiniteAdelicGeneralLinear₂ K N) : X.toComplexCochain 𝒱 χ ℓ η t a = ℓ ∘ (η t a ᵥ* T X 𝒱 χ₀ a⁻¹) := by
  ext i; simp [Frame.toComplexCochain, repTw_eq h, vecMul_smul]

theorem rep_rational_eq_map_complexTwistedRep (h : X.IsSmoothHeckeCharacter χ χ₀) (γ) : T X 𝒱 χ₀ (iK K N γ) = (complexTwistedRep X.emb 𝒱 (ws X χ) γ).map Q.ι := by
  have d : (iK K N γ).det = γ.det.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom := GeneralLinearGroup.map_det _ _
  have j (σ : AllEmbeddings 𝒦) : Q.ι.comp (X.emb σ) = ((embIn ℂ_[p] σ.2).comp (X.π σ.1)).comp (algebraMap K _) :=
    RingHom.ext fun x => congrArg (algebraMap _ ℂ_[p]) (X.j_emb σ x)
  have := repTw_eq (𝒱 := 𝒱) h (iK K N γ)
  rw [d, h.global, Units.val_one, one_smul] at this
  rw [← this, complexTwistedRep, Weight.map_twist, Frame.repTw]
  refine congrArg₂ (fun (a : ℂ_[p]) b => a • b) ?_ ((one_smul ℂ_[p] _).trans (by simp only [j]; rfl))
  rw [← GeneralLinearGroup.val_det_apply, d]
  simp [fun σ x => show Q.ι (X.emb σ x) = _ from DFunLike.congr_fun (j σ) x]

theorem σ_eq (h : ∀ u ∈ U, χ₀ u.det = 1) (u) : (X.level 𝒱 hU 1).σ u = T X 𝒱 χ₀ u.1 := by
  rw [T_apply, h _ u.2, map_one, inv_one]; rfl

theorem isCo_ofCx_of_isCx (h : X.IsSmoothHeckeCharacter χ χ₀) (h1 : ∀ u ∈ U, χ₀ u.det = 1) {θ} (c : IsComplexCochain (complexTwistedRep X.emb 𝒱 (ws X χ)) U θ) :
    (X.level 𝒱 hU 1).IsCo (ofComplexCochain X 𝒱 χ₀ θ) := by
  refine ⟨by funext a; simp [ofComplexCochain, c.nil], fun γ t a => ?_, fun u t a => by simp [ofComplexCochain, σ_eq h1, c.right _ u.2]⟩
  rw [ofComplexCochain, map_mul, ← vecMul_vecMul, rep_rational_eq_map_complexTwistedRep h, ofComplexCochain, ← c.left γ t a]
  congr 1; exact funext fun i => (RingHom.map_vecMul ..).symm

section
variable {ℓ : ℂ_[p] →+ ℂ} (hℓ : ∀ c x, ℓ (Q.ι c * x) = c * ℓ x) {κ : Ker K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d)}

variable (X 𝒱 χ₀ ℓ κ) in
def kx : Ker K N ℂ (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) := fun τ a a' => (T X 𝒱 χ₀ a' * κ τ a a' * T X 𝒱 χ₀ a⁻¹).map ℓ

theorem kx_eq_zero_of_eq_zero {τ} (h : κ τ = 0) : kx X 𝒱 χ₀ ℓ κ τ = 0 := by funext a a'; simp [kx, h]

theorem coboundary_complexKernel_eq_zero (h : cob κ = 0) : cob (kx X 𝒱 χ₀ ℓ κ) = 0 := funext fun τ =>
  (map_cob (AddMonoidHom.mk' (fun x => kx X 𝒱 χ₀ ℓ (fun _ => x) []) fun x y => by ext; simp [kx, mul_add, add_mul]) κ τ).symm.trans
    (kx_eq_zero_of_eq_zero (κ := cob κ) (congrFun h τ))

include hℓ

theorem isAbsoluteCochain_kx (h : X.IsSmoothHeckeCharacter χ χ₀) (h1 : ∀ u ∈ U, χ₀ u.det = 1) {r} (c : IsKer (X.level 𝒱 hU 1) (X.level 𝒱 hU 1) r κ) :
    IsAbsoluteCochain (complexTwistedRep X.emb 𝒱 (ws X χ)) U r (kx X 𝒱 χ₀ ℓ κ) := by
  refine ⟨fun t n => kx_eq_zero_of_eq_zero (c.deg t n), fun γ γ' t a a' => ?_, fun u m u' m' t a a' => ?_⟩
  · have l (A : Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ) (B : Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p]) :
        A * B.map ℓ = (A.map Q.ι * B).map ℓ ∧ B.map ℓ * A = (B * A.map Q.ι).map ℓ := by
      constructor <;> ext <;> simp [mul_apply, hℓ, mul_comm (B _ _), mul_comm (ℓ _)]
    rw [kx, kx, (l _ _).1, (l _ _).2, ← rep_rational_eq_map_complexTwistedRep h, ← rep_rational_eq_map_complexTwistedRep h, c.left (γ, γ'), mul_assoc, ← map_mul]
    simp [mul_assoc]
  · have := c.right ⟨u, m⟩ ⟨u', m'⟩ t a a'
    rw [σ_eq h1, σ_eq h1] at this
    rw [kx, map_mul, mul_assoc (T X 𝒱 χ₀ a'), this]
    simp only [mul_assoc, ← map_mul, _root_.mul_inv_rev, mul_inv_cancel_left, kx]

theorem cap_complexKernel (f θ t a) : ℓ ∘ (cap f κ (ofComplexCochain X 𝒱 χ₀ θ) t a ᵥ* T X 𝒱 χ₀ a⁻¹) = cap f (kx X 𝒱 χ₀ ℓ κ) θ t a := by
  obtain ⟨_, _, _, _, _, -, e⟩ := exists_cap_eq f t
  simp only [e, sum_vecMul, smul_vecMul, ofComplexCochain, vecMul_vecMul, kx]
  ext i
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul, vecMul, dotProduct, hℓ, map_apply]
end

theorem theta_mul {E : Type} [Fintype E] [DecidableEq E] (e : E ≃ (K →+* ℂ)) (Φ k) (c : ℂ) (Ψ : AdelicMatrix K N → ℂ) (τ a a') :
    theta e Φ 𝒱 k (fun x => c * Ψ x) τ a a' = c • theta e Φ 𝒱 k Ψ τ a a' := by
  ext
  have (q : Prop) (x : ℂ) : ∑ᶠ _ : q, c * x = c * ∑ᶠ _ : q, x := by by_cases h : q <;> simp [h]
  simp only [this, theta, of_apply, Matrix.smul_apply, smul_eq_mul, Z.K.gauss, Z.K.gaussAt, symbol, mul_assoc, ← mul_finsum _ c, tsum_mul_left,
    MeasureTheory.integral_const_mul]

variable {φ : AdelicMatrix K N → ℂ_[p]} {φ' : AdelicMatrix K N → ℂ} {Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]} {Φ' : ∀ v, GL (Fin N) (𝒦 v) → ℂ}

variable (X φ' Φ') in
def schwartz (x : AdelicMatrix K N) : ℂ := φ' x * ∏ v, ext0 (Φ' v) (x.map (X.π v))

theorem isCc_schwartz (r : IsReg 𝔠 S φ') (h : ∀ v, IsCc (Φ' v)) : IsCc (schwartz X φ' Φ') := by
  have h (v) := LocalModelProperties.isCc_extendByZeroFromUnits (h v)
  refine ⟨r.smooth.mul ?_, ?_⟩
  · rw [← Finset.prod_fn]
    exact Finset.prod_induction _ IsLocallyConstant (fun _ _ a b => a.mul b) (.const _) fun v _ =>
      (h v).smooth.comp_continuous (continuous_id.matrix_map (X.cont v))
  obtain ⟨C, c, m⟩ := r.compact
  let j (y : AdelicMatrix K N × ∀ v, Matrix (Fin N) (Fin N) (𝒦 v)) : AdelicMatrix K N := ind (tame p K) • y.1 + ∑ v, (y.2 v).map (sg (X.pl v) ∘ (X.iso v).symm)
  have cj : Continuous j := (continuous_fst.const_smul (ind (tame p K))).add <| continuous_finsetSum _ fun v _ => ((continuous_apply v).comp continuous_snd).matrix_map <|
    (continuous_adeleSingle₃ _).comp ((X.iso v).toEquiv.continuous_symm_iff.2 (X.homeo v).isOpenMap)
  refine .of_support_subset_isCompact ((c.prod (isCompact_univ_pi fun v => (h v).compact)).image cj) fun x n =>
    ⟨(_, fun v => x.map (X.π v)), ⟨m x (left_ne_zero_of_mul n),
      fun v _ => subset_closure (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul n) v (by simp))⟩, Matrix.ext fun a b => ev_ext fun w => ?_⟩
  simp only [j, Matrix.add_apply, Matrix.sum_apply, map_add, map_sum, map_apply, Function.comp_apply, X.π_eq, RingEquiv.symm_apply_apply]
  by_cases t : w ∈ tame p K
  · rw [Finset.sum_eq_zero fun v _ => ev_adeleSingle_of_ne (ne_of_mem_of_not_mem t (pl_not_mem_tame X v)) _]
    simp [adelicProj_apply, t]
  · obtain ⟨v, rfl⟩ := X.range_place.ge t
    rw [Fintype.sum_eq_single v fun u n => ev_adeleSingle_of_ne (X.pl.injective.ne n.symm) _]
    simp [t]; rfl

variable {𝔭 : Periods Q} (Z : Zeta F N 𝔭 X)

theorem ker_untwist (r : IsReg 𝔠 S φ) (tw : IsTwist p S (toChar χ))
    (e : ∀ x, Q.ι (φ' x) = ext0 (fun y : FiniteAdelicGeneralLinear₂ K N => toChar χ (1 / y.det)) (pr S x) * φ x) (t : Pole p (Idx F N) → Matrix δ δ ℂ_[p]) (τ) (a a' : FiniteAdelicGeneralLinear₂ K N) (b) :
    let z : FiniteAdelicGeneralLinear₂ K N := GeneralLinearGroup.scalar _ b
    Z.ker 𝔠 S (toChar χ) φ t τ (a * z⁻¹) a' = toChar χ (a'.det / (a * z⁻¹).det) • Z.ker 𝔠 S 1 (Q.ι ∘ φ') t τ a (a' * z) := by
  intro z
  have r' : IsReg 𝔠 S (Q.ι ∘ φ') := (funext e : Q.ι ∘ φ' = _) ▸ r.twist tw.ray 1
  have sm := Z.coef_sum (I := Unit) (fun _ => r') (f := 1) (.of_forall fun _ _ => rfl) fun _ => toChar χ (a'.det / (a * z⁻¹).det)
  simp only [Finset.univ_unique, Finset.sum_singleton] at sm
  have zv : z.val = b.val • 1 := (smul_one_eq_diagonal _).symm
  have mm : X.mulMat F (a * z⁻¹)⁻¹ a' = X.mulMat F a⁻¹ (a' * z) := by
    simp only [Frame.mulMat, Model.mulMat, _root_.mul_inv_rev, inv_inv, Units.val_mul, zv, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
      Matrix.map_smul' _ _ _ (map_mul (X.π _)), Matrix.smul_apply, smul_eq_mul, mul_assoc]
    exact congrArg _ (funext fun v => Matrix.ext fun i j => congrArg ((F v).repr · i.1) (by ring))
  have m2 (x) : (a * z⁻¹)⁻¹.val * x * a'.val = a⁻¹.val * x * (a' * z).val := by simp [zv]
  rw [Zeta.ker, Zeta.ker, ← tsum_const_smul'']
  refine tsum_congr fun α => ?_
  rw [smul_smul]
  refine congrArg (· • t α) (.trans ?_ congr($sm τ a (a' * z) α))
  unfold Zeta.coef
  rw [mm]
  refine congrArg _ (funext fun l => ?_)
  rw [m2]
  generalize a⁻¹.val * _ * _ = x
  simp only [Pi.smul_apply, Function.comp_apply, e, smul_eq_mul]
  by_cases u : IsUnit (pr S x)
  · obtain ⟨u, h⟩ := u
    simp only [← h, LocalModelProperties.extendByZeroFromUnits_val, map_div, Pi.one_apply, map_one]; ring
  · simp [LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _ u]

def shift (u : Rˣ) (z : FiniteAdelicGeneralLinear₂ K N) (κ : Ker K N R δ δ) : Ker K N R δ δ := fun τ a a' => u⁻¹.val • κ τ (a * z⁻¹) a'

theorem shift_spec {L : Level K N R δ} {r κ} (k0 : IsKer L L r κ) (c : cob κ = 0) (u : Rˣ) {z : FiniteAdelicGeneralLinear₂ K N} (cz : ∀ y, y * z = z * y) :
    IsKer L L r (shift u z κ) ∧ cob (shift u z κ) = 0 ∧
      ∀ f η η' (c : R), cap f (shift u z κ) η - c • η' ∈ bd L → cap f κ η - (u.val * c) • tr z η' ∈ bd L := by
  refine ⟨⟨fun t n => ?_, fun t n => ?_, fun γ t a a' => ?_, fun u u' t a a' => ?_⟩, ?_, fun f η η' c h => ?_⟩
  · funext a a'; simp [shift, k0.deg t n]
  · funext a a'; simp [shift, k0.rel t n]
  · rw [shift, shift, mul_assoc, k0.left]
  · rw [shift, shift, (Commute.inv_right (cz u)).right_comm, Matrix.mul_smul, k0.right, Matrix.smul_mul]
  · funext τ a a'
    have := congrFun₃ c τ (a * z⁻¹) a'
    rw [cob_apply, cob_apply] at this ⊢
    exact (cob_smul _).trans (smul_eq_zero_of_right _ this)
  · refine Set.mem_of_eq_of_mem ?_ ((bd L).smul_mem u.val (tr_mem cz h))
    funext t a
    obtain ⟨_, m, _, _, _, -, e⟩ := exists_cap_eq f t
    simp only [Pi.smul_apply, Pi.sub_apply, tr_apply, e, shift, vecMul_smul, smul_comm (m _), ← Finset.smul_sum, mul_inv_cancel_right, smul_sub,
      smul_smul, u.mul_inv, one_smul]

theorem co_sub {L : Level K N R δ} {a b} (h : L.IsCo a) (h' : L.IsCo b) (c : R) : L.IsCo (a - c • b) := (co L).sub_mem h ((co L).smul_mem c h')

theorem mem_bd {L : Level K N R δ} {a} : a ∈ bd L ↔ Exact L.IsCo a := .rfl

theorem exact_sub_smul_of_forall_functional {V : GL (Fin N) K →* Matrix δ δ ℂ} {a b : AdelicCochain K N ℂ δ} {c : ℂ}
    (h : ∀ ξ : AdelicCochain K N ℂ δ →ₗ[ℂ] ℂ, (∀ θ, IsComplexCochain V U θ → ξ (cob θ) = 0) → ξ a = c * ξ b) : Exact (IsComplexCochain V U) (a - c • b) :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ((cx V U).map coboundaryLinearMap) _).1 fun ξ hξ => by
    rw [ξ.map_sub, ξ.map_smul, h ξ fun θ m => (Submodule.mem_dualAnnihilator _).1 hξ _ ⟨θ, m, rfl⟩]; exact sub_self _

def IsSeries (s : Bool) (ε : ℤˣ) : Prop := ∀ {𝒱 : Weight N} {χ χ₀ f f'}, X.IsSmoothHeckeCharacter χ χ₀ → X.IsCrit s 𝒱 χ f f' →
  ∀ {U} {hU : IsNeat U}, (∀ u ∈ U, χ₀ (GeneralLinearGroup.det u) = 1) → ∀ {𝔠 S φ φ' Φ Φ'},
  X.IsTest (X.level 𝒱 hU 1) (X.level 𝒱 hU 1) 𝔠 S (toChar χ) φ (X.t F s 𝒱 χ Φ) → IsReg 𝔠 S φ' →
  (∀ x, Q.ι (φ' x) = ext0 (fun y : FiniteAdelicGeneralLinear₂ K N => toChar χ (1 / y.det)) (pr S x) * φ x) →
  (∀ u ∈ U, ∀ x, schwartz X φ' Φ' (x * u.val) = schwartz X φ' Φ' x ∧ schwartz X φ' Φ' (u.val * x) = schwartz X φ' Φ' x) →
  (∀ v, IsCc (Φ' v)) → (∀ v g, Q.ι (Φ' v g) = Φ v g / sm (χ.comp (X.inc v)) g.det) →
  ∀ {θ θ'}, IsClass (IsComplexCochain (complexTwistedRep X.emb 𝒱 (ws X χ)) U) (eulerAt K f') θ → (X.level 𝒱 hU 1).IsCo (ofComplexCochain X 𝒱 χ₀ θ') →
  ∀ {x : ℂ}, HasZeta (complexTwistedRep X.emb 𝒱 (ws X χ)) U (fun a => schwartz X φ' Φ' a.val) θ (x • θ') →
    Z.op 𝔠 S (toChar χ) φ (X.t F s 𝒱 χ Φ) U (ofComplexCochain X 𝒱 χ₀ θ) -
      (toChar χ (up K (𝔭.b s)) ^ N * (Q.ι ((ε : ℤ) * gam K 𝒱 (ws X χ) s * x) * kernelPeriod Q K 𝒱 (ws X χ) s (𝔭.Ω s))) •
        tr (GeneralLinearGroup.scalar _ (up K (𝔭.b s))) (ofComplexCochain X 𝒱 χ₀ θ') ∈ bd (X.level 𝒱 hU 1)

theorem exists_isSeries (s : Bool) : ∃ ε, IsSeries Z s ε := by
  obtain ⟨ε₁, cmp⟩ := Z.ker_eq_theta s
  obtain ⟨ε₂, eig⟩ := Z.hasEigen _ X.emb (type 𝒦 s) fun σ => by
    rw [← cj, mem_type, mem_type, side_conjEmbedding]; cases s <;> simp
  refine ⟨ε₁ * ε₂, ?_⟩
  intro 𝒱 χ χ₀ f f' h crit U hU h1 𝔠 S φ φ' Φ Φ' test reg eφ inv cc eΦ θ θ' cl hθ' x zeta
  have un (τ a a') := ker_untwist Z test.reg test.twist eφ (X.t F s 𝒱 χ Φ) τ a a' (up K (𝔭.b s))
  have cz := scalar_comm (N := N) (up K (𝔭.b s))
  rw [← map_pow, show up K (𝔭.b s) ^ N = (GeneralLinearGroup.scalar (Fin N) (up K (𝔭.b s))).det by simp]
  obtain ⟨hκ, closed, back⟩ := shift_spec (Z.isKer test) (Z.cob_ker test.reg test.twist.ray test.null)
    (χ (GeneralLinearGroup.scalar (Fin N) (up K (𝔭.b s))).det) cz
  generalize eκ : shift _ _ (Z.ker 𝔠 S (toChar χ) φ (X.t F s 𝒱 χ Φ)) = κ at hκ closed back
  let per := kernelPeriod Q K 𝒱 (ws X χ) s (𝔭.Ω s)
  let c := ((ε₁ * ε₂ : ℤˣ) : ℤ) * gam K 𝒱 (ws X χ) s * x
  refine back (Z.fund U) (ofComplexCochain X 𝒱 χ₀ θ) (ofComplexCochain X 𝒱 χ₀ θ') (Q.ι c * per) ?_
  rw [mem_bd, X.exact_iff h hU (fun u m => ⟨m, rfl, h1 u m⟩) (co_sub (hκ.isCo_cap _ _) hθ' _)]
  intro ℓ hℓ
  rw [show X.toComplexCochain 𝒱 χ ℓ (cap (Z.fund U) κ (ofComplexCochain X 𝒱 χ₀ θ) - (Q.ι c * per) • ofComplexCochain X 𝒱 χ₀ θ') = cap (Z.fund U) (kx X 𝒱 χ₀ ℓ κ) θ - (c * ℓ per) • θ' by
    funext t a i
    simp only [toComplexCochain_eq_vecMul h, Pi.sub_apply, ← cap_complexKernel hℓ, sub_vecMul, Function.comp_apply, map_sub, Pi.smul_apply, smul_vecMul]
    rw [ofComplexCochain, vecMul_vecMul, ← map_mul, mul_inv_cancel, map_one, vecMul_one, Function.comp_apply, smul_eq_mul, mul_comm, hℓ, hℓ, mul_comm]; rfl]
  refine exact_sub_smul_of_forall_functional fun ξ hξ => ?_
  obtain ⟨β, hβ, β0, eq⟩ := cmp 𝒱 (ws X χ) (fun σ => crit.crit σ.1 σ.2) (fun v => algHom (integerWeights (χ.comp (X.inc v)))) (fun _ => algHom_apply _)
    Φ' cc 𝔠 S φ' reg U inv ℓ hℓ
  have et : (Op.tprod fun v => (F v).t s 𝒱 (algHom (integerWeights (χ.comp (X.inc v)))) (Q.ι ∘ Φ' v)) = X.t F s 𝒱 χ Φ := by
    unfold Frame.t Model.t Model.tM
    simp only [Function.comp_apply, eΦ, sm, (isAlg_algHom _).2, div_self', ContinuousMonoidHom.one_toFun, Units.val_one, div_one]
  have sc := isCc_schwartz (X := X) reg cc
  obtain ⟨G, r, d, sum, val⟩ := eig 𝒱 (ws X χ) (fun σ i => (crit.crit σ.1 σ.2 i).trans mem_type.symm) U hU
    (fun y => ((ε₁ : ℤ) * ℓ per) * schwartz X φ' Φ' y) (sc.smooth.comp _) sc.compact.mul_left (fun u m y => by simp only [inv u m y, and_self])
    (fun y e => by
      suffices φ' y = 0 by simp [schwartz, this]
      by_contra n
      obtain ⟨q, m, -⟩ := reg.supp
      simpa [det_proj, e, m] using ((isUnit_iff_isUnit_det _).1 (reg.unit y n)).map (AdelicRules.ev q))
    _ β (isAbsoluteCochain_kx hℓ h h1 hκ) hβ (coboundary_complexKernel_eq_zero closed) (fun t n => kx_eq_zero_of_eq_zero (hκ.rel t n))
    (fun t l => by
      funext a a'
      rw [Pi.add_apply, Pi.add_apply, theta_mul]
      refine .trans (congrArg (Matrix.map · ℓ) ?_) (eq t l a a')
      simp only [← eκ, shift, un, et, repTw_eq h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      refine congrArg₂ _ ?_ rfl
      simp; field_simp) β0 f' θ crit.wt' cl ξ hξ
  have : G 0 = ((ε₁ : ℤ) * ℓ per) * ξ (x • θ') :=
    zeta (((ε₁ : ℤ) * ℓ per) • ξ) (fun θ m => by simp [hξ θ m]) G r d fun s hs => (sum s hs).congr_fun fun d => by
      rw [LinearMap.smul_apply, smul_eq_mul]; ring
  rw [val, this, ξ.map_smul]
  simp only [smul_eq_mul, c, gam, Units.val_mul, Int.cast_mul]; ring

end ArtinSoluble.L.Op.ZetaEigenvalues
