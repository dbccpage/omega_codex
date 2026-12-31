import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Operator.KernelCochain
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Operator.RegularFunctions
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.ZetaOperatorConstruction
open Z.K (cob cob_map)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc AdelicRules
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {R R' I : Type} [CommRing R] [CommRing R']
  {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X) {𝔠 : Cut p} {S : Set (RamanujanSelberg.Pl K)} {φ : AdelicMatrix K N → R} {f : (FiniteAdeles₈ K)ˣ → R}

theorem finite_out {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Zero A] {U : Subgroup G} (o : IsOpen (U : Set G))
    {c : G → A} (h : HasCompactSupport c) : ∃ T : Finset (G ⧸ U), ∀ y ∉ T, c y.out = 0 :=
  have := QuotientGroup.discreteTopology o
  ⟨(h.image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete.toFinset, fun y n =>
    image_eq_zero_of_notMem_tsupport fun m => n ((Set.Finite.mem_toFinset _).2 ⟨_, m, y.out_eq⟩)⟩

theorem hasSum_cob {A J : Type} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] {c : List I → J → A} {d : List I → A}
    (h : ∀ t, HasSum (c t) (d t)) (s) : HasSum (fun j => cob (c · j) s) (cob d s) := by
  induction s generalizing c d with
  | nil => exact hasSum_zero
  | cons x s ih => exact (h s).sub (ih fun t => h _)

theorem equivFun_mem_iff_firstColumn_eq_zero (γ l) : Z.basis.equivFun l ∈ (Z.vx γ).U ↔ ∀ i, (l * γ.2.val) i ⟨0, Z.pos⟩ = 0 := by
  show (∃ x, x ∈ Z.U ∧ (Z.ρ γ).val *ᵥ x = _) ↔ _
  simp only [Z.basis.equivFun.surjective.exists, Z.mem_U, Z.ρ_eq, Z.basis.equivFun.injective.eq_iff]
  refine ⟨?_, fun h => ⟨γ.1⁻¹.val * (l * γ.2.val), fun i => ?_, by rw [Units.mul_inv_cancel_left, Units.mul_inv_cancel_right]⟩⟩
  · rintro ⟨x, h, rfl⟩ i
    rw [Units.inv_mul_cancel_right, mul_apply]; simp [h]
  · rw [mul_apply]; simp [h]

theorem good_rational_of_isReg (h : IsReg 𝔠 S φ) : Good 𝔠 (insert ⊥ (.range fun γ => (Z.vx γ).U)) fun l => φ (rat (Z.basis.equivFun.symm l)) := by
  have : NeZero N := ⟨Z.pos.ne'⟩
  refine ((good h Z.pos).comp Z.basis.equivFun.symm).mono le_rfl fun U m => ⟨U.comap Z.basis.equivFun.toLinearMap, fun l => ?_,
    Submodule.ext fun x => by simp only [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]⟩
  obtain rfl | ⟨γ, rfl⟩ := m
  · simp +contextual
  simp only [Submodule.mem_comap, LinearEquiv.coe_coe, equivFun_mem_iff_firstColumn_eq_zero]
  exact fun e => ⟨by simpa [γ.2.det_ne_zero] using det_eq_zero_of_column_eq_zero _ e, fun g i => by rw [mul_assoc, mul_apply]; simp only [e, mul_zero, Finset.sum_const_zero]⟩

variable (S φ f) in
def fn (a a' : FiniteAdelicGeneralLinear₂ K N) (l : Idx F N → k) : R := tw S φ f (a'.det / a.det) (a⁻¹.val * rat (Z.basis.equivFun.symm l) * a'.val)

theorem good_fn (h : IsReg 𝔠 S φ) (hf : IsRay S f) (τ : List _) (a a') : Good 𝔠 (subs FramedVertex.U (τ.map Z.vx)) (fn Z S φ f a a') :=
  (good_rational_of_isReg Z (translate (twist h hf _) a⁻¹ a')).mono le_rfl (Set.image_subset_iff.2 (List.forall_mem_map.2 fun γ _ => .inr ⟨γ, rfl⟩))

theorem unit (a a' : FiniteAdelicGeneralLinear₂ K N) : IsUnit (X.mulMat F a a' * Z.chart) := (X.isUnit_mulMat a a').mul Z.isUnit_chart

theorem fn_translate (h : IsReg 𝔠 S φ) (a a' g g' : FiniteAdelicGeneralLinear₂ K N) : fn Z S φ f (a * g) (a' * g') =
    fn Z S (fun x => φ (g⁻¹.val * x * g'.val)) (fun y => f (y * part Sᶜ (g'.det / g.det))) a a' := by
  ext l
  rw [fn, fn, tw_eq h.unit, tw_eq (translate h g⁻¹ g').unit]
  generalize rat (Z.basis.equivFun.symm l) = x
  rw [show (a * g)⁻¹.val * x * (a' * g').val = g⁻¹.val * (a⁻¹.val * x * a'.val) * g'.val by simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]]
  generalize a⁻¹.val * x * a'.val = x
  by_cases n : φ (g⁻¹.val * x * g'.val) = 0
  · rw [n, mul_zero, mul_zero]
  have : dS S (g⁻¹.val * x * g'.val) = part S g⁻¹.det * dS S x * part S g'.det := Units.ext <| by
    rw [val_det_eq_proj_det (h.unit _ n), Units.val_mul, Units.val_mul, val_det_eq_proj_det ((translate h g⁻¹ g').unit x n), det_mul, det_mul, map_mul, map_mul]; rfl
  rw [this, mul_rotate, mul_assoc, ← map_mul, map_inv, ← div_eq_mul_inv, map_mul, map_mul, mul_div_mul_comm, mul_div_mul_comm,
    eq_div_of_mul_eq'' (part_mul_compl S (g'.det / g.det))]

variable [Algebra (Witt p) R] [Algebra (Witt p) R']

theorem coef_def (τ a a' α) :
    Z.coef 𝔠 S f φ τ a a' α = ex 𝔈 𝔠 (X.mulMat F a⁻¹ a' * Z.chart) (Z.κ 𝔠) (τ.map Z.vx) (fn Z S φ f a a') α := rfl

theorem coef_comb [Fintype I] {φ : I → AdelicMatrix K N → R} {f : I → (FiniteAdeles₈ K)ˣ → R} (h : ∀ i, IsReg 𝔠 S (φ i)) (hf : ∀ i, IsRay S (f i))
    (j : R →ₐ[Witt p] R') (c : I → R') {φ' f'} {a a' : FiniteAdelicGeneralLinear₂ K N}
    (e : ∀ x (y : FiniteAdelicGeneralLinear₂ K N), y.val = pr S x → f' (a'.det / a.det / y.det) * φ' x = ∑ i, c i * j (f i (a'.det / a.det / y.det) * φ i x)) (τ α) :
    Z.coef 𝔠 S f' φ' τ a a' α = ∑ i, c i * j (Z.coef 𝔠 S (f i) (φ i) τ a a' α) := by
  have e (x) : tw S φ' f' (a'.det / a.det) x = ∑ i, c i * j (tw S (φ i) (f i) (a'.det / a.det) x) := by
    by_cases u : ∃ y : FiniteAdelicGeneralLinear₂ K N, y = pr S x
    · obtain ⟨y, hy⟩ := u
      simp only [tw, ext0, ← hy, Units.val_injective.extend_apply, e x y hy]
    · simp [tw, ext0, Function.extend_apply' _ _ _ u]
  simp only [coef_def]
  rw [← ex_comb (Z.isKernel 𝔠).toIsCochain (unit Z _ _) fun i => good_fn Z (h i) (hf i) τ a a']
  exact congrArg (ex _ _ _ _ _ · α) (funext fun l => e _)

theorem coef_mul (h : IsReg 𝔠 S φ) (hf : IsRay S f) (j : R →ₐ[Witt p] R') (c : R') {φ' f'} (e : ∀ x y, f' y * φ' x = c * j (f y * φ x)) (τ a a' α) :
    Z.coef 𝔠 S f' φ' τ a a' α = c * j (Z.coef 𝔠 S f φ τ a a' α) :=
  (coef_comb Z (fun _ : Unit => h) (fun _ => hf) j (fun _ => c) (by simp [e]) τ α).trans (Fintype.sum_unique _)

theorem coef_left {χ : (FiniteAdeles₈ K)ˣ →* R} (h : IsReg 𝔠 S φ) (hχ : IsTwist p S χ) (γ) (τ : List _) (a a' α) :
    Z.coef 𝔠 S χ φ (τ.map (γ * ·)) (iK K N (Prod.fst γ) * a) (iK K N (Prod.snd γ) * a') α = Z.coef 𝔠 S χ φ τ a a' α := by
  have e : (τ.map (γ * ·)).map Z.vx = (τ.map Z.vx).map (Z.ρ γ • ·) := by simp only [List.map_map, Function.comp_def, Zeta.vx, map_mul, mul_smul]
  rw [coef_def, coef_def, e, ex_smul (Z.isKernel 𝔠).toIsCochain (unit Z _ _) _ (e ▸ good_fn Z h hχ.ray _ _ _), mul_assoc, Z.chart_mul, ← mul_assoc,
    ← X.mulMat_mul, _root_.mul_inv_rev, inv_mul_cancel_right, inv_mul_cancel_left]
  refine congrArg (ex _ _ _ _ _ · α) (funext (Z.basis.equivFun.surjective.forall.2 fun l => ?_))
  have r (g : GL (Fin N) K) : rat g.val = (iK K N g).val := rfl
  have one (g) : χ (iK K N g).det = 1 := (congrArg χ (GeneralLinearGroup.map_det _ g)).trans (hχ.global _)
  have inv (g : GL (Fin N) K) := one g⁻¹
  simp only [map_inv] at inv
  simp only [fn, Z.ρ_eq, LinearEquiv.symm_apply_apply, tw_eq h.unit, div_eq_mul_inv, inv, mul_one, map_mul, one, one_mul, r, map_inv, _root_.mul_inv_rev, Units.val_mul,
    mul_assoc, Units.inv_mul_cancel_left]

theorem not_spans {τ : List (GL (Fin N) K × GL (Fin N) K)} (h : ¬ Spans (τ.map Prod.snd)) : sInf (subs FramedVertex.U (τ.map Z.vx)) ≠ ⊥ :=
  fun e => h fun x hx => by
    have : Z.basis.equivFun (.of fun _ => x) ∈ sInf (subs FramedVertex.U (τ.map Z.vx)) := Submodule.mem_sInf.2 <| Set.forall_mem_image.2 <|
      List.forall_mem_map.2 fun γ m => (equivFun_mem_iff_firstColumn_eq_zero Z γ _).2 fun _ => hx _ (List.mem_map_of_mem m) _ rfl
    exact congrFun (Z.basis.equivFun.map_eq_zero_iff.1 (e.le this)) ⟨0, Z.pos⟩

end ArtinSoluble.L.Op.ZetaOperatorConstruction
