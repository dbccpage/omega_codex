import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.IwahoriHecke
import Gln.GaussianModel.ArthurParameters.BaseChange.FiniteRankProjection

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity.Sign
open Filter Topology
open scoped InnerProductSpace
open Matrix Chevalley Cartan KatoIdentity
variable {ι n O K H : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [CommRing O] [Field K] [Algebra O K]
  [TopologicalSpace K] [IsTopologicalRing K] (L : Setting G O K)
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : G.points K →* H ≃ₗᵢ[ℂ] H) {χ : ι → ℂˣ} {φ : ℕ → H} {t : Poly ι}

local notation "Γ" => Extension.Γ (Setting.ext' L)
local notation "inc" => Extension.inc (Setting.ext' L)
local notation "τ" => Extension.t (Setting.ext' L)
local notation "I'" => Subgroup.map inc (Setting.I L)

theorem exists_oper : ∃ ρ : Hecke L →ₙₐ[ℂ] H →L[ℂ] H, (∀ x, ρ (elementT L x) = coset π L.I x) ∧
    ∀ A f (g : Γ) η, ∀ ξ ∈ fixed π L.I, (∀ y, f ↑(g * inc y) = ⟪η, π y ξ⟫_ℂ) → val L A f g = ⟪η, ρ A ξ⟫_ℂ := by
  let P (A) (B : H →L[ℂ] H) := (∀ ξ, B ξ ∈ fixed π L.I) ∧ (∀ ξ, B (proj π L.I ξ) = B ξ) ∧
    ∀ (f : Γ ⧸ I' → ℂ) (g : Γ) η, ∀ ξ ∈ fixed π L.I, (∀ y, f ↑(g * inc y) = ⟪η, π y ξ⟫_ℂ) → val L A f g = ⟪η, B ξ⟫_ℂ
  have base (x) : P (elementT L x) (coset π L.I x) := ⟨fun _ => proj_mem π _ _, by simp [coset_apply], fun f g η ξ m e => by
    rw [val_heckeT, L.heckeOperator_inc_eq_mean (N := L.I) le_rfl e fun y k h => by simp [m k h], coset_apply, proj_eq_self.2 m, proj_eq_avg m, avg_apply]
    exact (map_mean (innerₛₗ ℂ η)).symm⟩
  have add {A B A' B'} (p : P A B) (q : P A' B') : P (A + A') (B + B') := ⟨fun ξ => add_mem (p.1 ξ) (q.1 ξ), by simp [p.2.1, q.2.1],
    fun f g η ξ m e => by simp [p.2.2 f g η ξ m e, q.2.2 f g η ξ m e, inner_add_right]⟩
  have smul {A B} (c : ℂ) (p : P A B) : P (c • A) (c • B) := ⟨fun ξ => Submodule.smul_mem _ c (p.1 ξ), by simp [p.2.1], fun f g η ξ m e => by simp [p.2.2 f g η ξ m e, inner_smul_right]⟩
  choose ρ h using fun A => show ∃ B, P A B from hecke_induction A (⟨_, base ·⟩) (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, add p q⟩) fun c _ ⟨_, p⟩ => ⟨_, smul c p⟩
  have unique {A B} (p : P A B) : ρ A = B := ContinuousLinearMap.ext fun ξ => ext_inner_left ℂ fun η => by
    have e (y) := (congrArg (L.lift _ <| QuotientGroup.mk ·) (one_mul _)).trans (L.lift_inc (F := (⟪η, π · (proj π L.I ξ)⟫_ℂ)) (fun y k m => by simp [proj_mem π _ ξ k m]) y)
    rw [← p.2.1, ← (h A).2.1, ← p.2.2 _ 1 η _ (proj_mem π L.I ξ) e, (h A).2.2 _ 1 η _ (proj_mem π L.I ξ) e]
  refine ⟨{ toFun := ρ, map_smul' c A := unique (smul c (h A)), map_zero' := unique (by simpa only [zero_smul] using smul 0 (h 0)), map_add' A B := unique (add (h A) (h B))
            map_mul' A B := unique ⟨fun _ => (h A).1 _, by simp [(h B).2.1], fun f g η ξ m e => (h A).2.2 (val L B f) g η _ ((h B).1 ξ) fun y => ?_⟩ },
    (unique <| base ·), (h · |>.2.2)⟩
  rw [(h B).2.2 f _ (π y⁻¹ η) ξ m fun z => by rw [mul_assoc, ← map_mul, e, inner_rep]; simp, inner_rep, inv_inv]; rfl

@[irreducible] def oper := (exists_oper L π).choose

@[simp] theorem oper_heckeT (x) : oper L π (elementT L x) = coset π L.I x := by unfold oper; exact (exists_oper L π).choose_spec.1 x

theorem val_apply (A) {f : Γ ⧸ I' → ℂ} {g : Γ} {η ξ} (m : ξ ∈ fixed π L.I) (e : ∀ y, f ↑(g * inc y) = ⟪η, π y ξ⟫_ℂ) : val L A f g = ⟪η, oper L π A ξ⟫_ℂ := by
  unfold oper; exact (exists_oper L π).choose_spec.2 A f g η ξ m e

theorem oper_one : oper L π 1 = proj π L.I := by rw [← heckeT_one, oper_heckeT]; ext; simp [coset_apply]

theorem oper_oper (A B ξ) : oper L π A (oper L π B ξ) = oper L π (A * B) ξ := by rw [map_mul]; rfl

theorem oper_mem (A ξ) : oper L π A ξ ∈ fixed π L.I := proj_eq_self.1 (by rw [← oper_one, oper_oper, one_mul])

theorem oper_proj (A ξ) : oper L π A (proj π L.I ξ) = oper L π A ξ := by rw [← oper_one, oper_oper, mul_one]

theorem star_heckeT (x) : star (oper L π (elementT L x)) = oper L π (elementT L x⁻¹) := ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (by simp [inner_coset])).symm

theorem exists_star (A) : ∃ B, star (oper L π A) = oper L π B :=
  hecke_induction A (⟨_, star_heckeT L π ·⟩) (fun _ _ ⟨A, p⟩ ⟨B, q⟩ => ⟨A + B, by simp [p, q]⟩) fun c _ ⟨A, p⟩ => ⟨star c • A, by simp [p]⟩

theorem star_st : star (oper L π (st L)) = oper L π (st L) := by
  have e (i) : star (oper L π (ess L i)) = oper L π (ess L i) := by
    rw [ess_eq, star_heckeT]; exact congrArg _ (val_injective L ((congrArg _ (map_inv ..)).trans (L.T_refl_inv i)))
  have := map_st L (LinearMap.mulRight ℂ (star (oper L π (st L))) ∘ₗ (oper L π : Hecke L →ₗ[ℂ] _)) fun A i => by
    change oper L π _ * _ = _ • (oper L π _ * _)
    rw [map_mul, mul_assoc, ← e, ← star_mul, ← map_mul, st_ess, map_smul, star_smul, mul_smul_comm]; simp
  replace this : oper L π (st L) * star (oper L π (st L)) = star (oper L π (st L)) := this.trans (by
    change oper L π 1 * _ = _
    rw [← heckeT_one, ← inv_one, ← star_heckeT, ← star_mul, ← map_mul, heckeT_one, mul_one])
  exact this.symm.trans (by simpa using congrArg star this)

theorem st_eq_self {ξ} : oper L π (st L) ξ = ξ ↔ ξ ∈ fixed π L.I ∧ ∀ i, oper L π (ess L i) ξ = -(L.q : ℂ)⁻¹ • ξ :=
  ⟨fun e => e ▸ ⟨oper_mem L π _ ξ, fun i => by rw [oper_oper, ess_st, map_smul]; rfl⟩, fun ⟨m, h⟩ =>
    (map_st L ((ContinuousLinearMap.apply ℂ H ξ).1 ∘ₗ (oper L π : Hecke L →ₗ[ℂ] _)) (by simp [h])).trans (by simpa [oper_one, proj_eq_self])⟩

theorem commute_oper {B} (h : ∀ x, Commute B (coset π L.I x)) (A) : Commute B (oper L π A) :=
  hecke_induction A (by simpa only [oper_heckeT]) (fun _ _ p q => by simpa only [map_add] using p.add_right q) fun c _ p => by simpa only [map_smul] using p.smul_right c

theorem norm_oper_le {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {ρ : G.points K →* V ≃ₗᵢ[ℂ] V} (U : V →ₗᵢ[ℂ] H)
    (e : ∀ x ξ, U (ρ x ξ) = π x (U ξ)) (A) : ‖oper L ρ A‖ ≤ ‖oper L π A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ => le_of_eq_of_le ?_ ((oper L π A).le_opNorm_of_le ((U.norm_map _).trans_le (norm_proj_le ρ L.I ξ)))
  rw [← oper_proj, ← U.norm_map]
  refine congrArg _ (hecke_induction A (fun x => ?_) (by simp +contextual) (by simp +contextual))
  have m : U (proj ρ L.I ξ) ∈ fixed π L.I := fun k m => by rw [← e, proj_mem ρ _ ξ k m]
  rw [oper_heckeT, oper_heckeT, coset_apply, coset_apply, proj_proj, proj_eq_self.2 m, proj_eq_avg m, proj_eq_avg (proj_mem ρ L.I ξ)]
  exact map_avg (ρ := rep ρ) (σ := rep π) U.toLinearMap (e · _) x

def size (p : Poly ι) : ℝ := ‖oper L π (theta L p * st L)‖

variable (χ) in
def InSpec : Prop := ∀ t, Symm C t → ‖eval χ t‖ ≤ size L π t

theorem theta_st_mul (s : Symm C t) (p) : theta L p * st L * (theta L t * st L) = theta L (p * t) * st L := by rw [(commute_st L s).symm.mul_mul_mul_comm, st_st, map_mul]

theorem inSpec_of_powers (h : ∀ t, Symm C t → ∃ c ≥ 0, ∀ k : ℕ, ‖eval χ (t ^ (k + 1))‖ ≤ c * (k + 1) * size L π (t ^ (k + 1))) : InSpec L π χ := fun t s => not_lt.1 fun lt => by
  have pow (k : ℕ) : size L π (t ^ (k + 1)) ≤ size L π t ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, size, ← theta_st_mul L s, map_mul]; exact norm_mul_le_of_le ih le_rfl
  obtain ⟨c, _, le⟩ := h t s
  have pos := (norm_nonneg _).trans_lt lt
  obtain ⟨k, small⟩ := ((((tendsto_self_mul_const_pow_of_lt_one (div_nonneg (norm_nonneg _) pos.le) ((div_lt_one pos).2 lt)).comp (tendsto_add_atTop_nat 1)).const_mul c).eventually_lt_const
    (u := 1) (by simp)).exists
  rw [Function.comp, div_pow, ← mul_assoc, ← mul_div_assoc, div_lt_one (by positivity)] at small
  exact small.not_ge (by grw [← norm_pow, ← map_pow, le, pow, Nat.cast_succ, size])

omit [CompleteSpace H] in
theorem acts_cancel {A B : H →L[ℂ] H} {a b} (h : Acts φ (A * B) (a * b)) (p : Acts φ B b) (ne : b ≠ 0) : Acts φ A a := by
  simpa [Acts, smul_sub, mul_comm a, mul_smul, ne] using (Tendsto.sub h ((A.continuous.tendsto 0).comp p)).const_smul b⁻¹

variable (C) in
theorem exists_contracts (μ) : ∃ ν, Contracts C ν ∧ Contracts C (μ + ν) := (exists_above C (1 ⊔ (1 - C.A *ᵥ μ))).imp fun ν le => by
  rwa [sup_le_iff, sub_le_iff_le_add', ← mulVec_add] at le

theorem acts_theta (h : ∀ μ, Contracts C μ → Acts φ (oper L π (theta L (X μ))) (char μ χ)) (p) : Acts φ (oper L π (theta L p)) (eval χ p) := by
  refine poly_induction p (fun μ => ?_) (fun _ _ p q => by simpa using p.add q) fun c _ p => by simpa using p.smul c
  obtain ⟨ν, p, q⟩ := exists_contracts C μ
  exact acts_cancel (by simpa [X_add, char_add] using h _ q) (h _ p) (Units.ne_zero _)

theorem θ_mem (p) : L.θ ℂ p ∈ Submodule.span ℂ (Set.range (L.T ℂ)) := by
  refine poly_induction p (fun a => ?_) (fun _ _ p q => by simpa using add_mem p q) fun c _ p => by simpa using Submodule.smul_mem _ c p
  obtain ⟨μ, le⟩ := exists_above C (-a)
  rw [← add_neg_cancel_right a (C.A *ᵥ μ), X_add, map_mul, L.θ_X (neg_le_iff_add_nonneg'.1 le), ← mulVec_neg, ← L.θ₀_eq, ← val_theta, smul_mul_assoc]
  exact Submodule.smul_mem _ _ (hecke_induction (theta L _) (fun x => heckeOperator_mul_mem le_rfl le_rfl _ fun _ _ => Submodule.subset_span ⟨_, rfl⟩)
    (fun _ _ p q => by simpa [mul_add] using add_mem p q) fun c _ p => by simpa using Submodule.smul_mem _ c p)

variable (conj : ∀ a A, ‖oper L (π.comp (outer G L.D.τ a)) A‖ ≤ ‖oper L π A‖)
include conj

theorem norm_sandwich (A a b η) {ξ} (m : ξ ∈ fixed π L.I) :
    ‖L.T ℂ a (val L A (L.T ℂ b (⟪η, L.lift (π · ξ) ·⟫_ℂ))) (1 : Γ)‖ ≤ ‖η‖ * (‖oper L π A‖ * ‖ξ‖) := by
  classical
  have le {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : Γ ⧸ I' → V} {c} (h : ∀ p, ‖f p‖ ≤ c) (x p) : ‖L.T V x f p‖ ≤ c := by
    rw [← QuotientGroup.out_eq' p, heckeOperator_apply₂ le_rfl, mean_apply, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 card_orb_ne)]
    exact (norm_sum_le_of_le _ fun _ _ => h _).trans (by simp)
  have bound := le (f := L.lift (π · ξ)) (c := ‖ξ‖) (fun p => by rw [Setting.lift, Function.extend_def]; split_ifs <;> simp) b
  have equi (x) := heckeOperator_smul_equivariant (L := I') (x := b) le_rfl _ ((L.lift_spec (ρ := rep π) m).2 x)
  rw [show L.T ℂ b _ = (⟪η, L.T H b (L.lift (π · ξ)) ·⟫_ℂ) from funext fun _ => (map_mean (innerₛₗ ℂ η)).symm]
  simp only [rep_apply] at equi
  simp only [Setting.T] at bound ⊢
  generalize hop H I' I' b _ = F at bound equi
  refine le (QuotientGroup.forall_mk.2 fun g => ?_) _ _
  obtain ⟨y, a, rfl⟩ := L.ext'.cover g
  have e (x) : F ↑(τ a * inc x) = π.comp (outer G L.D.τ a) x (F (τ a)) := by rw [L.ext'.conj]; exact equi _ (τ a)
  rw [val_apply L (π.comp (outer G L.D.τ a)) A (η := π y⁻¹ η) (fun k m => (e k).symm.trans (congrArg F (QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_map_of_mem _ m))))
    fun x => by rw [inner_rep, inv_inv, ← e, ← equi, mul_assoc]; rfl]
  grw [norm_inner_le_norm, ContinuousLinearMap.le_opNorm, conj, bound, (π _).norm_map]

theorem inSpec_of_acts (one : ∀ k, ‖φ k‖ = 1) (h : ∀ p, Acts φ (oper L π (theta L p)) (eval χ p)) (dom : Dominant χ⁻¹) : InSpec L π χ := by
  obtain ⟨p, ne, num⟩ : ∃ p, eval χ p ≠ 0 ∧ push C.A.mulVecLin p = X (-1) * numer C.dual L.q := by
    rw [numer, mul_left_comm, ← mul_assoc, X_neg, one_mul]
    refine Finset.prod_induction _ (fun r => ∃ p, eval χ p ≠ 0 ∧ push C.A.mulVecLin p = r) (fun _ _ ⟨p, a⟩ ⟨q, b⟩ => ⟨p * q, by simp [a, b]⟩) ⟨1, by simp⟩ fun α m => ?_
    obtain ⟨μ, p, e⟩ := (Finset.mem_filter.1 m).2.mem_cone
    refine ⟨1 - (L.q : ℂ) • X (-μ), ?_, by simp [e, Cartan.dual, vecMul_transpose, mulVec_neg]⟩
    have : 1 ≤ ‖(char (-μ) χ).1‖ := by simpa [char] using Finset.one_le_prod₀ (s := .univ) fun i _ => one_le_zpow₀ (dom i) (p i)
    rw [map_sub, map_one, map_smul, eval_X, sub_ne_zero]
    exact fun e => L.norm_lt.not_ge (inv_eq_of_mul_eq_one_right e.symm ▸ this)
  let Φ (A B : Module.End ℂ (Γ ⧸ I' → ℂ)) (x : Poly ι × H × fixed π L.I) := A (val L (theta L x.1 * st L) (B (⟪x.2.1, L.lift (π · x.2.2) ·⟫_ℂ))) (1 : Γ)
  have big (a b) : Φ (L.θ ℂ a) (L.θ ℂ b) =O[⊤] fun x => ‖x.2.1‖ * (size L π x.1 * ‖x.2.2‖) := by
    refine Submodule.span_induction₂ (p := fun A B _ _ => Φ A B =O[⊤] _) ?_ (by simp [Φ, Asymptotics.isBigO_zero]) (by simp [Φ, Asymptotics.isBigO_zero])
      (fun _ _ _ _ _ _ p q => p.add q) (fun _ _ _ _ _ _ p q => (p.add q).congr_left (by simp [Φ])) (fun c _ _ _ _ p => p.const_mul_left c)
      (fun c _ _ _ _ p => (p.const_mul_left c).congr_left (by simp [Φ])) (θ_mem L a) (θ_mem L b)
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact .of_norm_le fun x => norm_sandwich L π conj _ a b _ x.2.2.2
  obtain ⟨c, s, e⟩ := kato_identity_steinberg L
  obtain ⟨c, pos, le⟩ := (Asymptotics.IsBigO.fun_sum (s := s) fun x _ => big (X (-1) * c • x.1) x.2).exists_nonneg
  replace le (t η) (ξ : fixed π L.I) : ‖⟪η, oper L π (theta L (p * t)) ξ⟫_ℂ‖ ≤ c * size L π t * ‖ξ‖ * ‖η‖ := by
    refine le_of_eq_of_le (congrArg _ ?_) ((Asymptotics.isBigOWith_top.1 le (t, η, ξ)).trans_eq (by simp [size]; ring))
    rw [← val_apply L π _ (f := (⟪η, L.lift (π · ξ) ·⟫_ℂ)) (g := 1) ξ.2 fun y => by rw [one_mul, L.lift_inc fun y k m => by simp [ξ.2 k m]], val_theta, mul_comm, map_mul,
      show L.θ₀ ℂ p = _ from congrArg (L.θ ℂ) num, map_mul, e]
    simp only [Finset.mul_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc (L.θ ℂ _), ← map_mul, Setting.θ₀, AlgHom.comp_apply, ((Commute.all _ _).map (L.θ ℂ)).left_comm]; rfl
  refine inSpec_of_powers L π fun t _ => ⟨c / ‖eval χ p‖, by positivity, fun k => ?_⟩
  have s : 0 ≤ size L π (t ^ (k + 1)) := norm_nonneg _
  grw [← show (1 : ℝ) ≤ k + 1 by simp]
  rw [mul_one, div_mul_eq_mul_div, le_div_iff₀' (norm_pos_iff.2 ne), ← norm_mul, ← map_mul]
  refine le_of_tendsto' ((h _).inner one).norm fun j => ?_
  rw [← oper_proj]
  exact (le _ _ ⟨_, proj_mem π L.I (φ j)⟩).trans (by grw [← Submodule.norm_coe, norm_proj_le, one, mul_one, mul_one])

end ArthurParameters.Change.KatoIdentity.Sign
