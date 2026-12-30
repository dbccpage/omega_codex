import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TriangularFlatStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleBaseCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc Fam IsNaturalTensorDerivation)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime]
theorem isUnit_geom_sum_of_unipotent {R : Type} [Ring R] [Algebra ℂ_[p] R] {A : R} (h : IsNilpotent (A - 1)) {n : ℕ} (n0 : n ≠ 0) : IsUnit (∑ i ∈ Finset.range n, A ^ i) := by
  have : IsNilpotent (∑ i ∈ Finset.range n, (A ^ i - 1)) := Commute.isNilpotent_sum (fun i _ => geom_sum_mul A i ▸ (Commute.sum_left _ _ _ fun j _ => ((Commute.refl A).sub_right (.one_right A)).pow_left j).isNilpotent_mul_left h)
    fun i j _ _ => (((Commute.refl A).pow_pow i j).sub_right (.one_right _)).sub_left (.one_left _)
  simpa using this.isUnit_add_right_of_commute (u := (n : R)) (map_natCast (algebraMap ℂ_[p] R) n ▸ (Nat.cast_ne_zero.2 n0).isUnit.map _) (Nat.commute_cast _ n)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A L K J : Matrix ι ι ℂ_[p]}
theorem eventually_pow_prime_pow_sub_one_pow_eq_zero (t : Tendsto (fun i : ℕ => A ^ p ^ i) atTop (𝓝 1)) {k m : ℕ} (k0 : k ≠ 0) (h : (A ^ k - 1) ^ m = 0) : ∀ᶠ i in atTop, (A ^ p ^ i - 1) ^ m = 0 := by
  have c : ∀ (B : Matrix ι ι ℂ_[p]) n, (B ^ n - 1) ^ m = (∑ i ∈ Finset.range n, B ^ i) ^ m * (B - 1) ^ m := fun B n => by
    rw [← geom_sum_mul, (Commute.sum_left _ _ _ fun j _ => ((Commute.refl B).sub_right (.one_right B)).pow_left j).mul_pow]
  have d : Continuous fun B : Matrix ι ι ℂ_[p] => (∑ i ∈ Finset.range k, B ^ i).det := (continuous_finsetSum _ fun i _ => continuous_pow i).matrix_det
  refine (((d.tendsto 1).comp t).eventually_ne ((isUnit_iff_isUnit_det _).1 (isUnit_geom_sum_of_unipotent (p := p) (by simp) k0)).ne_zero).mono fun i o => (((isUnit_iff_isUnit_det _).2 (Ne.isUnit o)).pow m).mul_right_eq_zero.1 ?_
  rw [← c, pow_right_comm, c, h, mul_zero]
variable (t : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (A ^ p ^ i - 1)) atTop (𝓝 L))
include t
theorem tendsto_matrix_pow_prime_pow_one : Tendsto (fun i : ℕ => A ^ p ^ i) atTop (𝓝 1) := by
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(p : ℂ_[p])‖ < 1 by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)).smul t).add_const 1
  simpa [smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ_[p]) ≠ 0))] using this
theorem sub_one_mulVec_eq_zero_of_log_mulVec_eq_zero (m : ℕ) : ∀ x, (A - 1) ^ (m + 1) *ᵥ x = 0 → L *ᵥ x = 0 → (A - 1) *ᵥ x = 0 := by
  induction m with
  | zero => exact fun x h _ => by simpa using h
  | succ m ih =>
  intro x h o
  have c : L * (A - 1) = (A - 1) * L := tendsto_nhds_unique (t.mul_const _) ((t.const_mul _).congr fun i => by
    rw [mul_smul_comm, smul_mul_assoc, ((((Commute.refl A).pow_right _).sub_right (.one_right _)).sub_left (.one_left _)).eq])
  have z := ih ((A - 1) *ᵥ x) (by rwa [mulVec_mulVec, ← pow_succ]) (by rw [mulVec_mulVec, c, ← mulVec_mulVec, o, mulVec_zero])
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at z
  have e : ∀ n : ℕ, A ^ n *ᵥ x = x + (n : ℂ_[p]) • (A - 1) *ᵥ x := fun n => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ', ← mulVec_mulVec, i, mulVec_add, mulVec_smul, z, Nat.cast_succ, add_smul, one_smul, sub_mulVec A, one_mulVec]; abel
  refine .trans (tendsto_nhds_unique tendsto_const_nhds ((((continuous_id.matrix_mulVec continuous_const).tendsto L).comp t).congr fun i => ?_)) o
  simp [smul_mulVec, sub_mulVec (A ^ _), e, inv_smul_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ_[p]) ≠ 0))]
theorem pow_card_mul_sub_one_eq_zero {q e : ℂ_[p]} (t' : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (q ^ p ^ i - 1)) atTop (𝓝 e)) (a : Aᵀ * J * A = q • J) (k : Kᵀ * J * K = J) (nd : ∀ X : Matrix ι ι ℂ_[p], Xᵀ * J = 0 → X = 0)
    (h : ∀ β ≠ e, ∀ m y, (L - β • 1) ^ m *ᵥ y = 0 → K *ᵥ y = y) : L ^ Fintype.card ι * (K - 1) = 0 := by
  have a' : ∀ n : ℕ, (A ^ n)ᵀ * J * A ^ n = q ^ n • J := fun n => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ' A, transpose_mul, pow_succ' q, mul_smul, ← i, ← smul_mul_assoc, ← mul_smul_comm, ← a]; simp only [mul_assoc]
  have d : Lᵀ * J * 1 + J * L = e • J := tendsto_nhds_unique ((((((continuous_id.matrix_transpose).tendsto L).comp t).mul_const J).mul (tendsto_matrix_pow_prime_pow_one t)).add (t.const_mul J)) ((t'.smul_const J).congr fun i => by
    simp only [Function.comp, id, transpose_smul, transpose_sub, transpose_one, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, a', one_mul, mul_one, ← smul_add, smul_assoc, sub_smul, one_smul, sub_add_sub_cancel])
  have d' : ∀ n : ℕ, (L ^ n)ᵀ * J = J * (e • 1 - L) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ, transpose_mul, mul_assoc, i, ← mul_assoc, pow_succ', ← mul_assoc, mul_sub J, mul_smul_comm, mul_one, ← d, mul_one, add_sub_cancel_right]
  have g : ∀ (β : ℂ_[p]) (m : ℕ) y, ((toLin' L - β • 1 : End ℂ_[p] (ι → ℂ_[p])) ^ m) y = (L - β • 1) ^ m *ᵥ y := fun β m y => by
    rw [← toLinAlgEquiv'_apply, map_pow, map_sub, map_smul, map_one]; rfl
  have f : K * (e • 1 - L) ^ Fintype.card ι = (e • 1 - L) ^ Fintype.card ι := toLin'.injective (LinearMap.ext fun y => by
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec]
    refine Submodule.iSup_induction _ (motive := fun y => K *ᵥ (e • 1 - L) ^ Fintype.card ι *ᵥ y = (e • 1 - L) ^ Fintype.card ι *ᵥ y) ((End.iSup_maxGenEigenspace_eq_top (toLin' L)).ge (Submodule.mem_top (x := y))) (fun β y o => ?_) (by simp)
      fun _ _ u v => by simp only [mulVec_add, u, v]
    rw [End.maxGenEigenspace_eq_genEigenspace_finrank, End.mem_genEigenspace_nat, LinearMap.mem_ker, g, finrank_fintype_fun_eq_card] at o
    by_cases b : β = e
    · rw [← neg_sub, neg_pow, ← mulVec_mulVec, ← b, o, mulVec_zero, mulVec_zero]
    refine h β b (Fintype.card ι) _ ?_
    rw [mulVec_mulVec, (Commute.pow_pow (a := L - β • 1) (b := e • 1 - L) (by simp [Commute, SemiconjBy, mul_sub, sub_mul, smul_smul, mul_comm, smul_sub]; abel) _ _).eq, ← mulVec_mulVec, o, mulVec_zero])
  refine nd _ ?_
  rw [transpose_mul, mul_assoc, d', transpose_sub, transpose_one, sub_mul, one_mul]
  conv_lhs => rw [← f, ← mul_assoc, ← mul_assoc, ← mul_assoc, k, mul_assoc J, f, sub_self]
end
theorem isNilpotent_family_of_isNilpotent {Γ G : Type} [Monoid Γ] [TopologicalSpace Γ] {χ w} {Θ : Fam p Γ} (nt : IsNaturalTensorDerivation χ w Θ) {n m : ℕ} {ρ : Γ →* Matrix (Fin n) (Fin n) ℚ_[p]} {σ : Γ →* Matrix (Fin m) (Fin m) ℚ_[p]} (c : Continuous ρ) (d : Continuous σ)
    (A : G → Matrix (Fin m) (Fin n) ℚ_[p]) (h : ∀ᶠ e in 𝓝 1, (∀ g, A g * ρ e = σ e * A g) ∧ ∀ v, (∀ g, A g *ᵥ v = 0) → ρ e *ᵥ v = v) (a : IsNilpotent (Θ _ σ)) (b : IsNilpotent (Θ (Fin n) 1)) : IsNilpotent (Θ _ ρ) := by
  obtain ⟨N, a⟩ := a
  obtain ⟨M, b⟩ := b
  let W : Submodule ℚ_[p] (Fin n → ℚ_[p]) := ⨅ g, LinearMap.ker (toLin' (A g))
  have w : ∀ v, v ∈ W ↔ ∀ g, A g *ᵥ v = 0 := fun v => by simp [W]
  obtain ⟨π, hπ⟩ := LinearMap.exists_extend (LinearMap.id : W →ₗ[ℚ_[p]] W)
  obtain ⟨P, hP⟩ := toLin'.surjective (W.subtype ∘ₗ π)
  replace hP : ∀ v, P *ᵥ v = π v := fun v => LinearMap.congr_fun hP v
  have tau : ∀ {k} (B : Matrix (Fin k) (Fin n) ℚ_[p]) (τ : Dual ℚ_[p] ℂ_[p]) z, τ ∘ (bc B *ᵥ z) = B *ᵥ τ ∘ z := fun B τ z => funext fun i => by simp [mulVec, dotProduct, dual_apply_algebraMap_mul]
  have pw : ∀ {k l} {X : Matrix (Fin k) (Fin l) ℂ_[p]} {S : Matrix (Fin l) (Fin l) ℂ_[p]} {T : Matrix (Fin k) (Fin k) ℂ_[p]}, X * S = T * X → ∀ i : ℕ, X * S ^ i = T ^ i * X := fun {_ _ X S T} e i => by
    induction i with
    | zero => simp
    | succ i h => rw [pow_succ, ← Matrix.mul_assoc, h, Matrix.mul_assoc, e, pow_succ, Matrix.mul_assoc]
  have e1 := pw ((nt.2 (Fin n) _ 1 ρ continuous_const c).1 P (h.mono fun e o => toLin'.injective (LinearMap.ext fun v => by
    rw [toLin'_apply, toLin'_apply, MonoidHom.one_apply, mul_one, ← mulVec_mulVec, hP, o.2 _ ((w _).1 (π v).2)]))) M
  have e2 : bc P * Θ _ ρ ^ N = Θ _ ρ ^ N := toLin'.injective (LinearMap.ext fun z => funext fun i => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun τ => by
    have : τ ∘ (Θ _ ρ ^ N *ᵥ z) ∈ W := (w _).2 fun g => by
      rw [← tau, mulVec_mulVec, pw ((nt.2 _ _ ρ σ c d).1 _ (h.mono fun e o => o.1 g)), a]; ext; simp
    rw [map_sub, sub_eq_zero, toLin'_apply, toLin'_apply, ← mulVec_mulVec]
    exact congrFun ((tau P τ _).trans ((hP _).trans (congrArg Subtype.val (LinearMap.congr_fun hπ ⟨_, this⟩)))) i))
  exact ⟨M + N, by rw [pow_add, ← e2, ← mul_assoc, ← e1, b, mul_zero, zero_mul]⟩
variable {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (h2 : ∀ e, Z.H2 e)
include h2
theorem hm_kappa_ch₂ (e : Z.E) : HasMultiplier₂ (Z.κ e) (ch e) := ⟨(k_con Z).comp (.prodMk_right e), (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (h2 e)⟩
theorem tendsto_lm_zC_ch_and_eq_zero_of_isOfFinOrder {s : Z.E} (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ s)) : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (zC p (ch s) ^ p ^ i - 1)) atTop (𝓝 (lm p (zC p (ch s)))) ∧ (IsOfFinOrder (ch s) → lm p (zC p (ch s)) = 0) := by
  let χ : Z.E →* ℚ_[p] := (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom.comp ((Units.coeHom _).comp (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicCyclotomicChar.comp Z.pr))
  obtain ⟨A, -, -, t⟩ := k_lm (ρ := (scalar (Fin 1)).toMonoidHom.comp χ) ((continuous_pi fun _ => continuous_subtype_val.comp (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicCyclotomicChar_cont.comp Z.con.2.2)).matrix_diagonal) (fun e m => by
    have := multiplier_unique_of_form_scaling (hm_kappa_ch₂ h2 e) (v := 1) (by rw [show Z.κ e = 1 from m]; simp)
    exact (congrArg (fun z : ℤ_[p] => scalar (Fin 1) (algebraMap ℤ_[p] ℚ_[p] z)) this).trans (by simp)) sm
  have e : bc (((scalar (Fin 1)).toMonoidHom.comp χ) s) = scalar (Fin 1) (zC p (ch s)) := diagonal_map (map_zero _)
  rw [e] at t
  have t' : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (zC p (ch s) ^ p ^ i - 1)) atTop (𝓝 (bc A 0 0)) := (((continuous_id.matrix_elem 0 0).tendsto _).comp t).congr fun i => by simp [diagonal_pow]
  rw [show lm p (zC p (ch s)) = _ from t'.limUnder_eq]
  refine ⟨t', fun o => ?_⟩
  obtain ⟨k, k0, o⟩ := o.exists_pow_eq_one
  refine tendsto_nhds_unique t' (tendsto_const_nhds.congr' ((eventually_pow_prime_pow_sub_one_pow_eq_zero (tendsto_matrix_pow_prime_pow_one t) k0.ne' (m := 1) (by rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, o]; simp)).mono fun i u => ?_))
  have := congrFun (congrFun u 0) 0
  simp [diagonal_pow] at this
  simp [this]
omit h2
theorem exists_bs_of_isOpen {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) : ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (L : J → _) (x : J → _), IsDualBasisOfForms (p := p) U L x := let ⟨_, _, _, _, b⟩ := exists_surface_generators_dual_basis Y o; ⟨_, _, _, _, _, b⟩
theorem exists_pairing_of_forms {O : Subgroup Y.Q} (o : IsOpenCharacteristicSubgroup O) : ∃ ω : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ l, IsZeroExtendedHom O l → ((∀ m, IsZeroExtendedHom O m → ω l m = 0) → l = 0) ∧ ∀ k q m, HasMultiplier₂ k q → IsZeroExtendedHom O m → ω (l ∘ k) (m ∘ k) = zC p q * ω l m := by
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily C.intersection_numbers_exist Y
  obtain ⟨J, _, _, L, x, b⟩ := exists_bs_of_isOpen o.1
  obtain ⟨h1, h3, h4, -⟩ := h O o.1
  choose y y1 y2 using fun i => (h1 _).1 (b.1 i).1
  obtain ⟨ω, hω⟩ : ∃ ω : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ l m, ω l m = ∑ i, l (y i) * m (x i) := ⟨LinearMap.mk₂ ℂ_[p] (fun l m : Y.Q → ℂ_[p] => ∑ i, l (y i) * m (x i)) (by simp [add_mul, Finset.sum_add_distrib]) (by simp [Finset.mul_sum, mul_assoc]) (by simp [mul_add, Finset.sum_add_distrib]) (by simp [Finset.mul_sum, mul_left_comm]), fun _ _ => rfl⟩
  have ex : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l = ∑ i, l (x i) • zC p ∘ I O (y i) := fun l a => funext fun z => by rw [b.2 l a z]; simp [y2, mul_comm]
  have w1 : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → ∀ z ∈ O, ω l (zC p ∘ I O z) = l z := fun l a z m => by
    have : ∀ j, ω (zC p ∘ I O (y j)) (zC p ∘ I O z) = zC p (I O (y j) z) := fun j => by
      rw [h3 (y j) z, b.z (u_ho h o.1 m) (y j)]
      simp [hω, ← y2, h3 (y j)]
    conv_lhs => rw [ex l a]
    rw [b.2 l a z, LinearMap.map_sum₂]
    exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.map_smul₂, this, y2, smul_eq_mul, mul_comm]
  refine ⟨ω, fun l a => ⟨fun z => funext fun u => (em (u ∈ O)).elim (fun m => (w1 l a u m).symm.trans (z _ (isForm_padicComplex_comp (u_ho h o.1 m)))) (a.2.1 u), fun k q m c d => ?_⟩⟩
  have ke := Ke_of_Cr o c.1
  have : ∀ i, ω (l ∘ k) (pb k (zC p ∘ I O (y i))) = zC p q * ω l (zC p ∘ I O (y i)) := fun i => by
    rw [show pb k (zC p ∘ I O (y i)) = zC p q • zC p ∘ I O (k⁻¹ (y i)) from funext fun z => (congrArg (zC p) ((congrArg (I O · (k z)) (k.apply_symm_apply _).symm).trans (h4 k q c ke (k⁻¹ (y i)) z))).trans (map_mul _ _ _),
      map_smul, w1 _ (isForm_comp_of_isOpenInvariant a c.1 ke) _ ((ke.inv.2 _).2 (y1 i)), w1 l a _ (y1 i)]
    exact congrArg (zC p q * l ·) (k.apply_symm_apply _)
  rw [show m ∘ k = pb k m from rfl, ex m d]
  simp only [map_sum, map_smul, this, Finset.mul_sum, smul_eq_mul, mul_left_comm]
theorem apply_pow_mulVec_eq_iterate {ι X : Type} [Fintype ι] [DecidableEq ι] {F : (ι → ℂ_[p]) → X} {A : Matrix ι ι ℂ_[p]} {g : X → X} (h : ∀ x, F (A *ᵥ x) = g (F x)) (m : ℕ) (x) : F (A ^ m *ᵥ x) = g^[m] (F x) := by
  induction m generalizing x with
  | zero => simp
  | succ m i => rw [pow_succ, ← mulVec_mulVec, i, h]; rfl
theorem pb_pow_sub_one_pow_eq_zero_iff {n : ℕ} {φ : Fin n → Y.Q → ℚ_[p]} (li : LinearIndependent ℚ_[p] φ) {A : Matrix (Fin n) (Fin n) ℂ_[p]} {k : MulAut Y.Q} (h : ∀ x, lgF φ (A *ᵥ x) = lgF φ x ∘ k) (j m : ℕ) :
    (∀ x, ((pb (k ^ j) - 1) ^ m) (lgF φ x) = 0) ↔ (A ^ j - 1) ^ m = 0 := by
  have : ∀ x, ((pb (k ^ j) - 1) ^ m) (lgF φ x) = lgF φ ((A ^ j - 1) ^ m *ᵥ x) := fun x => (End.pow_apply ..).trans (apply_pow_mulVec_eq_iterate (fun x => by
    rw [sub_mulVec, one_mulVec, map_sub, apply_pow_mulVec_eq_iterate (g := pb k) h, ← End.pow_apply, pb_pow₂]; rfl) m x).symm
  exact ⟨fun o => toLin'.injective (LinearMap.ext fun x => (eq_zero_of_scalarCombination_eq_zero φ li ((this x).symm.trans (o x))).trans (by simp)), fun o x => by rw [this, o, zero_mulVec, map_zero]⟩
theorem vp_of_exists_lg_pow {e : Z.E} (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹)) (h : ∀ O, IsOpenCharacteristicSubgroup O → ∃ n ≠ 0, ∃ N, IsUnipotentLogarithm O (Z.κ e ^ n) N) : PrimePowerUnipotentOnLayers (Z.κ e) := fun O o => by
  obtain ⟨n, ρ, φ, r, li, w, d⟩ := k_ho (Z := Z) o
  obtain ⟨k, k0, _, m, u, -⟩ := h O o
  obtain ⟨_, -, -, t⟩ := k_lm r.1 r.2.1 sm
  obtain ⟨j, v⟩ := (eventually_pow_prime_pow_sub_one_pow_eq_zero (tendsto_matrix_pow_prime_pow_one t) k0 ((pb_pow_sub_one_pow_eq_zero_iff li (fun x => (d e x).1) k m).1 fun x => u _ ((w _).2 ⟨x, rfl⟩))).exists
  exact ⟨j, _, m, fun l a => ((w l).1 a).elim fun x b => b ▸ (pb_pow_sub_one_pow_eq_zero_iff li (fun x => (d e x).1) _ m).2 v x, rfl⟩
theorem isNilpotent_of_charpoly_roots_map {n : ℕ} {L T : Matrix (Fin n) (Fin n) ℂ_[p]} (φ : ℂ_[p] →+ ℂ_[p]) (h : L.charpoly.roots.map φ = T.charpoly.roots) (a : IsNilpotent L) : IsNilpotent T := by
  rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent a).eq_zero, Polynomial.roots_X_pow] at h
  have := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq T.charpoly_monic (by rw [← h]; simp)
  rw [← h] at this
  exact ⟨n, by simpa [← this, Multiset.map_nsmul, Multiset.prod_nsmul] using T.aeval_self_charpoly⟩
include h2 in
theorem iterate_lg_comp_sub_eq_zero {O : Subgroup Y.Q} (o : IsOpenCharacteristicSubgroup O) {S : Set (MulAut Y.Q)} {s : Z.E} (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ s)) (sm' : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ s⁻¹)) (mo : OnlyWeightsMoveOn S (Z.κ s) (lm p (zC p (ch s))) {1} O) (R : Set Z.E)
    (hR : ∀ e ∈ R, Z.κ e ∈ S ∧ Z.pr e = 1 ∧ HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹) ∧ ∃ N, IsUnipotentLogarithm O (Z.κ e) N) : ∃ N, ∀ e ∈ R, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → (lg (Z.κ s))^[N] (l ∘ Z.κ e - l) = 0 ∧
      (lm p (zC p (ch s)) ≠ 0 → ∀ e' ∈ R, (l ∘ Z.κ e - l) ∘ Z.κ e' = l ∘ Z.κ e - l) := by
  obtain ⟨n, ρ, φ, r, li, w, d⟩ := k_ho (Z := Z) o
  obtain ⟨ω, hω⟩ := exists_pairing_of_forms o
  have w' := fun x => (w _).2 ⟨x, rfl⟩
  obtain ⟨J, hJ⟩ := (toLinearMap₂' ℂ_[p]).surjective (ω.compl₁₂ (lgF φ) (lgF φ))
  replace hJ : ∀ x y, x ⬝ᵥ J *ᵥ y = ω (lgF φ x) (lgF φ y) := fun x y => (toLinearMap₂'_apply' ..).symm.trans (LinearMap.congr_fun₂ hJ x y)
  have tr : ∀ (X : Matrix (Fin n) (Fin n) ℂ_[p]) x y, x ⬝ᵥ (Xᵀ * J) *ᵥ y = ω (lgF φ (X *ᵥ x)) (lgF φ y) := fun X x y => by rw [← hJ, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have eq : ∀ e, (bc (ρ e⁻¹))ᵀ * J * bc (ρ e⁻¹) = zC p (ch e) • J := fun e => (toLinearMap₂' ℂ_[p] (S₁ := ℂ_[p]) (S₂ := ℂ_[p])).injective (LinearMap.ext₂ fun x y => by
    rw [toLinearMap₂'_apply', toLinearMap₂'_apply', ← mulVec_mulVec, tr, (d e _).1, (d e _).1, (hω _ (w' x)).2 _ _ _ (hm_kappa_ch₂ h2 e) (w' y), smul_mulVec, dotProduct_smul, hJ, smul_eq_mul])
  obtain ⟨L, -, a, t⟩ := k_lm r.1 r.2.1 sm'
  have dl : ∀ x, lgF φ (bc L *ᵥ x) = lg (Z.κ s) (lgF φ x) := fun x => a ▸ (d s x).2 sm'
  have fx : ∀ e ∈ R, ∀ β ≠ lm p (zC p (ch s)), ∀ (m : ℕ) y, (bc L - β • 1) ^ m *ᵥ y = 0 → bc (ρ e⁻¹) *ᵥ y = y := fun e u β b m y z => by
    obtain ⟨u1, -, u3, _, j, u4, -⟩ := hR e u
    obtain ⟨L', -, a', t'⟩ := k_lm r.1 r.2.1 u3
    have := sub_one_mulVec_eq_zero_of_log_mulVec_eq_zero t' j y (by rw [pow_succ', ← pow_one (bc _), (pb_pow_sub_one_pow_eq_zero_iff li (fun x => (d e x).1) 1 j).1 fun x => (pow_one (Z.κ e)).symm ▸ u4 _ (w' x), mul_zero, zero_mulVec])
      (eq_zero_of_scalarCombination_eq_zero φ li ((a' ▸ (d e y).2 u3).trans (by_contra fun c => by
        obtain ⟨_, rfl, c⟩ := mo _ u1 β _ (w' y) ⟨m, (apply_pow_mulVec_eq_iterate (A := bc L - β • 1) (fun x => by rw [sub_mulVec, smul_mulVec, one_mulVec, map_sub, map_smul, dl]) m y).symm.trans (by rw [z, map_zero])⟩ c
        exact b (by simpa using c))))
    rwa [sub_mulVec, one_mulVec, sub_eq_zero] at this
  refine ⟨n, fun e u l v => ?_⟩
  obtain ⟨x, rfl⟩ := (w l).1 v
  have z := pow_card_mul_sub_one_eq_zero t (tendsto_lm_zC_ch_and_eq_zero_of_isOfFinOrder h2 sm).1 (eq s) (by simpa [ch, (hR e u).2.1] using eq e) (fun X c => toLin'.injective (LinearMap.ext fun x => (eq_zero_of_scalarCombination_eq_zero φ li ((hω _ (w' _)).1 fun m v => by
    obtain ⟨y, rfl⟩ := (w m).1 v
    rw [toLin'_apply, ← tr, c, zero_mulVec, dotProduct_zero])).trans (by simp))) (fx e u)
  rw [Fintype.card_fin] at z
  rw [show lgF φ x ∘ Z.κ e - lgF φ x = lgF φ ((bc (ρ e⁻¹) - 1) *ᵥ x) by rw [sub_mulVec, one_mulVec, map_sub, (d e x).1]]
  exact ⟨by rw [← apply_pow_mulVec_eq_iterate dl, mulVec_mulVec, z, zero_mulVec, map_zero], fun c e' u' => by rw [← (d e' _).1, fx e' u' 0 c.symm n _ (by rw [zero_smul, sub_zero, mulVec_mulVec, z, zero_mulVec])]⟩
end ProPGrothendieck.SO.F
