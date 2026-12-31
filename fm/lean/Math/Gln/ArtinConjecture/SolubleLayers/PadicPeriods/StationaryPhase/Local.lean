import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.NeumannSeries
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.TestVector

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  [DecidableEq κ] {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] {ν : Type} [Fintype ν] [DecidableEq ν]
  {𝔅 : Type} [Ring 𝔅] [Algebra (WittVector p κ) 𝔅] (O : Order p d κ 𝔅)

theorem isUnit_mat {g : Matrix d d (WittVector p κ)} : IsUnit g ↔ (WittVector.constantCoeff.mapMatrix g).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff, RingHom.map_det]

include O in
theorem isUnit_one_add {h : ℕ} (h0 : h ≠ 0) (y : 𝔅) : IsUnit (1 + (p : 𝔅) ^ h * y) := by
  rw [← Algebra.lmul_isUnit_iff (R := WittVector p κ), ← LinearMap.isUnit_toMatrix_iff O.b, ← Algebra.leftMulMatrix_apply, isUnit_mat]
  have : (p : Matrix d d κ) = 0 := by rw [← map_natCast (algebraMap κ _), CharP.cast_eq_zero, map_zero]
  simp only [map_add, map_mul, map_pow, map_natCast, map_one, this]
  simp [h0]

theorem one_add_pow (h7 : 7 ≤ p) {h : ℕ} (h0 : h ≠ 0) (y : 𝔅) (k : ℕ) :
    ∃ w, (1 + (p : 𝔅) ^ h * y) ^ p ^ k = 1 + (p : 𝔅) ^ (h + k) * (y + (p : 𝔅) ^ h * w) := by
  obtain ⟨w, hw⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq hp.1 (dvd_refl ((p : Polynomial ℤ) ^ h))
    (by rw [← pow_succ', ← pow_add, ← pow_mul]; exact pow_dvd_pow _ (by nlinarith [Nat.pos_of_ne_zero h0])) .X k
  rw [← pow_add, add_comm k] at hw
  exact ⟨Polynomial.aeval y w, by simpa using congrArg (Polynomial.aeval y) hw⟩

variable (κ) in
theorem ppow_mul (h : ℕ) (y : 𝔅) : (p : 𝔅) ^ h * y = (p : WittVector p κ) ^ h • y := by simp [Algebra.smul_def]

theorem mat_mulVec (g g' : 𝔅ˣ) (x : 𝔅) : O.mat g g' *ᵥ O.b.equivFun x = O.b.equivFun (g * x * ↑g'⁻¹) :=
  LinearMap.toMatrix_mulVec_repr _ _ _ x

theorem mat_apply (g : 𝔅ˣ) (i j : d) : O.mat g 1 i j = O.b.repr (g * O.b j) i := by
  simp [Order.mat, LinearMap.toMatrix_apply]

theorem mat_dvd {g : 𝔅ˣ} {h : ℕ} (H : (p : 𝔅) ^ h ∣ g - 1) (i j : d) : (p : WittVector p κ) ^ h ∣ (O.mat g 1 - 1) i j := by
  obtain ⟨y, hy⟩ := H
  rw [Matrix.sub_apply, mat_apply, eq_add_of_sub_eq hy, ppow_mul κ]
  simp [add_mul, Finsupp.single_apply, Matrix.one_apply, eq_comm]

theorem tr_sum (x : 𝔅) : ∑ j, O.tr (O.b j) * O.b.repr x j = O.tr x := by
  conv_rhs => rw [← O.b.sum_repr x, map_sum]
  simp [mul_comm]

variable (L) in
def InverseExponentialTrace (x : d → L.X) : T := L.E (∑ j, (-O.tr (O.b j)) • x j + 0)

theorem isMul_Einv_order : L.IsMul (L.InverseExponentialTrace O) := .E _ _

variable (L) in
theorem exists_moves (h7 : 7 ≤ p) : ∀ᶠ h in atTop, ∃ (γ : d → κˣ → 𝔅ˣ) (M : L.Moves (fun i => O.tr (O.b i * O.b i)) h),
    ∀ l : Letter d κ, (p : 𝔅) ^ h ∣ ↑(γ l.1 l.2.2 ^ p ^ l.2.1) - 1 ∧ M.g l = O.mat (γ l.1 l.2.2 ^ p ^ l.2.1) 1 ∧
      M.b l + O.b.equivFun 1 = M.g l *ᵥ O.b.equivFun 1 ∧
      ∀ x, L.E (O.lg (γ l.1 l.2.2 ^ p ^ l.2.1) • L.ξ) * (M.m l x * L.InverseExponentialTrace O (L.aff (M.g l) (M.b l) x)) = L.InverseExponentialTrace O x := by
  have : ∀ᶠ h in atTop, ∀ i, O.tr (O.b i * O.b i) * p ∣ (p : WittVector p κ) ^ h := eventually_all.2 fun i => by
    obtain ⟨n, u, e⟩ := WittVector.exists_eq_pow_p_mul' (O.tr (O.b i * O.b i)) (by simp [O.orth])
    filter_upwards [eventually_gt_atTop n] with h hh
    rw [e, mul_right_comm, Units.mul_right_dvd, ← pow_succ]; exact pow_dvd_pow _ hh
  filter_upwards [this, eventually_ne_atTop 0, eventually_forall_ge_atTop.2 O.lg_eq] with h h1 h0 h2
  choose γ hγ using fun i (a : κˣ) => isUnit_one_add O h0 (WittVector.teichmuller p a.1 • O.b i)
  choose w hw using fun l : Letter d κ => one_add_pow h7 h0 (WittVector.teichmuller p l.2.2.1 • O.b l.1) l.2.1
  refine ⟨γ, ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : Letter d κ → 𝔅ˣ, ∀ l, γ l.1 l.2.2 ^ p ^ l.2.1 = G l := ⟨_, fun _ => rfl⟩
  simp only [← hγ, ← Units.val_pow_eq_pow_val, hG] at hw ⊢
  have dv (l) : (p : 𝔅) ^ (h + l.2.1) ∣ G l - 1 := ⟨_, sub_eq_of_eq_add' (hw l)⟩
  simp only [ppow_mul κ] at hw
  refine ⟨⟨fun l => O.mat (G l) 1, fun l => O.b.equivFun (G l - 1),
    fun l x => L.E (∑ j, O.tr ((G l - 1) * O.b j) • x j + (O.tr (G l - 1) - O.lg (G l)) • L.ξ),
    fun l => mat_dvd O (dv l), fun l j => ⟨O.b.equivFun (w l) j, ?_⟩, fun l => .E _ _, fun l => ?_⟩,
    fun l => ⟨(pow_dvd_pow _ (by omega)).trans (dv l), rfl, ?_, fun x => ?_⟩⟩
  · simp only [hw, add_sub_cancel_left, map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, O.b.equivFun_self, eq_comm (a := j)]
    split_ifs <;> ring
  · obtain ⟨c, hc⟩ := h1 l.1
    obtain ⟨u, v, e⟩ := h2 _ (Nat.le_add_right _ _) _ _ (hw l)
    simp only [hw l, add_sub_cancel_left, e]
    have t1 (j) : O.tr ((WittVector.teichmuller p l.2.2.1 • O.b l.1 + (p : WittVector p κ) ^ h • w l) * O.b j) =
        O.tr (O.b l.1 * O.b l.1) * ((if l.1 = j then WittVector.teichmuller p l.2.2.1 else 0) + p * (c * O.tr (w l * O.b j))) := by
      simp only [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, hc]
      split_ifs with k
      · rw [← k]; ring
      · rw [(O.orth _ _).2 k]; ring
    generalize WittVector.teichmuller p l.2.2.1 • O.b l.1 + (p : WittVector p κ) ^ h • w l = y at t1
    obtain ⟨s, t2⟩ : O.tr (O.b l.1 * O.b l.1) ∣ O.tr (y * y) := by
      nth_rw 2 [← O.b.sum_repr y]
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, t1, smul_eq_mul]
      exact Finset.dvd_sum fun j _ => (dvd_mul_right _ _).mul_left _
    refine ⟨fun j => c * O.tr (w l * O.b j), -p ^ l.2.1 * (s * u + p * c * p ^ l.2.1 * v), fun x => ?_⟩
    rw [← add_assoc (_ • x l.1), smul_add, smul_smul]
    refine congrArg L.E (congrArg₂ (· + ·) ?_ ?_)
    · simp only [smul_mul_assoc, map_smul, t1, smul_eq_mul, mul_smul (_ ^ _), mul_smul (O.tr _), ← Finset.smul_sum, add_smul,
        Finset.sum_add_distrib]
      simp
    · refine congrArg (· • L.ξ) ?_
      rw [map_smul, t2, smul_eq_mul]
      linear_combination (-(p : WittVector p κ) ^ (2 * h) * p ^ (3 * l.2.1) * v) * hc
  · dsimp only; rw [mat_mulVec, ← map_add]; simp
  · simp only [InverseExponentialTrace, ← AddChar.map_add_eq_mul]
    refine congrArg L.E ?_
    simp only [neg_smul, Finset.sum_neg_distrib, aff, smul_add, Finset.smul_sum, Finset.sum_add_distrib, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, mat_apply, Module.Basis.equivFun_apply, neg_mul, Finset.sum_neg_distrib, tr_sum]
    simp only [sub_mul, one_mul, map_sub, sub_smul, Finset.sum_sub_distrib, neg_smul, Finset.sum_neg_distrib]
    abel

theorem Tri.of_dvd {g : Matrix d d (WittVector p κ)} (hg : ∀ i j, (p : WittVector p κ) ∣ (g - 1) i j) : Tri ∅ g := by
  refine ⟨fun i => ?_, fun i j h => .inr (by simpa [h.symm] using hg i j)⟩
  have := hg i i
  rw [p_dvd_iff, Matrix.sub_apply, map_sub, sub_eq_zero] at this
  rw [isUnit_iff, this]; simp

theorem Tri.one : Tri ∅ (1 : Matrix d d (WittVector p κ)) := .of_dvd (by simp)

variable (L) in
theorem rad_zero_bounds (h7 : 7 ≤ p) : ‖L.ξ‖ < ‖L.rad 0‖ ^ 2 ∧ ‖L.rad 0‖ < 1 := by
  have h7 : (7 : ℝ) ≤ p := mod_cast h7
  rw [rad, norm_frobeniusIterate, norm_c, ← Real.rpow_mul_natCast (norm_nonneg _)]
  refine ⟨Real.self_lt_rpow_of_lt_one L.ξ_pos (L.norm_lt _) ?_, Real.rpow_lt_one (norm_nonneg _) (L.norm_lt _) (by positivity)⟩
  norm_num; rw [inv_mul_lt_one₀ pR0]; linarith

theorem Tri.adm₀ (h7 : 7 ≤ p) {g : Matrix d d (WittVector p κ)} (h : Tri ∅ g) (b) : L.Adm (fun _ => L.rad 0) g b := by
  simpa using h.adm b (L.rad_zero_bounds h7).1 (L.rad_zero_bounds h7).2

variable (L C ν) in
theorem local_phase (h7 : 7 ≤ p) (hr : ∃ r : T, ‖r‖ = ‖L.ξ‖ ^ (0.4 : ℝ)) :
    ∀ᶠ h in atTop, ∃ (γ : d → κˣ → 𝔅ˣ) (ε : ℝ) (α₀ : Idx p d), 0 < ε ∧ (∀ i a k, (p : 𝔅) ^ h ∣ ↑(γ i a ^ p ^ k) - 1) ∧
    ∀ (R : Type) [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] (τ : Teich p T R)
      (𝔼 : Type) [NormedAddCommGroup 𝔼] [Module R 𝔼] [IsBoundedSMul R 𝔼] [CompleteSpace 𝔼] [IsUltrametricDist 𝔼]
      (S : Letter d κ → 𝔼 → 𝔼) (e₀ : 𝔼), τ.e = 1 → τ.ε ≤ ε → (∀ l x, ‖S l x‖ ≤ ε ^ (l.2.1 + 1) * ‖x‖) →
    ∃ a : Idx p d → 𝔼, IsConvergentPrincipalPart τ a ∧ ∀ (τ' : Teich p T C) (φ : R →+* C) (Ψ : ν → 𝔼 →SL[φ] C) (G : Letter d κ → Matrix ν ν C)
      (t : ν → Idx p d → C), Spec τ τ' φ → τ'.ε ≤ ε ^ τ'.e → (∀ l i j, ‖G l i j‖ ≤ (ε ^ τ'.e) ^ (l.2.1 + 1)) →
      (∀ l i x, Ψ i (S l x) = ∑ j, G l i j * Ψ j x) → (∀ i, τ'.Conv (fun _ => L.rad 0) (t i)) →
      (∀ i (ρ : T), ‖(p : WittVector p κ) ^ h • L.ξ‖ < ‖ρ‖ → ‖ρ‖ < 1 →
        τ'.Conv (fun _ => ρ) (L.op τ'.tm (fun _ => L.rad 0) (L.aff 1 (O.b.equivFun 1)) 1 (t i)) ∧
        τ'.Decay f (fun _ => ρ) (L.op τ'.tm (fun _ => L.rad 0) (L.aff 1 (O.b.equivFun 1)) 1 (t i))) →
      (∀ l i, L.op τ'.tm (fun _ => L.rad 0) (L.aff (O.mat (γ l.1 l.2.2 ^ p ^ l.2.1) 1) 0) 1 (t i) =
        fun α => ∑ j, τ'.tm (L.E (O.lg (γ l.1 l.2.2 ^ p ^ l.2.1) • L.ξ)) * (1 + G l) i j * t j α) →
      (∀ i, Ψ i e₀ = L.op τ'.tm (fun _ => L.rad 0) (L.aff 1 (O.b.equivFun 1)) (L.InverseExponentialTrace O) (t i) α₀) →
      ∀ i, t i = fun α => Ψ i (a α) := by
  obtain ⟨r, hr⟩ := hr
  filter_upwards [L.exists_moves O h7, L.elliptic h7 (dd := fun i => O.tr (O.b i * O.b i)) (by simp [O.orth]),
    eventually_ne_atTop 0] with h ⟨γ, M, hM⟩ ⟨w, hw⟩ h0
  refine ⟨γ, w.ε, w.α₀, w.ε_pos, fun i a k => (hM (i, k, a)).1, ?_⟩
  intro R _ _ _ _ τ 𝔼 _ _ _ _ _ S e₀ τe τε hS
  obtain ⟨ρ, hρ⟩ : ∃ ρ : T, ‖ρ‖ = (‖L.ξ‖ ^ (0.4 : ℝ)) ^ p ^ (f * h) := ⟨r ^ _, by rw [norm_pow, hr]⟩
  obtain ⟨a, a1, a2⟩ := rigid C ν M h0 hρ τe w (hw M ρ hρ R τ τe τε) S hS e₀
  generalize O.b.equivFun 1 = z at hM
  have A (b : d → WittVector p κ) : L.Adm (fun _ => L.rad 0) 1 b := Tri.one.adm₀ h7 b
  have mE := isMul_Einv_order (L := L) O
  have mE' := IsMul.E (L := L) (fun j => O.tr (O.b j)) (∑ j, O.tr (O.b j) • L.cen (-z) j)
  obtain ⟨a', b1, b2⟩ := a1.op C .one (A (-z)) mE'
  refine ⟨a', b1, fun τ' φ Ψ G t sp hε hG hΨ t1 t2 eig H i => ?_⟩
  have := a2 τ' φ Ψ G (fun i => L.op τ'.tm (fun _ => L.rad 0) (L.aff 1 z) (L.InverseExponentialTrace O) (t i)) sp hε hG hΨ (fun i => ?_) (fun l i α => ?_) H i
  · rw [← b2 τ' φ _ sp, ← funext this, op_op (A _) mE' (A _) mE (t1 i)]
    refine (principalPart_fn_eq_self (L := L) (A 0).rad (t1 i)).symm.trans (congrArg _ (funext fun x => ?_))
    rw [aff_aff, InverseExponentialTrace, ← AddChar.map_add_eq_mul, aff_one (b := -z)]
    simp [Finset.sum_add_distrib, add_add_add_comm]
  · obtain ⟨c1, c2⟩ := t2 i ρ (by rw [norm_ppow]; exact (ball_rad hρ).1) (ball_rad hρ).2
    have A' : L.Adm (fun _ : d => ρ) 1 0 := .of_dvd (ball_rad hρ).2 (fun _ => lt_of_le_of_lt (by simp) (ball_rad hρ).1) (by simp)
    have := And.intro (op_conv A' mE c1) (op_decay A' mE (.E _ _) c1 c2)
    rw [op_indep A' mE (A 0), op_op (A 0) mE (A z) .one (t1 i)] at this
    simpa only [op_fn (A z) mE (t1 i), aff_id, Pi.one_apply, mul_one] using this
  obtain ⟨-, m1, m2, m3⟩ := hM l
  have Al (b) : L.Adm (fun _ => L.rad 0) (M.g l) b := (Tri.of_dvd fun i j => (dvd_pow_self _ (by omega)).trans (M.hg l i j)).adm₀ h7 b
  have e := congrArg (L.op τ'.tm (fun _ => L.rad 0) (L.aff 1 z) (L.InverseExponentialTrace O) · α) (eig l i)
  have θ0 := L.norm_E (O.lg (γ l.1 l.2.2 ^ p ^ l.2.1) • L.ξ)
  generalize L.E (O.lg (γ l.1 l.2.2 ^ p ^ l.2.1) • L.ξ) = θ at e m3 θ0
  beta_reduce at e
  rw [op_sum (A z) mE _ _ fun j _ => t1 j, ← m1, op_op (A z) mE (Al 0) .one (t1 i)] at e
  simp only [mul_assoc, ← Finset.mul_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
  refine mul_left_cancel₀ (a := τ'.tm θ) (by rw [map_ne_zero]; rintro rfl; simp at θ0) (Eq.trans ?_ e)
  have an := isLaurentAnalyticOn_mul_comp_affine (A z) mE (isLaurentAnalyticOn_fn_of_converges (L := L) (t1 i))
  have s := principalPart_sum₂ (A 0).rad {()} (fun _ => τ'.tm θ) (fun _ _ => isLaurentAnalyticOn_mul_comp_affine (Al (M.b l)) (M.isMul l) an) α
  simp only [Finset.sum_singleton] at s
  rw [op_indep (M.adm hρ h0 l) (M.isMul l) (Al _), op_fn (A z) mE (t1 i), op_principalPart₂ (Al _) (M.isMul l) an, ← s]
  congr 1; ext x
  rw [← m3 x]
  simp only [aff_aff, Matrix.one_mulVec, m2, one_mul, mul_one, add_zero, Pi.one_apply, map_mul, mul_assoc]

end
end ArtinSoluble.P.Phase.LT
