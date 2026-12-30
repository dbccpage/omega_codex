import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetInduction.LinearFactor


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables
namespace G
section
open Polynomial
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {n : ℕ}
def vz (n v : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := vandermonde fun s => ((v + s : ℕ) : ℤ)
theorem cast_intVandermonde (v : ℕ) : intCastMatrix₂ K (vz n v) = vandermonde fun s => (((v + s : ℕ) : ℤ) : K) := by ext; simp [intCastMatrix₂, vz]
theorem bij_u {ι : Type} [Fintype ι] [DecidableEq ι] {θ : Matrix ι ι K} : Bij θ ↔ IsUnit θ :=
  ⟨fun h => mulVec_injective_iff_isUnit.1 h.1, fun h => ⟨mulVec_injective_iff_isUnit.2 h, mulVec_surjective_iff_isUnit.2 h⟩⟩
theorem bijective_intVandermonde {q : Nat.Primes} (h : n < q.1) (v : ℕ) : Bij (intCastMatrix₂ (Kbar q) (vz n v)) := by
  rw [bij_u, cast_intVandermonde, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_vandermonde_ne_zero_iff]
  intro a b e
  simp only [Int.cast_natCast, Nat.cast_add, Int.cast_add, add_right_inj] at e
  exact Fin.ext (CharP.natCast_injOn_Iio (Kbar q) q.1 (by have := a.2; simp; omega) (by have := b.2; simp; omega) e)
theorem entries_intVandermonde_le (v : ℕ) : Ent (n * Real.log (v + n + 1)) (vz n v) := fun a b => by
  have : (a : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ a.2
  rw [Real.exp_nat_mul, Real.exp_log (by positivity), vz, vandermonde_apply, abs_of_nonneg (by positivity)]; push_cast
  exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith [v.cast_nonneg (α := ℝ), n.cast_nonneg (α := ℝ)]) (Nat.le_of_lt_succ b.2))
abbrev md (K : Type) [Field K] (n v : ℕ) : PointNilpotentModule K Unit 1 where
  κ := Fin (n + 1)
  w s _ := (v + s : ℕ)
  φ := (diagonalRingHom _ _).comp (Pi.ringHom fun s => MvPolynomial.eval₂Hom (Int.castRingHom K) fun _ => (((v + s : ℕ) : ℤ) : K))
  blk _ x y h _ := by rw [by_contra fun e : x ≠ y => h (diagonal_apply_ne _ e)]
  nil _ := by rw [pow_one, sub_eq_zero]; exact congrArg diagonal (funext fun _ => MvPolynomial.eval₂Hom_X' _ _ _)
def ev (n v : ℕ) : K[X] →ₗ[K] Fin (n + 1) → K := LinearMap.pi fun s => leval (((v + s : ℕ) : ℤ) : K)
theorem ev_eq (v : ℕ) {p : K[X]} (h : p.natDegree < n + 1) : ev n v p = intCastMatrix₂ K (vz n v) *ᵥ fun i => p.coeff i := funext fun s => by
  rw [cast_intVandermonde]
  refine (eval_eq_sum_range' h _).trans ?_
  rw [Finset.sum_range]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem vandermonde_shift_distance_le {z : (Unit → ℤ) → W.M.F} {ν v : ℕ} {ε R : ℝ} (h : Cv z ν 1 ε R) (b₀ : Bij (intCastMatrix₂ K (vz n 0))) (b : Bij (intCastMatrix₂ K (vz n v))) :
    dist (op (intCastMatrix₂ K (vz n v) * (intCastMatrix₂ K (vz n 0))⁻¹) (ds fun s => z fun _ => (0 + s : ℕ))) (ds fun s => z fun _ => (v + s : ℕ)) ≤ ε + R * √(ν / (n + 1)) := by
  have u := bij_u.1 b₀
  have k : ∀ p : K[X], p.natDegree < n + 1 → (intCastMatrix₂ K (vz n v) * (intCastMatrix₂ K (vz n 0))⁻¹) *ᵥ ev n 0 p = ev n v p := fun p l => by
    rw [ev_eq _ l, ev_eq _ l, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 u)]
  have dl : ∀ p : degreeLT K (n + 1 - ν), p.1 = 0 ∨ p.1.natDegree + ν < n + 1 := fun p => (eq_or_ne p.1 0).imp_right fun e => by
    have := (natDegree_lt_iff_degree_lt e).2 (mem_degreeLT.1 p.2); omega
  refine h (md K n 0) (md K n v) _ _ (bij_u.2 ((bij_u.1 b).mul (isUnit_nonsing_inv_iff.2 u)))
    ⟨LinearMap.range ((ev n 0).domRestrict (degreeLT K (n + 1 - ν))), ?_, ?_⟩
  · refine le_trans ?_ (Nat.cast_le.2 (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun p e => Subtype.ext ?_)).ge)
    · rw [(degreeLTEquiv K _).finrank_eq, Module.finrank_fin_fun, show card (md K n 0).κ = n + 1 from Fintype.card_fin _, sub_mul, one_mul, Nat.cast_succ,
        div_mul_cancel₀ _ (by positivity), sub_le_iff_le_add]
      exact_mod_cast le_tsub_add
    · refine (dl p).elim id fun l => ?_
      have := b₀.1 (((ev_eq 0 (Nat.lt_of_add_right_lt l)).symm.trans e).trans (mulVec_zero _).symm)
      exact leadingCoeff_eq_zero.1 (congrFun this ⟨_, Nat.lt_of_add_right_lt l⟩)
  · rintro P hP _ ⟨p, rfl⟩
    have f : ∀ (v) (p : K[X]), (md K n v).φ P *ᵥ ev n v p = ev n v (MvPolynomial.eval₂Hom (Int.castRingHom _) (fun _ => X) P * p) := fun v p =>
      funext fun s => (mulVec_diagonal _ _ _).trans (by
        refine Eq.trans ?_ eval_mul.symm
        exact congrArg (· * _) (((MvPolynomial.map_eval₂Hom _ _ (evalRingHom _) P).trans
          (MvPolynomial.eval₂Hom_congr (RingHom.ext_int _ _) (funext fun _ => eval_X) rfl)).symm))
    have g : (MvPolynomial.eval₂Hom (Int.castRingHom K[X]) (fun _ => X) P).natDegree ≤ ν := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
      refine natDegree_sum_le_of_forall_le _ _ fun m hm => natDegree_mul_le.trans ?_
      simpa using (MvPolynomial.monomial_le_degreeOf () hm).trans (hP ())
    change _ *ᵥ (md K n 0).φ P *ᵥ ev n 0 p.1 = (md K n v).φ P *ᵥ _ *ᵥ ev n 0 p.1
    rcases dl p with e | l
    · rw [f, e, mul_zero, k 0 (by simp), f, mul_zero]
    · rw [f, k p.1 (by omega), f, k _ (natDegree_mul_le.trans_lt (by omega))]
end

section
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {𝒦 : Set X} (h : FlatCone 𝒦) {u : ℕ → X} (m : ∀ i, u i ∈ 𝒦)
include h m
theorem sum_mem (N : ℕ) : JetTheory.boxSum u N ∈ 𝒦 ∧ ∀ z ∈ 𝒦, ip z (JetTheory.boxSum u N) = ∑ i ∈ Finset.range N, ip z (u i) := by
  induction N with
  | zero => exact ⟨h.zero, fun z _ => coneInner_zero_right z⟩
  | succ N ih => exact ⟨h.box _ ih.1 _ (m N), fun z k => by rw [Finset.sum_range_succ, ← ih.2 z k]; exact h.add _ ih.1 _ (m N) z k⟩
theorem mean_le {N : ℕ} (N0 : 0 < N) {z : X} (hz : z ∈ 𝒦) {B : ℝ} (a : ∀ i < N, ip z (u i) = ip z z ∧ ip (u i) (u i) ≤ B)
    (b : ∀ i < N, ∀ i' < N, i ≠ i' → ip (u i) (u i') = ip z z) : dist (sN u N) z ^ 2 ≤ B / N := by
  obtain ⟨s, e⟩ := sum_mem h m N
  have N1 : (0 : ℝ) < N := Nat.cast_pos.2 N0
  have z0 : 0 ≤ ip z z := by rw [coneInner_self]; positivity
  have e₁ : ip z (JetTheory.boxSum u N) = N * ip z z := by
    rw [e z hz, Finset.sum_congr rfl fun i k => (a i (Finset.mem_range.1 k)).1]; simp
  have e₂ : ip (JetTheory.boxSum u N) (JetTheory.boxSum u N) ≤ N * (B + N * ip z z) := by
    rw [e _ s]
    refine (Finset.sum_le_card_nsmul _ _ (B + N * ip z z) fun i k => ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul])
    rw [coneInner_comm, e _ (m i), ← Finset.add_sum_erase _ _ k]
    refine add_le_add (a i (Finset.mem_range.1 k)).2 ((Finset.sum_le_card_nsmul _ _ _ fun i' k' => (b i (Finset.mem_range.1 k) i'
      (Finset.mem_range.1 (Finset.mem_of_mem_erase k')) (Finset.ne_of_mem_erase k').symm).le).trans ?_)
    rw [nsmul_eq_mul]; gcongr; exact Finset.card_erase_le.trans_eq (Finset.card_range _)
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, sN, coneInner_smul_smul, coneInner_smul_left, coneInner_comm (JetTheory.boxSum u N) z, e₁]
  push_cast
  have := mul_le_mul_of_nonneg_left e₂ (show 0 ≤ (N : ℝ)⁻¹ * (N : ℝ)⁻¹ by positivity)
  rw [show (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * (N * (B + N * ip z z)) = B / N + ip z z by field_simp] at this
  rw [inv_mul_cancel_left₀ N1.ne']; linarith
omit h m in
theorem sum_lip (u u' : ℕ → X) (N : ℕ) : dist (JetTheory.boxSum u N) (JetTheory.boxSum u' N) ≤ ∑ i ∈ Finset.range N, dist (u i) (u' i) := by
  induction N with
  | zero => simp [JetTheory.boxSum]
  | succ N ih => rw [Finset.sum_range_succ]; exact (dist_box _ _ _ _).trans (add_le_add_left ih _)
end

def MM (d : ℕ) : Finset (Unit → ℕ) := (Finset.range (d + 1)).image fun k _ => k
theorem mem_monomialsUpTo_iff {d : ℕ} {m} : m ∈ MM d ↔ m () < d + 1 := by
  simp only [MM, Finset.mem_image, Finset.mem_range]
  exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h => ⟨_, h, rfl⟩⟩
def eM (d : ℕ) : Fin (d + 1) ≃ MM d := ⟨fun k => ⟨fun _ => k, mem_monomialsUpTo_iff.2 k.2⟩, fun m => ⟨m.1 (), mem_monomialsUpTo_iff.1 m.2⟩, fun _ => rfl, fun _ => rfl⟩
theorem isLowerSet_univariateExponents (d : ℕ) : IsLowerSet (MM d : Set (Unit → ℕ)) := fun _ _ l h => mem_monomialsUpTo_iff.2 ((l ()).trans_lt (mem_monomialsUpTo_iff.1 h))
variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {𝒥 : Jets W w (1 / 8) (AbuttingWindows p)} {a b : ℝ} {d j : ℕ}
variable (𝒥 a b j) in
def boxJetSum (E : NameSampleSpace → Fin (d + 1) → ZMod (p ^ w)) : W.M.F := zt 𝒥 a b (fun α : Fin (d + 1) => j - α) fun α ω => E ω α
theorem unif_hom {Γ Δ : Type} [AddCommGroup Γ] [AddCommGroup Δ] {i : Fintype Γ} {i' : Fintype Δ} {E : NameSampleSpace → Γ} (u : JetTheory.Unif E) (f : Γ →+ Δ)
    (s : Function.Surjective f) : JetTheory.Unif fun ω => f (E ω) := u.comp (balanced_hom f s)
theorem ui {Γ : Type} {i i' : Fintype Γ} {E : NameSampleSpace → Γ} (u : @JetTheory.Unif _ i E) : @JetTheory.Unif _ i' E := Subsingleton.elim i i' ▸ u
theorem unif_at {σ Γ : Type} [AddCommGroup Γ] [Fintype Γ] {i : Fintype (σ → Γ)} {E : NameSampleSpace → σ → Γ} (u : JetTheory.Unif E) (α : σ) :
    JetTheory.Unif fun ω => E ω α := unif_hom u (Pi.evalAddMonoidHom _ α) (Function.surjective_eval α)
variable (Z : ZtLaws 𝒥 a b) {E E' : NameSampleSpace → Fin (d + 1) → ZMod (p ^ w)} (u : JetTheory.Unif E)
include u
theorem unif_taylorShift (s) : JetTheory.Unif fun ω => tm _ s *ᵥ E ω := unif_hom u (tm _ s).mulVecLin.toAddMonoidHom (taylorShift_mulVec_bijective s).2
theorem unif_M : JetTheory.Unif fun ω (m : MM d) => E ω ((eM d).symm m) := ui (unif_equiv u ((eM d).arrowCongr (.refl _)))
include Z
theorem polyJetSum_eq_taylorShift (hj : j ≤ w) (s : ℤ) : zj 𝒥 a b j (fun ω m => E ω ((eM d).symm m)) (fun _ => s) = boxJetSum 𝒥 a b j fun ω => tm _ (s : ZMod _) *ᵥ E ω := by
  refine (Z.sub (eM d).toEmbedding _ _ (ui (Z.jet _ j _ 0 (isLowerSet_univariateExponents d) (ui (unif_M u)) hj).1) fun α _ => (eM d).surjective α).trans ?_
  refine congrArg₂ _ (funext fun α => by simp [eM]) (funext₂ fun α ω => ?_)
  exact ((eM d).sum_comp _).symm.trans (Finset.sum_congr rfl fun i _ => by simp [eM, tm])
theorem dist_coeffJetSum_le_of_prob_ne (u' : JetTheory.Unif E') {m δ : ℝ} (h : pr (fun ω => E ω ≠ E' ω) ≤ m) (δ0 : 0 ≤ δ) (k : 16 * (2 * √m + m * w * Real.log p) ≤ δ ^ 2) :
    dist (boxJetSum 𝒥 a b j E) (boxJetSum 𝒥 a b j E') ≤ (d + 1) * δ := by
  rw [boxJetSum, boxJetSum, Z.split _ _ (ui u), Z.split _ _ (ui u')]
  refine (lipschitz_dist_finsetBoxSum_le _ _ _).trans ((Finset.sum_le_card_nsmul _ _ δ fun α _ => ?_).trans_eq (by simp))
  exact (abs_le_of_sq_le_sq' ((Z.hat _ _ _ m (unif_at u α) (unif_at u' α) ((Vars.prob_mono₄ fun ω => mt fun e => congrFun e α).trans h)).trans k) δ0).2
omit u in
theorem z1_eq {σ : Type} [Fintype σ] {E : σ → NameSampleSpace → ZMod (p ^ w)} (u : JetTheory.Unif fun ω α => E α ω) (α : σ) :
    z1 𝒥 a b j (E α) = zt 𝒥 a b (fun γ => if γ = α then j else 0) E :=
  ((Z.sub ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ _ u fun γ h => ⟨(), by_contra fun n => h (if_neg (Ne.symm n))⟩).trans
    (congrArg₂ _ (funext fun _ => if_pos rfl) rfl)).symm
theorem boxSum_eq_boxJetSum (hj : j ≤ w) (jd : j ≤ d) (hb : 2 * b ≤ p) :
    JetTheory.boxSum (fun i => z1 𝒥 a b (j - i) fun ω => E ω (Fin.ofNat _ i)) j = boxJetSum 𝒥 a b j E := by
  obtain ⟨𝒦, f, m, m'⟩ := Z.flat (fun α ω => E ω α) (ui u)
  obtain ⟨s, e⟩ := sum_mem f (fun i => m' a b (j - i) (Fin.ofNat _ i)) j
  have o : ∀ i < j, (Fin.ofNat (d + 1) i : ℕ) = i := fun i l => Nat.mod_eq_of_lt (by omega)
  have k : ∀ c : Fin (d + 1) → ℕ, (∀ α, c α ≤ w) → ip (zt 𝒥 a b c fun α ω => E ω α) (JetTheory.boxSum (fun i => z1 𝒥 a b (j - i) fun ω => E ω (Fin.ofNat _ i)) j) =
      ip (zt 𝒥 a b c fun α ω => E ω α) (boxJetSum 𝒥 a b j E) := fun c hc => by
    rw [e _ (m _ _ _), boxJetSum, Z.gram _ _ _ _ _ (ui u) (fun α => ⟨hc α, by omega⟩) hb, Finset.sum_congr rfl fun i _ => by
      rw [z1_eq Z (E := fun α ω => E ω α) (ui u), Z.gram _ _ _ _ _ (ui u) (fun α => ⟨hc α, by split_ifs <;> omega⟩) hb], ← Finset.sum_mul, ← Nat.cast_sum]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single (α : ℕ) (fun i l n => by rw [if_neg fun e => n (by rw [e, o i (Finset.mem_range.1 l)]), Nat.min_zero])
      fun n => by simp [Nat.sub_eq_zero_of_le (not_lt.1 (mt Finset.mem_range.2 n))], if_pos (by simp)]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  have k₁ := k (fun α => j - α) fun _ => by omega
  rw [← boxJetSum] at k₁
  rw [dist_sq_eq, ← coneInner_self, ← coneInner_self, coneInner_comm (JetTheory.boxSum _ _) (boxJetSum _ _ _ _ _), e _ s, Finset.sum_congr rfl fun i _ => by
    rw [coneInner_comm, z1_eq Z (E := fun α ω => E ω α) (ui u), k _ fun _ => by split_ifs <;> omega, ← z1_eq Z (E := fun α ω => E ω α) (ui u), coneInner_comm],
    ← e (boxJetSum 𝒥 a b j E) (m _ _ _), k₁]
  ring
end G

end JetModuleSystems.U
