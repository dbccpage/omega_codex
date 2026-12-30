import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.Weighted
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.Main
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part01

open Filter Matrix Fintype Topology
open scoped NNReal
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open FiniteVariables Finset
open Function (Injective)
open MvPolynomial MumfordTateTateForms.AW
variable {σ : Type} [Fintype σ]
theorem hat_lin {β l : σ → ℕ} {m : ℕ} [NeZero m] (h : ∀ α, m ≤ β α ∧ 2 ≤ β α) (i : Injective fun α => nm (β α) (l α)) {I : Finset Name}
    (n : ∀ α, nm (β α) (l α) ∉ I) {R : σ → NameSampleSpace → ℤ} (d : ∀ α, DependsOn (R α) (I : Set Name)) {M : Matrix σ σ ℤ} (u : IsUnit (M.det : ZMod m)) :
    ∃ E : σ → NameSampleSpace → ZMod m, JointlyUniform E ∧ Indep (fun ω α => E α ω) (CoordinateRestriction₂ I) ∧
      ∀ α, pr (fun ω => E α ω ≠ JetTheory.rs m (fun ω => ∑ γ, M α γ * iv (coord (β γ) (l γ)) ω + R α ω) ω) ≤ ∑ γ, (m / β γ : ℝ) := by
  have : ∀ α, NeZero (β α) := fun α => ⟨by have := h α; omega⟩
  obtain ⟨E, a, b, c⟩ := hats m (unif_coords (fun α => (h α).2) i) (indep_of_disjoint (I := univ.image fun α => nm (β α) (l α))
    (fun _ _ e => funext fun α => Vars.dependsOn_coord _ _ fun x k => e x (by simpa using ⟨α, by simpa [eq_comm] using k⟩)) (dependsOn_coordinateRestriction₃ I)
    (Finset.disjoint_left.2 fun x k => by obtain ⟨α, -, rfl⟩ := mem_image.1 k; exact n α)) fun α => (h α).1
  rw [show (M.det : ZMod m) = (M.map (↑)).det from (Int.castRingHom (ZMod m)).map_det M, ← isUnit_iff_isUnit_det] at u
  have s := b.shear a fun z => (Equiv.ofBijective _ ⟨mulVec_injective_of_isUnit u, mulVec_surjective_iff_isUnit.2 u⟩).trans
    (Equiv.addRight fun α => (R α (extend I z) : ZMod m))
  refine ⟨fun α ω => ∑ γ, M α γ * E γ ω + R α (extend I (CoordinateRestriction₂ I ω)), s.1, s.2, fun α => le_trans (Vars.prob_mono₄ fun ω k => ?_)
    ((parts_lemma120 _).trans (sum_le_sum fun γ _ => c γ))⟩
  by_contra z
  simp only [not_exists, not_not] at z
  exact k (by simp [z, JetTheory.rs, apply_extend_coordinateRestriction (d α)])
theorem right_inv {τ F : Type} [Fintype τ] [Field F] {M : Matrix σ τ F} (h : LinearIndependent F M) : ∃ B : Matrix τ σ F, M * B = 1 := by
  obtain ⟨g, e⟩ := M.vecMulLinear.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (vecMul_injective_iff.2 h))
  refine ⟨.of fun y => g (Pi.single y 1), Matrix.ext fun α γ => ?_⟩
  have := congrFun (LinearMap.congr_fun e (Pi.single α 1)) γ
  rw [LinearMap.comp_apply, vecMulLinear_apply, single_one_vecMul, pi_eq_sum_univ' (M.row α), map_sum] at this
  simpa [Matrix.mul_apply, one_apply, Pi.single_apply, eq_comm] using this
theorem det_poly {ρ S τ F : Type} [Fintype ρ] [Fintype τ] [Field F] {ε : σ → ρ × τ → F} (h : LinearIndependent F ε) (col : σ ↪ S) (b : Matrix σ σ F) :
    ∃ g : MvPolynomial ((ρ × S) × τ) F, g ≠ 0 ∧ g.totalDegree ≤ card σ ∧
      ∀ t, eval t g = det (.of fun α γ => ∑ y, ε α y * t ((y.1, col γ), y.2) + b α γ) := by
  obtain ⟨B, e⟩ := right_inv (M := .of ε) h
  let G : Matrix σ σ (MvPolynomial ((ρ × S) × τ) F) := .of fun α γ => ∑ y, ε α y • X ((y.1, col γ), y.2) + C (b α γ)
  have v : ∀ t, eval t G.det = det (.of fun α γ => ∑ y, ε α y * t ((y.1, col γ), y.2) + b α γ) := fun t =>
    ((eval t).map_det G).trans (congrArg _ (Matrix.ext fun α γ => by simp [G, smul_eval]))
  refine ⟨_, fun z => ?_, ?_, v⟩
  · have := v fun y => ∑ γ, if col γ = y.1.2 then (B * (1 - b) : Matrix (ρ × τ) σ F) (y.1.1, y.2) γ else 0
    rw [z, map_zero, show (of _ : Matrix σ σ F) = of ε * (B * (1 - b)) + b from Matrix.ext fun α γ => by
      simp only [of_apply, col.injective.eq_iff, Fintype.sum_ite_eq', Matrix.add_apply, Matrix.mul_apply (M := of ε)], ← Matrix.mul_assoc, e] at this
    simp at this
  · rw [det_apply]
    refine totalDegree_finsetSum_le fun p _ => (totalDegree_smul_le (Equiv.Perm.sign p : ℤ) _).trans ((totalDegree_finset_prod _ _).trans
      ((sum_le_card_nsmul _ _ 1 fun α _ => ?_).trans (by simp)))
    exact (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le fun y _ => (totalDegree_smul_le _ _).trans (totalDegree_X _).le) (by simp))
variable {q w ν k : ℕ} [hq : Fact q.Prime]
theorem le_wt' (s : σ × Fin w → ℕ) (y) : s y ≤ ∑ y : σ × Fin w, q ^ (y.2 : ℕ) * s y :=
  (Nat.le_mul_of_pos_left _ (pow_pos hq.out.pos _)).trans (single_le_sum (f := fun y : σ × Fin w => q ^ (y.2 : ℕ) * s y) (fun _ _ => Nat.zero_le _) (mem_univ y))
theorem digit_weight_sum_split (d r : σ × Fin w → ℕ) : ∑ y, q ^ (y.2 : ℕ) * (q ^ (w - 1 - y.2) * d y + r y) = q ^ (w - 1) * ∑ y, d y + ∑ y, q ^ (y.2 : ℕ) * r y := by
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun y _ => by rw [← wt_mul (q := q) y, MumfordTateTateForms.AW.wt]; ring
theorem exists_zero_count_card (e : ν = q ^ (w - 1) * k) (l : card σ * w ≤ k) : ∃ κ : (∀ x : σ × Fin w, Fin (q ^ (w - 1 - x.2))) → ℕ, (∀ r, k - card σ * w ≤ κ r ∧ κ r ≤ k) ∧
    ∀ P : (σ × Fin w → ℕ) → Prop, Nat.card {s : S.Pm σ q w ν // P fun y => s.1 y} =
      ∑ r, Nat.card {d : σ × Fin w → ℕ // ∑ x, d x ≤ κ r ∧ P fun y => q ^ (w - 1 - y.2) * d y + r y} := by
  have hp : ∀ n, 0 < q ^ n := fun n => pow_pos hq.out.pos n
  have wl : ∀ r : ∀ x : σ × Fin w, Fin (q ^ (w - 1 - x.2)), ∑ y : σ × Fin w, q ^ (y.2 : ℕ) * r y ≤ q ^ (w - 1) * (card σ * w) := fun r => by
    have := sum_le_card_nsmul univ (fun y : σ × Fin w => q ^ (y.2 : ℕ) * r y) (q ^ (w - 1)) fun y _ => by
      rw [← wt_mul (q := q) y, mul_comm]; exact Nat.mul_le_mul_right _ (r y).2.le
    rwa [card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_comm] at this
  have le : ∀ (r : ∀ x : σ × Fin w, Fin (q ^ (w - 1 - x.2))) a, a ≤ (ν - ∑ y : σ × Fin w, q ^ (y.2 : ℕ) * r y) / q ^ (w - 1) ↔
      q ^ (w - 1) * a + ∑ y : σ × Fin w, q ^ (y.2 : ℕ) * r y ≤ ν := fun r a => by
    rw [Nat.le_div_iff_mul_le (hp _), mul_comm, Nat.le_sub_iff_add_le ((wl r).trans (e ▸ Nat.mul_le_mul_left _ l))]
  refine ⟨fun r => (ν - ∑ y : σ × Fin w, q ^ (y.2 : ℕ) * r y) / q ^ (w - 1), fun r => ⟨(le _ _).2 ((Nat.add_le_add_left (wl r) _).trans (by
    rw [← mul_add, Nat.sub_add_cancel l, e])), Nat.div_le_of_le_mul (e ▸ Nat.sub_le _ _)⟩, fun P => ?_⟩
  simp only [le, ← digit_weight_sum_split]
  let f : (Σ r : ∀ x : σ × Fin w, Fin (q ^ (w - 1 - x.2)), {d : σ × Fin w → ℕ // ∑ y : σ × Fin w, q ^ (y.2 : ℕ) * (q ^ (w - 1 - y.2) * d y + r y) ≤ ν ∧
      P fun y => q ^ (w - 1 - y.2) * d y + r y}) → {s : S.Pm σ q w ν // P fun y => s.1 y} :=
    fun z => ⟨⟨fun y => ⟨_, Nat.lt_succ_of_le ((le_wt' _ y).trans z.2.2.1)⟩, z.2.2.1⟩, z.2.2.2⟩
  have i : Injective f := by
    rintro ⟨r, d, a⟩ ⟨r', d', a'⟩ h
    have h : ∀ y, q ^ (w - 1 - y.2) * d y + r y = q ^ (w - 1 - y.2) * d' y + r' y := fun y => congrArg (fun s => (s.1.1 y : ℕ)) h
    obtain rfl : r = r' := funext fun y => Fin.ext (by simpa [Nat.mod_eq_of_lt] using congrArg (· % q ^ (w - 1 - y.2)) (h y))
    obtain rfl : d = d' := funext fun y => Nat.eq_of_mul_eq_mul_left (hp _) (Nat.add_right_cancel (h y))
    rfl
  have := fun r => Finite.of_injective _ (i.comp (sigma_mk_injective (i := r)))
  rw [← Nat.card_sigma]
  refine (Nat.card_congr (.ofBijective f ⟨i, fun s => ⟨⟨fun y => ⟨s.1.1 y % _, Nat.mod_lt _ (hp _)⟩, fun y => s.1.1 y / q ^ (w - 1 - y.2), ?_⟩, ?_⟩⟩)).symm
  · simp only [Nat.div_add_mod]; exact ⟨s.1.2, s.2⟩
  · exact Subtype.ext (Subtype.ext (funext fun y => Fin.ext (Nat.div_add_mod _ _)))
theorem ncard_zeros_weightedMonomials_le (e : ν = q ^ (w - 1) * k) (l : card σ * w ≤ k) {F : Type} [Field F] (T : σ × Fin w → ℕ → F) {g : MvPolynomial (σ × Fin w) F} (g0 : g ≠ 0)
    (h : ∀ x, ∀ r < q ^ (w - 1 - x.2), ∀ i ≤ k, ∀ j < i, T x (q ^ (w - 1 - x.2) * i + r) ≠ T x (q ^ (w - 1 - x.2) * j + r)) :
    (k - card σ * w) * Set.ncard {s : S.Pm σ q w ν | eval (fun x => T x (s.1 x)) g = 0} ≤ card σ * w * g.totalDegree * card (S.Pm σ q w ν) := by
  obtain ⟨κ, a, c⟩ := exists_zero_count_card e l
  have t := c fun _ => True
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_eq_fintype_card] at t
  rw [t, ← Nat.card_coe_set_eq, Set.coe_setOf, c fun s => eval (fun x => T x (s x)) g = 0, mul_sum, mul_sum]
  refine sum_le_sum fun r _ => (Nat.mul_le_mul_right _ (a r).1).trans ?_
  simpa only [and_true, Fintype.card_prod, Fintype.card_fin] using zeroStmt _ F (κ r) (fun x i => T x (q ^ (w - 1 - x.2) * i + r x)) g g0
    fun x i l => h x _ (r x).2 i (l.trans (a r).2)

end JetModuleSystems.U
