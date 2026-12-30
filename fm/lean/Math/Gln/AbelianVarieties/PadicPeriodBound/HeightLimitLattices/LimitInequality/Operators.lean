import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.LimitInequalityStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LevelData.GroupAlgebraFourier
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.Folner

open Filter Topology Matrix Fintype NumberField
open scoped NNReal
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone Tower Tower.Sight Classical
namespace Ops

theorem complexBoundedOn_mono {G : Type} [Fintype G] {h h' : ℝ} {t b : Matrix G G ℂ} (H : CBdOn h t b) (l : h ≤ h') :
    CBdOn h' t b := fun v hv => (H v hv).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (by linarith)) (by positivity))

theorem fourierOperator_mul_inv {n N : ℕ} [NeZero N] {G : Type} [Group G] [Fintype G] {s : (Fin n → ZMod N) → G}
    (F : FourLaws n N s) {R : Type} [Field R] {ζ : R} (hζ : IsPrimitiveRoot ζ N) {f : (Fin n → ZMod N) → R}
    (hf : ∀ x, f x ≠ 0) : fourierOperator₂ ζ s f * fourierOperator₂ ζ s f⁻¹ = 1 ∧ fourierOperator₂ ζ s f⁻¹ * fourierOperator₂ ζ s f = 1 := by
  have e : f * f⁻¹ = 1 := funext fun x => mul_inv_cancel₀ (hf x)
  rw [← F.mul hζ, ← F.mul hζ, mul_comm f⁻¹, e, F.one hζ]
  exact ⟨rfl, rfl⟩

variable {T : Tower} {n : ℕ} {N : ℕ → ℕ} [∀ j, NeZero (N j)] {s : ∀ j, (Fin n → ZMod (N j)) → T.G j}

theorem integral_translationMatrix (k : ∀ j, T.G j) : Tower.Int fun j => rightTranslationMatrix₂ (T.L j) (k j) := by
  refine ⟨0, .of_forall fun j g g' => ?_⟩
  simp only [rightTranslationMatrix₂]
  split_ifs
  · exact ⟨isIntegral_one, by simp⟩
  · exact ⟨isIntegral_zero, by simp⟩

theorem rightTranslationMatrix_mul_inv (F : ∀ j, FourLaws n (N j) (s j)) (R : Type) [CommRing R] {j} (k : T.G j) :
    rightTranslationMatrix₂ R k * rightTranslationMatrix₂ R k⁻¹ = 1 ∧ rightTranslationMatrix₂ R k⁻¹ * rightTranslationMatrix₂ R k = 1 := by
  rw [← ((F j).prm_mul R _ _).1, ← ((F j).prm_mul R _ _).1, mul_inv_cancel, inv_mul_cancel, ((F j).prm_mul R k k).2]
  exact ⟨rfl, rfl⟩

theorem invertible_translationMatrix (F : ∀ j, FourLaws n (N j) (s j)) (k : ∀ j, T.G j) : Tower.Inv fun j => rightTranslationMatrix₂ (T.L j) (k j) :=
  .of_forall fun j => ⟨⟨_, _, (rightTranslationMatrix_mul_inv F _ (k j)).1, (rightTranslationMatrix_mul_inv F _ (k j)).2⟩, rfl⟩

theorem integral_smul_fourierOperator (F : ∀ j, FourLaws n (N j) (s j)) {ζ : ∀ j, T.L j} (hζ : ∀ j, IsPrimitiveRoot (ζ j) (N j))
    (q : ∀ j, (Fin n → ZMod (N j)) → T.L j) (C : ℝ) (hN : ∀ j, Real.log (N j) ≤ C * T.H j)
    (hq : ∀ j x, IsIntegral ℤ (q j x) ∧ ∀ τ : T.L j →+* ℂ, ‖τ (q j x)‖ ≤ Real.exp (C * T.H j)) :
    Tower.Int fun j => ((N j : T.L j) ^ n) • fourierOperator₂ (ζ j) (s j) (q j) := by
  refine ⟨(n + 1) * C, .of_forall fun j g g' => ?_⟩
  obtain ⟨h₁, h₂⟩ := (F j).int (hζ j) (q j) _ (hq j) g g'
  refine ⟨h₁, fun τ => (h₂ τ).trans ?_⟩
  have hp : (0 : ℝ) < N j := by exact_mod_cast NeZero.pos (N j)
  have : (N j : ℝ) ≤ Real.exp (C * T.H j) := (Real.log_le_iff_le_exp hp).1 (hN j)
  rw [show ((n : ℝ) + 1) * C * T.H j = n * (C * T.H j) + C * T.H j by ring, Real.exp_add, Real.exp_nat_mul]
  gcongr

variable {S : T.Sight}

theorem tame_translationMatrix (F : ∀ j, FourLaws n (N j) (s j)) (k : ∀ j, S.P j → T.G j) :
    Tame (S := S) fun j p => rightTranslationMatrix₂ ℂ (k j p) :=
  ⟨0, le_rfl, .of_forall fun j p => by
    rw [zero_mul]
    exact ⟨(F j).prm_bd _, _, (rightTranslationMatrix_mul_inv F ℂ (k j p)).2, (F j).prm_bd _⟩⟩

theorem tame_fourierOperator (F : ∀ j, FourLaws n (N j) (s j)) {ζ : ∀ j, S.P j → ℂ} (hζ : ∀ j p, IsPrimitiveRoot (ζ j p) (N j))
    (hN : ∀ j, Real.log (N j) ≤ S.s.et j) {f : ∀ j, S.P j → (Fin n → ZMod (N j)) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j p x, f j p x ≠ 0 ∧ |Real.log ‖f j p x‖| ≤ C * S.s.et j) :
    Tame (S := S) fun j p => fourierOperator₂ (ζ j p) (s j) (f j p) := by
  refine ⟨C + n, by positivity, .of_forall fun j p => ?_⟩
  have l : C * S.s.et j + n * Real.log (N j) ≤ (C + n) * S.s.et j := by
    have := mul_le_mul_of_nonneg_left (hN j) (Nat.cast_nonneg (α := ℝ) n)
    linarith
  refine ⟨complexBoundedOn_mono ((F j).bd (hζ j p) _ _ fun x => ?_) l, _, (fourierOperator_mul_inv (F j) (hζ j p) fun x => (hf j p x).1).2,
    complexBoundedOn_mono ((F j).bd (hζ j p) _ _ fun x => ?_) l⟩
  · exact (Real.log_le_iff_le_exp (norm_pos_iff.2 (hf j p x).1)).1 (abs_le.1 (hf j p x).2).2
  · refine (Real.log_le_iff_le_exp (norm_pos_iff.2 (inv_ne_zero (hf j p x).1))).1 ?_
    rw [norm_inv, Real.log_inv]
    linarith [(abs_le.1 (hf j p x).2).1]

theorem off_fourierOperator (F : ∀ j, FourLaws n (N j) (s j)) {ζ : ∀ j, S.P j → ℂ} (hζ : ∀ j p, IsPrimitiveRoot (ζ j p) (N j))
    (hN : ∀ j, Real.log (N j) ≤ S.s.et j) {f f' : ∀ j, S.P j → (Fin n → ZMod (N j)) → ℂ}
    {Bad : ∀ j, S.P j → Finset (Fin n → ZMod (N j))} {ν : ℕ → ℝ} (hν : Tendsto ν T.U (𝓝 0))
    (hB : ∀ j p, ((Bad j p).card : ℝ) ≤ ν j * N j ^ n)
    (hf : ∀ j p, ∀ x ∉ Bad j p, ‖f j p x - f' j p x‖ ≤ Real.exp (-S.s.r j)) {t t' : S.Mat}
    (ht : ∀ j p, t j p = fourierOperator₂ (ζ j p) (s j) (f j p)) (ht' : ∀ j p, t' j p = fourierOperator₂ (ζ j p) (s j) (f' j p)) :
    Off t t' := by
  refine ⟨n, Nat.cast_nonneg n, fun ε hε => (hν.eventually (gt_mem_nhds hε)).mono fun j hj p => ?_⟩
  obtain ⟨b, hb, hb'⟩ := (F j).off (hζ j p) (Bad j p)
  refine ⟨b, ?_, ?_⟩
  · have hp : (0 : ℝ) < (N j : ℝ) ^ n := pow_pos (by exact_mod_cast NeZero.pos (N j)) n
    have h₁ : (b.rank : ℝ) * (N j : ℝ) ^ n ≤ (Bad j p).card * card (T.G j) := by exact_mod_cast hb
    have h₂ : ((Bad j p).card : ℝ) ≤ ε * N j ^ n := (hB j p).trans (mul_le_mul_of_nonneg_right hj.le hp.le)
    have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (card (T.G j)))
    exact le_of_mul_le_mul_right (by linarith) hp
  · rw [ht, ht', ← (F j).sub]
    refine complexBoundedOn_mono (hb' _ _ (hf j p)) ?_
    have := mul_le_mul_of_nonneg_left (hN j) (Nat.cast_nonneg (α := ℝ) n)
    linarith

theorem mean_zero {f : ∀ j, S.P j → ℝ} {d : ℕ → ℝ} (hd : Tendsto d T.U (𝓝 0)) (h : ∀ j p, 0 ≤ f j p ∧ f j p ≤ d j) :
    S.Mean (fun j p => f j p ^ 2) 0 := by
  have h2 : Tendsto (fun j => d j ^ 2) T.U (𝓝 0) := by simpa using hd.pow 2
  refine squeeze_zero (fun j => by positivity) (fun j => ?_) h2
  refine div_le_of_le_mul₀ (Nat.cast_nonneg _) (sq_nonneg _) ?_
  calc ∑ p, f j p ^ 2 ≤ ∑ _p : S.P j, d j ^ 2 :=
        Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (h j p).1 (h j p).2 2
    _ = _ := by simp [mul_comm]

theorem exists_kappa {A : Arith} {G : Type} [Group G] (π : G →* GG Name) {N : ℕ} {s : (Fin n → ZMod N) → G}
    (hs : ∀ a b, s (a + b) = s a * s b) (g : Matrix (Fin n) (Fin n) (ZMod N)) (R : ℕ) (y : A.M.F) (δ : ℝ)
    (h : ∀ a : Fin n → ℤ, (∀ l, |a l| ≤ 2 * (2 * R + 1) ^ (n + 1)) →
      dist y (A.mv (π (s (g *ᵥ fun l => a l))) y) ≤ δ) :
    ∃ κ : A.M.F, dist y κ ≤ δ ∧ ∑ a : Fin n → Fin (2 * R + 1),
      dist κ (A.mv (π (s (g *ᵥ fun l => ((((a l : ℕ) : ℤ) - R : ℤ) : ZMod N)))) κ) ≤ n * δ := by
  have hR : R ≤ (2 * R + 1) ^ (n + 1) :=
    (show R ≤ 2 * R + 1 by omega).trans (Nat.le_self_pow (by omega) _)
  obtain ⟨κ, h₁, h₂⟩ := folnerAlmostFixedPoint_holds A.M.F n (fun a => A.mv (π (s (g *ᵥ fun l => a l))))
    (fun a => A.isometry_mv _) (fun a b x => by
      rw [← A.mv_mul, ← map_mul, ← hs, ← mulVec_add]
      congr 4
      funext l; simp) y δ ((2 * R + 1) ^ (n + 1)) R (by positivity) hR (fun a ha => h a (by exact_mod_cast ha))
  have hδ : 0 ≤ δ := dist_nonneg.trans h₁
  refine ⟨κ, dist_comm κ y ▸ h₁, (Finset.sum_le_sum fun a _ => h₂ (fun l => ((a l : ℕ) : ℤ) - R) fun l => ?_).trans ?_⟩
  · have := (a l).2
    rw [abs_le]; constructor <;> omega
  · simp only [Finset.sum_const, Finset.card_univ, card_pi, card_fin, Finset.prod_const, nsmul_eq_mul]
    push_cast
    have hp : (0 : ℝ) < (2 * R + 1) ^ n := by positivity
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), pow_succ]
    have : 0 ≤ (2 * R + 1 : ℝ) ^ n * (n * δ) := by positivity
    nlinarith
end Ops

open Ops in
theorem tower_operator_laws : OperatorProperty := by
  intro A T W n N _ ζ s f h
  have F : ∀ j, FourLaws n (N j) (s j) := fun j => fourierOperatorStatement_holds n (N j) (s j) (h j).2.1 (h j).2.2.1
  have hζ := fun j => (h j).1
  have hf := fun j => (h j).2.2.2
  have inv : Tower.Inv fun j => fourierOperator₂ (ζ j) (s j) (f j) := .of_forall fun j =>
    ⟨⟨_, _, (fourierOperator_mul_inv (F j) (hζ j) (hf j)).1, (fourierOperator_mul_inv (F j) (hζ j) (hf j)).2⟩, rfl⟩
  have hσ : ∀ (S : T.Sight) j p, IsPrimitiveRoot (S.σ j p (ζ j)) (N j) := fun S j p =>
    (hζ j).map_of_injective (S.σ j p).injective
  refine ⟨inv, fun k => ⟨invertible_translationMatrix F k, ?_⟩, fun q₁ q₂ C hq => ?_, fun S V v Bad ν hν H => ?_,
    fun S V g Bad α β ν δ C R y hν hδ hy H => ?_⟩
  · exact W.op_mem _ _ _ (invertible_translationMatrix F k) (invertible_translationMatrix F fun _ => 1) (integral_translationMatrix k) (integral_translationMatrix fun _ => 1)
      (.of_forall fun j => by rw [← ((F j).prm_mul _ _ _).1, one_mul])
  · have h₂ : ∀ j x, q₂ j x ≠ 0 := fun j x e => hf j x (by rw [((hq j).2 x).1, e, div_zero])
    refine W.op_mem _ _ _ inv (.of_forall fun j => ?_)
      (integral_smul_fourierOperator F hζ q₁ C (fun j => (hq j).1) fun j x => ⟨((hq j).2 x).2.1, fun τ => (((hq j).2 x).2.2.2 τ).1⟩)
      (integral_smul_fourierOperator F hζ q₂ C (fun j => (hq j).1) fun j x => ⟨((hq j).2 x).2.2.1, fun τ => (((hq j).2 x).2.2.2 τ).2⟩)
      (.of_forall fun j => ?_)
    · have hN : ((N j : T.L j) ^ n) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne _))
      obtain ⟨e₁, e₂⟩ := fourierOperator_mul_inv (F j) (hζ j) (h₂ j)
      refine ⟨⟨_, ((N j : T.L j) ^ n)⁻¹ • fourierOperator₂ (ζ j) (s j) (q₂ j)⁻¹, ?_, ?_⟩, rfl⟩
      · rw [smul_mul_smul_comm, e₁, mul_inv_cancel₀ hN, one_smul]
      · rw [smul_mul_smul_comm, e₂, inv_mul_cancel₀ hN, one_smul]
    · rw [smul_mul_assoc, ← (F j).mul (hζ j)]
      congr 2
      funext x
      rw [Pi.mul_apply, ((hq j).2 x).1, mul_div_cancel₀ _ (h₂ j x)]
  · exact V.off_red _ _ (tame_translationMatrix F _) inv (off_fourierOperator F (hσ S) (fun j => (H j).1) hν (fun j p => ((H j).2 p).1)
      (f := fun j p => chr (S.σ j p (ζ j)) (v j p)) (f' := fun j p => S.σ j p ∘ f j)
      (fun j p x hx => norm_sub_rev (S.σ j p (f j x)) _ ▸ ((H j).2 p).2 x hx)
      (fun j p => ((F j).chr (hσ S j p) _).symm) fun j p => (F j).map _ _ _)
  · have hN := fun j => (H j).1
    have hB := fun j p => ((H j).2 p).1
    have hG := fun j p => ((H j).2 p).2.1
    choose κ hκ hκ' using fun j p => exists_kappa (T.π j) (h j).2.1 (g j p) (R j) (y j p) (δ j) ((H j).2 p).2.2.2.2
    have near := mean_zero hδ fun j p => ⟨dist_nonneg, hκ j p⟩
    have lκ := V.low_near y κ hy near
    have eκ : V.fam y = V.fam κ := by
      simpa using tendsto_nhds_unique (V.low_dist y κ hy lκ) near
    have et : ∀ j, C * S.s.et j ≤ |C| * S.s.et j ∧ 0 ≤ |C| * S.s.et j := fun j => by
      have := S.s.et_ge j
      exact ⟨mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith), by positivity⟩
    let f₀ : ∀ j, S.P j → (Fin n → ZMod (N j)) → ℂ := fun j p x => if x ∈ Bad j p then 1 else S.σ j p (f j x)
    let β₀ : ∀ j, S.P j → (Fin n → ZMod (N j)) → ℂ := fun j p x => if x ∈ Bad j p then 1 else β j p x
    have bf : ∀ j p x, f₀ j p x ≠ 0 ∧ |Real.log ‖f₀ j p x‖| ≤ |C| * S.s.et j := fun j p x => by
      simp only [f₀]
      split_ifs with hx
      · simpa using (et j).2
      · exact ⟨(map_ne_zero _).2 (hf j x), (hG j p x hx).2.2.2.trans (et j).1⟩
    have bβ : ∀ j p x, β₀ j p x ≠ 0 ∧ |Real.log ‖β₀ j p x‖| ≤ |C| * S.s.et j := fun j p x => by
      simp only [β₀]
      split_ifs with hx
      · simpa using (et j).2
      · exact ⟨(hG j p x hx).2.2.1, (hG j p x hx).2.1.trans (et j).1⟩
    have tf := tame_fourierOperator F (hσ S) hN (abs_nonneg C) bf
    have tβ := tame_fourierOperator F (hσ S) hN (abs_nonneg C) bβ
    have tα := tame_fourierOperator F (hσ S) hN (f := fun j p => f₀ j p * β₀ j p) (C := 2 * |C|) (by positivity) fun j p x => by
      refine ⟨mul_ne_zero (bf j p x).1 (bβ j p x).1, ?_⟩
      rw [Pi.mul_apply, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (bf j p x).1) (norm_ne_zero_iff.2 (bβ j p x).1)]
      linarith [abs_add_le (Real.log ‖f₀ j p x‖) (Real.log ‖β₀ j p x‖), (bf j p x).2, (bβ j p x).2]
    have fix : ∀ φ φ₀ : ∀ j, S.P j → (Fin n → ZMod (N j)) → ℂ,
        Tame (S := S) (fun j p => fourierOperator₂ (S.σ j p (ζ j)) (s j) (φ₀ j p)) → (∀ j p, ∀ x ∉ Bad j p, φ₀ j p x = φ j p x) →
        (∀ j p, IsNearCharacterSum (S.σ j p (ζ j)) (g j p) (S.s.r j) (R j) (φ j p)) →
        V.act (fun j p => fourierOperator₂ (S.σ j p (ζ j)) (s j) (φ₀ j p)) (V.fam κ) = V.fam κ := fun φ φ₀ tφ e hb => by
      choose c hc using hb
      refine V.off_fam _ (fun j => Fin n → Fin (2 * R j + 1))
        (fun j p a => s j (g j p *ᵥ fun l => ((((a l : ℕ) : ℤ) - R j : ℤ) : ZMod (N j)))) c κ tφ
        (off_fourierOperator F (hσ S) hN hν hB (f := φ₀) (fun j p x hx => by rw [e j p x hx]; exact hc j p x)
          (fun _ _ => rfl) fun j p => ?_) lκ
        (mean_zero (d := fun j => n * δ j) (by simpa using hδ.const_mul (n : ℝ)) fun j p =>
          ⟨Finset.sum_nonneg fun _ _ => dist_nonneg, hκ' j p⟩)
      rw [(F j).sum]
      simp only [(F j).chr (hσ S j p)]
    have fβ := fix β β₀ tβ (fun j p x hx => if_neg hx) fun j p => ((H j).2 p).2.2.2.1
    have fα := fix α _ tα (fun j p x hx => by
      simp only [Pi.mul_apply, f₀, β₀, if_neg hx]
      rw [mul_comm]; exact (hG j p x hx).1) fun j p => ((H j).2 p).2.2.1
    rw [V.act_mul _ _ _ tf tβ (.of_forall fun j p => (F j).mul (hσ S j p) _ _), fβ] at fα
    refine ⟨_, (V.act_iso _ tf).1, by simpa using (V.act_iso _ tf).2 0 0, eκ ▸ fα, ?_⟩
    exact V.off_red _ _ tf inv (off_fourierOperator F (hσ S) hN hν hB (f := f₀) (f' := fun j p => S.σ j p ∘ f j)
      (fun j p x hx => by simp [f₀, hx, Real.exp_nonneg]) (fun _ _ => rfl) fun j p => (F j).map _ _ _)

end HeightLimitLattices
