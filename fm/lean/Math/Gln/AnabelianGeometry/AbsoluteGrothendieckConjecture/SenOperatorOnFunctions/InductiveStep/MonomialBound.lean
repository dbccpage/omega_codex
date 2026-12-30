import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.InductiveStepBounds
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem step_zero (x : ℂ_[p]) (K : ℝ) (h : ∀ k : ℕ, ‖x‖ ≤ K * ((p : ℝ)⁻¹) ^ k) : x = 0 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have ht : Tendsto (fun k : ℕ => K * ((p : ℝ)⁻¹) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 (by positivity))
      (inv_lt_one_of_one_lt₀ hp)).const_mul K
  exact norm_le_zero_iff.1 (ge_of_tendsto' ht h)

theorem step_real (R a K : ℝ) (n s : ℕ) (hR0 : 0 < R) (hR1 : R ≤ 1) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hn : n ≤ s) : (R⁻¹ * a + n) ^ n * (K * R ^ (s + 1)) ≤ (a + n) ^ n * K * R := by
  have hRi : 1 ≤ R⁻¹ := one_le_inv₀ hR0 |>.2 hR1
  have h1 : R⁻¹ * a + n ≤ R⁻¹ * (a + n) := by
    have : (n : ℝ) ≤ R⁻¹ * n := le_mul_of_one_le_left (Nat.cast_nonneg _) hRi
    linarith
  have h2 : (R⁻¹ * a + n) ^ n ≤ (R⁻¹) ^ n * (a + n) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 n
  have h3 : R ^ (s + 1) = R ^ n * R ^ (s + 1 - n) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
  have h4 : R ^ (s + 1 - n) ≤ R := pow_le_of_le_one hR0.le hR1 (by omega)
  have h5 : (R⁻¹) ^ n * R ^ n = 1 := by rw [← mul_pow, inv_mul_cancel₀ hR0.ne', one_pow]
  calc (R⁻¹ * a + n) ^ n * (K * R ^ (s + 1)) ≤ ((R⁻¹) ^ n * (a + n) ^ n) * (K * R ^ (s + 1)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ((R⁻¹) ^ n * R ^ n) * ((a + n) ^ n * K * R ^ (s + 1 - n)) := by rw [h3]; ring
    _ = (a + n) ^ n * K * R ^ (s + 1 - n) := by rw [h5, one_mul]
    _ ≤ (a + n) ^ n * K * R := mul_le_mul_of_nonneg_left h4 (by positivity)

theorem norm_fallingFactorial_apply_le {X : Type} (T : Module.End ℂ_[p] (X → ℂ_[p])) (S : Submodule ℂ_[p] (X → ℂ_[p]))
    (hS : ∀ g ∈ S, T g ∈ S) (A : ℝ) (hA : 0 ≤ A)
    (hT : ∀ g ∈ S, ∀ C : ℝ, (∀ y, ‖g y‖ ≤ C) → ∀ y, ‖T g y‖ ≤ A * C) (g : X → ℂ_[p]) (hg : g ∈ S)
    (C : ℝ) (hC : 0 ≤ C) (hgC : ∀ y, ‖g y‖ ≤ C) :
    ∀ n : ℕ, PP T n g ∈ S ∧ ∀ y, ‖PP T n g y‖ ≤ (A + n) ^ n * C := by
  intro n
  induction n with
  | zero => exact ⟨by simpa [PP] using hg, fun y => by simpa [PP] using hgC y⟩
  | succ n ih =>
    obtain ⟨hm, hb⟩ := ih
    have hPP : PP T (n + 1) g = T (PP T n g) - n • PP T n g := by
      simp only [PP, Module.End.mul_apply, LinearMap.sub_apply, Module.End.natCast_apply]
    refine ⟨?_, fun y => ?_⟩
    · rw [hPP]
      exact S.sub_mem (hS _ hm) (nsmul_mem hm n)
    · rw [hPP, Pi.sub_apply, Pi.smul_apply]
      have h1 := hT _ hm _ hb y
      have h2 : ‖n • PP T n g y‖ ≤ n * ((A + n) ^ n * C) :=
        le_trans norm_nsmul_le (mul_le_mul_of_nonneg_left (hb y) (Nat.cast_nonneg _))
      calc ‖T (PP T n g) y - n • PP T n g y‖ ≤ ‖T (PP T n g) y‖ + ‖n • PP T n g y‖ := norm_sub_le _ _
        _ ≤ A * ((A + n) ^ n * C) + n * ((A + n) ^ n * C) := add_le_add h1 h2
        _ = (A + n) ^ (n + 1) * C := by ring
        _ ≤ (A + ((n + 1 : ℕ) : ℝ)) ^ (n + 1) * C :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _) hC

theorem step_list_bound {X : Type} (P : ℕ → X → Prop) (r : ℕ → ℝ) (hr : ∀ k, 0 ≤ r k) :
    ∀ l : List (X → ℂ_[p]), (∀ φ ∈ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ k v, P k v → ‖φ v‖ ≤ C * r k) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k v, P k v → ‖l.prod v‖ ≤ C * r k ^ l.length
  | [], _ => ⟨1, zero_le_one, fun k v _ => by simp⟩
  | φ :: l, h => by
    obtain ⟨C1, hC1, h1⟩ := h φ List.mem_cons_self
    obtain ⟨C2, hC2, h2⟩ := step_list_bound P r hr l (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))
    refine ⟨C1 * C2, mul_nonneg hC1 hC2, fun k v hv => ?_⟩
    rw [List.prod_cons, Pi.mul_apply, norm_mul, List.length_cons, pow_succ]
    calc ‖φ v‖ * ‖l.prod v‖ ≤ (C1 * r k) * (C2 * r k ^ l.length) :=
          mul_le_mul (h1 k v hv) (h2 k v hv) (norm_nonneg _) (mul_nonneg hC1 (hr k))
      _ = C1 * C2 * (r k ^ l.length * r k) := by ring

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)

theorem step_hom_bound (hSM : HomSmallOnLevel p) (hC : Ctx p ρ) (V : Subgroup F) (hV : IsOpen (V : Set F))
    (φ : V → ℂ_[p]) (hφ : isContinuousHomToCp p V φ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V),
      (∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v) → ‖φ v‖ ≤ C * ((p : ℝ)⁻¹) ^ k := by
  obtain ⟨C, hC0, h⟩ := hSM H0 F ρ hC V hV φ hφ
  refine ⟨C, hC0, fun k v hv => ?_⟩
  have := h k v hv
  rwa [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, ← inv_pow] at this

theorem step_mon_bound (hSM : HomSmallOnLevel p) (hC : Ctx p ρ) (V : Subgroup F) (hV : IsOpen (V : Set F))
    (t : ℕ × ℕ) (M : V → ℂ_[p]) (hM : M ∈ Mon p ρ V t) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V),
      (∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v) → ‖M v‖ ≤ C * (((p : ℝ)⁻¹) ^ k) ^ (t.1 + t.2) := by
  obtain ⟨l0, l1, hl0, hl1, h0, h1, rfl⟩ := hM
  have hb : ∀ (l : List (V → ℂ_[p])) (w : ℤ), (∀ φ ∈ l, φ ∈ HomsOfWeight₂ p ρ V w) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (v : V), (∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v) →
        ‖l.prod v‖ ≤ C * (((p : ℝ)⁻¹) ^ k) ^ l.length := fun l w hl =>
    step_list_bound p (fun (k : ℕ) (v : V) => ∀ l, IsHom p V l → (p : ℤ_[p]) ^ k ∣ l v)
      (fun k => ((p : ℝ)⁻¹) ^ k) (fun k => by positivity) l (fun φ hφ => by
        obtain ⟨H, -, -, hE⟩ := hl φ hφ
        exact step_hom_bound p ρ hSM hC V hV φ hE.1)
  obtain ⟨C0, hC0, hb0⟩ := hb l0 0 h0
  obtain ⟨C1, hC1, hb1⟩ := hb l1 1 h1
  refine ⟨C0 * C1, mul_nonneg hC0 hC1, fun k v hv => ?_⟩
  rw [Pi.mul_apply, norm_mul, pow_add, ← hl0, ← hl1]
  calc ‖l0.prod v‖ * ‖l1.prod v‖ ≤ (C0 * (((p : ℝ)⁻¹) ^ k) ^ l0.length) *
        (C1 * (((p : ℝ)⁻¹) ^ k) ^ l1.length) :=
      mul_le_mul (hb0 k v hv) (hb1 k v hv) (norm_nonneg _) (mul_nonneg hC0 (by positivity))
    _ = _ := by ring
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.InductiveStepBounds
