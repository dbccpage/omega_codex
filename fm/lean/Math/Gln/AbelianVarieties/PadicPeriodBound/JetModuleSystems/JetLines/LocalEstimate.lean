import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetLines.Shifts


open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
namespace Vb
open Cu FiniteVariables
theorem cone {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {u P f s s' : X} {B ι : ℝ} (hu : nrm u ≤ 3 * B) (hf : nrm f ≤ B) (hs : nrm s ≤ B)
    (a : ip f s = nrm s ^ 2) (a' : ip f s' = nrm s' ^ 2) (i : ip u s' ≤ ι) :
    dist P s ^ 2 ≤ dist u P ^ 2 + (nrm f ^ 2 - nrm s ^ 2 - nrm s' ^ 2) + 2 * ι + 12 * B * dist P f + dist P f ^ 2 := by
  have b₁ := dist_sq_eq f s
  have b₂ := dist_sq_eq f s'
  have b₃ := dist_sq_eq u f
  have b₄ := product_sub_product_le u f s'
  have c₁ : dist u f ≤ 4 * B := (dist_triangle_right u f 0).trans (by unfold nrm at *; linarith)
  have c₂ : dist f s ≤ 2 * B := (dist_triangle_right f s 0).trans (by unfold nrm at *; linarith)
  have e0 := dist_nonneg (x := P) (y := f)
  have d₁ := pow_le_pow_left₀ dist_nonneg (dist_triangle P f s) 2
  have d₂ := mul_le_mul_of_nonneg_left (dist_triangle u P f) (dist_nonneg (x := u) (y := f))
  nlinarith [sq_nonneg (nrm u - dist f s'), sq_nonneg (dist u f - dist u P), mul_le_mul_of_nonneg_left c₁ e0, mul_le_mul_of_nonneg_left c₂ e0]
variable {A : Arith} {q : Nat.Primes} {𝒥 : Jets (p := q.1) (A.res q) 1 (1 / 8) (AbuttingWindows q.1)} (hZ : JetSumStatement) {E : NameSampleSpace → ZMod (q.1 ^ 1)}
theorem un1 {Γ : Type} [Fintype Γ] {E : NameSampleSpace → Γ} (u : JetTheory.Unif E) {_ : Fintype (Unit → Γ)} : JetTheory.Unif fun ω (_ : Unit) => E ω :=
  unif_equiv u (Equiv.funUnique Unit _).symm
include hZ
theorem inner_singleJetSum_eq_windowMass (u : JetTheory.Unif E) {a b a' b' : ℝ} (h : 2 * b ≤ q.1) : ip (z1 𝒥 a b 1 E) (z1 𝒥 a' b' 1 E) = om (max a a') (min b b') := by
  simpa [z1] using (hZ.2 _ _ _ 𝒥 a b).gram (fun _ : Unit => 1) (fun _ => 1) (fun _ => E) a' b' (un1 u) (fun _ => ⟨le_rfl, le_rfl⟩) h
theorem z_nrm (u : JetTheory.Unif E) (a b : ℝ) {B : ℝ} (B0 : 0 ≤ B) (h : Real.log q.1 ≤ B ^ 2) : nrm (z1 𝒥 a b 1 E) ≤ B ∧ (z1 𝒥 a b 1 E).mean = 0 :=
  have k := (hZ.2 _ _ _ 𝒥 a b).nrm_le (fun _ : Unit => 1) (fun _ => E) (un1 u)
  ⟨(abs_le_of_sq_le_sq' (k.1.trans (by simpa using h)) B0).2, k.2.1⟩
theorem z_hat {E' m} (u : JetTheory.Unif E) (u' : JetTheory.Unif E') (h : pr (fun ω => E ω ≠ E' ω) ≤ m) (hm : 16 * (2 * √m + m * Real.log q.1) ≤ 1) (a b : ℝ) :
    dist (z1 𝒥 a b 1 E) (z1 𝒥 a b 1 E') ≤ 1 :=
  (abs_le_of_sq_le_sq' (((hZ.2 _ _ _ 𝒥 a b).hat 1 E E' m u u' h).trans (by simpa using hm)) zero_le_one).2
theorem loc (hT : BasicLawsStatement) {J n l ν ν' : ℕ} {E : Option (Fin J) → NameSampleSpace → ZMod (q.1 ^ 1)} (u : JetTheory.Unif fun ω α => E α ω) {g : Fin J → ℕ → Ren}
    {m a₀ a' a b ε R η δ B : ℝ} (hg : ∀ i (s d : ℕ), s ≤ n + l + 1 →
      pr (fun ω => variableMap₂ (g i s) (fun ω => E none ω + (d : ℤ) * E (some i) ω) ω ≠ E none ω + ((s + d : ℕ) : ℤ) * E (some i) ω) ≤ m)
    (hm : 16 * (2 * √m + m * Real.log q.1) ≤ 1) (hq : n + l + 1 < q.1) (ln : l ≤ n) (J0 : 0 < J)
    (c₁ : ∀ E E', JetTheory.Unif (pair E E') → Cv1 (fun s => zt 𝒥 a b ![1, 1 - 1] ![fun ω => E ω + s * E' ω, E']) ν (l + 1) ε R ∧
      Cv1 (fun s => zt 𝒥 a₀ a' ![1, 1 - 1] ![fun ω => E ω + s * E' ω, E']) ν' 1 ε R)
    (k₁ : 2 * ν ≤ η * (n + 1)) (k₂ : 3 * ν' ≤ η * (l + 1)) (hδ : ε + R * √η + 2 ≤ δ) (δ0 : 0 ≤ δ) (B0 : 0 ≤ B) (hB : Real.log q.1 ≤ B ^ 2)
    (w₀ : 2 ≤ a₀) (w₁ : a₀ ≤ a') (w₂ : a' ≤ a) (w₃ : a ≤ b) (w₄ : 2 * b ≤ q.1) :
    (∀ i, md n l (g i) (z1 𝒥 a b 1 (E none)) ≤ δ) ∧ ∀ (x P : (A.res q).M.F) (d : ℝ), (∀ i, md n l (g i) x ≤ d) → nrm x ≤ 3 * B →
      dist P (z1 𝒥 a b 1 (E none)) ^ 2 ≤ dist x P ^ 2 + (Real.log (a / a') + 3) + 2 * (3 * B * B / √J + d * B + 3 * B * δ) +
        12 * B * dist P (z1 𝒥 a₀ b 1 (E none)) + dist P (z1 𝒥 a₀ b 1 (E none)) ^ 2 := by
  have hK := kb (q := q) (m := n + l) (by omega)
  have u₀ := (unif_pi_iff.1 u).1 none
  have up : ∀ i, JetTheory.Unif (pair (E none) (E (some i))) := fun i => u.comp (balanced_hom
    ((Pi.evalAddMonoidHom _ none).prod (Pi.evalAddMonoidHom _ (some i))) fun y => ⟨fun α => α.elim y.1 fun _ => y.2, rfl⟩)
  have u₂ : ∀ i (s : ℤ), JetTheory.Unif fun ω α => (![fun ω => E none ω + s * E (some i) ω, E (some i)] : Fin 2 → NameSampleSpace → _) α ω := fun i s => by
    obtain ⟨x, y, i⟩ := unif_pair_iff.1 (up i)
    have := i.shear x fun c => Equiv.addRight (s * c)
    convert unif_equiv (unif_pair_iff.2 ⟨this.1, y, this.2⟩) (finTwoArrowEquiv _).symm using 2 with ω
    ext α; fin_cases α <;> rfl
  have u₁ := fun i s => (unif_pi_iff.1 (u₂ i s)).1 0
  let z := fun a b i (s : ℤ) => z1 𝒥 a b 1 fun ω => E none ω + s * E (some i) ω
  have ze : ∀ a b i, (fun s : ℤ => zt 𝒥 a b ![1, 1 - 1] ![fun ω => E none ω + s * E (some i) ω, E (some i)]) = z a b i := fun a b i => funext fun s =>
    (hZ.2 _ _ _ 𝒥 a b).sub ⟨fun _ : Unit => 0, fun _ _ _ => rfl⟩ _ _ (by convert u₂ i s using 1) fun α h => by fin_cases α; exacts [⟨(), rfl⟩, (h rfl).elim]
  have z0 : ∀ a b i, z a b i 0 = z1 𝒥 a b 1 (E none) := fun a b i => by simp [z]
  have hz : ∀ a b i (s d : ℕ), s ≤ n + l + 1 → dist (g i s • z a b i d) (z a b i (s + d : ℕ)) ≤ 1 := fun a b i s d h => by
    have := (hZ.2 _ _ _ 𝒥 a b).eqv (fun _ : Unit => 1) (fun _ ω => E none ω + (d : ℤ) * E (some i) ω) (g i s) (un1 (u₁ i d))
    exact (congrArg (dist · _) this).trans_le (z_hat hZ ((u₁ i d).variableMap₃ _) (u₁ i _) (hg i s d h) hm a b)
  refine ⟨fun i => z0 a b i ▸ (meanDeviation_le (hT _ _) hK (hz a b i) (ze a b i ▸ (c₁ _ _ (up i)).1) k₁).trans (by linarith), fun x P d hd hx => ?_⟩
  have x0 := nrm_nonneg x
  have j0 : (0 : ℝ) < J := Nat.cast_pos.2 J0
  have sm : ∀ y : JetLineIndex n l, ∑ i, ip x (z a₀ a' i (y.2 + 1 : ℕ)) ≤ 3 * B * (B * √J) := fun y => by
    obtain ⟨c, hc⟩ := ((ZMod.isUnit_iff_coprime (y.2 + 1) (q.1 ^ 1)).2 (Nat.Coprime.pow_right _ (Nat.coprime_of_lt_prime (Nat.succ_ne_zero _) (by have := y.2.2; omega) q.2).symm)).exists_right_inv
    have v : JetTheory.Unif fun ω i => E none ω + ((y.2 + 1 : ℕ) : ℤ) * E (some i) ω := u.comp (balanced_hom
      (AddMonoidHom.mk' (fun (e : Option (Fin J) → ZMod (q.1 ^ 1)) i => e none + ((y.2 + 1 : ℕ) : ℤ) * e (some i)) fun _ _ => funext fun _ => by simp; ring)
      fun y => ⟨fun α => α.elim 0 fun i => c * y i, funext fun i => by
        change 0 + _ * (c * _) = _; rw [← mul_assoc, Int.cast_natCast, hc, one_mul, zero_add]⟩)
    have L := hZ.2 _ _ _ 𝒥 a₀ a'
    refine (inner_finsetBoxSum x _ _).trans ((le_abs_self _).trans ((abs_coneInner_le _ _).trans (mul_le_mul hx ?_ (nrm_nonneg _) (by positivity))))
    rw [← L.split (fun _ => 1) _ (by convert v using 1)]
    refine (abs_le_of_sq_le_sq' ((L.nrm_le _ _ (by convert v using 1)).1.trans ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt j0.le, mul_comm]; simp; gcongr
  have n' := (z_nrm (𝒥 := 𝒥) hZ u₀ a₀ a' B0 hB).1
  have ii : ip x (z1 𝒥 a₀ a' 1 (E none)) ≤ 3 * B * B / √J + d * B + 3 * B * δ := by
    have s := Finset.sum_le_sum (s := Finset.univ) fun i _ => (z0 a₀ a' i ▸ inner_le_mean_add_deviation (hT _ _) hK (hz a₀ a' i) (ze a₀ a' i ▸ (c₁ _ _ (up i)).2) ln k₂ x).trans
      (add_le_add (add_le_add_right (mul_le_mul (hd i) n' (nrm_nonneg _) (dist_nonneg.trans (hd i))) _)
        ((mul_le_mul_of_nonneg_left (show _ ≤ δ by linarith) x0).trans (mul_le_mul_of_nonneg_right hx δ0)))
    have s' := Finset.sum_le_card_nsmul Finset.univ _ _ fun y _ => sm y
    rw [Finset.card_univ, nsmul_eq_mul, Finset.sum_comm, mul_comm, ← div_le_iff₀ (Nat.cast_pos.2 card_pos), Finset.sum_div] at s'
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    refine le_of_mul_le_mul_left ?_ j0
    have : J * (3 * B * B / √J) = 3 * B * (B * √J) := (by ring : _ = 3 * B * (B * (J / √J))).trans (by rw [Real.div_sqrt])
    linarith
  have e₁ := inner_singleJetSum_eq_windowMass (𝒥 := 𝒥) hZ u₀ (a := a₀) (a' := a₀) (b' := b) w₄
  have e₂ := inner_singleJetSum_eq_windowMass (𝒥 := 𝒥) hZ u₀ (a := a) (a' := a) (b' := b) w₄
  have e₃ := inner_singleJetSum_eq_windowMass (𝒥 := 𝒥) hZ u₀ (a := a₀) (b := a') (a' := a₀) (b' := a') (by linarith)
  rw [coneInner_self, max_self, min_self] at e₁ e₂ e₃
  refine (cone hx (z_nrm hZ u₀ a₀ b B0 hB).1 (z_nrm hZ u₀ a b B0 hB).1 (by rw [inner_singleJetSum_eq_windowMass hZ u₀ w₄, e₂, max_eq_right (w₁.trans w₂), min_self])
    (by rw [inner_singleJetSum_eq_windowMass hZ u₀ w₄, e₃, min_eq_right (w₂.trans w₃), max_self]) ii).trans ?_
  have o₁ := (abs_le.1 (hZ.1 a₀ b w₀ (by linarith))).2
  have o₂ := (abs_le.1 (hZ.1 a b (by linarith) w₃)).1
  have o₃ := (abs_le.1 (hZ.1 a₀ a' w₀ w₁)).1
  rw [Real.log_div (by linarith) (by linarith)] at o₁ o₂ o₃ ⊢
  linarith
end Vb

end JetModuleSystems.U
