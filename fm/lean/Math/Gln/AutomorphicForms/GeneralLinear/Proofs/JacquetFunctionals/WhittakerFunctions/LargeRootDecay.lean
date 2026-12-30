import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.WhittakerFunctions.SimpleRootNorms

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetWhittakerGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem y_ent {t : Fin n → 𝕜ˣ} {o : GL (Fin n) 𝕜} {C : ℝ} (ho : HasEntriesBoundedBy C o) (i : Fin n) (hi : i.val + 1 < n)
    (h : i ≠ ⟨i.val + 1, hi⟩) (x0 : 𝕜) (a b : Fin n) :
    ‖(((dg t * o)⁻¹ * uu i ⟨i.val + 1, hi⟩ h x0 * (dg t * o)).val - 1) a b‖ ≤ C ^ 2 * ‖x0‖ / ‖(rt t i).val‖ := by
  rw [conj_ent, dgo_inv, dgo_val, norm_simpleRoot t i hi]
  simp only [norm_mul, Units.val_inv_eq_inv_val, norm_inv]
  have hp : 0 < ‖(t i).val‖ := norm_pos_iff.2 (t i).ne_zero
  have hq : 0 < ‖(t ⟨i.val + 1, hi⟩).val‖ := norm_pos_iff.2 (t _).ne_zero
  have h1 := (ho a i).2
  have h2 := (ho ⟨i.val + 1, hi⟩ b).1
  have key : ‖o.inv a i‖ * ‖o.val ⟨i.val + 1, hi⟩ b‖ ≤ C ^ 2 := by
    rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  calc ‖o.inv a i‖ * ‖(t i).val‖⁻¹ * ‖x0‖ * (‖(t ⟨i.val + 1, hi⟩).val‖ * ‖o.val ⟨i.val + 1, hi⟩ b‖)
        = (‖o.inv a i‖ * ‖o.val ⟨i.val + 1, hi⟩ b‖) * (‖x0‖ * ‖(t ⟨i.val + 1, hi⟩).val‖ / ‖(t i).val‖) := by
          field_simp
    _ ≤ C ^ 2 * (‖x0‖ * ‖(t ⟨i.val + 1, hi⟩).val‖ / ‖(t i).val‖) := mul_le_mul_of_nonneg_right key (by positivity)
    _ = C ^ 2 * ‖x0‖ / (‖(t i).val‖ * ‖(t ⟨i.val + 1, hi⟩).val‖⁻¹) := by field_simp

theorem bound_iterate (k1d : InducedSpaceStability) {P : List CharacterEntry} (A δ : ℕ → ℝ)
    (hAδ : ∀ N, 0 < δ N ∧ ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) P, ∀ B (y : GL (Fin n) 𝕜) (ε : ℝ),
      0 ≤ ε → ε ≤ δ N → (∀ a b, ‖(y.val - 1) a b‖ ≤ ε) → PBk (N + 1) f B →
        PBk N (fun x : GL (Fin n) 𝕜 => f (x * y) - f x) (A N * ε * B))
    (y : GL (Fin n) 𝕜) (ε : ℝ) (hε : 0 ≤ ε) (hy : ∀ a b, ‖(y.val - 1) a b‖ ≤ ε) :
    ∀ m N0 (f : GL (Fin n) 𝕜 → ℂ) B, (∀ k < m, ε ≤ δ (N0 + k)) → f ∈ NormalisedPrincipalSeries P → PBk (N0 + m) f B →
      PBk N0 ((RightDifference y)^[m] f) ((∏ k ∈ Finset.range m, A (N0 + k)) * ε ^ m * B) := by
  intro m
  induction m with
  | zero => intro N0 f B _ _ h; simpa using h
  | succ m ih =>
    intro N0 f B hδ hf h
    rw [Function.iterate_succ_apply]
    have h1 : PBk (N0 + m) (RightDifference y f) (A (N0 + m) * ε * B) :=
      (hAδ (N0 + m)).2 f hf B y ε hε (hδ m (Nat.lt_succ_self m)) hy h
    have h2 := ih N0 (RightDifference y f) _ (fun k hk => hδ k (Nat.lt_succ_of_lt hk)) (V_D k1d hf y) h1
    rw [Finset.prod_range_succ, pow_succ]
    exact PBk_mono_bound h2 (le_of_eq (by ring))

theorem l_iter (k1d : InducedSpaceStability) {P : List CharacterEntry} {c : 𝕜} {l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ}
    (hl : ∀ f ∈ NormalisedPrincipalSeries P, ∀ y, Uni y → l (fun x => f (x * y)) = ek (c * SymmetricFunctions.sup 0 y) * l f) {u : GL (Fin n) 𝕜} (hu : Uni u) :
    ∀ m, ∀ G ∈ NormalisedPrincipalSeries P, l ((RightDifference u)^[m] G) = (ek (c * SymmetricFunctions.sup 0 u) - 1) ^ m * l G := by
  intro m
  induction m with
  | zero => intro G _; simp
  | succ m ih =>
    intro G hG
    rw [Function.iterate_succ_apply']
    have hH := V_iter k1d hG u m
    have : RightDifference u ((RightDifference u)^[m] G) = (fun x => ((RightDifference u)^[m] G) (x * u)) - (RightDifference u)^[m] G := rfl
    rw [this, map_sub, hl _ hH u hu, ih G hG, pow_succ]
    ring

def x0 (c : 𝕜) : 𝕜 := ((1 / (2 * dd 𝕜) : ℝ) : 𝕜) * c⁻¹

theorem ek_mul_x0_eq_neg_one {c : 𝕜} (hc : c ≠ 0) : ek (c * x0 c) = -1 := by
  have d0 : (dd 𝕜 : ℂ) ≠ 0 := by
    have : 0 < dd 𝕜 := Module.finrank_pos
    exact_mod_cast this.ne'
  have e : c * x0 c = ((1 / (2 * dd 𝕜) : ℝ) : 𝕜) := by rw [x0]; field_simp
  rw [ek, e, RCLike.ofReal_re]
  have : (2 * Real.pi * I * dd 𝕜 * ((1 / (2 * dd 𝕜) : ℝ) : ℂ)) = Real.pi * I := by push_cast; field_simp
  rw [this, Complex.exp_pi_mul_I]

theorem additiveCharacter_norm (w : 𝕜) : ‖ek w‖ = 1 := by
  have : (2 * Real.pi * I * dd 𝕜 * (RCLike.re w : ℝ) : ℂ) = ((2 * Real.pi * dd 𝕜 * RCLike.re w : ℝ) : ℂ) * I := by push_cast; ring
  rw [ek, this, Complex.norm_exp_ofReal_mul_I]

theorem core_large (k1d : InducedSpaceStability) {P : List CharacterEntry} {c : 𝕜} (hc : c ≠ 0) {l : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] ℂ} {f : GL (Fin n) 𝕜 → ℂ} (hf : f ∈ NormalisedPrincipalSeries P)
    (hl : ∀ f ∈ NormalisedPrincipalSeries P, ∀ y, Uni y → l (fun x => f (x * y)) = ek (c * SymmetricFunctions.sup 0 y) * l f) {N0 r : ℕ} {A0 : ℝ}
    (h0 : ∀ G ∈ NormalisedPrincipalSeries P, ∀ B, PBk N0 G B → ∀ (g : GL (Fin n) 𝕜) (C : ℝ), 1 ≤ C → HasEntriesBoundedBy C g → ‖l (fun x => G (x * g))‖ ≤ A0 * B * C ^ r)
    (A δ : ℕ → ℝ)
    (hAδ : ∀ N, 0 < δ N ∧ ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) P, ∀ B (y : GL (Fin n) 𝕜) (ε : ℝ),
      0 ≤ ε → ε ≤ δ N → (∀ a b, ‖(y.val - 1) a b‖ ≤ ε) → PBk (N + 1) f B →
        PBk N (fun x : GL (Fin n) 𝕜 => f (x * y) - f x) (A N * ε * B))
    (t : Fin n → 𝕜ˣ) (o : GL (Fin n) 𝕜) {C1 : ℝ} (hC1 : 1 ≤ C1) (ho : HasEntriesBoundedBy C1 o) (i : Fin n) (hi : i.val + 1 < n)
    (m : ℕ) {Bm : ℝ} (hBm : PBk (N0 + m) f Bm) (hδ : ∀ k < m, C1 ^ 2 * ‖x0 c‖ / ‖(rt t i).val‖ ≤ δ (N0 + k)) :
    ‖l (fun x => f (x * (dg t * o)))‖ * 2 ^ m ≤
      A0 * ((∏ k ∈ Finset.range m, A (N0 + k)) * (C1 ^ 2 * ‖x0 c‖ / ‖(rt t i).val‖) ^ m * Bm) * (C1 * hgt t) ^ r := by
  have hne : i ≠ ⟨i.val + 1, hi⟩ := fun e => by
    have := congrArg Fin.val e; simp at this
  have hlt : i < ⟨i.val + 1, hi⟩ := by rw [Fin.lt_def]; exact Nat.lt_succ_self _
  have hu : Uni (uu i ⟨i.val + 1, hi⟩ hne (x0 c)) := unipotent_elementaryMatrix hlt _
  have hsup : SymmetricFunctions.sup 0 (uu i ⟨i.val + 1, hi⟩ hne (x0 c)) = x0 c := superdiagonalSum_elementaryMatrix rfl hne _
  have hgy : (dg t * o) * ((dg t * o)⁻¹ * uu i ⟨i.val + 1, hi⟩ hne (x0 c) * (dg t * o)) =
      uu i ⟨i.val + 1, hi⟩ hne (x0 c) * (dg t * o) := by group
  have hε0 : 0 ≤ C1 ^ 2 * ‖x0 c‖ / ‖(rt t i).val‖ := by positivity
  have hH := bound_iterate k1d A δ hAδ _ _ hε0 (y_ent ho i hi hne (x0 c)) m N0 f Bm hδ hf hBm
  have hHV := V_iter k1d hf ((dg t * o)⁻¹ * uu i ⟨i.val + 1, hi⟩ hne (x0 c) * (dg t * o)) m
  have hg : HasEntriesBoundedBy (C1 * hgt t) (dg t * o) := Bn_mul_hgt_dg_mul ho (by linarith)
  have hCg : 1 ≤ C1 * hgt t := one_le_mul_of_one_le_of_one_le hC1 (one_le_torusHeight₂ t)
  have h5 := h0 _ hHV _ hH _ _ hCg hg
  rw [← iterate_Dl_comp_mul_right hgy f m, l_iter k1d hl hu m _ (V_tr k1d hf _)] at h5
  simp only [hsup, ek_mul_x0_eq_neg_one hc, norm_mul, norm_pow] at h5
  have e2 : ‖(-1 - 1 : ℂ)‖ = 2 := by norm_num
  rw [e2, mul_comm] at h5
  exact h5

end GeneralLinearForms.Proofs₂.JacquetWhittakerGrowth
