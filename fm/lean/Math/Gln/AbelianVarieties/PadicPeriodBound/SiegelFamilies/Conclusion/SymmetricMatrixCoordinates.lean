import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.ChowMembership

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace Z
variable {g n : ℕ}

theorem exists_lin (g : ℕ) : ∃ (Z : Lin (dm g) g) (R : Mat ℂ g → Fin (dm g) → ℂ), Continuous R ∧ (∀ τ, R (Z τ) = τ ∧ (Z τ).IsSymm) ∧
    ∀ M : Mat ℂ g, M.IsSymm → Z (R M) = M := by
  have e : Sym2 (Fin g) ≃ Fin (dm g) := Fintype.equivFinOfCardEq (by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm])
  refine ⟨⟨⟨fun τ => of fun i j => τ (e s(i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun M k => M (e.symm k).out.1 (e.symm k).out.2,
    by fun_prop, fun τ => ⟨funext fun k => ?_, ?_⟩, fun M h => ?_⟩
  · have : s((e.symm k).out.1, (e.symm k).out.2) = e.symm k := Quot.out_eq _
    show τ (e _) = _
    rw [this, e.apply_symm_apply]
  · ext i j
    show τ (e _) = τ (e _)
    rw [Sym2.eq_swap]
  · ext i j
    have : s((s(i, j)).out.1, (s(i, j)).out.2) = s(i, j) := Quot.out_eq _
    show M (e.symm (e _)).out.1 (e.symm (e _)).out.2 = _
    rw [e.symm_apply_apply]
    rcases Sym2.eq_iff.1 this with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
    exact h.apply _ _

theorem sieg_pos {Ω : Mat ℂ g} (h : Sieg Ω) {v : Fin g → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ Ω.map im *ᵥ v := by
  simpa using h.2.dotProduct_mulVec_pos hv

theorem sieg_I : Sieg (I • (1 : Mat ℂ g)) := by
  refine ⟨isSymm_one.smul _, ?_⟩
  convert PosDef.one (n := Fin g) (R := ℝ)
  ext i j
  by_cases h : i = j <;> simp [h, one_apply]

variable {Z : Lin n g}
theorem sieg_open (s : ∀ τ, (Z τ).IsSymm) : IsOpen {τ | Sieg (Z τ)} := by
  refine isOpen_iff_mem_nhds.2 fun τ h => ?_
  obtain ⟨H, h1, h2⟩ := Sieg.exists_reg h
  have c : Continuous fun t => 2 * H * nm (Z t - Z τ) := by
    have := Z.continuous_of_finiteDimensional
    unfold nm
    fun_prop
  filter_upwards [c.continuousAt.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp [nm])] with t ht
  refine D.sieg_of (s t) fun v hv => ?_
  have := h2.near (by linarith) ht.le v
  have p : 0 < v ⬝ᵥ v := by simpa using (PosDef.one (n := Fin g) (R := ℝ)).dotProduct_mulVec_pos hv
  exact pos_of_mul_pos_left (p.trans_le this |>.trans_eq (mul_comm _ _)) (by linarith)

theorem sieg_convex (s : ∀ τ, (Z τ).IsSymm) : Convex ℝ {τ | Sieg (Z τ)} := by
  intro x hx y hy a b ha hb hab
  refine D.sieg_of (s _) fun v hv => ?_
  have e : (Z (a • x + b • y)).map im = a • (Z x).map im + b • (Z y).map im := by
    rw [map_add, Z.map_smul_of_tower, Z.map_smul_of_tower]
    ext i j
    simp
  have h1 := sieg_pos hx hv
  have h2 := sieg_pos hy hv
  rw [e, add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add] at hab
    simpa [hab] using h2
  · positivity

theorem analyticOnNhd_mvPolynomial_eval₂ {E σ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {y : E → σ → ℂ} {T : Set E} (h : ∀ i, AnalyticOnNhd ℂ (fun τ => y τ i) T)
    (P : MP σ ℂ) : AnalyticOnNhd ℂ (fun τ => MvPolynomial.eval (y τ) P) T := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simpa using hp.mul (h i)

theorem analyticOnNhd_eq_zero_of_mul_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : E → ℂ} {T : Set E} (o : IsOpen T) (c : IsPreconnected T)
    (hF : AnalyticOnNhd ℂ F T) (hG : AnalyticOnNhd ℂ G T) (h : ∀ z ∈ T, F z * G z = 0) {z} (hz : z ∈ T) (h0 : F z ≠ 0) : ∀ w ∈ T, G w = 0 := by
  refine hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero c hz ?_
  filter_upwards [o.mem_nhds hz, (hF z hz).continuousAt.eventually_ne h0] with t h1 h2
  exact (mul_eq_zero.1 (h t h1)).resolve_left h2

variable {F σ : Type} [Field F] [Fintype σ] {S S' : Set (MP σ F)}
omit [Fintype σ] in
theorem zeroSet_union_eq_of_subset_span (h : S ⊆ S') (h' : S' ⊆ Submodule.span F S) (W : Set (MP σ F)) : Zs (S ∪ W) = Zs (S' ∪ W) := by
  refine Set.ext fun x => and_congr_right fun _ => ⟨fun k f hf => hf.elim (fun hf => ?_) fun hf => k f (.inr hf), fun k f hf => k f (hf.imp_left fun a => h a)⟩
  have : Submodule.span F S ≤ LinearMap.ker (MvPolynomial.aeval x).toLinearMap := Submodule.span_le.2 fun f hf => by
    simpa using k f (.inl hf)
  simpa using this (h' hf)

theorem smoothPoint_iff_of_subset_span (h : S ⊆ S') (h' : S' ⊆ Submodule.span F S) (r x) : Smt S r x ↔ Smt S' r x := by
  let L : MP σ F →ₗ[F] σ → F := LinearMap.pi fun i => (MvPolynomial.aeval x).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap
  have e : (fun f i => MvPolynomial.eval x (MvPolynomial.pderiv i f)) = L := by
    funext f i
    simp [L]
  have : Submodule.span F S = Submodule.span F S' := le_antisymm (Submodule.span_mono h) (Submodule.span_le.2 h')
  rw [Smt, Smt, e, Submodule.span_image, Submodule.span_image, this]
end Z
end MumfordTateTateForms.LG.LevelRing
