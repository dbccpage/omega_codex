import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.NodeAlongLine

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.C ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (W2)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D : Subgroup Z.E} {χ : Z.E →* ℤ_[p]ˣ}
theorem f1_ex (sw : IsCyclotomicWeightSubgroup D χ) : ∃ σ, ¬ IsOfFinOrder (χ σ) := by
  obtain ⟨s, φ, f, -⟩ := sw.2.2.2.2.2.2.2 (fun _ => 0) (fun _ => 1) ⊤ fun i => ⟨⟨continuous_const, ⟨⊤, (inferInstance : (⊤ : Subgroup Z.E).Normal)⟩, fun _ => 0, continuousOn_const,
    eq_top_iff.2 fun y _ => by rw [Subsingleton.elim y 0]; exact zero_mem _, fun d _ => ⟨fun _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩⟩, fun e _ => ⟨1, Subsingleton.elim _ _⟩⟩
  exact ⟨s, fun q => by
    rw [log_multiplier_eq_zero_of_isOfFinOrder (fun e => (sw.2.2.2.2.2.1 e).2) (sw.2.2.2.2.2.1 s).1 q, map_zero] at f
    exact zero_ne_one f⟩
theorem exists_mul_logarithm_eq_conj_pow (hs : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) (lf : SO.LF) (hi : F.InnerOverFieldAtAllDepths) (cl : IsClosed (D : Set Z.E)) {ε ε' : Z.E} (m : ε ∈ D) (m' : ε' ∈ D) (h : ∀ k' ∈ Z.κ '' (D : Set Z.E), ∃ γ, f1S (Z.κ ε) k' γ) {μ : ℤ_[p]} (z : (μ : ℚ_[p]) ≠ 0)
    (S : f1S (Z.κ ε) (Z.κ ε') (algebraMap ℚ_[p] ℂ_[p] μ)) : ∃ (a : ℕ → ℕ) (c : Y.Q), ∀ N : OpenSubgroup Y.Q, ∀ᶠ n in atTop, ∀ y, (Z.κ ε' y)⁻¹ * (c * (Z.κ ε ^ a n) y * c⁻¹) ∈ N := by
  have hJ : ∀ e ∈ (⊤ : Subgroup Z.E), HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e _ => hs e
  have tp : ∀ e : Z.E, e ∈ (⊤ : Subgroup Z.E) := fun _ => trivial
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have ul : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ω, -, t⟩ := isCompact_univ.ultrafilter_le_nhds (u.map fun i => ε ^ μ.appr i) (by simp)
  replace t : Tendsto (fun i => ε ^ μ.appr i) u (𝓝 ω) := t
  have mω : ω ∈ D := cl.mem_of_tendsto t (.of_forall fun i => pow_mem m _)
  have fo := lf p Y (Z.κ (ε' * ω⁻¹)) (continuous_kappa Z _) fun O o => by
    obtain ⟨n, ρ, φ, K⟩ := k_ho (Z := Z) o
    replace K : layerInCoordinates O ρ φ := K
    let r : Z.E →* SenTheoryCharts.Mx (Fin n) ℚ_[p] := ρ
    have cr : Continuous r := K.1.1
    obtain ⟨A, a, b, -⟩ := K.la (hs ε⁻¹)
    obtain ⟨A', a', b', -⟩ := K.la (hs ε'⁻¹)
    obtain ⟨B, a'', -⟩ := K.la (hs ω⁻¹)
    obtain rfl : B = (μ : ℚ_[p]) • A := f1_lim (r := r) cr (t.inv.congr fun i => (inv_pow _ _).symm) ((f1_ap μ).mono_left ul) a a''
    obtain rfl : A' = (μ : ℚ_[p]) • A := map_injective (algebraMap ℚ_[p] ℂ_[p]).injective (b'.symm.trans ((log_baseChange_eq_smul_of_proportional K o hJ (tp ε) (tp ε') S).trans ((congrArg _ b).trans (baseChange_matrix_smul _ A).symm)))
    obtain ⟨d, d0, hd⟩ := f1_tor (r := r) cr (G := D) (D.inv_mem mω) (D.inv_mem m') a'' a' fun e me => by
      obtain ⟨γ, q⟩ := h _ ⟨e⁻¹, D.inv_mem me, rfl⟩
      obtain ⟨C, x, y, -⟩ := K.la (hs e)
      have := log_baseChange_eq_smul_of_proportional K o hJ (tp ε) (tp e⁻¹) q
      rw [inv_inv, y, b] at this
      exact ⟨C, x, fun g w => f1_cm z this w⟩
    refine ⟨d, d0, fun l hl => ?_⟩
    obtain ⟨x, rfl⟩ := (K.2.2.1 l).1 hl
    rw [← map_pow, K.isMatrixOfOperator_pullback, ← inv_pow, map_pow, _root_.mul_inv_rev, show ρ (ω⁻¹⁻¹ * ε'⁻¹) ^ d = 1 from hd]
    simp
  obtain ⟨c, hc⟩ : Z.κ (ε' * ω⁻¹) ∈ In Y := by
    rw [← inv_mem_iff, ← map_inv]
    exact hi p Y _ (hs _) fun c => let ⟨_, _, q⟩ := c6_lev Z c; q.2.2.1 _ (hs _) fo
  refine ⟨μ.appr, c, fun N => ?_⟩
  obtain ⟨O, o, le⟩ := exists_Cr_subset_of_isOpen Y N.isOpen N.one_mem
  let H : Subgroup Z.E := ⟨⟨⟨{e | ∀ y, y⁻¹ * Z.κ e y ∈ O}, fun {a b} x x' y => by simpa [mul_assoc] using mul_mem (x' y) (x (Z.κ b y))⟩, fun y => by simp⟩, fun {a} x y => by simpa using inv_mem (x (Z.κ a⁻¹ y))⟩
  have := O.quotient_finite_of_isOpen o.1
  obtain ⟨i, hi⟩ := (eventually_all.2 fun r : Y.Q ⧸ O => ((tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf (hs ε) r.out).const_mul r.out⁻¹).eventually_mem (o.1.mem_nhds (by simp))).exists
  have mi : ε ^ p ^ i ∈ H := fun y => by
    obtain ⟨v, q⟩ := QuotientGroup.mk_out_eq_mul O y
    have := mul_mem (mul_mem v.2 (hi y)) (inv_mem (o.2 _ (continuous_kappa Z (ε ^ p ^ i)) _ v.2))
    rw [q] at this
    simpa [mul_assoc] using this
  refine (eventually_ge_atTop i).mono fun n hn y => le ?_
  have mh : (ε ^ μ.appr n)⁻¹ * ω ∈ H := fun y => (O.isClosed_of_isOpen o.1).mem_of_tendsto (((((k_con Z).comp (.prodMk_left y)).tendsto _).comp (t.const_mul (ε ^ μ.appr n)⁻¹)).const_mul y⁻¹)
    (((eventually_ge_atTop n).filter_mono ul).mono fun j hj => by
      obtain ⟨d, hd⟩ := (pow_dvd_pow p hn).trans (PadicInt.dvd_appr_sub_appr μ n j hj)
      have : (ε ^ μ.appr n)⁻¹ * ε ^ μ.appr j ∈ H := by
        rw [← Nat.add_sub_cancel' (PadicInt.appr_mono μ hj), pow_add, inv_mul_cancel_left, hd, pow_mul]; exact pow_mem mi d
      exact this y)
  have e : Z.κ ε' y = c * Z.κ ω y * c⁻¹ := by simpa using (congrArg (· (Z.κ ω y)) hc).symm
  have := (normal_of_Cr o).conj_mem _ (o.2 _ (continuous_kappa Z ω) _ (H.inv_mem mh y)) c
  rw [e]
  simpa [mul_assoc] using this
theorem f1_of (vu : CommutatorFlagStatement) (lf : SO.LF) (hi : F.InnerOverFieldAtAllDepths) (wa : FirstWeightCondition) (wc : WeightsEqualOne) (tf : F.PositiveWeightTower) (uf : U.IsotropicTowerHasNode) : F1 := fun p _ Y Z D χ sw so mo hW => by
  obtain ⟨ju, -, vu⟩ := vu p Y Z D χ sw so mo
  have hs := fun e => (sw.2.2.2.2.2.1 e).1
  have hm := fun e => (sw.2.2.2.2.2.1 e).2
  have hS : ∀ k ∈ Z.κ '' (D : Set Z.E), ∃ e, Z.κ e = k := fun k ⟨e, _, h⟩ => ⟨e, h⟩
  have ug : ∀ O, IsOpenCharacteristicSubgroup O → ∃ s G, IsNormalizedPowerSubgroup (Z.κ '' (D : Set Z.E)) s O G := fun O o => let ⟨_, _, u⟩ := vu O o; ⟨_, _, u 1⟩
  by_cases c6 : ∃ k ∈ Z.κ '' (D : Set Z.E), ∀ n ≠ 0, k ^ (n : ℕ) ∉ In Y
  swap
  · push Not at c6
    obtain ⟨x, x1⟩ : ∃ x : Y.Q, x ≠ 1 := by
      by_contra! a
      exact one_ne_zero ((Subgroup.relIndex_eq_one.2 fun g _ => (show g = 1 from MulEquiv.ext fun y => (a _).trans (a y).symm) ▸ one_mem _).symm.trans mo.2.1)
    exact ⟨x, fun k m => ⟨x1, fun O n o mx => let ⟨r, r0, h⟩ := c6 k m; f1_in o ((hS k m).elim fun e q => q ▸ continuous_kappa Z e) r0 h mx⟩⟩
  obtain ⟨k, m, ni⟩ := c6
  obtain ⟨ε, he, rfl⟩ := id m
  have hJ : ∀ e ∈ (⊤ : Subgroup Z.E), HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e _ => hs e
  have tp : ∀ e : Z.E, e ∈ (⊤ : Subgroup Z.E) := fun _ => trivial
  have h1 : HasMultiplier₂ (Z.κ ε) 1 := (show χ ε = 1 from sw.2.2.2.1 he) ▸ hm ε
  obtain ⟨O, o, l, a, z⟩ : ∃ O, IsOpenCharacteristicSubgroup O ∧ ∃ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l ∧ lg (Z.κ ε) l ≠ 0 := by
    by_contra! no
    obtain ⟨n, n0, q⟩ := lf p Y _ (continuous_kappa Z ε) fun O o => let ⟨_, _, _, K⟩ := k_ho (Z := Z) o; layerInCoordinates.fin K hJ (tp ε) (no O o)
    exact ni n n0 q
  have h := fun k' (m' : k' ∈ Z.κ '' (D : Set Z.E)) => exists_logarithm_proportional hs hS hW ug m o a z m'
  obtain ⟨σ, fσ, μ, μ0, S⟩ : ∃ σ, ¬ IsOfFinOrder (χ σ) ∧ ∃ μ : ℤ_[p], (μ : ℚ_[p]) ≠ 0 ∧ f1S (Z.κ ε) (Z.κ (σ * ε * σ⁻¹)) (algebraMap ℚ_[p] ℂ_[p] μ) := by
    obtain ⟨σ, g3⟩ := f1_ex sw
    have q : ∀ σ, ∃ μ : ℚ_[p], f1S (Z.κ ε) (Z.κ (σ * ε * σ⁻¹)) (algebraMap ℚ_[p] ℂ_[p] μ) := fun σ => by
      obtain ⟨γ, S⟩ := h _ ⟨_, sw.2.1.conj_mem ε he σ, rfl⟩
      obtain ⟨μ, rfl⟩ := f1_q hJ (tp ε) (tp (σ * ε * σ⁻¹)) o a z S
      exact ⟨μ, S⟩
    obtain ⟨μ, S⟩ := q σ
    obtain ⟨μ', S'⟩ := q σ⁻¹
    have e : μ' * μ = 1 := (algebraMap ℚ_[p] ℂ_[p]).injective (smul_left_injective ℂ_[p] z (by
      have x := S O o l a
      have y := S' O o _ (isForm_comp_of_isOpenInvariant a (continuous_kappa Z σ) (Ke_of_Cr o (continuous_kappa Z σ)))
      rw [map_mul, map_mul, map_inv, ← inv_inv (Z.κ σ), inv_inv (Z.κ σ)⁻¹, log_inv_mul_mul_eq_comp, inv_inv] at x
      rw [inv_inv, map_mul, map_mul, map_inv, log_inv_mul_mul_eq_comp, show (l ∘ Z.κ σ) ∘ ⇑(Z.κ σ)⁻¹ = l from funext fun _ => by simp] at y
      simp only [map_mul, map_one, one_smul, mul_smul, ← x]
      funext v
      simpa using (congrFun y ((Z.κ σ)⁻¹ v)).symm))
    rcases le_total ‖μ‖ 1 with b | b
    · exact ⟨σ, g3, ⟨μ, b⟩, right_ne_zero_of_mul_eq_one e, S⟩
    · refine ⟨σ⁻¹, by simpa using g3, ⟨μ', ?_⟩, left_ne_zero_of_mul_eq_one e, S'⟩
      rw [eq_inv_of_mul_eq_one_left e, norm_inv]; exact inv_le_one_of_one_le₀ b
  obtain ⟨α, c, R⟩ := exists_mul_logarithm_eq_conj_pow hs lf hi sw.1 he (sw.2.1.conj_mem ε he σ) h μ0 S
  obtain ⟨X, x1, x2, x3, x4⟩ := tf p Y (Z.κ σ) (Z.κ ε) (χ σ) _ α c (hs σ) (hs ε) (hm σ) fσ h1 rfl
    (fun O o => (ju O o).imp fun r q w e l a => by simpa [List.foldr_map] using q (w.map fun x => ⟨x.1, Set.mem_of_eq_of_mem x.2 m⟩) (by simpa using e) l a)
    (f1_w1 hs hS m h (wa p Y Z D χ sw so mo σ)) (fun O o k' e => wc p Y Z D χ sw so mo σ fσ O o k' (Set.mem_of_eq_of_mem e m)) (by simpa using ni 1 one_ne_zero)
    fun N => (R N).mono fun n q y => by simpa using q (Z.κ σ y)
  obtain ⟨x, hx⟩ := uf p Y X {Z.κ ε} ⟨x1, by
    rintro _ rfl
    exact ⟨fun k' m' O o => let ⟨_, _, u⟩ := ug O o; exists_Lg_pow_of_mem_zpowers u m k' m', h1, x2, x3⟩, _, rfl, ni⟩ x4
  exact ⟨x, fun k' m' => let ⟨_, S⟩ := h k' m'; node_of_logarithm_proportional hs hS ug m m' S (node_of_le le_sup_left (hx _ rfl))⟩
end ProPGrothendieck.SO.S
