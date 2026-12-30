import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.Ideals

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Integers Rules Filter Topology MeasureTheory FormsAsCovers.Powers.Bands Eqns
open scoped Pointwise

variable {L L' : Lin} [World L] [Grand.Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (Grand.thetaCode L) Z} {R : Realisation N L'}
  {J J' B : L'.Place → ℝ} {D E E₁ E₂ D₁ D₂ : Triple L' Z} {θ φ ψ : Z → ℝ}

theorem Eqns.isTheta_shift (h : IsTheta R.curve.square θ) (z : Z) : IsTheta R.curve.square (Z.shift z θ) := by
  have ez := Z.exp_pos z
  have key {θ} (i : Integrable θ (Powers.Bands.both Z)) : Integrable (Z.shift z θ) (Powers.Bands.both Z) ∧ size (Z.shift z θ) ≤ (1 + Z.exp z) * size θ := by
    have j := (((integrable_both.1 i.abs).comp_mul_right z⁻¹).const_mul (1 + Z.exp z))
    have le (σ) : (1 + Z.exp σ) * |Z.shift z θ σ| ≤ (1 + Z.exp z) * (|θ (σ * z⁻¹)| * (1 + Z.exp (σ * z⁻¹))) := by
      rw [Flow.shift, show Z.exp σ = Z.exp (σ * z⁻¹) * Z.exp z by rw [← Z.exp_mul, inv_mul_cancel_right]]
      linarith [mul_nonneg (abs_nonneg (θ (σ * z⁻¹))) (add_pos ez (Z.exp_pos (σ * z⁻¹))).le]
    have pos (σ) := add_pos one_pos (Z.exp_pos σ)
    refine ⟨integrable_both.2 (j.mono' (((integrable_of_both i).1.comp_mul_right z⁻¹).1.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (.of_forall fun σ => le_trans (by simp [abs_of_pos (pos σ), mul_comm]) (le σ))), ?_⟩
    rw [size, size, integral_both, integral_both, ← integral_mul_right_eq_self (fun σ => _ * |θ σ|) z⁻¹, ← integral_const_mul]
    exact (integral_mono_of_nonneg (.of_forall fun σ => mul_nonneg (pos σ).le (abs_nonneg _)) j (.of_forall le)).trans_eq (by simp only [mul_comm |_|])
  refine ⟨fun σ => h.nonneg (σ * z⁻¹), h.continuous.comp (by fun_prop), (key h.integrable).1, fun ε p => ?_⟩
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p (1 + Z.exp z)
  obtain ⟨ψ, f, e, s⟩ := h.near δ q
  exact ⟨_, (f.shift z).1, by rw [(f.shift z).2]; nlinarith, (key (h.integrable.sub (integrable_open f.1))).2.trans (by grw [s, l])⟩

namespace Pencil.Obeys
variable {𝓧 : Pencil R} {P : Type*} {l : Filter P} {𝔼 : Submodule ℝ (Triple L' Z)} {o : Triple L' Z →ₗ[ℝ] P → ℝ} (h : 𝓧.Obeys l 𝔼 o)

theorem _root_.FormsAsCovers.Cover.Pencil.HasEquationOf.smul (h : 𝓧.HasEquationOf 𝔼 D) (s : ℝ) : 𝓧.HasEquationOf 𝔼 (s • D) := ⟨Submodule.smul_mem _ s h.1, 𝓧.cut_smul s D ▸ 𝔼.smul_mem s h.2⟩

theorem _root_.FormsAsCovers.Cover.Pencil.HasEquationOf.add (h : 𝓧.HasEquationOf 𝔼 D) (k : 𝓧.HasEquationOf 𝔼 E) : 𝓧.HasEquationOf 𝔼 (D + E) := ⟨add_mem h.1 k.1, 𝓧.cut_add h.1 k.1 ▸ add_mem h.2 k.2⟩

include h

theorem ord_nonneg (d : 𝓧.HasEquationOf 𝔼 D) (band : 0 ≤ D.1) (first : 0 ≤ᵐ[volume] D.2.1) (second : 0 ≤ᵐ[volume] D.2.2) :
    ∀ᶠ p in l, D.deg₁ * min (o (0, 𝓧.div, 0) p) 0 + D.deg₂ * min (o (0, 0, 𝓧.div) p) 0 ≤ 𝓧.ord o D p := by
  have a : 0 ≤ D.deg₁ := add_nonneg (integral_nonneg band) (integral_nonneg_of_ae first)
  have b : 0 ≤ D.deg₂ := add_nonneg (integral_nonneg fun σ => mul_nonneg (Z.exp_pos σ).le (band σ)) (integral_nonneg_of_ae second)
  have le {s : ℝ} {J : L'.Place → ℝ} (p : 0 ≤ s) (q : 0 ≤ᵐ[volume] J) : s • 𝓧.div ⊓ 0 ≤ᵐ[volume] J - s • 𝓧.pole := by
    filter_upwards [q, 𝓧.ae_min] with v (q : 0 ≤ _) e
    change min (s * 𝓧.div v) 0 ≤ J v - s * _
    rw [← mul_zero s, ← mul_min_of_nonneg _ _ p, e.2]; linarith
  have e (s : ℝ) : ((0, s • 𝓧.div, 0) : Triple L' Z) = s • (0, 𝓧.div, 0) ∧ ((0, 0, s • 𝓧.div) : Triple L' Z) = s • (0, 0, 𝓧.div) := by simp
  filter_upwards [h.nonneg d.mem ((e _).1 ▸ 𝔼.smul_mem _ h.first) ((e _).2 ▸ 𝔼.smul_mem _ h.second) (by simpa [cut] using band) (le a first) (le b second)] with p k
  simpa only [e, map_smul, Pi.smul_apply, smul_eq_mul, mul_min_of_nonneg _ _ a, mul_min_of_nonneg _ _ b, mul_zero] using k

theorem ord_inf (a : 𝓧.HasEquationOf 𝔼 (0, J, 0)) (b : 𝓧.HasEquationOf 𝔼 (0, J', 0)) (c : 𝓧.HasEquationOf 𝔼 (0, J ⊓ J', 0)) :
    ∀ᶠ p in l, 0 ≤ o (0, 𝓧.div, 0) p → 𝓧.ord o (0, J ⊓ J', 0) p = min (𝓧.ord o (0, J, 0) p) (𝓧.ord o (0, J', 0) p) := by
  have cut (J : L'.Place → ℝ) : 𝓧.cut (0, J, 0) = (0, J - (∫ v, J v) • 𝓧.pole, 0) := by simp [cut, Triple.deg₁, Triple.deg₂]
  have mono {B} (b : 𝓧.HasEquationOf 𝔼 (0, B, 0)) (le : J ⊓ J' ≤ B) : ∀ᶠ p in l, 0 ≤ o (0, 𝓧.div, 0) p → 𝓧.ord o (0, J ⊓ J', 0) p ≤ 𝓧.ord o (0, B, 0) p := by
    filter_upwards [h.ord_nonneg (b.add (c.smul (-1))) (by simp) (.of_forall fun v => by simpa using le v) (.of_forall (by simp))] with p k fin
    rw [ord, 𝓧.cut_add b.1 (c.smul _).1, cut_smul, map_add, map_smul] at k
    simpa [fin, Triple.deg₂] using k
  have deg {B} (b : 𝓧.HasEquationOf 𝔼 (0, B, 0)) (le : J ⊓ J' ≤ B) : ∫ v, (J ⊓ J') v ≤ ∫ v, B v := integral_mono (hasDegrees_of_mem c.1).3 (hasDegrees_of_mem b.1).3 le
  obtain ⟨X, e, le⟩ : ∃ X, (0, X, 0) = 𝓧.cut (0, J', 0) - 𝓧.cut (0, J, 0) ∧ X ⊓ 0 ≤ᵐ[volume] (𝓧.cut (0, J ⊓ J', 0) - 𝓧.cut (0, J, 0)).2.1 := by
    simp only [cut, Prod.mk_sub_mk, sub_self]
    refine ⟨_, rfl, 𝓧.ae_min.mono fun v n => ?_⟩
    have x := mul_le_mul_of_nonneg_right (deg a inf_le_left) n.1; have y := mul_le_mul_of_nonneg_right (deg b inf_le_right) n.1
    simp only [Pi.inf_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, min_le_iff] at x y ⊢
    exact (min_choice (J v) (J' v)).symm.imp (fun _ => by linarith) fun _ => by linarith
  have m : (0, X, 0) ∈ 𝔼 := by rw [e]; exact sub_mem b.2 a.2
  filter_upwards [mono a inf_le_left, mono b inf_le_right, h.nonneg (Y := 0) (sub_mem c.2 a.2) m (zero_mem 𝔼) (by simp [cut]) le (.of_forall (by simp [cut]))] with p x y k fin
  rw [e] at k
  simp only [Prod.mk_zero_zero, map_zero, map_sub, Pi.sub_apply, Pi.zero_apply, ord, min_self, add_zero, min_le_iff] at x y k ⊢
  refine (le_min (x fin) (y fin)).antisymm (min_le_iff.2 (k.symm.imp (fun _ => ?_) fun _ => ?_)) <;> linarith

theorem min_le (e : Effective R E) (m : 𝓧.HasEquationOf 𝔼 E) (m₁ : 𝓧.HasEquationOf 𝔼 D₁) (m₂ : 𝓧.HasEquationOf 𝔼 D₂) (e₁ : Locus R E₁) (e₂ : Locus R E₂) (l₁ : D₁ ≤ E₁) (l₂ : D₂ ≤ E₂)
    (k : ∀ ρ > 0, Spans R E E₁ E₂ ρ) : ∀ᶠ p in l, 𝓧.IsFinite o p → min (𝓧.ord o D₁ p) (𝓧.ord o D₂ p) ≤ 𝓧.ord o E p :=
  (h.of_spans (ι := Unit) e m (fun _ => m₁) (fun _ => m₂) fun ρ p => ⟨(), _, _, e₁, e₂, l₁, l₂, k ρ p⟩).mono fun _ h fin =>
    le_of_forall_pos_le_add fun ε p => (h fin ε p).choose_spec

theorem divides (j : Stable R J) (a : IsOpenProfile φ) (b : IsOpenProfile ψ) {t : ℝ} (p : 0 < t)
    (d : ∀ k, Graphs.excMod (t • J) (R.curve.K k (Z.adj ψ)) (R.curve.K k (Z.adj φ)) = 0) (m : 𝓧.HasEquationOf 𝔼 (0, J, 0)) :
    ∀ ⦃A θ θ₁ θ₂⦄, IsOpenProfile A → IsTheta R.curve.square θ → 𝓧.HasEquationOf 𝔼 (θ, 0, 0) → 𝓧.HasEquationOf 𝔼 (θ₁, 0, 0) → 𝓧.HasEquationOf 𝔼 (θ₂, 0, 0) →
      R.curve.square.Fin (A + φ) → A + ψ ≤ θ → θ₁ ≤ A + φ → θ₂ ≤ A → ∀ᶠ p in l, 𝓧.IsFinite o p →
        min (𝓧.ord o (θ₁, 0, 0) p) (𝓧.ord o (θ₂, 0, 0) p + t * 𝓧.ord o (0, J, 0) p) ≤ 𝓧.ord o (θ, 0, 0) p := by
  intro A θ θ₁ θ₂ k e n n₁ n₂ f le l₁ l₂
  simpa only [ord, 𝓧.cut_add n₂.1 (m.smul t).1, cut_smul, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    h.min_le ⟨e, .zero, .zero⟩ n n₁ (n₂.add (m.smul t)) (.of_open f.1 .zero) (.of_open k (j.smul p.le)) ⟨l₁, le_rfl⟩ (by simpa)
      fun ρ q => spans_of_divides (j.smul p.le) k a b f le q d

theorem apart (cross : IsCrossings R B) (m : 𝓧.HasEquationOf 𝔼 (0, B, 0)) (a : Zeros.Within .univ φ) (b : Zeros.Within (tsupport φ)ᶜ ψ) :
    ∃ k ≥ 0, ∀ ⦃θ₁ θ₂⦄, 𝓧.HasEquationOf 𝔼 (θ₁, 0, 0) → 𝓧.HasEquationOf 𝔼 (θ₂, 0, 0) → θ₁ ≤ φ → θ₂ ≤ ψ →
      ∀ᶠ p in l, 𝓧.IsFinite o p → min (𝓧.ord o (θ₁, 0, 0) p) (𝓧.ord o (θ₂, 0, 0) p) ≤ k * 𝓧.ord o (0, B, 0) p := by
  have co := continuous_adj b.continuous; have adj := b.isOpen.adj
  obtain ⟨Q, one, k, sub, range⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen (a.compact.isCompact.mul b.compact.isCompact.inv) (isOpen_compl_singleton (x := 1))
    (by rintro _ ⟨x, m, y, n, rfl⟩ (e : x * y = 1); exact b.4 n (inv_eq_of_mul_eq_one_left e ▸ m))
  obtain ⟨M, bound⟩ := (a.compact.isCompact.prod b.compact.isCompact.inv).bddAbove_image (f := fun x => φ x.1 + Z.adj ψ x.2 / Z.exp x.1)
    (a.continuous.fst'.add (co.snd'.div_exp continuous_fst)).continuousOn
  have w : Zeros.Within {1}ᶜ ((|M| + 1) • ⇑Q) := .smul ⟨Q.continuous, k, fun x => (range x).1, sub⟩ (by positivity)
  obtain ⟨A, C, f, g, u, v, z, len, tail⟩ := Crossings.Inside.bound (c := R.curve) ⟨w.isOpen, ⟨a.compact, a.continuous, a.nonneg⟩, ⟨b.compact.isCompact.inv, co, adj.1⟩,
    fun x m y n => (Crossings.binomial _).below (a.nonneg x) (div_nonneg (adj.1 y) (Z.exp_pos x).le) ((bound ⟨(x, y), ⟨m, n⟩, rfl⟩).trans_lt (by
      simpa [one (Set.mul_mem_mul m n)] using (le_abs_self M).trans_lt (lt_add_one _)))⟩ (w.4 · rfl)
  obtain ⟨k, k0, deep⟩ := cross.le w
  have j := cross.stable.smul k0
  replace u : φ ≤ Z.adj A := Rules.Within.le ⟨a.profile, a.continuous, u⟩ f.fin.adj.1
  replace v : Z.adj ψ ≤ C := fun y => (eq_or_ne (ψ y⁻¹) 0).elim (fun e => by simpa [Flow.adj, e] using g.nonneg y) fun e => (v y (subset_closure e)).le
  refine ⟨k, k0, fun θ₁ θ₂ n₁ n₂ l₁ l₂ => ?_⟩
  have e : k • ((0, B, 0) : Triple L' Z) = (0, k • B, 0) := by simp
  simpa only [ord, cut_smul, map_smul, Pi.smul_apply, smul_eq_mul] using h.min_le (e ▸ ⟨.zero, j, .zero⟩) (m.smul k) n₁ n₂ (.of_open f.fin.adj.1 .zero)
    (.of_open g.fin.adj.1 .zero) ⟨l₁.trans u, le_rfl⟩ ⟨l₂.trans (by simpa using adj_mono v), le_rfl⟩ fun ρ q => e ▸ spans_of_cross j f.fin g.fin z q len
      ((deep.and R.curve.isLocal).mono fun x h => Crossings.crossTail_of_le f.fin.profile g.fin.profile (tail x _ h.2.1) h.1)

theorem far_of_tendsto (a : IsTheta R.curve.square θ) (m : ∀ j : ℤ, 𝓧.HasEquationOf 𝔼 (Z.shift (Z.real j) θ, 0, 0)) {f : Filter ℤ} [f.NeBot] (le : f ≤ cofinite) {c : ℤ → ℝ}
    (pos : ∀ j, 0 ≤ c j) {s t : ℝ} (u : Tendsto c f (𝓝 s)) (v : Tendsto (fun j => c j * Real.exp j) f (𝓝 t)) (z : s * t = 0) :
    ∀ᶠ p in l, 𝓧.IsFinite o p → ∀ ε > 0, ∃ j, c j * 𝓧.ord o (Z.shift (Z.real j) θ, 0, 0) p ≤ ε := by
  have zero : 𝓧.cut 0 = 0 := by simpa using 𝓧.cut_smul 0 0
  refine (h.of_spans (ι := ℤ × ℤ) .zero ⟨zero_mem _, zero.symm ▸ zero_mem _⟩ (fun j => (m j.1).smul (c j.1)) (fun j => (m j.2).smul (c j.2)) fun ρ p => ?_).mono
    fun p h fin ε q => (h fin ε q).elim fun j k => by
      simp only [ord, cut_smul, zero, map_zero, map_smul, Pi.zero_apply, zero_add, min_le_iff] at k; exact k.elim (⟨_, ·⟩) (⟨_, ·⟩)
  let G (x y : ℝ × ℝ) (d : ℝ × ℝ) := (1 + (x.1 + y.1) * d.1) * (1 + (x.2 + y.2) * d.2) - 1 + (x.1 * y.2 + y.1 * x.2) * (mass θ * comass θ)
  obtain ⟨η, q, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((Continuous.tendsto' (f := G (s, t) (s, t)) (by fun_prop) 0 0 (by simp [G, z])).eventually_lt_const p)
  have eff {θ} (a : IsTheta R.curve.square θ) : Locus R (θ, 0) := Effective.locus ⟨a, .zero, .zero⟩
  obtain ⟨φ, ψ, w, k, sub, x, y⟩ := (eff a).near η q
  replace sub : φ ≤ θ := (w.le k).trans sub
  replace near := near (x := (mass θ - mass φ, comass θ - comass φ)) (by
    have x' := a.null.mass_le w.isOpen sub; have y' := a.null.adj.mass_le w.isOpen.adj (adj_mono sub)
    simp only [mem_closedBall_zero_iff, Prod.norm_mk, Real.norm_eq_abs, mass_adj] at x y y' ⊢; grind)
  have lim := u.prodMk_nhds v
  obtain ⟨i, near⟩ := (((Continuous.tendsto (f := fun x : _ × _ => G x.1 x.2 _) (by fun_prop) _).comp ((lim.comp tendsto_fst).prodMk_nhds (lim.comp tendsto_snd))).eventually_le_const near).curry.exists
  have op (j : ℤ) := (w.isOpen.shift (Z.real j)).smul (pos j); have th (j : ℤ) := (isTheta_shift a (Z.real j)).smul (pos j)
  have sub' (j : ℤ) : c j • Z.shift (Z.real j) φ ≤ c j • Z.shift (Z.real j) θ := fun _ => mul_le_mul_of_nonneg_left (sub _) (pos j)
  obtain ⟨j, near, apart⟩ := (near.and ((Z.isometry_real.isClosedEmbedding.tendsto_cocompact.comp (Int.tendsto_coe_cofinite.mono_left le)).eventually
    (eventually_apart (op i).compact w.isOpen.compact))).exists
  refine ⟨(i, j), _, _, eff (th i), eff (th j), by simp [Prod.le_def], by simp [Prod.le_def], spans_of_far (th i) (th j) (op i) (op j) (sub' i) (sub' j) (funext fun σ => ?_)
    (le_trans (le_of_eq ?_) near)⟩
  · exact le_antisymm ((apart σ).elim (inf_le_left.trans ·.le) fun e => inf_le_right.trans (mul_eq_zero_of_right _ e).le) (le_inf ((op i).1 σ) ((op j).1 σ))
  · simp [G, Flow.exp]; ring

theorem far (a : IsTheta R.curve.square θ) (m : ∀ j : ℤ, 𝓧.HasEquationOf 𝔼 (Z.shift (Z.real j) θ, 0, 0)) : ∀ᶠ p in l, 𝓧.IsFinite o p → ∀ ε > 0,
    (∃ j : ℤ, 𝓧.ord o (Z.shift (Z.real j) θ, 0, 0) p ≤ ε) ∧ ∃ j : ℤ, 𝓧.ord o (Z.shift (Z.real j) θ, 0, 0) p ≤ ε * Real.exp j := by
  filter_upwards [h.far_of_tendsto a m atBot_le_cofinite (c := fun _ => 1) (by simp) tendsto_const_nhds
      ((Real.tendsto_exp_atBot.comp (tendsto_intCast_atBot_iff.2 tendsto_id)).const_mul 1) (by simp),
    h.far_of_tendsto a m atTop_le_cofinite (c := fun j => (Real.exp j)⁻¹) (t := 1) (fun _ => by positivity)
      (Real.tendsto_exp_atTop.comp tendsto_intCast_atTop_atTop).inv_tendsto_atTop (by simp) (by simp)] with p x y fin ε q
  exact ⟨by simpa using x fin ε q, (y fin ε q).imp fun j => (inv_mul_le_iff₀' (Real.exp_pos _)).1⟩

end Pencil.Obeys
end FormsAsCovers.Cover
