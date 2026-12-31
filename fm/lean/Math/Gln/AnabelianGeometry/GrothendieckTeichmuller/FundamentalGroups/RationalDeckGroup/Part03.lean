import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.Twist
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ModuliSpaces.ModularCovering.Defs
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

theorem isClusterTwist_conj_path {J : Type} {A : Set J} {a b : M J} {g t : G (M J)} (h : IsClusterTwist A a g)
    (ht : t ∈ P a b) : IsClusterTwist A b (t * g * t⁻¹) := by
  obtain ⟨c, γ, h1, s, hs, rfl⟩ := h
  exact ⟨c, γ, h1, t * s, P.mul ht hs, by group⟩

theorem isClusterTwist_of_free_homotopy (hh : T.HomotopyStatement) {J : Type} (A : Set J) (H : C(unitInterval × unitInterval, M J))
    (hc : ∀ t, H (t, 1) = H (t, 0)) {a b a' b' : M J} (γ : Path a' b') (hγ : ∀ s, γ s = H (0, s))
    (h0 : IsClusterTwist A a' (cls γ)) (δ : Path a b) (hδ : ∀ s, δ s = H (1, s)) : IsClusterTwist A a (cls δ) := by
  let f : C(unitInterval, M J) := ⟨fun s => H (0, s), by fun_prop⟩
  let g : C(unitInterval, M J) := ⟨fun s => H (1, s), by fun_prop⟩
  let F : f.Homotopy g := ⟨H, fun _ => rfl, fun _ => rfl⟩
  let p : Path (0 : unitInterval) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have h := (hh _ _ f g F 0 1).2 _ (cls_mem p)
  have ha : a = g 0 := by rw [← δ.source, hδ]; rfl
  have ha' : a' = f 0 := by rw [← γ.source, hγ]; rfl
  have e1 : cls (F.evalAt 1) = cls (F.evalAt 0) := cls_congr _ _ fun t => hc t
  have e2 : profinitePathMap f (cls p) = cls γ := by rw [gmap_cls_eq_cls_map]; exact cls_congr _ _ fun s => (hγ s).symm
  have e3 : profinitePathMap g (cls p) = cls δ := by
    rw [gmap_cls_eq_cls_map]; exact cls_congr _ _ fun s => (hδ s).symm
  rw [e1, e2, e3, ← eq_mul_inv_iff_mul_eq] at h
  rw [h]
  refine isClusterTwist_conj_path h0 ?_
  rw [ha, ha']; exact cls_mem _

theorem isClusterTwist_small_circle (L : BaseFacts) {J : Type} [Finite J] (A : Set J) (n : ℤ) (b : J → ℂ) (u : J) (c : ℂ → ℂ)
    (hb : ∀ i j, i ≠ u → j ≠ u → i ≠ j → b i ≠ b j ∧ n + (if i ∈ A ∧ j ∈ A then 1 else 0) = 0)
    (hc : ∀ j, j ≠ u → ∃ l : ℂ, l ≠ 0 ∧ Tendsto (fun w => (c w - b j) /
      w ^ (n + if u ∈ A ∧ j ∈ A then 1 else 0)) (𝓝[≠] 0) (𝓝 l)) :
    ∃ ε > 0, ∀ (w : ℂ) (a : PlaneConfiguration J) (γ : Path a a), w ≠ 0 → ‖w‖ < ε →
      (∀ s, (γ s).1 = Function.update b u (c (w * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))))) →
      IsClusterTwist A (mk a) (profinitePathMap mk (cls γ)) := by
  have hA : ModuliFrameLemmas.IsAsymptoticToMonomials (fun z => Function.update b u (c z))
      (fun i j => n + if i ∈ A ∧ j ∈ A then 1 else 0) := by
    intro i j hij
    by_cases hi : i = u
    · subst hi
      simpa [Function.update_of_ne hij.symm] using hc j hij.symm
    by_cases hj : j = u
    · subst hj
      obtain ⟨l, h0, hl⟩ := hc i hi
      refine ⟨-l, neg_ne_zero.2 h0, hl.neg.congr fun w => ?_⟩
      simp only [Function.update_of_ne hi, Function.update_self, and_comm (a := i ∈ A)]
      ring
    · obtain ⟨h1, h2⟩ := hb i j hi hj hij
      refine ⟨b i - b j, sub_ne_zero.2 h1, ?_⟩
      simp [Function.update_of_ne hi, Function.update_of_ne hj, h2]
  obtain ⟨ε, h0, h⟩ := L.p3.arc J _ _ hA
  refine ⟨ε, h0, fun w a γ h1 h2 h3 => ?_⟩
  have hl : Lam [A] := by
    intro B hB C hC
    simp only [List.mem_singleton] at hB hC
    subst hB hC
    exact .inl subset_rfl
  obtain ⟨o, ho⟩ := ((L.p3.ord J).1 _ hl).1
  obtain ⟨g, hg, e⟩ := (h w a γ h1 h2 h3).1 o [A] n hl ho (fun i j _ => by simp [cnt])
  rw [e]
  simpa [multiTwist] using (((L.p3.fr J o (mk a)).2.2 g hg.1).1 A (ho A (by simp))).2

def ComplexToPlane (z : ℂ) : V := ![z.im, z.re]
def SqrtInPlane (z : ℂ) : V := ComplexToPlane (z ^ ((2 : ℕ) : ℂ)⁻¹)

theorem zz_complexToPlane (z : ℂ) : zz Complex.I (ComplexToPlane z) = z := by
  apply Complex.ext <;> simp [zz, ComplexToPlane]

theorem zz_sub₂ (v w : V) : zz Complex.I (v - w) = zz Complex.I v - zz Complex.I w := by
  simp [zz]; ring

theorem zz_injective₂ {v w : V} (h : zz Complex.I v = zz Complex.I w) : v = w :=
  sub_eq_zero.1 (eq_zero_of_periodCoord_I_eq_zero (by rw [zz_sub₂, h, sub_self]))

theorem zz_sqrtInPlane_sq (z : ℂ) : zz Complex.I (SqrtInPlane z) ^ 2 = z := by
  rw [SqrtInPlane, zz_complexToPlane]; exact Complex.cpow_nat_inv_pow z two_ne_zero

theorem sqrtInPlane_sq_eq_or_eq_neg (v : V) : SqrtInPlane (zz Complex.I v ^ 2) = v ∨ SqrtInPlane (zz Complex.I v ^ 2) = -v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (zz_sqrtInPlane_sq (zz Complex.I v ^ 2)) with h | h
  · exact .inl (zz_injective₂ h)
  · exact .inr (zz_injective₂ (h.trans (by simp [zz]; ring)))

theorem sqrtInPlane_lim : Tendsto SqrtInPlane (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun z : ℂ => Real.sqrt ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun z : ℂ => Real.sqrt ‖z‖ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm (fun z => (norm_le_norm_zz_I _).trans (le_of_eq ?_)) h
  conv_rhs => rw [← zz_sqrtInPlane_sq z, norm_pow, Real.sqrt_sq (norm_nonneg _)]

theorem exists_tendsto_div_zpow_of_even_order {f : V → ℂ} {q : V} {c : ℂ} (n : ℤ) (h : Loc f q c (2 * n)) :
    ∃ l : ℂ, l ≠ 0 ∧ Tendsto (fun w => (f (q + SqrtInPlane w) - c) / w ^ n) (𝓝[≠] 0) (𝓝 l) := by
  obtain ⟨U, r, hr, uc, un, ue⟩ := h
  have hb := Metric.ball_mem_nhds (0 : V) hr
  refine ⟨U 0, un 0 (Metric.mem_ball_self hr), ((uc.continuousAt hb).tendsto.comp sqrtInPlane_lim).congr' ?_⟩
  filter_upwards [sqrtInPlane_lim hb, self_mem_nhdsWithin] with w h1 h2
  have h2 : w ≠ 0 := h2
  have h3 : SqrtInPlane w ≠ 0 := fun e => h2 (by rw [← zz_sqrtInPlane_sq w, e]; simp [zz])
  rw [ue _ h1 h3, _root_.zpow_mul, zpow_ofNat, zz_sqrtInPlane_sq]
  have := zpow_ne_zero n h2
  simp only [Function.comp]
  field_simp
  ring

theorem curveClass_double_eq_mul_self {Y : Type} [TopologicalSpace Y] (f : ℝ → Y) (hf : ∀ t, f (t + 1) = f t)
    (γ δ : C(unitInterval, Y)) (h1 : ∀ s, γ s = f s) (h2 : ∀ s, δ s = f (2 * s)) :
    curveClass₂ δ = curveClass₂ γ * curveClass₂ γ := by
  let l : Path (γ 0) (γ 0) := ⟨γ, rfl, by
    change γ 1 = γ 0
    rw [h1, h1, ← hf (0 : unitInterval)]; simp⟩
  have e : curveClass₂ γ = cls l := cls_congr _ _ fun _ => rfl
  rw [e, ← cls_trans]
  refine cls_congr _ _ fun s => ?_
  change δ s = _
  rw [Path.trans_apply, h2]
  split_ifs
  · exact (h1 ⟨_, _⟩).symm
  · refine Eq.trans ?_ (h1 ⟨_, _⟩).symm
    rw [← hf (2 * s - 1)]; simp

theorem pathConnectedSpace_of_embedding_codiscrete {Y : Type} [TopologicalSpace Y] (ζ : Y → ℂ) (h : IsEmbedding ζ)
    (hd : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∈ Set.range ζ) : PathConnectedSpace Y := by
  have hc : (Set.range ζ)ᶜ.Countable := by
    have : DiscreteTopology ((Set.range ζ)ᶜ : Set ℂ) := by
      rw [discreteTopology_subtype_iff]
      intro z _
      rw [inf_principal_eq_bot, compl_compl]
      exact hd z
    exact countable_of_Lindelof_of_discrete (X := ((Set.range ζ)ᶜ : Set ℂ))
  have := hc.isPathConnected_compl_of_one_lt_rank (by simp)
  rw [compl_compl, isPathConnected_iff_pathConnectedSpace] at this
  exact h.toHomeomorph.symm.surjective.pathConnectedSpace h.toHomeomorph.symm.continuous

end PadicSections.GrothendieckTeichmullerTheory.R
