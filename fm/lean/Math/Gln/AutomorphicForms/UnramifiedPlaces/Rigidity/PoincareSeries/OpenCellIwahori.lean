import Mathlib

open Filter Topology MeasureTheory Matrix
open scoped Classical ComplexConjugate ENNReal Pointwise

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.SeedP

theorem lc_ind {X : Type} [TopologicalSpace X] {s : Set X} [∀ g, Decidable (g ∈ s)] (h : IsClopen s) : IsLocallyConstant fun g => if g ∈ s then (1 : ℂ) else 0 := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases e : x ∈ s
  · filter_upwards [h.isOpen.mem_nhds e] with y hy
    rw [ite_eq_left e, ite_eq_left hy]
  · filter_upwards [h.compl.isOpen.mem_nhds e] with y hy
    rw [ite_eq_right e, ite_eq_right hy]

theorem entry {K : Type} [NormedField K] [IsUltrametricDist K] {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {c : Fin n → K} (hc : c ≠ 0) :
    ∃ a, ∀ x : Matrix (Fin n) (Fin n) K, ‖x a a‖ = 1 → (∀ b, a < b → ‖x a b‖ ≤ δ ^ ((b.val : ℤ) - a.val)) →
      (∀ b, b < a → ‖x a b‖ < δ ^ ((b.val : ℤ) - a.val)) → (x *ᵥ c) a ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  have : Nonempty (Fin n) := ⟨i⟩
  set w : Fin n → ℝ := fun b => δ ^ (b.val : ℤ) * ‖c b‖ with hw
  obtain ⟨a₀, h₀⟩ := Finite.exists_max w
  obtain ⟨a, ha, hm⟩ := Finset.exists_max_image (Finset.univ.filter fun a => ∀ b, w b ≤ w a) id ⟨a₀, by simpa using h₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at ha hm
  have pa : 0 < δ ^ (a.val : ℤ) := zpow_pos hδ _
  have p : 0 < ‖c a‖ := (mul_pos_iff_of_pos_left pa).1 ((mul_pos (zpow_pos hδ _) (norm_pos_iff.2 hi)).trans_le (ha i))
  have e (b : Fin n) : δ ^ ((b.val : ℤ) - a.val) * ‖c b‖ = w b / δ ^ (a.val : ℤ) := by
    rw [zpow_sub₀ hδ.ne', hw]; ring
  have ea : ‖c a‖ = w a / δ ^ (a.val : ℤ) := by rw [← e]; simp
  refine ⟨a, fun x h1 h2 h3 z => ?_⟩
  have lt : ∀ b ≠ a, ‖x a b * c b‖ < ‖c a‖ := fun b hb => by
    rw [norm_mul]
    rcases lt_or_gt_of_ne hb with l | l
    · rcases (norm_nonneg (c b)).eq_or_lt with q | q
      · rw [← q, mul_zero]; exact p
      · refine (mul_lt_mul_of_pos_right (h3 b l) q).trans_le ?_
        rw [e, ea]; exact div_le_div_of_nonneg_right (ha b) pa.le
    · refine (mul_le_mul_of_nonneg_right (h2 b l) (norm_nonneg _)).trans_lt ?_
      rw [e, ea]
      exact div_lt_div_of_pos_right (lt_of_not_ge fun q => (hm b fun d => (ha d).trans q).not_gt l) pa
  have z' : x a a * c a = -∑ b ∈ Finset.univ.erase a, x a b * c b :=
    eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase _ (fun b => x a b * c b) (Finset.mem_univ a)).trans z)
  have z'' : ‖c a‖ = ‖∑ b ∈ Finset.univ.erase a, x a b * c b‖ := by rw [← norm_neg (∑ _ ∈ _, _), ← z', norm_mul, h1, one_mul]
  rcases (Finset.univ.erase a).eq_empty_or_nonempty with q | q
  · rw [q, Finset.sum_empty, norm_zero] at z''; exact p.ne' z''
  · obtain ⟨b, hb, le⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty q fun b => x a b * c b
    exact (le.trans_lt (lt b (Finset.ne_of_mem_erase hb))).ne' z''

variable {G H V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem lc_right {W : G → ℂ} (h : ∀ᶠ z in 𝓝 (1 : G), ∀ g, W (g * z) = W g) : IsLocallyConstant W := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have c : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := (continuous_const.mul continuous_id).tendsto' _ _ (inv_mul_cancel x)
  filter_upwards [c h] with y hy
  simpa using hy x

theorem lc_left {W : G → ℂ} (h : ∀ᶠ z in 𝓝 (1 : G), ∀ g, W (z * g) = W g) : IsLocallyConstant W := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have c : Tendsto (fun y => y * x⁻¹) (𝓝 x) (𝓝 1) := (continuous_id.mul continuous_const).tendsto' _ _ (mul_inv_cancel x)
  filter_upwards [c h] with y hy
  simpa using hy x

structure Cell (up : H →* G) (u : V → G) (a : H → V → V) (D : Set G) (yy : G → V) : Prop where
  cup : Continuous up
  cu : Continuous u
  ca : Continuous fun p : V × H => a p.2 p.1
  add : ∀ y z, u (y + z) = u y * u z
  swap : ∀ x y, u y * up x = up x * u (a x y)
  zero : ∀ x, a x 0 = 0
  op : IsOpen D
  cy : ContinuousOn yy D
  one : 1 ∈ D ∧ yy 1 = 0
  uu : ∀ g ∈ D, ∀ y, g * u y ∈ D ∧ yy (g * u y) = yy g + y
  xx : ∀ g ∈ D, ∀ x, g * up x ∈ D ∧ yy (g * up x) = a x (yy g)
  smallG : ∀ U ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ ↑K ⊆ U
  smallV : ∀ U ∈ 𝓝 (0 : V), ∃ L, IsClopen L ∧ 0 ∈ L ∧ L ⊆ U

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  {up : H →* G} {u : V → G} {a : H → V → V} {D : Set G} {yy : G → V} (C : Cell up u a D yy)
  (μ : Measure G) [SFinite μ] [μ.IsMulRightInvariant] (τ : Measure V) [SFinite τ] [τ.IsAddLeftInvariant]
include C

theorem Cell.fubini_haar_unipotent_coordinate {K : Subgroup G} (oK : IsOpen (K : Set G)) (hK : ↑K ⊆ D) {L : Set V} (oL : IsOpen L) (hL : ∀ y ∈ L, u y ∈ K) :
    μ (K ∩ yy ⁻¹' L) * τ (u ⁻¹' K) = τ L * μ (K ∩ yy ⁻¹' (u ⁻¹' K)) := by
  have o : ∀ L : Set V, IsOpen L → IsOpen (↑K ∩ yy ⁻¹' L) := fun L h => (C.cy.mono hK).isOpen_inter_preimage oK h
  have oB : IsOpen (u ⁻¹' K) := oK.preimage C.cu
  have m : MeasurableSet {p : G × V | p.2 ∈ u ⁻¹' K ∧ p.1 * u p.2 ∈ ↑K ∩ yy ⁻¹' L} :=
    ((oB.preimage continuous_snd).inter ((o L oL).preimage (continuous_fst.mul (C.cu.comp continuous_snd)))).measurableSet
  have h := (Measure.prod_apply_symm (μ := μ) (ν := τ) m).symm.trans (Measure.prod_apply m)
  rw [← lintegral_indicator_const oB.measurableSet, ← lintegral_indicator_const (o _ oB).measurableSet]
  refine (lintegral_congr fun b => ?_).trans (h.trans (lintegral_congr fun g => ?_))
  · by_cases e : b ∈ u ⁻¹' K
    · rw [Set.indicator_of_mem e, ← measure_preimage_mul_right μ (u b)]
      congr 1; ext g; exact ⟨fun h => ⟨e, h⟩, fun h => h.2⟩
    · rw [Set.indicator_of_notMem e, ← measure_empty (μ := μ)]
      congr 1; ext g; exact ⟨False.elim, fun h => e h.1⟩
  · by_cases e : g ∈ ↑K ∩ yy ⁻¹' (u ⁻¹' K)
    · rw [Set.indicator_of_mem e, ← measure_preimage_add τ (yy g) L]
      congr 1; ext b
      have q := (C.uu g (hK e.1) b).2
      refine ⟨fun h => by simpa [q] using h.2.2, fun h => ?_⟩
      have : u b ∈ K := (K.mul_mem_cancel_left e.2).1 (C.add _ _ ▸ hL _ h)
      exact ⟨this, K.mul_mem e.1 this, by simpa [q] using h⟩
    · rw [Set.indicator_of_notMem e, ← measure_empty (μ := τ)]
      congr 1; ext b
      refine ⟨fun h => e ?_, False.elim⟩
      have k : g ∈ K := (K.mul_mem_cancel_right h.1).1 h.2.1
      have := hL _ h.2.2
      rw [(C.uu g (hK k) b).2, C.add] at this
      exact ⟨k, (K.mul_mem_cancel_right h.1).1 this⟩

theorem Cell.main [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts τ] [τ.IsOpenPosMeasure]
    (ν : Measure H) [SFinite ν] [IsFiniteMeasureOnCompacts ν] {χ : H → ℝ} (h0 : ∀ x, 0 ≤ χ x) (hχ : ∀ x L, IsOpen L → τ (a x ⁻¹' L) = .ofReal (χ x) * τ L)
    {k : H → ℂ} (ck : Continuous k) (sk : HasCompactSupport k) {W : G → ℂ} (hW : ∀ᶠ z in 𝓝 (1 : G), ∀ g, W (g * z) = W g)
    (ne : ∫ x, conj (k x) * (χ x⁻¹ * W (up x⁻¹)) ∂ν ≠ 0) :
    ∃ A A' : G → ℂ, (IsLocallyConstant A ∧ HasCompactSupport A) ∧ (IsLocallyConstant A' ∧ HasCompactSupport A') ∧ (∀ g, A g ≠ 0 → g ∈ D) ∧
      (∀ g ∈ D, yy g = 0 → ∀ y, A (g * u y) = ∫ x, k x * A' (g * up x * u y) ∂ν) ∧ ∫ g, conj (A g) * W g ∂μ ≠ 0 := by
  have u0 : u 0 = 1 := by simpa using C.add 0 0
  have uy (y) : u y ∈ D ∧ yy (u y) = y := by simpa [C.one.2] using C.uu 1 C.one.1 y
  have aa (x y) : a x (a x⁻¹ y) = y := by
    have h1 := C.xx _ (uy y).1 x⁻¹
    have h2 := (C.xx _ h1.1 x).2
    rw [h1.2, (uy y).2, map_inv, inv_mul_cancel_right, (uy y).2] at h2
    exact h2.symm
  have e1 : ∀ᶠ z in 𝓝 (1 : G), ∀ x ∈ tsupport k, ∀ g, W (g * (up x * z * (up x)⁻¹)) = W g :=
    sk.isCompact.eventually_forall_of_forall_eventually fun x _ => by
      have c : Continuous fun p : G × H => up p.2 * p.1 * (up p.2)⁻¹ := ((C.cup.comp continuous_snd).mul continuous_fst).mul (C.cup.comp continuous_snd).inv
      exact c.tendsto' (1, x) 1 (by simp) hW
  obtain ⟨K, oK, cK, hK⟩ := C.smallG _ (e1.and (C.op.mem_nhds C.one.1))
  have kD : ↑K ⊆ D := fun z hz => (hK hz).2
  have nK : ↑K ∈ 𝓝 (1 : G) := oK.mem_nhds K.one_mem
  have e2 : ∀ᶠ y in 𝓝 (0 : V), ∀ x ∈ tsupport k, u (a x y) ∈ K :=
    sk.isCompact.eventually_forall_of_forall_eventually fun x _ => (C.cu.comp C.ca).tendsto' (0, x) 1 (by simp [C.zero, u0]) nK
  obtain ⟨L, cL, L0, hL⟩ := C.smallV _ (e2.and (C.cu.tendsto' 0 1 u0 nK))
  set Ω : Set G := ↑K * (fun x => up x⁻¹) '' tsupport k with hΩ
  have cΩ : IsCompact Ω := cK.mul (sk.isCompact.image (C.cup.comp continuous_inv))
  have ΩD : Ω ⊆ D := by
    rintro _ ⟨z, hz, _, ⟨x, -, rfl⟩, rfl⟩
    exact (C.xx z (kD hz) _).1
  have mΩ (g x) (hx : k x ≠ 0) (h : g * up x ∈ K) : g ∈ Ω := ⟨_, h, _, ⟨x, subset_tsupport _ hx, rfl⟩, by simp⟩
  have cl (s : Set G) (o : IsOpen s) (c : IsCompact s) (h : s ⊆ D) : IsClopen (s ∩ yy ⁻¹' L) :=
    ⟨(C.cy.mono h).preimage_isClosed_of_isClosed c.isClosed cL.isClosed, (C.cy.mono h).isOpen_inter_preimage o cL.isOpen⟩
  let A : G → ℂ := fun g => ∫ x, k x * if g * up x ∈ K ∧ yy g ∈ L then 1 else 0 ∂ν
  have eA : A = fun g => (if g ∈ Ω ∩ yy ⁻¹' L then 1 else 0) * ∫ x, k x * if g * up x ∈ K then 1 else 0 ∂ν := by
    funext g
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases e : k x = 0
    · simp [e]
    by_cases e' : g * up x ∈ K
    · simp [e', mΩ g x e e']
    · simp [e']
  have sA (g) (h : A g ≠ 0) : g ∈ Ω := by
    rw [eA] at h
    by_contra e
    exact left_ne_zero_of_mul h (ite_eq_right fun q => e q.1)
  refine ⟨A, fun g => if g ∈ ↑K ∩ yy ⁻¹' L then 1 else 0, ⟨?_, .intro cΩ fun g hg => by_contra fun e => hg (sA g e)⟩,
    ⟨lc_ind (cl _ oK cK kD), .intro cK fun g hg => ite_eq_right fun q => hg q.1⟩, fun g h => ΩD (sA g h), fun g hg g0 y => ?_, ?_⟩
  · rw [eA]
    refine (lc_ind (cl _ oK.mul_right cΩ ΩD)).mul (lc_left ?_)
    filter_upwards [nK] with z hz g
    simp only [mul_assoc, K.mul_mem_cancel_left hz]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases e : k x = 0
    · simp [e]
    have q1 : yy (g * u y) = y := by rw [(C.uu g hg y).2, g0, zero_add]
    have q2 : yy (g * up x * u y) = y := by rw [(C.uu _ (C.xx g hg x).1 y).2, (C.xx g hg x).2, g0, C.zero, zero_add]
    simp only [Set.mem_inter_iff, Set.mem_preimage, q1, q2, SetLike.mem_coe]
    congr 1
    refine if_congr (and_congr_left fun hy => ?_) rfl rfl
    rw [mul_assoc, C.swap, ← mul_assoc, K.mul_mem_cancel_right ((hL hy).1 x (subset_tsupport _ e)), K.mul_mem_cancel_right (hL hy).2]
  have cW := (lc_right hW).continuous
  have oB : IsOpen (u ⁻¹' K) := oK.preimage C.cu
  have fB : τ (u ⁻¹' K) ≠ ⊤ :=
    ne_top_of_le_ne_top (cK.image_of_continuousOn (C.cy.mono kD)).measure_lt_top.ne (measure_mono fun y hy => ⟨u y, hy, (uy y).2⟩)
  have pB : 0 < τ.real (u ⁻¹' K) := ENNReal.toReal_pos (oB.measure_pos τ ⟨0, by simp [u0]⟩).ne' fB
  have pL : 0 < τ.real L := ENNReal.toReal_pos (cL.isOpen.measure_pos τ ⟨0, L0⟩).ne' (ne_top_of_le_ne_top fB (measure_mono fun y hy => (hL hy).2))
  have pT : 0 < μ.real (K ∩ yy ⁻¹' (u ⁻¹' K)) := ENNReal.toReal_pos (((C.cy.mono kD).isOpen_inter_preimage oK oB).measure_pos μ
    ⟨1, K.one_mem, by simp [C.one.2, u0]⟩).ne' (ne_top_of_le_ne_top cK.measure_lt_top.ne (measure_mono Set.inter_subset_left))
  set c : ℝ := τ.real L * μ.real (K ∩ yy ⁻¹' (u ⁻¹' K)) / τ.real (u ⁻¹' K) with hc
  have pc : 0 < c := div_pos (mul_pos pL pT) pB
  let J : G → H → ℂ := fun g x => conj (k x * if g * up x ∈ K ∧ yy g ∈ L then 1 else 0) * W g
  have iJ : Integrable (Function.uncurry J) (μ.prod ν) := by
    have i1 : Integrable (Ω.indicator W) μ := (integrable_indicator_iff cΩ.measurableSet).2 (cW.continuousOn.integrableOn_compact cΩ)
    have i2 : Integrable (fun x => conj (k x)) ν := (Complex.continuous_conj.comp ck).integrable_of_hasCompactSupport (sk.comp_left (map_zero _))
    have m : MeasurableSet {p : G × H | p.1 * up p.2 ∈ K ∧ p.1 ∈ D ∩ yy ⁻¹' L} :=
      ((oK.preimage (continuous_fst.mul (C.cup.comp continuous_snd))).inter
        ((C.cy.isOpen_inter_preimage C.op cL.isOpen).preimage continuous_fst)).measurableSet
    refine ((i1.mul_prod i2).indicator m).congr (.of_forall fun p => ?_)
    by_cases e : k p.2 = 0
    · simp [J, e, Function.uncurry, Set.indicator_apply]
    by_cases e' : p.1 * up p.2 ∈ K
    · simp [J, e', mΩ _ _ e e', ΩD (mΩ _ _ e e'), Function.uncurry, Set.indicator_apply, mul_comm, apply_ite conj]
    · simp [J, e', Function.uncurry, Set.indicator_apply]
  have inner (x) : ∫ g, J g x ∂μ = c * (conj (k x) * (χ x⁻¹ * W (up x⁻¹))) := by
    by_cases e : k x = 0
    · simp [J, e]
    have hx := subset_tsupport _ e
    have oL : IsOpen (a x⁻¹ ⁻¹' L) := cL.isOpen.preimage (C.ca.comp (Continuous.prodMk_left x⁻¹))
    have f := C.fubini_haar_unipotent_coordinate μ τ oK kD oL fun y hy => aa x y ▸ (hL hy).1 x hx
    have f' := congrArg ENNReal.toReal f
    rw [hχ _ _ cL.isOpen, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 _)] at f'
    have f'' : μ.real (K ∩ yy ⁻¹' (a x⁻¹ ⁻¹' L)) = c * χ x⁻¹ := by
      rw [hc, div_mul_eq_mul_div, eq_div_iff pB.ne']
      simp only [Measure.real]
      rw [f']; ring
    have t : ∀ g, J (g * up x⁻¹) x = (↑K ∩ yy ⁻¹' (a x⁻¹ ⁻¹' L) : Set G).indicator (fun _ => conj (k x) * W (up x⁻¹)) g := fun g => by
      by_cases q : g ∈ K
      · have w : W (g * up x⁻¹) = W (up x⁻¹) := by simpa [mul_assoc] using (hK q).1 x hx (up x⁻¹)
        simp only [J, w, (C.xx g (kD q) _).2]
        simp [q, Set.indicator_apply, apply_ite conj]
      · simp [J, q]
    rw [← integral_mul_right_eq_self _ (up x⁻¹)]
    simp only [t]
    rw [integral_indicator_const _ ((C.cy.mono kD).isOpen_inter_preimage oK oL).measurableSet, f'', Complex.real_smul]
    push_cast; ring
  have : ∫ g, conj (A g) * W g ∂μ = ∫ g, ∫ x, J g x ∂ν ∂μ := by
    simp only [A, J, ← integral_conj, integral_mul_const]
  rw [this, integral_integral_swap iJ]
  simp only [inner]
  rw [integral_const_mul]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 pc.ne') ne

end UnramifiedPlaces.PotentialAutomorphy.CuspFormRigidity.SeedP
