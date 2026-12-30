import Gln.ArtinConjecture.GaloisFields.Topology.KoecherCells.Statements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.RelativeInteriorFaces
open Classical Pointwise Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem mem_ii (t : Set E) (x : E) : x ∈ intrinsicInterior ℝ t ↔
    x ∈ affineSpan ℝ t ∧ ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, y ∈ affineSpan ℝ t → y ∈ t := by
  rw [mem_intrinsicInterior]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨V, hVs, hV, hyV⟩ := mem_interior.1 hy
    obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hV
    exact ⟨y.2, U, hU, hyV, fun z hz hz' => @hVs ⟨z, hz'⟩ hz⟩
  · rintro ⟨hx, U, hU, hxU, hUt⟩
    exact ⟨⟨x, hx⟩, mem_interior.2 ⟨Subtype.val ⁻¹' U, fun z hz => hUt _ hz z.2,
      hU.preimage continuous_subtype_val, hxU⟩, rfl⟩

theorem seg {t : Set E} (ht : Convex ℝ t) {v a : E} (hv : v ∈ t) (ha : a ∈ intrinsicInterior ℝ t)
    {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) : (1 - τ) • v + τ • a ∈ intrinsicInterior ℝ t := by
  obtain ⟨haA, U, hU, haU, hUt⟩ := (mem_ii t a).1 ha
  have hat : a ∈ t := intrinsicInterior_subset ha
  have hmt : (1 - τ) • v + τ • a ∈ t := ht hv hat (by linarith) h0.le (by ring)
  have hmA : (1 - τ) • v + τ • a ∈ affineSpan ℝ t := subset_affineSpan ℝ t hmt
  refine (mem_ii t _).2 ⟨hmA, (fun y => a + τ⁻¹ • (y - ((1 - τ) • v + τ • a))) ⁻¹' U,
    hU.preimage (by fun_prop), by simpa using haU, fun y hy hyA => ?_⟩
  have hz : a + τ⁻¹ • (y - ((1 - τ) • v + τ • a)) ∈ t := by
    refine hUt _ hy ?_
    have hd : y - ((1 - τ) • v + τ • a) ∈ (affineSpan ℝ t).direction :=
      AffineSubspace.vsub_mem_direction hyA hmA
    have := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ τ⁻¹ hd) haA
    rwa [vadd_eq_add, add_comm] at this
  have hy' : y = (1 - τ) • v + τ • (a + τ⁻¹ • (y - ((1 - τ) • v + τ • a))) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]; abel
  rw [hy']
  exact ht hv hz (by linarith) h0.le (by ring)

theorem support [FiniteDimensional ℝ E] {t : Set E} (ht : Convex ℝ t) {p : E} (hp : p ∈ t)
    (hpi : p ∉ intrinsicInterior ℝ t) : ∃ ℓ : E →L[ℝ] ℝ, (∀ x ∈ t, ℓ p ≤ ℓ x) ∧ ∃ a ∈ t, ℓ p < ℓ a := by
  have hpA : p ∈ affineSpan ℝ t := subset_affineSpan ℝ t hp
  have hmemV : ∀ x ∈ t, x - p ∈ (affineSpan ℝ t).direction := fun x hx =>
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ t hx) hpA
  let s : Set (affineSpan ℝ t).direction := {w | (w : E) + p ∈ intrinsicInterior ℝ t}
  have hs_open : IsOpen s := by
    rw [isOpen_iff_forall_mem_open]
    intro w hw
    obtain ⟨-, U, hU, hwU, hUt⟩ := (mem_ii t _).1 hw
    refine ⟨(fun z : (affineSpan ℝ t).direction => (z : E) + p) ⁻¹' U, fun z hz => ?_,
      hU.preimage (by fun_prop), hwU⟩
    have hzA : (z : E) + p ∈ affineSpan ℝ t := by
      have := AffineSubspace.vadd_mem_of_mem_direction z.2 hpA
      rwa [vadd_eq_add] at this
    exact (mem_ii t _).2 ⟨hzA, U, hU, hz, hUt⟩
  have hs_conv : Convex ℝ s := by
    intro w1 hw1 w2 hw2 a b ha hb hab
    obtain rfl : a = 1 - b := by linarith
    show ((((1 - b) • w1 + b • w2 : (affineSpan ℝ t).direction)) : E) + p ∈ intrinsicInterior ℝ t
    have he : ((((1 - b) • w1 + b • w2 : (affineSpan ℝ t).direction)) : E) + p =
        (1 - b) • ((w1 : E) + p) + b • ((w2 : E) + p) := by
      simp only [Submodule.coe_add, Submodule.coe_smul]; module
    rw [he]
    rcases hb.eq_or_lt with hb0 | hb0
    · subst hb0; rw [sub_zero, one_smul, zero_smul, add_zero]; exact hw1
    · exact seg ht (intrinsicInterior_subset hw1) hw2 hb0 (by linarith)
  have h0 : (0 : (affineSpan ℝ t).direction) ∉ s := by
    show ((0 : (affineSpan ℝ t).direction) : E) + p ∉ intrinsicInterior ℝ t
    simpa using hpi
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hs_conv hs_open h0
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (affineSpan ℝ t).direction f
  obtain ⟨a0, ha0⟩ := Set.Nonempty.intrinsicInterior ht ⟨p, hp⟩
  have ha0t : a0 ∈ t := intrinsicInterior_subset ha0
  have key : ∀ x ∈ intrinsicInterior ℝ t, g (x - p) < 0 := by
    intro x hx
    have h := hf ⟨x - p, hmemV x (intrinsicInterior_subset hx)⟩
      (by show x - p + p ∈ intrinsicInterior ℝ t; rw [sub_add_cancel]; exact hx)
    rw [map_zero] at h
    exact (hg _).trans_lt h
  have hneg : g (a0 - p) < 0 := key a0 ha0
  have hle : ∀ x ∈ t, g (x - p) ≤ 0 := by
    intro x hx
    by_contra hcon
    have hcon : 0 < g (x - p) := not_le.1 hcon
    set τ := g (x - p) / (g (x - p) - g (a0 - p)) with hτ
    have hde : g (x - p) - g (a0 - p) ≠ 0 := by linarith
    have hτd : τ * (g (x - p) - g (a0 - p)) = g (x - p) := div_mul_cancel₀ _ hde
    have hτ0 : 0 < τ := div_pos hcon (by linarith)
    have hτ1 : τ ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have h1 := key _ (seg ht hx ha0 hτ0 hτ1)
    have h2 : g ((1 - τ) • x + τ • a0 - p) = (1 - τ) * g (x - p) + τ * g (a0 - p) := by
      have : (1 - τ) • x + τ • a0 - p = (1 - τ) • (x - p) + τ • (a0 - p) := by module
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h3 : (1 - τ) * g (x - p) + τ * g (a0 - p) = 0 := by linear_combination -hτd
    linarith
  refine ⟨-g, fun x hx => ?_, a0, ha0t, ?_⟩
  · have := hle x hx; rw [map_sub] at this; simp; linarith
  · have := hneg; rw [map_sub] at this; simp; linarith

theorem face_hull (G : Finset E) (ℓ : E →L[ℝ] ℝ) (c : ℝ) (hG : ∀ v ∈ G, c ≤ ℓ v) {p : E}
    (hp : p ∈ convexHull ℝ (↑G : Set E)) (hc : ℓ p = c) :
    p ∈ convexHull ℝ (↑(G.filter (fun v => ℓ v = c)) : Set E) := by
  obtain ⟨w, hw0, hw1, hwp⟩ := Finset.mem_convexHull'.1 hp
  have hlp : ℓ p = ∑ v ∈ G, w v * ℓ v := by rw [← hwp, map_sum]; simp [smul_eq_mul]
  have hsum : ∑ v ∈ G, w v * (ℓ v - c) = 0 := by
    rw [Finset.sum_congr rfl (fun v _ => mul_sub (w v) (ℓ v) c), Finset.sum_sub_distrib, ← Finset.sum_mul,
      hw1, ← hlp, hc]; ring
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun v hv => mul_nonneg (hw0 v hv) (sub_nonneg.2 (hG v hv)))).1 hsum
  have hne : ∀ v ∈ G, w v ≠ 0 → ℓ v = c := fun v hv h => by
    rcases mul_eq_zero.1 (hz v hv) with h' | h'
    · exact absurd h' h
    · linarith
  refine Finset.mem_convexHull'.2 ⟨w, fun v hv => hw0 v (Finset.mem_filter.1 hv).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne (fun v hv h => hne v hv h), hw1]
  · rw [Finset.sum_filter_of_ne (fun v hv h => hne v hv (fun h0 => h (by simp [h0]))), hwp]

theorem compose (F : Finset E) (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (c₁ c₂ : ℝ) (h1 : ∀ v ∈ F, c₁ ≤ ℓ₁ v)
    (h2 : ∀ v ∈ F, ℓ₁ v = c₁ → c₂ ≤ ℓ₂ v) :
    ∃ (ℓ : E →L[ℝ] ℝ) (c : ℝ), (∀ v ∈ F, c ≤ ℓ v) ∧
      F.filter (fun v => ℓ v = c) = (F.filter (fun v => ℓ₁ v = c₁)).filter (fun v => ℓ₂ v = c₂) := by
  have hev : ∀ᶠ M : ℝ in atTop, ∀ v ∈ F, ℓ₁ v ≠ c₁ → c₂ - ℓ₂ v < M * (ℓ₁ v - c₁) := by
    rw [eventually_all_finset]
    intro v hv
    by_cases he : ℓ₁ v = c₁
    · exact Eventually.of_forall fun _ h => absurd he h
    · have hd : 0 < ℓ₁ v - c₁ := lt_of_le_of_ne (sub_nonneg.2 (h1 v hv)) (fun h => he (by linarith))
      exact ((tendsto_id.atTop_mul_const hd).eventually_gt_atTop (c₂ - ℓ₂ v)).mono fun M hM _ => hM
  obtain ⟨M, hM⟩ := hev.exists
  refine ⟨ℓ₂ + M • ℓ₁, c₂ + M * c₁, fun v hv => ?_, ?_⟩
  · simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    by_cases he : ℓ₁ v = c₁
    · rw [he]; linarith [h2 v hv he]
    · have := hM v hv he; rw [mul_sub] at this; linarith
  · ext v
    simp only [Finset.mem_filter, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨hv, hc⟩
      by_cases he : ℓ₁ v = c₁
      · rw [he] at hc; exact ⟨⟨hv, he⟩, by linarith⟩
      · have := hM v hv he; rw [mul_sub] at this; linarith
    · rintro ⟨⟨hv, he⟩, hc⟩
      exact ⟨hv, by rw [he, hc]⟩

end ArtinGaloisProofs.RelativeInteriorFaces
