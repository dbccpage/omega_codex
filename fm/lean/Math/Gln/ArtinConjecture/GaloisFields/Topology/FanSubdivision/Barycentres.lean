import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.Statements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.FanBarycentricSubdivision
open Classical ArtinGalois.TFan Set

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ClosedCone (F : Finset E) : Set E :=
  {x | ∃ w : E → ℝ, (∀ v ∈ F, 0 ≤ w v) ∧ x = ∑ v ∈ F, w v • v}

def PositiveCone₂ (F : Finset E) : Set E :=
  {x | ∃ w : E → ℝ, (∀ v ∈ F, 0 < w v) ∧ x = ∑ v ∈ F, w v • v}

def bc (F : Finset E) : E := ∑ v ∈ F, (F.card : ℝ)⁻¹ • v

theorem mem_Cn_of_mem_PC {F : Finset E} {x : E} (h : x ∈ PositiveCone₂ F) : x ∈ ClosedCone F := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, fun v hv => (hw v hv).le, rfl⟩

theorem zero_mem_closedCone (F : Finset E) : (0 : E) ∈ ClosedCone F := ⟨0, by simp, by simp⟩

theorem smul_mem_closedCone {F : Finset E} {x : E} {t : ℝ} (ht : 0 ≤ t) (h : x ∈ ClosedCone F) : t • x ∈ ClosedCone F := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨fun v => t * w v, fun v hv => mul_nonneg ht (hw v hv), by simp [Finset.smul_sum, smul_smul]⟩

theorem add_mem_closedCone {F : Finset E} {x y : E} (h : x ∈ ClosedCone F) (h' : y ∈ ClosedCone F) : x + y ∈ ClosedCone F := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  exact ⟨fun v => w v + w' v, fun v hv => add_nonneg (hw v hv) (hw' v hv),
    by simp [add_smul, Finset.sum_add_distrib]⟩

theorem smul_mem_positiveCone {F : Finset E} {x : E} {t : ℝ} (ht : 0 < t) (h : x ∈ PositiveCone₂ F) : t • x ∈ PositiveCone₂ F := by
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨fun v => t * w v, fun v hv => mul_pos ht (hw v hv), by simp [Finset.smul_sum, smul_smul]⟩

theorem add_mem_positiveCone_of_mem_closedCone {F : Finset E} {x y : E} (h : x ∈ PositiveCone₂ F) (h' : y ∈ ClosedCone F) : x + y ∈ PositiveCone₂ F := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  exact ⟨fun v => w v + w' v, fun v hv => add_pos_of_pos_of_nonneg (hw v hv) (hw' v hv),
    by simp [add_smul, Finset.sum_add_distrib]⟩

theorem closedCone_mono {F F' : Finset E} (hs : F' ⊆ F) {x : E} (h : x ∈ ClosedCone F') : x ∈ ClosedCone F := by
  obtain ⟨w, hw, rfl⟩ := h
  refine ⟨fun v => if v ∈ F' then w v else 0, fun v _ => ?_, ?_⟩
  · beta_reduce
    split_ifs with hv
    · exact hw v hv
    · exact le_rfl
  · simp only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hs]

theorem mem_closedCone_of_mem {F : Finset E} {v : E} (hv : v ∈ F) : v ∈ ClosedCone F :=
  closedCone_mono (Finset.singleton_subset_iff.2 hv) ⟨1, by simp, by simp⟩

theorem barycentre_mem_PC {F : Finset E} (h : F.Nonempty) : bc F ∈ PositiveCone₂ F :=
  ⟨fun _ => (F.card : ℝ)⁻¹, fun v _ => by have := h.card_pos; positivity, rfl⟩

theorem mem_span_of_mem_closedCone {F : Finset E} {x : E} (h : x ∈ ClosedCone F) : x ∈ Submodule.span ℝ (↑F : Set E) := by
  obtain ⟨w, _, rfl⟩ := h
  exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (Submodule.subset_span hv)

theorem convex_positiveCone (F : Finset E) : Convex ℝ (PositiveCone₂ F) := by
  refine convex_iff_forall_pos.2 fun x hx y hy a b ha hb _ => ?_
  exact add_mem_positiveCone_of_mem_closedCone (smul_mem_positiveCone ha hx) (mem_Cn_of_mem_PC (smul_mem_positiveCone hb hy))

theorem exists_phi {F : Finset E} (h : (0 : E) ∉ affineSpan ℝ (↑F : Set E)) (hn : F.Nonempty) :
    ∃ φ : E →ₗ[ℝ] ℝ, ∀ v ∈ F, φ v = 1 := by
  obtain ⟨v₀, hv₀⟩ := hn
  have hm : v₀ ∈ affineSpan ℝ (↑F : Set E) := mem_affineSpan ℝ hv₀
  have hD : v₀ ∉ (affineSpan ℝ (↑F : Set E)).direction := by
    intro hd
    apply h
    simpa using AffineSubspace.vadd_mem_of_mem_direction (neg_mem hd) hm
  obtain ⟨f, hf0, hfD⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hD inferInstance
  refine ⟨(f v₀)⁻¹ • f, fun v hv => ?_⟩
  have hd : v - v₀ ∈ (affineSpan ℝ (↑F : Set E)).direction :=
    AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ hv) hm
  have h2 : f (v - v₀) = 0 := (Submodule.eq_bot_iff _).1 hfD _ ⟨_, hd, rfl⟩
  rw [map_sub, sub_eq_zero] at h2
  simp [h2, hf0]

theorem phi_sum {F : Finset E} {φ : E →ₗ[ℝ] ℝ} (hφ : ∀ v ∈ F, φ v = 1) (w : E → ℝ) :
    φ (∑ v ∈ F, w v • v) = ∑ v ∈ F, w v := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun v hv => by simp [hφ v hv]

theorem pos_of_mem_positiveCone {F : Finset E} {φ : E →ₗ[ℝ] ℝ} (hφ : ∀ v ∈ F, φ v = 1) (hn : F.Nonempty) {x : E}
    (hx : x ∈ PositiveCone₂ F) : 0 < φ x := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [phi_sum hφ]; exact Finset.sum_pos hw hn

theorem pos_of_mem_closedCone_of_ne_zero {F : Finset E} {φ : E →ₗ[ℝ] ℝ} (hφ : ∀ v ∈ F, φ v = 1) {x : E}
    (hx : x ∈ ClosedCone F) (h0 : x ≠ 0) : 0 < φ x := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [phi_sum hφ]
  refine (Finset.sum_nonneg hw).lt_of_ne' fun he => h0 ?_
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [(Finset.sum_eq_zero_iff_of_nonneg hw).1 he v hv, zero_smul]

theorem exists_smul_mem_convexHull_of_mem_closedCone {F : Finset E} {x : E} (hx : x ∈ ClosedCone F) (h0 : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t • x ∈ convexHull ℝ (↑F : Set E) := by
  obtain ⟨w, hw, rfl⟩ := hx
  have hs : 0 < ∑ v ∈ F, w v := (Finset.sum_nonneg hw).lt_of_ne' fun he => h0 <|
    Finset.sum_eq_zero fun v hv => by rw [(Finset.sum_eq_zero_iff_of_nonneg hw).1 he v hv, zero_smul]
  exact ⟨_, inv_pos.2 hs, Finset.centerMass_mem_convexHull F hw hs fun v hv => hv⟩

variable [FiniteDimensional ℝ E]

theorem exists_isOpen_convex_inter_span_positiveCone (F : Finset E) :
    ∃ O : Set E, IsOpen O ∧ Convex ℝ O ∧ ∀ x ∈ Submodule.span ℝ (↑F : Set E), x ∈ O ↔ x ∈ PositiveCone₂ F := by
  set V := Submodule.span ℝ (↑F : Set E) with hV
  let T : ({v // v ∈ F} → ℝ) →ₗ[ℝ] V :=
    Fintype.linearCombination ℝ (fun v : {v // v ∈ F} => (⟨v.1, Submodule.subset_span v.2⟩ : V))
  have hTc : ∀ w, (T w : E) = ∑ v : {v // v ∈ F}, w v • v.1 := fun w => by
    simp [T, Fintype.linearCombination_apply]
  have hsurj : Function.Surjective T := by
    intro y
    obtain ⟨c, hc⟩ := Submodule.mem_span_finset.1 y.2
    refine ⟨fun v => c v.1, Subtype.ext ?_⟩
    rw [hTc, Finset.sum_coe_sort F fun v => c v • v]
    exact hc.2
  let Pos : Set ({v // v ∈ F} → ℝ) := Set.univ.pi fun _ => Ioi (0 : ℝ)
  have hPo : IsOpen Pos := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  refine ⟨V.orthogonalProjection ⁻¹' (T '' Pos),
    ((LinearMap.isOpenMap_of_finiteDimensional T hsurj) Pos hPo).preimage
      V.orthogonalProjection.continuous,
    (Convex.linear_image (convex_pi fun _ _ => convex_Ioi (0 : ℝ)) T).linear_preimage
      V.orthogonalProjection.toLinearMap, ?_⟩
  intro x hx
  have hp : (V.orthogonalProjection x : E) = x := Submodule.starProjection_eq_self_iff.2 hx
  constructor
  · rintro ⟨w, hw, he⟩
    refine ⟨fun v => if h : v ∈ F then w ⟨v, h⟩ else 0, fun v hv => ?_, ?_⟩
    · simpa [hv] using hw ⟨v, hv⟩ trivial
    · rw [← hp, ← he, hTc, ← Finset.sum_coe_sort F]
      exact Finset.sum_congr rfl fun v _ => by simp
  · rintro ⟨w, hw, he⟩
    refine ⟨fun v => w v.1, fun v _ => hw v.1 v.2, Subtype.ext ?_⟩
    rw [hTc, hp, Finset.sum_coe_sort F fun v => w v • v, he]

theorem sep {F : Finset E} {y : E} (hn : F.Nonempty) (hy : y ∈ ClosedCone F) (hy' : y ∉ PositiveCone₂ F) :
    ∃ ℓ : E →L[ℝ] ℝ, (∀ v ∈ F, 0 ≤ ℓ v) ∧ 0 < ℓ (bc F) ∧ ℓ y = 0 := by
  obtain ⟨O, hO, hOc, hOiff⟩ := exists_isOpen_convex_inter_span_positiveCone F
  have hyO : y ∉ O := fun h => hy' ((hOiff y (mem_span_of_mem_closedCone hy)).1 h)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hOc hO hyO
  have hlt : ∀ a ∈ PositiveCone₂ F, f a < f y := fun a ha => hf a ((hOiff a (mem_span_of_mem_closedCone (mem_Cn_of_mem_PC ha))).2 ha)
  have hb := barycentre_mem_PC hn
  have hle : ∀ a ∈ PositiveCone₂ F, f a ≤ 0 := by
    intro a ha
    by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (f y / f a)
    have := hlt _ (smul_mem_positiveCone (t := (n : ℝ) + 1) (by positivity) ha)
    rw [map_smul, smul_eq_mul] at this
    rw [div_lt_iff₀ hpos] at hn
    nlinarith
  have hv0 : ∀ a ∈ ClosedCone F, f a ≤ 0 := by
    intro a ha
    by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (-f (bc F) / f a)
    rw [div_lt_iff₀ hpos] at hn
    have := hle _ (add_mem_positiveCone_of_mem_closedCone hb (smul_mem_closedCone (t := (n : ℝ)) (by positivity) ha))
    rw [map_add, map_smul, smul_eq_mul] at this
    linarith
  have hy0 : f y = 0 := by
    refine le_antisymm (hv0 y hy) ?_
    by_contra hneg
    push Not at hneg
    obtain ⟨n, hn⟩ := exists_nat_gt (f (bc F) / f y)
    rw [div_lt_iff_of_neg hneg] at hn
    have := hlt _ (smul_mem_positiveCone (t := ((n : ℝ) + 1)⁻¹) (by positivity) hb)
    rw [map_smul, smul_eq_mul, inv_mul_lt_iff₀ (by positivity)] at this
    linarith
  exact ⟨-f, fun v hv => by simpa using hv0 v (mem_closedCone_of_mem hv), by simpa [hy0] using hlt _ hb, by simp [hy0]⟩

theorem exists_smul_mem_intrinsicInterior_of_mem_PC {F : Finset E} (h : (0 : E) ∉ affineSpan ℝ (↑F : Set E)) (hn : F.Nonempty) {x : E}
    (hx : x ∈ PositiveCone₂ F) : ∃ t : ℝ, 0 < t ∧ t • x ∈ intrinsicInterior ℝ (convexHull ℝ (↑F : Set E)) := by
  obtain ⟨φ, hφ⟩ := exists_phi h hn
  have hpos := pos_of_mem_positiveCone hφ hn hx
  obtain ⟨O, hO, -, hOiff⟩ := exists_isOpen_convex_inter_span_positiveCone F
  have hz := smul_mem_positiveCone (inv_pos.2 hpos) hx
  have hconv : ∀ z ∈ PositiveCone₂ F, φ z = 1 → z ∈ convexHull ℝ (↑F : Set E) := by
    rintro z ⟨w, hw, rfl⟩ h1
    rw [phi_sum hφ] at h1
    rw [show ∑ v ∈ F, w v • v = F.centerMass w id from (Finset.centerMass_eq_of_sum_1 F id h1).symm]
    exact Finset.centerMass_mem_convexHull F (fun v hv => (hw v hv).le) (by rw [h1]; norm_num) fun v hv => hv
  have hzc := hconv _ hz (by simp [hpos.ne'])
  refine ⟨_, inv_pos.2 hpos, mem_intrinsicInterior.2 ⟨⟨_, subset_affineSpan ℝ _ hzc⟩, ?_, rfl⟩⟩
  refine interior_maximal (t := (fun p : affineSpan ℝ (convexHull ℝ (↑F : Set E)) => (p : E)) ⁻¹' O)
    ?_ (hO.preimage continuous_subtype_val) ((hOiff _ (mem_span_of_mem_closedCone (mem_Cn_of_mem_PC hz))).2 hz)
  rintro ⟨p, hp⟩ hpO
  rw [affineSpan_convexHull] at hp
  have hs : p ∈ Submodule.span ℝ (↑F : Set E) := affineSpan_subset_span hp
  refine hconv p ((hOiff p hs).1 hpO) ?_
  obtain ⟨v₀, hv₀⟩ := hn
  have hd := AffineSubspace.vsub_mem_direction hp (mem_affineSpan ℝ (show v₀ ∈ (↑F : Set E) from hv₀))
  rw [direction_affineSpan] at hd
  have hker : vectorSpan ℝ (↑F : Set E) ≤ φ.ker := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [vsub_eq_sub, hφ a ha, hφ b hb]
  have := hker hd
  simp only [vsub_eq_sub, LinearMap.mem_ker, map_sub, hφ v₀ hv₀, sub_eq_zero] at this
  exact this

theorem mem_PC_of_mem_intrinsicInterior {F : Finset E} (hn : F.Nonempty) {z : E}
    (hz : z ∈ intrinsicInterior ℝ (convexHull ℝ (↑F : Set E))) : z ∈ PositiveCone₂ F := by
  obtain ⟨p, hp, rfl⟩ := mem_intrinsicInterior.1 hz
  have hconv : convexHull ℝ (↑F : Set E) ⊆ ClosedCone F := by
    intro y hy
    obtain ⟨w, hw, h1, he⟩ := (Finset.convexHull_eq (R := ℝ) F).subset hy
    rw [Finset.centerMass_eq_of_sum_1 F id h1] at he
    exact ⟨w, hw, by simpa using he.symm⟩
  have hb : bc F ∈ affineSpan ℝ (convexHull ℝ (↑F : Set E)) := by
    refine subset_affineSpan ℝ _ ?_
    have hc : ∑ v ∈ F, (F.card : ℝ)⁻¹ = 1 := by
      have := hn.card_pos; simp; field_simp
    rw [show bc F = F.centerMass (fun _ => (F.card : ℝ)⁻¹) id from (Finset.centerMass_eq_of_sum_1 F id hc).symm]
    exact Finset.centerMass_mem_convexHull F (fun v _ => by positivity) (by rw [hc]; norm_num) fun v hv => hv
  let c : ℝ → affineSpan ℝ (convexHull ℝ (↑F : Set E)) := fun e =>
    ⟨e • ((p : E) - bc F) + p, AffineSubspace.smul_vsub_vadd_mem _ e p.2 hb p.2⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h0 : c 0 = p := Subtype.ext (by simp [c])
  have hev := (hc.tendsto 0).eventually_mem (h0.symm ▸ mem_interior_iff_mem_nhds.1 hp)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hm : (δ / 2) • ((p : E) - bc F) + p ∈ convexHull ℝ (↑F : Set E) :=
    hball (y := δ / 2) (by simp [Real.dist_eq, abs_of_pos, hδ, half_lt_self])
  have hh : 0 < δ / 2 := half_pos hδ
  have hq := smul_mem_positiveCone (inv_pos.2 (show (0:ℝ) < 1 + δ / 2 by linarith))
    (add_mem_positiveCone_of_mem_closedCone (smul_mem_positiveCone hh (barycentre_mem_PC hn)) (hconv hm))
  have he : ((1 + δ / 2)⁻¹) • ((δ / 2) • bc F + ((δ / 2) • ((p : E) - bc F) + (p : E))) = p := by
    rw [inv_smul_eq_iff₀ (by linarith)]; module
  rwa [he] at hq

theorem maximal {F : Finset E} (h : (0 : E) ∉ affineSpan ℝ (↑F : Set E)) (hn : F.Nonempty) {x : E}
    (hx : x ∈ PositiveCone₂ F) : ∃ a : ℝ, ∃ y : E, 0 < a ∧ y ∈ ClosedCone F ∧ y ∉ PositiveCone₂ F ∧ x = a • bc F + y := by
  obtain ⟨φ, hφ⟩ := exists_phi h hn
  obtain ⟨w0, hw0, hx0⟩ := hx
  let W : Set ({v // v ∈ F} → ℝ) :=
    {w | (∀ v, 0 ≤ w v ∧ w v ≤ φ x) ∧ ∑ v : {v // v ∈ F}, w v • v.1 = x}
  have hcl : IsClosed {w : {v // v ∈ F} → ℝ | ∑ v : {v // v ∈ F}, w v • v.1 = x} :=
    isClosed_eq (by fun_prop) continuous_const
  have hWc : IsCompact W := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc (a := (0:ℝ)) (b := φ x))
      ?_ fun w hw v _ => hw.1 v
    convert (isClosed_set_pi (i := Set.univ) fun (v : {v // v ∈ F}) _ => isClosed_Icc (a := (0:ℝ)) (b := φ x)).inter hcl
      using 1
    ext w; simp [W, Set.mem_pi, Pi.le_def, forall_and]
  have hmem : ∀ u : E → ℝ, (∀ v ∈ F, 0 ≤ u v) → x = ∑ v ∈ F, u v • v → (fun v : {v // v ∈ F} => u v.1) ∈ W := by
    intro u hu he
    refine ⟨fun v => ⟨hu v.1 v.2, ?_⟩, ?_⟩
    · rw [he, phi_sum hφ]; exact Finset.single_le_sum hu v.2
    · rw [he]; exact Finset.sum_coe_sort F fun v => u v • v
  haveI : Nonempty {v // v ∈ F} := hn.to_subtype
  let m : ({v // v ∈ F} → ℝ) → ℝ := fun w => Finset.univ.inf' Finset.univ_nonempty fun v => w v
  have hmc : Continuous m := Continuous.finset_inf'_apply _ fun v _ => continuous_apply v
  obtain ⟨w, hwW, hmax⟩ := hWc.exists_isMaxOn ⟨_, hmem w0 (fun v hv => (hw0 v hv).le) hx0⟩ hmc.continuousOn
  have hm0 : 0 < m w := lt_of_lt_of_le ((Finset.lt_inf'_iff _).2 fun v _ => hw0 v.1 v.2)
    (hmax (hmem w0 (fun v hv => (hw0 v hv).le) hx0))
  let u : E → ℝ := fun v => if h : v ∈ F then w ⟨v, h⟩ - m w else 0
  have hu : ∀ v ∈ F, 0 ≤ u v := fun v hv => by
    simp only [u, dif_pos hv, sub_nonneg]; exact Finset.inf'_le _ (Finset.mem_univ _)
  have hcard : 0 < (F.card : ℝ) := by exact_mod_cast hn.card_pos
  have hbc : ∀ s : ℝ, (s * F.card) • bc F = ∑ v ∈ F, s • v := fun s => by
    rw [bc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [smul_smul]; congr 1; field_simp
  have heq : x = (m w * F.card) • bc F + ∑ v ∈ F, u v • v := by
    rw [hbc, ← Finset.sum_add_distrib, ← hwW.2, ← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun v _ => by simp [u, ← add_smul]
  refine ⟨_, _, mul_pos hm0 hcard, ⟨u, hu, rfl⟩, ?_, heq⟩
  rintro ⟨u', hu', he⟩
  have hW' := hmem (fun v => m w + u' v) (fun v hv => (add_pos hm0 (hu' v hv)).le) (by
    rw [heq, he, hbc, ← Finset.sum_add_distrib]; simp [add_smul])
  have hlt : m w < m (fun v => m w + u' v.1) :=
    (Finset.lt_inf'_iff _).2 fun v _ => by have := hu' v.1 v.2; linarith
  exact absurd (hmax hW') (not_le.2 hlt)

end ArtinGaloisProofs.FanBarycentricSubdivision
end
