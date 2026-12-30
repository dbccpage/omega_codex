import Gln.ArtinConjecture.GaloisFields.Topology.InvariantFans.LevelSetStatements

set_option autoImplicit false

noncomputable section
namespace ArtinGaloisProofs.SimplicialToPolyhedralFan
open Classical Pointwise ArtinGalois.TFan

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem sum_toFinset {M : Type} [AddCommMonoid M] (g : List E) (hn : Function.Injective g.get) (f : E → M) :
    ∑ v ∈ g.toFinset, f v = ∑ i, f (g.get i) := by
  have h : g.toFinset = Finset.univ.image g.get := by
    ext x; simp [List.mem_iff_get]
  rw [h, Finset.sum_image (fun a _ b _ hab => hn hab)]

theorem mem_openConeOf (g : List E) (hn : Function.Injective g.get) (x : E) :
    x ∈ openConeOf g ↔ ∃ W : E → ℝ, (∀ v ∈ g.toFinset, 0 < W v) ∧ x = ∑ v ∈ g.toFinset, W v • v := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Function.extend g.get w 0, fun v hv => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hv)
      rw [hn.extend_apply]; exact hw i
    · rw [sum_toFinset g hn]
      exact Finset.sum_congr rfl fun i _ => by rw [hn.extend_apply]
  · rintro ⟨W, hW, rfl⟩
    exact ⟨fun i => W (g.get i), fun i => hW _ (List.mem_toFinset.2 (List.get_mem g i)),
      sum_toFinset g hn _⟩

theorem exists_coord [FiniteDimensional ℝ E] (g : List E) (hg : LinearIndependent ℝ g.get) :
    ∃ φ : E → (E →L[ℝ] ℝ), ∀ v ∈ g.toFinset, ∀ u ∈ g.toFinset, φ v u = if u = v then (1 : ℝ) else 0 := by
  have h : ∀ i : Fin g.length, ∃ f : E →ₗ[ℝ] ℝ, ∀ j, f (g.get j) = if j = i then (1 : ℝ) else 0 := by
    intro i
    obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Finsupp.lapply i).comp hg.repr)
    refine ⟨f, fun j => ?_⟩
    have := LinearMap.congr_fun hf ⟨g.get j, Submodule.subset_span ⟨j, rfl⟩⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lapply_apply] at this
    rw [this, hg.repr_eq_single j _ rfl, Finsupp.single_apply]
  choose f hf using h
  refine ⟨Function.extend g.get (fun i => LinearMap.toContinuousLinearMap (f i)) 0, fun v hv u hu => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hv)
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 (List.mem_toFinset.1 hu)
  rw [hg.injective.extend_apply, LinearMap.coe_toContinuousLinearMap', hf]
  exact if_congr hg.injective.eq_iff.symm rfl rfl

variable {s : Finset E} {φ : E → (E →L[ℝ] ℝ)}

theorem coord_sum (hφ : ∀ v ∈ s, ∀ u ∈ s, φ v u = if u = v then (1 : ℝ) else 0) (W : E → ℝ) {v : E}
    (hv : v ∈ s) : φ v (∑ u ∈ s, W u • u) = W v := by
  rw [map_sum, Finset.sum_eq_single_of_mem v hv]
  · simp [hφ v hv v hv]
  · intro u hu hne; simp [hφ v hv u hu, hne]

theorem mem_hull (x : E) : x ∈ convexHull ℝ (↑s : Set E) ↔
    ∃ w : E → ℝ, (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ x = ∑ v ∈ s, w v • v := by
  rw [Finset.convexHull_eq]
  constructor
  · rintro ⟨w, hw, h1, rfl⟩
    exact ⟨w, hw, h1, Finset.centerMass_eq_of_sum_1 _ _ h1⟩
  · rintro ⟨w, hw, h1, rfl⟩
    exact ⟨w, hw, h1, Finset.centerMass_eq_of_sum_1 _ _ h1⟩

theorem affineSpan_coord (hφ : ∀ v ∈ s, ∀ u ∈ s, φ v u = if u = v then (1 : ℝ) else 0) {x : E}
    (hx : x ∈ affineSpan ℝ (↑s : Set E)) : x = ∑ v ∈ s, φ v x • v ∧ ∑ v ∈ s, φ v x = 1 := by
  refine affineSpan_induction (p := fun x => x = ∑ v ∈ s, φ v x • v ∧ ∑ v ∈ s, φ v x = 1) hx
    (fun y hy => ?_) (fun c u v w hu hv hw => ?_)
  · have hy : y ∈ s := hy
    constructor
    · rw [Finset.sum_eq_single_of_mem y hy]
      · simp [hφ y hy y hy]
      · intro u hu hne; simp [hφ u hu y hy, Ne.symm hne]
    · rw [Finset.sum_eq_single_of_mem y hy]
      · simp [hφ y hy y hy]
      · intro u hu hne; simp [hφ u hu y hy, Ne.symm hne]
  · simp only [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, smul_eq_mul, add_smul, mul_smul,
      sub_smul, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.mul_sum,
      ← hu.1, ← hv.1, ← hw.1, hu.2, hv.2, hw.2]
    exact ⟨trivial, by ring⟩

theorem zero_notMem (hφ : ∀ v ∈ s, ∀ u ∈ s, φ v u = if u = v then (1 : ℝ) else 0) :
    (0 : E) ∉ affineSpan ℝ (↑s : Set E) := by
  intro h
  simpa using (affineSpan_coord hφ h).2

theorem notMem_hull_erase (hφ : ∀ v ∈ s, ∀ u ∈ s, φ v u = if u = v then (1 : ℝ) else 0) {v : E} (hv : v ∈ s) :
    v ∉ convexHull ℝ (↑(s.erase v) : Set E) := by
  intro h
  obtain ⟨w, -, -, he⟩ := (mem_hull v).1 h
  have h0 : φ v (∑ u ∈ s.erase v, w u • u) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun u hu => by
      simp [hφ v hv u (Finset.mem_of_mem_erase hu), Finset.ne_of_mem_erase hu]
  rw [← he, hφ v hv v hv] at h0
  simp at h0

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

theorem mem_intrinsicInterior_convexHull_iff (hφ : ∀ v ∈ s, ∀ u ∈ s, φ v u = if u = v then (1 : ℝ) else 0) (x : E) :
    x ∈ intrinsicInterior ℝ (convexHull ℝ (↑s : Set E)) ↔
    ∃ w : E → ℝ, (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧ x = ∑ v ∈ s, w v • v := by
  rw [mem_ii, affineSpan_convexHull]
  constructor
  · rintro ⟨hxA, U, hU, hxU, hUt⟩
    obtain ⟨w, hw, h1, hx⟩ := (mem_hull x).1 (hUt x hxU hxA)
    refine ⟨w, fun v hv => ?_, h1, hx⟩
    by_contra hneg
    have hwv : w v = 0 := le_antisymm (not_lt.1 hneg) (hw v hv)
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ s, w u ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; exact one_ne_zero)
    have huv : u ≠ v := fun e => hu0 (e ▸ hwv)
    have hopen : IsOpen ((fun ε : ℝ => x + ε • (u - v)) ⁻¹' U) := hU.preimage (by fun_prop)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by simpa using hxU)
    have hy : x + (r / 2) • (u - v) ∈ U := hball (by simp [abs_of_pos hr]; linarith)
    have hyA : x + (r / 2) • (u - v) ∈ affineSpan ℝ (↑s : Set E) := by
      have := AffineSubspace.smul_vsub_vadd_mem _ (r / 2) (subset_affineSpan ℝ _ (Finset.mem_coe.2 hu))
        (subset_affineSpan ℝ _ (Finset.mem_coe.2 hv)) hxA
      rw [vadd_eq_add, vsub_eq_sub, add_comm] at this
      exact this
    obtain ⟨w', hw', -, hy'⟩ := (mem_hull _).1 (hUt _ hy hyA)
    have h2 := congrArg (φ v) hy'
    rw [coord_sum hφ w' hv, map_add, map_smul, map_sub, hx, coord_sum hφ w hv, hφ v hv u hu,
      hφ v hv v hv, hwv] at h2
    simp [huv] at h2
    linarith [hw' v hv]
  · rintro ⟨w, hw, h1, rfl⟩
    have hin : ∑ v ∈ s, w v • v ∈ convexHull ℝ (↑s : Set E) := (mem_hull _).2 ⟨w, fun v hv => (hw v hv).le, h1, rfl⟩
    refine ⟨convexHull_subset_affineSpan _ hin, ⋂ v ∈ s, {y | 0 < φ v y}, ?_, ?_, fun y hy hyA => ?_⟩
    · exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const (φ v).continuous
    · simp only [Set.mem_iInter]
      intro v hv
      show 0 < φ v _
      rw [coord_sum hφ w hv]; exact hw v hv
    · simp only [Set.mem_iInter] at hy
      obtain ⟨he, hs⟩ := affineSpan_coord hφ hyA
      exact (mem_hull y).2 ⟨fun v => φ v y, fun v hv => (hy v hv).le, hs, he⟩

theorem openCone_iff (hne : s.Nonempty) (hφ : ∀ v ∈ s, ∀ u ∈ s, φ v u = if u = v then (1 : ℝ) else 0) (x : E) :
    (∃ W : E → ℝ, (∀ v ∈ s, 0 < W v) ∧ x = ∑ v ∈ s, W v • v) ↔
    ∃ t : ℝ, 0 < t ∧ t • x ∈ intrinsicInterior ℝ (convexHull ℝ (↑s : Set E)) := by
  constructor
  · rintro ⟨W, hW, rfl⟩
    have hT : 0 < ∑ v ∈ s, W v := Finset.sum_pos hW hne
    refine ⟨(∑ v ∈ s, W v)⁻¹, inv_pos.2 hT, (mem_intrinsicInterior_convexHull_iff hφ _).2
      ⟨fun v => (∑ v ∈ s, W v)⁻¹ * W v, fun v hv => mul_pos (inv_pos.2 hT) (hW v hv), ?_, ?_⟩⟩
    · rw [← Finset.mul_sum, inv_mul_cancel₀ hT.ne']
    · simp only [Finset.smul_sum, mul_smul]
  · rintro ⟨t, ht, hx⟩
    obtain ⟨w, hw, -, he⟩ := (mem_intrinsicInterior_convexHull_iff hφ _).1 hx
    refine ⟨fun v => t⁻¹ * w v, fun v hv => mul_pos (inv_pos.2 ht) (hw v hv), ?_⟩
    simp only [mul_smul, ← Finset.smul_sum, ← he, inv_smul_smul₀ ht.ne']

theorem smul_hull_subset_coneOf (g : List E) (hn : Function.Injective g.get) {t : ℝ} (ht : 0 < t) :
    t • convexHull ℝ (↑g.toFinset : Set E) ⊆ coneOf g := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨w, hw, -, rfl⟩ := (mem_hull y).1 hy
  refine ⟨fun i => t * w (g.get i), fun i => mul_nonneg ht.le (hw _ (List.mem_toFinset.2 (List.get_mem g i))), ?_⟩
  show t • _ = _
  rw [sum_toFinset g hn, Finset.smul_sum]
  simp only [mul_smul]

theorem exists_erase {α : Type} {l g : List α} (h : l.Sublist g) :
    l ≠ g → ∃ k < g.length, l.Sublist (g.eraseIdx k) := by
  induction h with
  | slnil => simp
  | cons a h _ => exact fun _ => ⟨0, by simp, h⟩
  | cons_cons a h ih =>
    intro hne
    obtain ⟨k, hk, hk'⟩ := ih (fun e => hne (e ▸ rfl))
    exact ⟨k + 1, by simpa using hk, by rw [List.eraseIdx_cons_succ]; exact hk'.cons_cons a⟩

theorem sublist_mem {Ω : Set E} {F : Set (List E)} (hF : IsSimplicialFan Ω F) :
    ∀ n, ∀ g ∈ F, g.length = n → ∀ l : List E, l.Sublist g → l ≠ [] → l ∈ F := by
  intro n
  induction n with
  | zero => intro g hg hlen; exact absurd (List.length_eq_zero_iff.1 hlen) (hF.gens g hg).1
  | succ n ih =>
    intro g hg hlen l hl hne
    by_cases he : l = g
    · exact he ▸ hg
    obtain ⟨k, hk, hk'⟩ := exists_erase hl he
    have hlen' : (g.eraseIdx k).length = n := by rw [List.length_eraseIdx_of_lt hk]; omega
    have h1 := hk'.length_le
    have h2 := List.length_pos_of_ne_nil hne
    exact ih _ (hF.face g hg (by omega) k hk) hlen' l hk' hne

end ArtinGaloisProofs.SimplicialToPolyhedralFan
