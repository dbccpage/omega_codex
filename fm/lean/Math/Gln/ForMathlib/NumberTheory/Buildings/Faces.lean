import Gln.ForMathlib.NumberTheory.Buildings.Gauge
import Gln.ForMathlib.Compatibility.Lemmas

open Module
open scoped Pointwise

namespace Science.Buildings

section Mean

variable {K V : Type*} [NormedField K] [AddCommGroup V] [Module K V]

theorem UltraNorm.exists_mean {T : Type*} [Finite T] [Nonempty T] (g : T → UltraNorm K V)
    (hg : ∀ i j, Monovary (g i) (g j)) : ∃ μ : UltraNorm K V,
      (∀ v w, μ v ≤ μ w ↔ ∀ i, g i v ≤ g i w) ∧
      ((∀ i, (g i).FormsBounded) → μ.FormsBounded) := by
  have := Fintype.ofFinite T
  let N := Fintype.card T
  have hN : N ≠ 0 := Fintype.card_ne_zero
  let m : V → ℝ := fun v => (∏ i, g i v) ^ (N⁻¹ : ℝ)
  have h₀ (v) : 0 ≤ m v := by positivity
  have hpow (v) : m v ^ N = ∏ i, g i v := Real.rpow_inv_natCast_pow (by positivity) hN
  have hle (v w) : m v ≤ m w ↔ ∀ i, g i v ≤ g i w := by
    rw [← pow_le_pow_iff_left₀ (h₀ v) (h₀ w) hN, hpow, hpow]
    refine ⟨fun h i => le_of_not_gt fun hi => h.not_gt ?_,
      fun h => Finset.prod_le_prod₀ (fun _ _ => apply_nonneg _ _) fun i _ => h i⟩
    rcases eq_or_ne w 0 with rfl | hw
    · have hv : v ≠ 0 := fun h => by simp [h] at hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (map_zero _)]
      exact Finset.prod_pos fun j _ => (g j).pos hv
    · exact Finset.prod_lt_prod₀ (fun j _ => (g j).pos hw) (fun j _ => hg j i hi)
        ⟨i, Finset.mem_univ i, hi⟩
  have hna : IsNonarchimedean m := fun v w => by
    rcases le_total (m v) (m w) with h | h
    · exact le_max_of_le_right ((hle _ _).2 fun i =>
        ((g i).map_add_le_max v w).trans (max_le ((hle _ _).1 h i) le_rfl))
    · exact le_max_of_le_left ((hle _ _).2 fun i =>
        ((g i).map_add_le_max v w).trans (max_le le_rfl ((hle _ _).1 h i)))
  have hsmul (c : K) (v) : m (c • v) = ‖c‖ * m v := by
    rw [← pow_left_inj₀ (h₀ _) (mul_nonneg (norm_nonneg c) (h₀ v)) hN, mul_pow, hpow, hpow]
    simp [UltraNorm.map_smul, Finset.prod_mul_distrib, N]
  refine ⟨{ toFun := m
            map_zero' := by simpa using hsmul 0 0
            add_le' v w := (hna v w).trans (max_le_add_of_nonneg (h₀ v) (h₀ w))
            neg' v := by simpa using hsmul (-1) v
            smul' := hsmul
            eq_zero_of_map_eq_zero' v hv := by
              obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1
                ((hpow v).symm.trans (by rw [show m v = 0 from hv, zero_pow hN]))
              exact eq_zero_of_map_eq_zero _ hi
            isNonarchimedean' := hna }, hle, fun hb φ => ?_⟩
  choose C hC h using fun i => hb i φ
  have hC' : 0 < ∏ i, C i := Finset.prod_pos fun i _ => hC i
  refine ⟨(∏ i, C i) ^ (N⁻¹ : ℝ), by positivity, fun v => ?_⟩
  change _ ≤ _ * m v
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by positivity) (h₀ v)) hN, mul_pow, hpow,
    Real.rpow_inv_natCast_pow hC'.le hN, ← Finset.prod_mul_distrib]
  simpa [N] using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg (φ v))
    fun i _ => h i v

private theorem UltraNorm.IsOrthogonal.of_le_imp {ι : Type*} [Finite ι] {b : Basis ι K V}
    {μ x : UltraNorm K V} (h : μ.IsOrthogonal b) (hx : ∀ v w, μ v ≤ μ w → x v ≤ x w) :
    x.IsOrthogonal b :=
  UltraNorm.isOrthogonal_iff.2 fun v i => by
    rw [← x.map_smul]
    exact hx _ _ ((μ.map_smul _ _).trans_le (h.repr_le v i))

end Mean

section Action

variable {R K V : Type*} [CommRing R] [IsLocalRing R] [Field K] [Algebra R K] [AddCommGroup V]
  [Module K V] [Module R V] [IsScalarTower R K V] {ι : Type*}

theorem singleton_mem_building (Λ : LatticeClass R K V) : {Λ} ∈ building R K V :=
  ⟨Finset.singleton_nonempty Λ, by simp⟩

theorem Incident.smul {Λ Λ' : LatticeClass R K V} (h : Incident Λ Λ') (g : V ≃ₗ[K] V) :
    Incident (g • Λ) (g • Λ') := by
  obtain ⟨L, L', rfl, rfl, h₁, h₂⟩ := h
  exact ⟨g • L, g • L', rfl, rfl, (Submodule.map_smul'' _ _ _).ge.trans (Submodule.map_mono h₁),
    Submodule.map_mono h₂⟩

open scoped Classical in
private theorem image_smul_mem_building {s : Finset (LatticeClass R K V)} (hs : s ∈ building R K V)
    (g : V ≃ₗ[K] V) : s.image (g • ·) ∈ building R K V := by
  refine ⟨hs.1.image _, ?_⟩
  rw [Finset.coe_image]
  exact ((MulAction.injective g).injOn.pairwise_image).2 (hs.2.imp fun _ _ h => h.smul g)

open scoped Classical in
private theorem image_smul_mem_apartment [Finite ι] {b : Basis ι K V}
    {s : Finset (LatticeClass R K V)} (hs : s ∈ apartment R b) (g : V ≃ₗ[K] V) : s.image (g • ·) ∈ apartment R (b.map g) := by
  refine ⟨image_smul_mem_building hs.1 g, fun Λ hΛ => ?_⟩
  obtain ⟨Λ', hΛ', rfl⟩ := Finset.mem_image.1 hΛ
  obtain ⟨c, rfl⟩ := hs.2 Λ' hΛ'
  refine ⟨c, ?_⟩
  rw [Lattice.smul_toClass, Lattice.smul_ofBasis]
  congr 2
  ext i
  simp [Basis.unitsSMul_apply, Units.smul_def]

theorem isSimplicialIso_smul_apartment [Finite ι] (b : Basis ι K V) (g : V ≃ₗ[K] V) :
    IsSimplicialIso (apartment R b) (apartment R (b.map g)) (g • ·) := by
  classical
  refine ⟨(MulAction.injective g).injOn, SetLike.ext fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨s, hs, rfl⟩
    exact image_smul_mem_apartment hs g
  · refine ⟨t.image (g⁻¹ • ·), ?_, by simp [Finset.image_image, Function.comp_def]⟩
    have h : (b.map g).map g⁻¹ = b := by
      ext i
      simp
    exact h ▸ image_smul_mem_apartment ht g⁻¹

open scoped Classical in
theorem maximal_image_smul {C : Finset (LatticeClass R K V)}
    (hC : Maximal (· ∈ building R K V) C) (g : V ≃ₗ[K] V) :
    Maximal (· ∈ building R K V) (C.image (g • ·)) := by
  refine ⟨image_smul_mem_building hC.1 g, fun D hD h Λ hΛ => ?_⟩
  have := hC.2 (image_smul_mem_building hD g⁻¹) fun Λ hΛ =>
    Finset.mem_image.2 ⟨g • Λ, h (Finset.mem_image_of_mem _ hΛ), inv_smul_smul g Λ⟩
  exact Finset.mem_image.2 ⟨g⁻¹ • Λ, this (Finset.mem_image_of_mem _ hΛ), smul_inv_smul g Λ⟩

end Action

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [NormedField K]
  [IsUltrametricDist K] [Algebra R K] [IsFractionRing R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V] [hR : Fact ((NormedField.valuation (K := K)).Integers R)]
  {ι : Type*}

open _root_.Science.Buildings.Lattice

private theorem Lattice.gauge_le_mul_of_lt {π : R} (hπ : Irreducible π) {L L' : Lattice R K V}
    {v w : V} (h : L.gauge v < L'.gauge w) : L.gauge v ≤ ‖algebraMap R K π‖ * L'.gauge w := by
  have hϖ := generates_of_irreducible (K := K) hπ
  rcases eq_or_ne v 0 with rfl | hv
  · rw [map_zero]
    positivity
  obtain ⟨a, ha⟩ := L.exists_gauge_eq hv
  obtain ⟨a', ha'⟩ := L'.exists_gauge_eq (v := w) fun hw => by
    simp [hw, (apply_nonneg _ _).not_gt] at h
  obtain ⟨m, hm⟩ := hϖ.exists_zpow _ a.ne_zero
  obtain ⟨m', hm'⟩ := hϖ.exists_zpow _ a'.ne_zero
  rw [ha, ha', hm, hm'] at h ⊢
  rw [← zpow_one_add₀ hϖ.pos.ne']
  have := (zpow_lt_zpow_iff_right_of_lt_one₀ hϖ.pos hϖ.lt_one).1 h
  exact zpow_le_zpow_right_of_le_one₀ hϖ.pos hϖ.lt_one.le (by omega)

theorem Lattice.maximalIdeal_smul_le_iff {π : R} (hπ : Irreducible π) {L L' : Lattice R K V} :
    IsLocalRing.maximalIdeal R • L.1 ≤ L'.1 ↔
      ∀ v, ‖algebraMap R K π‖ * L'.gauge v ≤ L.gauge v := by
  have hϖ := generates_of_irreducible (K := K) hπ
  have : IsLocalRing.maximalIdeal R • L.1 = (Units.mk0 _ hϖ.ne_zero • L).1 := by
    rw [hπ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul]
    ext v
    exact ⟨fun ⟨w, hw, h⟩ => ⟨w, hw, (algebraMap_smul K π w).trans h⟩,
      fun ⟨w, hw, h⟩ => ⟨w, hw, (algebraMap_smul K π w).symm.trans h⟩⟩
  rw [this, le_iff_gauge]
  simp only [gauge_units_smul, Units.val_mk0, le_inv_mul_iff₀ hϖ.pos]

private theorem monovary_gauge_smul {L L' : Lattice R K V} (a a' : Kˣ) :
    Monovary (a • L).gauge (a' • L').gauge ↔ Monovary L.gauge L'.gauge := by
  have h (a : Kˣ) : 0 < ‖(a : K)‖⁻¹ := by simp
  simp only [Monovary, gauge_units_smul, mul_lt_mul_iff_right₀ (h _), mul_le_mul_iff_right₀ (h _)]

theorem monovary_gauge_congr {L L' M M' : Lattice R K V} (h : L.toClass = M.toClass)
    (h' : L'.toClass = M'.toClass) : Monovary L.gauge L'.gauge ↔ Monovary M.gauge M'.gauge := by
  obtain ⟨a, rfl⟩ := toClass_eq_iff.1 h
  obtain ⟨a', rfl⟩ := toClass_eq_iff.1 h'
  exact monovary_gauge_smul a a'

theorem incident_iff_monovary {L L' : Lattice R K V} :
    Incident L.toClass L'.toClass ↔ Monovary L.gauge L'.gauge := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ := generates_of_irreducible (K := K) hπ
  constructor
  · rintro ⟨M, M', h, h', h₁, h₂⟩
    rw [← monovary_gauge_congr h h']
    refine Monovary.symm fun v w hvw => (mul_le_mul_iff_right₀ hϖ.pos).1 ?_
    exact (((maximalIdeal_smul_le_iff hπ).1 h₁ v).trans (gauge_le_mul_of_lt hπ hvw)).trans
      (mul_le_mul_of_nonneg_left (le_iff_gauge.1 h₂ w) hϖ.pos.le)
  · intro h
    by_cases hV : ∃ v : V, v ≠ 0
    swap
    · push Not at hV
      exact ⟨L, L', rfl, rfl, fun v _ => by simp [hV v], fun v _ => by simp [hV v]⟩
    have := L.finite
    have : Nontrivial V := let ⟨v, hv⟩ := hV; ⟨v, 0, hv⟩
    have : Nonempty (Fin (finrank K V)) := ⟨⟨0, finrank_pos⟩⟩
    obtain ⟨b, rfl⟩ := L'.exists_ofBasis (finBasis K V)
    obtain ⟨k, hk⟩ := exists_forall_le (R := R) b L.gauge
    obtain ⟨a, ha⟩ := L.exists_gauge_eq (b.ne_zero k)
    refine ⟨a • L, _, toClass_units_smul a L, rfl, (maximalIdeal_smul_le_iff hπ).2 fun v => ?_,
      fun v hv => mem_units_smul_iff_gauge.2 (ha ▸ hk v hv)⟩
    by_contra! hv
    have hv₀ : v ≠ 0 := fun h => by simp [h] at hv
    obtain ⟨c, hc⟩ := (a • L).exists_gauge_eq hv₀
    have hc₀ : 0 < ‖(c : K)‖ := by simp
    have h₁ : (a • L).gauge (algebraMap R K π • (c : K)⁻¹ • v) < (a • L).gauge (b k) := by
      rw [UltraNorm.map_smul, UltraNorm.map_smul, hc, gauge_units_smul, ha]
      simpa using hϖ.lt_one
    have h₂ := ((monovary_gauge_smul a 1).2 h).symm h₁
    rw [one_smul, gauge_ofBasis_basis, UltraNorm.map_smul, UltraNorm.map_smul, norm_inv,
      mul_left_comm, inv_mul_le_iff₀ hc₀, mul_one, ← hc] at h₂
    exact h₂.not_gt hv

theorem mem_building_iff {s : Finset (LatticeClass R K V)} : s ∈ building R K V ↔ s.Nonempty ∧
    ∀ L L' : Lattice R K V, L.toClass ∈ s → L'.toClass ∈ s → Monovary L.gauge L'.gauge := by
  refine and_congr_right fun _ => ⟨fun h L L' hL hL' => ?_, fun h Λ hΛ Λ' hΛ' _ => ?_⟩
  · by_cases hLL : L.toClass = L'.toClass
    · exact (monovary_gauge_congr rfl hLL).1 (monovary_self _)
    · exact incident_iff_monovary.1 (h hL hL' hLL)
  · obtain ⟨L, rfl⟩ := toClass_surjective Λ
    obtain ⟨L', rfl⟩ := toClass_surjective Λ'
    exact incident_iff_monovary.2 (h L L' hΛ hΛ')

theorem mem_apartment_iff [Finite ι] {b : Basis ι K V} {s : Finset (LatticeClass R K V)} :
    s ∈ apartment R b ↔ s ∈ building R K V ∧
      ∀ L : Lattice R K V, L.toClass ∈ s → L.gauge.IsOrthogonal b :=
  and_congr_right fun _ => toClass_surjective.forall.trans
    (forall₂_congr fun _ _ => exists_toClass_eq_iff)

theorem mem_vertices_apartment [Finite ι] {b : Basis ι K V} {L : Lattice R K V} :
    L.toClass ∈ SimpleHomotopy.verts (apartment R b).faces ↔ L.gauge.IsOrthogonal b :=
  ⟨fun h => (mem_apartment_iff.1 h).2 L (Finset.mem_singleton_self _), fun h =>
    ⟨singleton_mem_building _, fun _ hΛ =>
      Finset.mem_singleton.1 hΛ ▸ exists_toClass_eq_iff.2 h⟩⟩

theorem mem_building_iff_isChain' (s : Finset (LatticeClass R K V)) :
    s ∈ building R K V ↔
      s.Nonempty ∧ IsChain (fun L L' : Lattice R K V => L.1 ≤ L'.1) {L | L.toClass ∈ s} := by
  refine mem_building_iff.trans (and_congr_right fun _ =>
    ⟨fun h L hL L' hL' _ => ?_, fun h L L' hL hL' v w hvw => ?_⟩)
  · by_contra! H
    obtain ⟨v, hv, hv'⟩ := SetLike.not_le_iff_exists.1 H.1
    obtain ⟨w, hw, hw'⟩ := SetLike.not_le_iff_exists.1 H.2
    rw [mem_iff_gauge] at hv hv' hw hw'
    exact hw' ((h L L' hL hL' (hw.trans_lt (not_le.1 hv'))).trans hv)
  · by_contra! H
    rcases eq_or_ne v 0 with rfl | hv
    · simp [(apply_nonneg _ _).not_gt] at H
    have hw : w ≠ 0 := fun h => by simp [h, (apply_nonneg _ _).not_gt] at hvw
    obtain ⟨a, ha⟩ := L.exists_gauge_eq hw
    obtain ⟨a', ha'⟩ := L'.exists_gauge_eq hv
    have : Std.Refl fun L L' : Lattice R K V => L.1 ≤ L'.1 := ⟨fun _ => le_rfl⟩
    rcases h.total (x := a • L) (y := a' • L') (by simpa using hL) (by simpa using hL') with h | h
    · exact (mem_units_smul_iff_gauge.1 (h (mem_units_smul_iff_gauge.2 ha.le))).not_gt (ha' ▸ hvw)
    · exact (mem_units_smul_iff_gauge.1 (h (mem_units_smul_iff_gauge.2 ha'.le))).not_gt (ha ▸ H)

theorem exists_barycentre {s : Finset (LatticeClass R K V)} (hs : s ∈ building R K V) :
    ∃ μ : UltraNorm K V, μ.FormsBounded ∧
      ∀ v w, μ v ≤ μ w ↔ ∀ L : Lattice R K V, L.toClass ∈ s → L.gauge v ≤ L.gauge w := by
  obtain ⟨⟨Λ, hΛ⟩, h⟩ := mem_building_iff.1 hs
  choose rep hrep using toClass_surjective (R := R) (K := K) (V := V)
  have : Nonempty s := ⟨⟨Λ, hΛ⟩⟩
  obtain ⟨μ, h₁, h₂⟩ := UltraNorm.exists_mean (fun i : s => (rep i).gauge)
    fun i j => h _ _ (by simp [hrep]) (by simp [hrep])
  refine ⟨μ, h₂ fun _ => formsBounded_gauge _, fun v w => (h₁ v w).trans
    ⟨fun H L hL => ?_, fun H i => H _ (by simp [hrep])⟩⟩
  obtain ⟨a, ha⟩ := toClass_eq_iff.1 (hrep L.toClass).symm
  rw [← ha, gauge_units_smul, gauge_units_smul]
  exact mul_le_mul_of_nonneg_left (H ⟨_, hL⟩) (by positivity)

theorem exists_apartment' [Finite ι] (b₀ : Basis ι K V)
    {s t : Finset (LatticeClass R K V)} (hs : s ∈ building R K V) (ht : t ∈ building R K V) :
    ∃ b : Basis ι K V, s ∈ apartment R b ∧ t ∈ apartment R b := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨μ, hμ, h⟩ := exists_barycentre hs
  obtain ⟨ν, hν, h'⟩ := exists_barycentre ht
  obtain ⟨b, hb, hb'⟩ := UltraNorm.exists_isOrthogonal_pair_of_formsBounded
    (generates_of_irreducible (K := K) hπ) b₀ hμ hν
  exact ⟨b, mem_apartment_iff.2 ⟨hs, fun L hL => hb.of_le_imp fun v w H => (h v w).1 H L hL⟩,
    mem_apartment_iff.2 ⟨ht, fun L hL => hb'.of_le_imp fun v w H => (h' v w).1 H L hL⟩⟩

private theorem apartment_reindex_unitsSMul [Finite ι] {κ : Type*} [Finite κ] (b : Basis ι K V)
    (e : ι ≃ κ) (c : κ → Kˣ) : apartment R ((b.reindex e).unitsSMul c) = apartment R b :=
  SetLike.ext fun s => by
    simp only [mem_apartment_iff, UltraNorm.isOrthogonal_unitsSMul]
    exact and_congr_right fun _ => forall₂_congr fun _ _ =>
      ⟨fun h => by
        have h' : (b.reindex e).reindex e.symm = b := by
          ext i
          simp
        exact h' ▸ h.reindex e.symm, fun h => h.reindex e⟩

theorem exists_isSimplicialIso_apartment' [Finite ι] (b b' : Basis ι K V) :
    ∃ g : V ≃ₗ[K] V, IsSimplicialIso (apartment R b) (apartment R b') (g • ·) ∧
      ∀ Λ ∈ SimpleHomotopy.verts (apartment R b).faces ∩ SimpleHomotopy.verts (apartment R b').faces, g • Λ = Λ := by
  obtain ⟨g, σ, c, hg, h⟩ := UltraNorm.exists_equiv_forall_smul_eq b b'
  refine ⟨g, ?_, fun Λ hΛ => ?_⟩
  · rw [← apartment_reindex_unitsSMul b' σ.symm c, ← hg]
    exact isSimplicialIso_smul_apartment b g
  · obtain ⟨L, rfl⟩ := toClass_surjective Λ
    rw [smul_toClass, gauge_injective ((gauge_equiv_smul g L).trans
      (h _ (mem_vertices_apartment.1 hΛ.1) (mem_vertices_apartment.1 hΛ.2)))]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsUltrametricDist K] [IsFractionRing R K] hR in
private theorem ball_smul {x : UltraNorm K V} {L : Lattice R K V} {t : ℝ}
    (h : ∀ v, v ∈ L.1 ↔ x v ≤ t) (a : Kˣ) (v : V) : v ∈ (a • L).1 ↔ x v ≤ ‖(a : K)‖ * t := by
  rw [mem_units_smul, h, Units.smul_def, x.map_smul, Units.val_inv_eq_inv_val, norm_inv,
    inv_mul_le_iff₀ (by simp)]

theorem exists_face_of_isOrthogonal [Finite ι] {x : UltraNorm K V} {b : Basis ι K V}
    (hb : x.IsOrthogonal b) : ∃ s ∈ building R K V, ∀ L : Lattice R K V,
      L.toClass ∈ s ↔ ∃ t > 0, ∀ v, v ∈ L.1 ↔ x v ≤ t := by
  let S : Set (LatticeClass R K V) :=
    toClass '' {L : Lattice R K V | ∃ t > 0, ∀ v, v ∈ L.1 ↔ x v ≤ t}
  have hS (L : Lattice R K V) : L.toClass ∈ S ↔ ∃ t > 0, ∀ v, v ∈ L.1 ↔ x v ≤ t := by
    refine ⟨fun ⟨L', ⟨t, ht, h⟩, hL⟩ => ?_, fun h => ⟨L, h, rfl⟩⟩
    obtain ⟨a, rfl⟩ := toClass_eq_iff.1 hL.symm
    exact ⟨_, mul_pos (by simp) ht, ball_smul h a⟩
  have hfin : S.Finite := by
    cases isEmpty_or_nonempty ι
    · refine (Set.finite_singleton (ofBasis R b).toClass).subset ?_
      rintro _ ⟨L, -, rfl⟩
      exact congrArg _ (Lattice.ext fun v => by simp [b.ext_elem (x := v) (y := 0) isEmptyElim])
    choose c hc using fun i => exists_ball (R := R) hb (x.basis_pos b i)
    refine (Set.finite_range fun i => (ofBasis R (b.unitsSMul (c i))).toClass).subset ?_
    rintro _ ⟨L, ⟨t, ht, h⟩, rfl⟩
    obtain ⟨d, hd⟩ := exists_ball (R := R) hb ht
    obtain ⟨k, hk⟩ := exists_forall_le (R := R) (b.unitsSMul d) x
    have hk' := (hd _).1 (Submodule.subset_span ⟨k, rfl⟩)
    refine ⟨k, (toClass_eq_iff.2 ⟨d k, Lattice.ext fun v => ?_⟩).symm⟩
    rw [ball_smul (hc k), h, ← x.map_smul, ← Units.smul_def, ← Basis.unitsSMul_apply]
    exact ⟨fun H => H.trans hk', fun H => hk v ((hd v).2 H)⟩
  obtain ⟨c, hc⟩ := exists_ball (R := R) hb one_pos
  refine ⟨hfin.toFinset, (mem_building_iff_isChain' _).2
    ⟨⟨_, hfin.mem_toFinset.2 ((hS _).2 ⟨1, one_pos, hc⟩)⟩, fun L hL L' hL' _ => ?_⟩,
    fun L => hfin.mem_toFinset.trans (hS L)⟩
  obtain ⟨t, -, h⟩ := (hS L).1 (hfin.mem_toFinset.1 hL)
  obtain ⟨t', -, h'⟩ := (hS L').1 (hfin.mem_toFinset.1 hL')
  exact (le_total t t').imp (fun H v hv => (h' v).2 (((h v).1 hv).trans H))
    fun H v hv => (h v).2 (((h' v).1 hv).trans H)

theorem exists_ultraNorm_of_face' {s : Finset (LatticeClass R K V)} (hs : s ∈ building R K V) :
    ∃ x : UltraNorm K V, ∀ L : Lattice R K V,
      L.toClass ∈ s ↔ ∃ t > 0, ∀ v, v ∈ L.1 ↔ x v ≤ t := by
  obtain ⟨μ, -, hμ⟩ := exists_barycentre hs
  refine ⟨μ, fun L => ?_⟩
  have := L.finite
  obtain ⟨b, rfl⟩ := L.exists_ofBasis (finBasis K V)
  obtain ⟨⟨Λ, hΛ⟩, hchain⟩ := (mem_building_iff_isChain' s).1 hs
  cases isEmpty_or_nonempty (Fin (finrank K V))
  · have h0 (v : V) : v = 0 := b.ext_elem isEmptyElim
    obtain ⟨L, rfl⟩ := toClass_surjective Λ
    exact iff_of_true (by rwa [Lattice.ext (L := ofBasis R b) (L' := L) fun v => by simp [h0 v]])
      ⟨1, one_pos, fun v => by simp [h0 v]⟩
  obtain ⟨k, hk⟩ := exists_forall_le (R := R) b μ
  refine ⟨fun hL => ⟨_, μ.basis_pos b k, fun v => ⟨hk v, fun H => mem_iff_gauge.2 ?_⟩⟩,
    fun ⟨t, _, h⟩ => ?_⟩
  · simpa using (hμ _ _).1 H _ hL
  ·
    let T : Set (Lattice R K V) := {L | L.toClass ∈ s ∧ L.gauge (b k) = 1}
    have hT (L : Lattice R K V) (hL : L.toClass ∈ s) : ∃ a : Kˣ, a • L ∈ T := by
      obtain ⟨a, ha⟩ := L.exists_gauge_eq (b.ne_zero k)
      exact ⟨a, by simpa using hL, by simp [gauge_units_smul, ha]⟩
    have hfin : T.Finite := by
      refine Set.Finite.of_injOn (f := toClass) (t := (s : Set _)) (fun L hL => hL.1)
        (fun L hL L' hL' H => ?_) s.finite_toSet
      obtain ⟨c, hc⟩ := toClass_eq_iff_gauge.1 H
      have : c = 1 := by simpa [hL.2, hL'.2] using (hc (b k)).symm
      exact gauge_injective (UltraNorm.ext fun v => by simp [hc, this])
    obtain ⟨L₀, rfl⟩ := toClass_surjective Λ
    obtain ⟨a, ha⟩ := hT L₀ hΛ
    obtain ⟨M, hM, hmin⟩ := hfin.exists_minimalFor (fun L => L.1) T ⟨_, ha⟩
    have : Std.Refl fun L L' : Lattice R K V => L.1 ≤ L'.1 := ⟨fun _ => le_rfl⟩
    suffices ofBasis R b = M from this ▸ hM.1
    refine Lattice.ext fun v => ⟨fun hv => mem_iff_gauge.2 (hM.2 ▸ (hμ _ _).1 (hk v hv) M hM.1),
      fun hv => (h v).2 (le_trans ((hμ _ _).2 fun L hL => ?_)
        ((h (b k)).1 (Submodule.subset_span ⟨k, rfl⟩)))⟩
    obtain ⟨a, ha⟩ := hT L hL
    have hle : M.1 ≤ (a • L).1 := (hchain.total hM.1 ha.1).elim id (hmin ha)
    have := mem_iff_gauge.1 (hle hv)
    rwa [← ha.2, gauge_units_smul, gauge_units_smul, mul_le_mul_iff_right₀ (by simp)] at this

end Science.Buildings
