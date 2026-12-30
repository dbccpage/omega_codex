import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TorusLayers.Components
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TorusHomComponents
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [T2Space G]
  (f : G →* Multiplicative ℤ_[p])

omit [T2Space G] in
theorem continuous_hom : Continuous fun x => (f x).toAdd :=
  continuous_toAdd.comp (IsFiniteZpModule.continuous f)

omit [T2Space G] in
theorem dvd_of_mem {u : G} (hu : IsUnit (f u).toAdd) {U : OpenSubgroup G} {y : G}
    (hy : y ∈ (Subgroup.zpowers u).topologicalClosure) (h0 : (f y).toAdd = 0) : y ∈ U := by
  obtain ⟨m, hm⟩ := IsFiniteZpModule.pow_mem U u
  let T : Set G := {x | (p : ℤ_[p]) ^ m ∣ (f x).toAdd}
  have hT : IsOpen T := (isOpen_dvd m).preimage (continuous_hom f)
  have hyT : y ∈ T := by show (p : ℤ_[p]) ^ m ∣ (f y).toAdd; rw [h0]; exact dvd_zero _
  have h1 : y ∈ closure (T ∩ (Subgroup.zpowers u : Set G)) := hT.inter_closure ⟨hyT, hy⟩
  refine closure_minimal ?_ U.isClosed h1
  rintro _ ⟨hd, j, rfl⟩
  change _ ∣ (f (u ^ j)).toAdd at hd
  rw [map_zpow, toAdd_zpow, zsmul_eq_mul, hu.dvd_mul_right] at hd
  obtain ⟨c, rfl⟩ := (PadicInt.pow_p_dvd_int_iff m j).1 hd
  show u ^ ((p : ℤ) ^ m * c) ∈ U
  rw [zpow_mul, ← Nat.cast_pow, zpow_natCast]
  exact U.toSubgroup.zpow_mem hm c
where
  isOpen_dvd (m : ℕ) : IsOpen {a : ℤ_[p] | (p : ℤ_[p]) ^ m ∣ a} := by
    have : {a : ℤ_[p] | (p : ℤ_[p]) ^ m ∣ a} = (Ideal.span {(p : ℤ_[p]) ^ m} : Ideal ℤ_[p]).toAddSubgroup := by
      ext a; simp [Ideal.mem_span_singleton]
    rw [this]
    refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (ε := (p : ℝ) ^ (-(m : ℤ))) ?_) fun a ha => ?_
    · exact zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
    · rw [Metric.mem_ball, dist_zero_right] at ha
      exact (PadicInt.norm_le_pow_iff_mem_span_pow a m).1 ha.le

omit [T2Space G] in
theorem eq_one_of_zero {u : G} (hu : IsUnit (f u).toAdd) {y : G}
    (hy : y ∈ (Subgroup.zpowers u).topologicalClosure) (h0 : (f y).toAdd = 0) : y = 1 := by
  by_contra h
  have := IsFiniteZpModule.isTopologicalGroup (p := p) (G := G)
  have := IsFiniteZpModule.compactSpace (p := p) (G := G)
  have := IsFiniteZpModule.totallyDisconnectedSpace (p := p) (G := G)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := y)).isOpen_compl (by simpa using Ne.symm h)
  exact hH (dvd_of_mem f hu (U := H.toOpenSubgroup) hy h0) rfl

omit [T2Space G] in
theorem exists_of_unit (P : Subgroup G) (hP : IsClosed (P : Set G)) {u : G} (hu : u ∈ P) (hf : IsUnit (f u).toAdd)
    (c : ℤ_[p]) : ∃ q ∈ P, (f q).toAdd = c := by
  have := IsFiniteZpModule.compactSpace (p := p) (G := G)
  let X : Set ℤ_[p] := {x | (f u).toAdd * x ∈ (fun g => (f g).toAdd) '' P}
  have hX : IsClosed X :=
    ((hP.isCompact.image (continuous_hom f)).isClosed).preimage (continuous_const_mul _)
  have : ∀ x, x ∈ X := fun x => closure_minimal (s := Set.range ((↑) : ℤ → ℤ_[p])) (by
    rintro _ ⟨j, rfl⟩
    exact ⟨u ^ j, P.zpow_mem hu j, by
      show (f (u ^ j)).toAdd = _
      rw [map_zpow, toAdd_zpow, zsmul_eq_mul, mul_comm]⟩) hX (PadicInt.denseRange_intCast x)
  obtain ⟨q, hq, e⟩ := this ((hf.unit⁻¹ : ℤ_[p]ˣ) * c)
  exact ⟨q, hq, e.trans (by rw [← mul_assoc, IsUnit.mul_val_inv, one_mul])⟩

theorem exists_kernel_gen (hf : Function.Surjective f) (a b : G)
    (hab : ∀ P : Subgroup G, IsClosed (P : Set G) → a ∈ P → b ∈ P → P = ⊤) :
    ∃ k : G, (f k).toAdd = 0 ∧ ∀ x : G, (f x).toAdd = 0 → ∀ P : Subgroup G, IsClosed (P : Set G) → k ∈ P → x ∈ P := by
  have := IsFiniteZpModule.isTopologicalGroup (p := p) (G := G)
  have := IsFiniteZpModule.compactSpace (p := p) (G := G)
  wlog ha : IsUnit (f a).toAdd generalizing a b with H
  · by_cases hb : IsUnit (f b).toAdd
    · exact H b a (fun P hP h1 h2 => hab P hP h2 h1) hb
    · exfalso
      rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
        PadicInt.maximalIdeal_eq_span_p] at ha hb
      let P : Subgroup G := (AddSubgroup.toSubgroup (Ideal.span {(p : ℤ_[p])}).toAddSubgroup).comap f
      have hP : IsClosed (P : Set G) := by
        have h1 : IsClosed ((Ideal.span {(p : ℤ_[p])} : Ideal ℤ_[p]) : Set ℤ_[p]) := by
          refine AddSubgroup.isClosed_of_isOpen (Ideal.span {(p : ℤ_[p])}).toAddSubgroup ?_
          convert dvd_of_mem.isOpen_dvd (p := p) 1 using 1
          ext a
          simp [Ideal.mem_span_singleton]
        exact h1.preimage (continuous_hom f)
      obtain ⟨g, hg⟩ := hf (Multiplicative.ofAdd 1)
      have : g ∈ P := hab P hP ha hb ▸ Subgroup.mem_top g
      have h1 : (f g).toAdd ∈ Ideal.span {(p : ℤ_[p])} := this
      rw [hg, toAdd_ofAdd, ← PadicInt.maximalIdeal_eq_span_p] at h1
      exact (IsLocalRing.mem_maximalIdeal _).1 h1 isUnit_one
  let Pa := (Subgroup.zpowers a).topologicalClosure
  have hPa : IsClosed (Pa : Set G) := Subgroup.isClosed_topologicalClosure _
  have haPa : a ∈ Pa := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers a)
  obtain ⟨q, hq, eq⟩ := exists_of_unit f Pa hPa haPa ha (f b).toAdd
  refine ⟨b / q, by rw [map_div, toAdd_div, eq, sub_self], fun x hx P hP hk => ?_⟩
  let Pk := (Subgroup.zpowers (b / q)).topologicalClosure
  have hPk : IsClosed (Pk : Set G) := Subgroup.isClosed_topologicalClosure _
  have hk0 : ∀ z ∈ Pk, (f z).toAdd = 0 := fun z hz => by
    refine closure_minimal (t := {z | (f z).toAdd = 0}) ?_ (isClosed_singleton.preimage (continuous_hom f)) hz
    rintro _ ⟨j, rfl⟩
    show (f ((b / q) ^ j)).toAdd = 0
    rw [map_zpow, toAdd_zpow, map_div, toAdd_div, eq, sub_self, zsmul_zero]
  have hM : IsClosed ((Pa ⊔ Pk : Subgroup G) : Set G) := by
    rw [Subgroup.normal_mul]
    exact (hPa.isCompact.mul hPk.isCompact).isClosed
  have htop : Pa ⊔ Pk = ⊤ := hab _ hM (Subgroup.mem_sup_left haPa) (by
    rw [← div_mul_cancel b q]
    exact mul_mem (Subgroup.mem_sup_right (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
      (Subgroup.mem_sup_left hq))
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 (htop ▸ Subgroup.mem_top x)
  rw [map_mul, toAdd_mul, hk0 z hz, add_zero] at hx
  rw [eq_one_of_zero f ha hy hx, one_mul]
  exact Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hk) hP hz

end ArtinAllFieldsProofs.TorusHomComponents
