import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K

theorem profiniteCompletion_right_exact {G : Type} [Group G] (N : Subgroup G) [N.Normal] (Z : Subgroup (Hat G))
    [Z.Normal] (c : IsClosed (Z : Set (Hat G))) (hN : ∀ x ∈ N, Hat.of x ∈ Z) (g : Hat G)
    (hg : Hat.lift (P := Hat (G ⧸ N)) (Hat.of.comp (QuotientGroup.mk' N)) g = 1) : g ∈ Z := by
  by_contra hne
  have hU : IsOpen ((fun x => g * x) ⁻¹' (Z : Set (Hat G))ᶜ) :=
    c.isOpen_compl.preimage (continuous_const.mul continuous_id)
  obtain ⟨L, hL⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (by simpa using hne)
  let M : Subgroup (Hat G) := Z ⊔ L.toSubgroup
  have hMo : IsOpen (M : Set (Hat G)) := Subgroup.isOpen_mono le_sup_right L.isOpen'
  have i1 : DiscreteTopology (Hat G ⧸ M) := QuotientGroup.discreteTopology hMo
  let r : G ⧸ N →* Hat G ⧸ M := QuotientGroup.lift N ((QuotientGroup.mk' M).comp Hat.of)
    (fun x hx => by
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left (hN x hx)))
  have e : Hat.lift r (Hat.lift (P := Hat (G ⧸ N)) (Hat.of.comp (QuotientGroup.mk' N)) g) =
      (g : Hat G ⧸ M) :=
    hat_ext (u := fun g => Hat.lift r
        (Hat.lift (P := Hat (G ⧸ N)) (Hat.of.comp (QuotientGroup.mk' N)) g))
      (v := fun g => (g : Hat G ⧸ M))
      ((Hat.lift r).continuous.comp (Hat.lift _).continuous) continuous_quot_mk
      (fun x => by
        simp only [Hat.lift_of, MonoidHom.comp_apply]
        rfl) g
  rw [hg, map_one] at e
  have hM : g ∈ M := (QuotientGroup.eq_one_iff _).1 e.symm
  have hM' : g ∈ ((Z ⊔ L.toSubgroup : Subgroup (Hat G)) : Set (Hat G)) := hM
  rw [Subgroup.mul_normal] at hM'
  obtain ⟨z, hz, l, hl, rfl⟩ := hM'
  have := hL (L.toSubgroup.inv_mem hl)
  apply this
  simpa using hz

theorem monoidHom_map_yy {G H : Type} [Group G] [Group H] (u : G →* H) (σ : ℕ → G) (k : ℕ) :
    u (yy σ k) = yy (fun i => u (σ i)) k := by
  induction k with
  | zero => simp [yy]
  | succ k ih => simp [yy, ih]

theorem monoidHom_map_om {G H : Type} [Group G] [Group H] (u : G →* H) (σ : ℕ → G) (k : ℕ) :
    u (om σ k) = om (fun i => u (σ i)) k := by
  induction k with
  | zero => simp [om]
  | succ k ih => simp [om, ih, monoidHom_map_yy]

theorem om_mem_normal_of_sq_mem {G : Type} [Group G] (S : Subgroup G) [hS : S.Normal] (σ : ℕ → G)
    (h : ∀ i, σ i ^ 2 ∈ S) (k : ℕ) : om σ k ∈ S := by
  have hy : ∀ k, yy σ k ∈ S := fun k => by
    induction k with
    | zero => exact S.one_mem
    | succ k ih =>
      have : yy σ (k + 1) = σ k * yy σ k * (σ k)⁻¹ * σ k ^ 2 := by
        simp [yy, pow_two, mul_assoc]
      rw [this]; exact S.mul_mem (hS.conj_mem _ ih _) (h k)
  induction k with
  | zero => exact S.one_mem
  | succ k ih => exact S.mul_mem ih (hy k)

theorem BT_sd (n : ℕ) : SatisfiesBraidRelations n (sd n) := by
  have key : ∀ r ∈ artinBraidRelations n, PresentedGroup.mk (artinBraidRelations n) r = 1 := fun r hr =>
    PresentedGroup.one_of_mem hr
  refine ⟨fun i h => ?_, fun i j h hj => ?_⟩
  · have hi : i < n := by omega
    have := key _ ⟨⟨i, hi⟩, ⟨i + 1, h⟩, Or.inl ⟨rfl, rfl⟩⟩
    simp only [map_mul, map_inv, mul_inv_eq_one] at this
    simp only [sd, dif_pos hi, dif_pos h]
    exact this
  · have hi : i < n := by omega
    have := key _ ⟨⟨i, hi⟩, ⟨j, hj⟩, Or.inr ⟨h, rfl⟩⟩
    simp only [map_mul, map_inv, mul_inv_eq_one] at this
    simp only [sd, dif_pos hi, dif_pos hj]
    exact this

theorem hat_of_om_sd (n k : ℕ) : Hat.of (om (sd n) k) = om (sb n) k := monoidHom_map_om _ _ _

theorem commute_om_sb (w : W1) (n : ℕ) (g : Hat (Br n)) : Commute g (om (sb n) (n + 1)) := by
  have h0 : ∀ x : Br n, Commute x (om (sd n) (n + 1)) := fun x => by
    have : x ∈ Subgroup.centralizer {om (sd n) (n + 1)} := by
      refine PresentedGroup.generated_by _ _ (fun j => ?_) x
      have := (w _ n _ (BT_sd n)).2.2.2.1 j.1 (n + 1) (by omega) le_rfl
      simp only [sd, dif_pos j.2] at this
      exact Subgroup.mem_centralizer_singleton_iff.2 this
    exact Subgroup.mem_centralizer_singleton_iff.1 this
  refine hat_ext (u := fun g => g * om (sb n) (n + 1)) (v := fun g => om (sb n) (n + 1) * g)
    (continuous_id.mul continuous_const) (continuous_const.mul continuous_id) (fun x => ?_) g
  rw [← hat_of_om_sd]
  exact (h0 x).map Hat.of

theorem qq_surjective (n : ℕ) : Function.Surjective (qq n) := fun y =>
  hat_ind (S := Set.range (qq n)) (isCompact_range (qq n).continuous).isClosed (fun x => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ x
    exact ⟨Hat.of x, Hat.lift_of _ _⟩) y

theorem mem_of_qq_eq_one (n : ℕ) (Z : Subgroup (Hat (Br n))) [Z.Normal]
    (c : IsClosed (Z : Set (Hat (Br n)))) (h : om (sb n) (n + 1) ∈ Z) (g : Hat (Br n))
    (hg : qq n g = 1) : g ∈ Z := by
  refine profiniteCompletion_right_exact _ Z c (fun x hx => ?_) g hg
  refine Subgroup.normalClosure_le_normal (N := Z.comap Hat.of) ?_ hx
  rintro _ rfl
  show Hat.of _ ∈ Z
  rwa [hat_of_om_sd]

theorem normal_Pur {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (σ : ℕ → P) : (PureBraidSubgroup σ).Normal := Subgroup.is_normal_topologicalClosure _

theorem sq_mem_Pur {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (σ : ℕ → P) (i : ℕ) : σ i ^ 2 ∈ PureBraidSubgroup σ :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)

theorem Pur_le_of_sq_mem {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (σ : ℕ → P) (S : Subgroup P) [S.Normal] (c : IsClosed (S : Set P)) (h : ∀ i, σ i ^ 2 ∈ S) :
    PureBraidSubgroup σ ≤ S :=
  Subgroup.topologicalClosure_minimal _
    (Subgroup.normalClosure_le_normal (by rintro _ ⟨i, rfl⟩; exact h i)) c

theorem kerOf_holds : KerOf := by
  intro w n
  have i1 := normal_Pur (sb n)
  have i2 := normal_Pur (sq n)
  have c1 : IsClosed (PureBraidSubgroup (sb n) : Set (Hat (Br n))) := Subgroup.isClosed_topologicalClosure _
  have c2 : IsClosed (PureBraidSubgroup (sq n) : Set (ProfiniteBraidModFullTwist n)) := Subgroup.isClosed_topologicalClosure _
  have h4 := om_mem_normal_of_sq_mem (PureBraidSubgroup (sb n)) (sb n) (sq_mem_Pur _)
  refine ⟨qq_surjective n, fun g => ⟨fun hg => ?_, ?_⟩, fun g => ⟨fun hg => ?_, fun hg => ?_⟩, h4⟩
  · let Z : Subgroup (Hat (Br n)) :=
      (Hat.lift (zpowersHom (Hat (Br n)) (om (sb n) (n + 1)))).toMonoidHom.range
    have : Z.Normal := ⟨by
      rintro _ ⟨m, rfl⟩ x
      refine ⟨m, ?_⟩
      exact (commute_profinitePow_right (commute_om_sb w n x) m).mul_inv_cancel.symm⟩
    exact mem_of_qq_eq_one n Z (isCompact_range (continuous_profinitePow _)).isClosed ⟨o, zp_o_eq_self _⟩ g hg
  · rintro ⟨m, rfl⟩
    have : qq n (om (sb n) (n + 1)) = 1 := by
      rw [← hat_of_om_sd, qq, Hat.lift_of, MonoidHom.comp_apply]
      have : QuotientGroup.mk' (Subgroup.normalClosure {om (sd n) (n + 1)})
          (om (sd n) (n + 1)) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
      rw [this, map_one]
    rw [map_profinitePow, this, one_profinitePow]
  · have i3 : ((PureBraidSubgroup (sb n)).map (qq n).toMonoidHom).Normal := i1.map _ (qq_surjective n)
    obtain ⟨p, hp, e⟩ := Pur_le_of_sq_mem (sq n) ((PureBraidSubgroup (sb n)).map (qq n).toMonoidHom)
      (c1.isCompact.image (qq n).continuous).isClosed
      (fun i => ⟨_, sq_mem_Pur (sb n) i, map_pow (qq n) _ _⟩) hg
    have e' : qq n p = qq n g := e
    have := mem_of_qq_eq_one n _ c1 (h4 _) (p⁻¹ * g) (by rw [map_mul, map_inv, e', inv_mul_cancel])
    simpa using (PureBraidSubgroup (sb n)).mul_mem hp this
  · exact Pur_le_of_sq_mem (sb n) ((PureBraidSubgroup (sq n)).comap (qq n).toMonoidHom)
      (c2.preimage (qq n).continuous)
      (fun i => by
        show qq n (sb n i ^ 2) ∈ PureBraidSubgroup (sq n)
        rw [map_pow]; exact sq_mem_Pur (sq n) i) hg

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
