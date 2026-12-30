import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part09

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ ProPGrothendieck.SO.M Multiplicative
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
theorem fin_four_exists_two_others : ∀ i j : Fin 4, i ≠ j → ∃ r r' : Fin 4, r ≠ i ∧ r ≠ j ∧ r' ≠ i ∧ r' ≠ j ∧ r ≠ r' := by decide
theorem exists_four_unjoined_cusp_elements (p2 : p ≠ 2) (hP : ProP p F) (hM : MarkSys p α β x) : ∃ V : Subgroup F, IsOpen (V : Set F) ∧ ∃ u : Fin 4 → F, (∀ i, u i ∈ V ∧ u i ∈ Cusp x) ∧
    ∀ i j, i ≠ j → ∀ a ∈ V, ∀ k l : ℕ, k ≠ 0 → l ≠ 0 → a * u i ^ k * a⁻¹ * u j ^ l ∉ Cusp x := by
  classical
  obtain ⟨c⟩ : Nonempty (Fin n) := ⟨⟨0, hM.1⟩⟩
  obtain ⟨τ, hτ⟩ := exists_four_cosets_cusp_group p2 hP hM c
  have oU : IsOpen {w : F | ∀ i j, i ≠ j → (τ j)⁻¹ * τ i * w ∉ Cyc (x c)} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      ((Subgroup.isClosed_topologicalClosure _).isOpen_compl).preimage (continuous_const.mul continuous_id)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oU (by simpa using hτ)
  obtain ⟨g', m, α', β', y, hy, cu, -⟩ := FreeGroupTowers.openSubgroupTypeWithCusps_holds F g n α β x hP hM V.toSubgroup V.isOpen' c
  have cV : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 (V.toSubgroup.isClosed_of_isOpen V.isOpen').isCompact
  have PV : ProP p V.toSubgroup := FreeGroupTowers.proP_of_isOpen_subgroup₄ hP V.isOpen'
  choose e v hv he using fun i => cu.2 c (τ i)
  have y1 : ∀ b, (y b : F) ≠ 1 := fun b h => (grp_cusp_max p p2 PV hy b).1 (Subtype.ext h)
  have z1 : ∀ i, v i * y (e i) * (v i)⁻¹ ∈ Cyc (τ i * x c * (τ i)⁻¹) := fun i => ((he i).ge (grp_self _)).1
  have inj : Function.Injective e := fun i j h => by_contra fun ne => by
    have a1 := inv_conj_mem_cyc_of_mem_cyc_conj (z1 i)
    have a2 := inv_conj_mem_cyc_of_mem_cyc_conj (z1 j)
    have a3 := (cusp_malnormal₂ p (SurfaceGroupDouble.dbl_main p) p2 hP hM c c ((τ j)⁻¹ * (v j * (v i)⁻¹) * τ i) _ (fun o => y1 (e i) (by
      have := congrArg (fun q => (v i)⁻¹ * (τ i * q * (τ i)⁻¹) * v i) o
      simpa [mul_assoc] using this)) a1 (by rw [← h] at a2; convert a2 using 1; group)).2
    have mem : (τ i)⁻¹ * (v j * (v i)⁻¹) * τ i ∈ V.toSubgroup := by
      have := V.isNormal'.conj_mem _ (mul_mem (hv j) (inv_mem (hv i))) (τ i)⁻¹
      simpa using this
    exact hV mem i j ne (by convert a3 using 1; group)
  refine ⟨V.toSubgroup, V.isOpen', fun i => y (e i), fun i => ⟨(y (e i)).2, ?_⟩, fun i j ne a ha k l k0 l0 => ?_⟩
  · obtain ⟨c', t, h⟩ := cu.1 (e i)
    exact ⟨c', t, (h.le (grp_self _)).1⟩
  rintro ⟨c', t', hz⟩
  obtain ⟨b, w, hw, hb⟩ := cu.2 c' t'
  obtain ⟨zz, hzz⟩ : ∃ zz : V.toSubgroup, zz = ⟨a, ha⟩ * y (e i) ^ k * ⟨a, ha⟩⁻¹ * y (e j) ^ l := ⟨_, rfl⟩
  have zc : (zz : F) = a * (y (e i) : F) ^ k * a⁻¹ * (y (e j) : F) ^ l := by rw [hzz]; rfl
  have key : ∀ f : V.toSubgroup →* Multiplicative ℤ_[p], Continuous f → f (y b) = 1 → f zz = 1 := fun f cf fb => by
    have h1 : (zz : F) ∈ Cyc (V.toSubgroup.subtype (⟨w, hw⟩ * y b * ⟨w, hw⟩⁻¹)) := hb.le ⟨zc ▸ hz, zz.2⟩
    rw [grp_cyc_map V.toSubgroup.subtype continuous_subtype_val] at h1
    obtain ⟨q, hq, e1⟩ := h1
    obtain rfl : q = zz := Subtype.ext e1
    have h2 := map_mem_cyc_map₃ f cf hq
    rw [map_mul, map_mul, map_inv, fb, mul_one, mul_inv_cancel, cyc_one_eq_bot, Subgroup.mem_bot] at h2
    exact h2
  have fz : ∀ f : V.toSubgroup →* Multiplicative ℤ_[p], f zz = f (y (e i)) ^ k * f (y (e j)) ^ l := fun f => by
    rw [hzz, map_mul, map_mul, map_mul, map_inv, map_pow, map_pow, mul_comm (f ⟨a, ha⟩), mul_inv_cancel_right]
  have nz : ∀ k : ℕ, k ≠ 0 → (ofAdd (1 : ℤ_[p])) ^ k ≠ 1 := fun k k0 o => by
    rw [← ofAdd_nsmul, ofAdd_eq_one, nsmul_one, Nat.cast_eq_zero] at o
    exact k0 o
  have k1 : ∀ r, r ≠ i → r ≠ j → b = e i ∨ b = e r := fun r ri rj => by
    obtain ⟨f, cf, f1, f2⟩ := exists_character_single_cusp hy (e i) (e r) (inj.ne ri.symm)
    by_contra h
    rw [not_or] at h
    have := key f cf (f2 b h.1 h.2)
    rw [fz, f1, f2 (e j) (inj.ne ne.symm) (inj.ne rj.symm), one_pow, mul_one] at this
    exact nz k k0 this
  have k2 : ∀ r, r ≠ i → r ≠ j → b = e j ∨ b = e r := fun r ri rj => by
    obtain ⟨f, cf, f1, f2⟩ := exists_character_single_cusp hy (e j) (e r) (inj.ne rj.symm)
    by_contra h
    rw [not_or] at h
    have := key f cf (f2 b h.1 h.2)
    rw [fz, f1, f2 (e i) (inj.ne ne) (inj.ne ri.symm), one_pow, one_mul] at this
    exact nz l l0 this
  have k3 : ∀ r, r ≠ i → r ≠ j → b = e r := fun r ri rj => (k1 r ri rj).elim (fun h => (k2 r ri rj).elim (fun h' => (ne (inj (h.symm.trans h'))).elim) id) id
  obtain ⟨r, r', a1, a2, a3, a4, a5⟩ := fin_four_exists_two_others i j ne
  exact a5 (inj ((k3 r a1 a2).symm.trans (k3 r' a3 a4)))
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
