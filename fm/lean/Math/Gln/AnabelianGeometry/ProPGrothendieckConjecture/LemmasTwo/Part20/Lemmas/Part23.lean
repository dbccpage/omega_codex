import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part25

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.IR Multiplicative MvPowerSeries AbsoluteGrothendieck.SecondMomentDistributions MulAction
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
@[reducible] def mulActionOnSetsOfMaps (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [Group E] (α : E →* MulAut Q) (W : Subgroup E) : MulAction W (Set (Q → ℤ_[p])) where
  smul e 𝒩 := {l | l ∘ α e.1 ∈ 𝒩}
  one_smul 𝒩 := Set.ext fun l => by
    show l ∘ α (1 : E) ∈ 𝒩 ↔ l ∈ 𝒩
    rw [map_one]; rfl
  mul_smul e e' 𝒩 := Set.ext fun l => by
    show l ∘ α (e.1 * e'.1) ∈ 𝒩 ↔ (l ∘ α e.1) ∘ α e'.1 ∈ 𝒩
    rw [map_mul]; rfl
set_option maxHeartbeats 800000 in
theorem finite_orbit_of_mem_inter {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
    (p2 : p ≠ 2) (hQ : ProP p Q) (uv : IsUniversalSurfaceCharacter x χ) {D A : Subgroup Q} {𝓐 : Set (Subgroup Q)} (hA : A ∈ 𝓐) {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (α : E →* MulAut Q) (cα : Continuous fun z : E × Q => α z.1 z.2)
    (S : Finset O) (hS : ∀ y ∈ S, ∃ g : O →* Multiplicative ℤ_[p], Continuous g ∧ g y ≠ 1) (mv : ∀ C ∈ ContinuousTwistedCocycles χ, ∃ a ∈ MemberwiseBoundingCocycles χ {D}, (∏ y ∈ S, (χ y - 1)) • C - a ∈ MemberwiseBoundingCocycles χ 𝓐)
    (rk : ∀ B, B = D ∨ B = A → ∃ (l m : O →* Multiplicative ℤ_[p]) (y y' : O), Continuous l ∧ Continuous m ∧ y.1 ∈ B ∧ y'.1 ∈ B ∧ (l y).toAdd * (m y').toAdd ≠ (l y').toAdd * (m y).toAdd)
    (wl : ∀ z : O, χ z ≠ 1 → VirtuallySolubleAction.HoldsOffFinitelyManyWalls (wallOfElement χ z) 1 fun ψ : O →* ℂ_[p] => ∃ c ∈ ContinuousTwistedCocycles ψ, c z ≠ 0) {U : Subgroup E} (iU : U.index ≠ 0) (kw : ∀ e ∈ U, Kw α χ (MemberwiseBoundingCocycles χ {D}) e ∧ Kw α χ (MemberwiseBoundingCocycles χ 𝓐) e)
    {z : O} (zD : z.1 ∈ D) (zA : z.1 ∈ A) : VirtuallySolubleAction.HomologyLineHasFiniteOrbit p α.range O z.1 := by
  classical
  have u := VirtuallySolubleAction.ub_of_uv hQ uv
  have := u.1
  obtain ⟨a, b, oa, -, ha, hb, hab⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : E))) (O.isClosed_of_isOpen uv.1).isCompact (uv.1.preimage cα) (by
    rintro ⟨e, y⟩ ⟨rfl, hy⟩
    simpa using hy)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oa (ha rfl)
  have kO : ∀ e ∈ N.toSubgroup, ∀ y ∈ O, α e y ∈ O := fun e he y hy => hab (show ((e, y) : E × Q) ∈ a ×ˢ b from ⟨hN he, hb hy⟩)
  have cα' : ∀ e, Continuous (α e) := fun e => cα.comp (continuous_const.prodMk continuous_id)
  have ai : ∀ e y, α e (α e⁻¹ y) = y := fun e y => by rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have ia : ∀ e y, α e⁻¹ (α e y) = y := fun e y => by rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
  let cm : N.toSubgroup → (O →* O) := fun e => ((α e.1).toMonoidHom.comp O.subtype).codRestrict O fun y => kO e.1 e.2 y y.2
  have ccm : ∀ e, Continuous (cm e) := fun e => ((cα' e.1).comp continuous_subtype_val).subtype_mk _
  have cmi : ∀ e y, cm e (cm e⁻¹ y) = y := fun e y => Subtype.ext (ai e.1 y.1)
  have cmi' : ∀ e y, cm e⁻¹ (cm e y) = y := fun e y => Subtype.ext (ia e.1 y.1)
  have ho : ∀ l : Q → ℤ_[p], IsZeroExtendedHom O l → ∃ f : O →* Multiplicative ℤ_[p], Continuous f ∧ ∀ y : O, (f y).toAdd = l y := fun l hl =>
    ⟨.mk' (fun y => ofAdd (l y)) fun a b => congrArg ofAdd (hl.2.2 _ a.2 _ b.2), continuous_ofAdd.comp (hl.1.comp continuous_subtype_val), fun _ => rfl⟩
  let Nn : Q → Set (Q → ℤ_[p]) := fun t => {l | IsZeroExtendedHom O l ∧ l t = 0}
  have main : ∀ e : N.toSubgroup, e.1 ∈ U → Nn (α e.1 z) ∈ insert (Nn z) ((fun y : O => Nn y.1) '' (S : Set O)) := fun e eU => by
    by_cases nz : χ z = 1
    · refine .inl (Set.ext fun l => and_congr_right fun hl => ?_)
      obtain ⟨f, cf, hf⟩ := ho l hl
      have a1 := padic_hom_eq_of_character_eq u (nz.trans (map_one χ).symm) f cf
      have a2 : f (cm e z) = f (cm e 1) := padic_hom_eq_of_character_eq u (nz.trans (map_one χ).symm) (f.comp (cm e)) (cf.comp (ccm e))
      rw [← hf z, a1, map_one, show l (α e.1 z) = (f (cm e z)).toAdd from (hf (cm e z)).symm, a2, map_one, map_one]
    · obtain ⟨σ, cσ, hσ⟩ := exists_ringHom_character_comp u (cm e⁻¹) (ccm _)
      have hσ' : ∀ y, σ (χ (cm e y)) = χ y := fun y => by rw [hσ, cmi']
      obtain ⟨y, yS, yB⟩ := exists_mem_wallOfElement_image p2 hQ uv hA (ccm e) (cmi e) cσ hσ' ((kw e.1 eU).1 σ (cm e) cσ fun y => ⟨rfl, hσ' y⟩) ((kw e.1 eU).2 σ (cm e) cσ fun y => ⟨rfl, hσ' y⟩) zD zA S mv (ccm e⁻¹) (cmi' e) nz rk wl
      obtain ⟨g, cg, gy⟩ := hS y yS
      refine .inr ⟨y, yS, Set.ext fun l => and_congr_right fun hl => ?_⟩
      obtain ⟨f, cf, hf⟩ := ho l hl
      rw [← hf y, show l (α e.1 z) = (f (cm e z)).toAdd from (hf (cm e z)).symm, toAdd_eq_zero, toAdd_eq_zero]
      exact (padic_hom_eq_one_iff_of_mem_wallOfElement u yB cg gy f cf).symm
  have hoc : ∀ e ∈ N.toSubgroup, ∀ l : Q → ℤ_[p], IsZeroExtendedHom O l → IsZeroExtendedHom O (l ∘ α e) := fun e he l hl => ⟨hl.1.comp (cα' e), fun y hy => hl.2.1 _ fun o => hy (by simpa [ia] using kO e⁻¹ (inv_mem he) _ o),
    fun y hy y' hy' => by simp only [Function.comp_apply, map_mul]; exact hl.2.2 _ (kO e he y hy) _ (kO e he y' hy')⟩
  letI := mulActionOnSetsOfMaps p α (U ⊓ N.toSubgroup)
  have sm : ∀ e : ↥(U ⊓ N.toSubgroup), e • Nn z = Nn (α e.1 z) := fun e => Set.ext fun l => ⟨fun ⟨a, b⟩ => ⟨by
    have := hoc e.1⁻¹ (inv_mem e.2.2) _ a
    rwa [Function.comp_assoc, show ⇑(α e.1) ∘ ⇑(α e.1⁻¹) = id from funext (ai e.1), Function.comp_id] at this, b⟩, fun ⟨a, b⟩ => ⟨hoc e.1 e.2.2 l a, b⟩⟩
  have fin : (orbit ↥(U ⊓ N.toSubgroup) (Nn z)).Finite := ((S.finite_toSet.image _).insert _).subset (by
    rintro _ ⟨e, rfl⟩
    show e • Nn z ∈ _
    rw [sm]
    exact main ⟨e.1, e.2.2⟩ e.2.1)
  have iS : (stabilizer ↥(U ⊓ N.toSubgroup) (Nn z)).index ≠ 0 := by
    rw [index_stabilizer]
    exact ((Set.ncard_pos fin).2 ⟨_, mem_orbit_self _⟩).ne'
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  refine ⟨((stabilizer ↥(U ⊓ N.toSubgroup) (Nn z)).map (Subgroup.subtype _)).map α, by rintro _ ⟨e, -, rfl⟩; exact ⟨e, rfl⟩, ?_, ?_⟩
  · rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map, top_sup_eq, Subgroup.relIndex_top_right]
    exact ne_zero_of_dvd_ne_zero (by rw [Subgroup.index_map_subtype]; exact mul_ne_zero iS (Subgroup.index_inf_ne_zero iU Subgroup.index_ne_zero_of_finite)) (Subgroup.index_dvd_of_le le_sup_left)
  · rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    refine ⟨fun y => ⟨fun o => by simpa [ia] using kO e.1⁻¹ (inv_mem e.2.2) _ o, kO e.1 e.2.2 y⟩, fun l m hl hm => ?_⟩
    have hf : (fun q => m z * l q - l z * m q) ∈ Nn z := ⟨⟨(continuous_const.mul hl.1).sub (continuous_const.mul hm.1), fun y hy => by simp [hl.2.1 y hy, hm.2.1 y hy],
      fun y hy y' hy' => by simp only [hl.2.2 y hy y' hy', hm.2.2 y hy y' hy']; ring⟩, by ring⟩
    have this : m z * l (α e.1 z) - l z * m (α e.1 z) = 0 := ((mem_stabilizer_iff.1 he).ge hf : _ ∈ e • Nn z).2
    show l z * m (α e.1 z) = l (α e.1 z) * m z
    linear_combination (-1 : ℤ_[p]) * this
theorem k4_of (mv : CutAlongEdges) (wl : ClassNonzeroOnWall) (k3 : K3) : K4 := by
  intro p _ Y k G hk good rig O h x χ uv rk D hD E _ _ _ α cα inn ba A hA z hz
  obtain ⟨S, s1, s2⟩ := mv p Y k G hk good rig O h x χ uv rk D hD
  obtain ⟨U, iU, kw⟩ := k3 p Y k G hk good rig O h x χ uv rk D hD E α cα inn ba
  obtain ⟨l₀, n, c₀, b⟩ := ba
  have zO : z ∈ O := by
    obtain ⟨v, g, e⟩ := hD
    exact (Subgroup.mem_inf.1 (e ▸ (Subgroup.mem_inf.1 hz).2)).1
  exact finite_orbit_of_mem_inter Y.odd (fun N o _ => Y.pro ⟨N, o⟩) uv hA α cα S (fun y hy => ⟨l₀, c₀, fun e => (s1 y hy).1 (by
    obtain ⟨i, g, m⟩ := (s1 y hy).2
    exact (b l₀ c₀ fun _ => by simp).1 i g y m e)⟩) (s2 _ rfl).1 (fun B hB => rk B (by rcases hB with rfl | rfl; exacts [hD, hA.1]))
    (fun z nz => wl p Y k G hk good rig O h x χ uv rk D hD z nz _ rfl) iU kw (z := ⟨z, zO⟩) (Subgroup.mem_inf.1 hz).2 (Subgroup.mem_inf.1 hz).1
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
