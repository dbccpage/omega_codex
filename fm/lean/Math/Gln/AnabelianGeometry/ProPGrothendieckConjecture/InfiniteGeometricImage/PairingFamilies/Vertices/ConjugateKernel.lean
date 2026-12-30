import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.NonvanishingPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.PolarDivisorSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Submodule Module
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [Fact p.Prime]
theorem comp_mem_saturation_of_comp_mem {V : Type} [Group V] [TopologicalSpace V] {M M' : Fa p V} (B : boundedStableUnderTwistedPullback p V) {k k' : V →* V} (o : Continuous k) (o' : Continuous k') (e : ∀ y, k (k' y) = y) (e' : ∀ y, k' (k y) = y)
    (h : ∀ ψ, ∀ c ∈ M ψ, c ∘ k ∈ M' (ψ.comp k)) (ψ c) (m : c ∈ sat M ψ) : c ∘ k ∈ sat M' (ψ.comp k) := by
  have i : ∀ χ : Pt p V, (χ.comp k').comp k = χ := fun χ => MonoidHom.ext fun y => congrArg χ (e' y)
  have i' : ∀ χ : Pt p V, (χ.comp k).comp k' = χ := fun χ => MonoidHom.ext fun y => congrArg χ (e y)
  refine (show sat M ψ ≤ (sat M' (ψ.comp k)).comap (LinearMap.funLeft _ _ k) from sup_le (span_le.2 ?_) (span_le.2 ?_)) m
  · rintro _ rfl
    exact mem_sup_left (sub_one_mem_bc (ψ.comp k))
  rintro _ ⟨s, a, b, t, rfl⟩
  refine mem_sup_right (subset_span ⟨fun χ => s (χ.comp k') ∘ k, fun y => B k' (·.comp k') 1 one_mem_finiteOrderCharacters_point o' (fun _ _ => (mul_one _).symm) _ (a (k y)), fun χ c => ?_, ?_, by beta_reduce; rw [i']; rfl⟩)
  · simpa only [i] using comp_mem_zc_comp o (b (χ.comp k') (c.comp o'))
  refine holdsOffThinSubset_mono (holdsOffThinSet_twisted_pullback B (ω := (·.comp k')) one_mem_finiteOrderCharacters_point o' (fun _ _ => (mul_one _).symm) (fun χ c => ⟨χ.comp k, c.comp o, i' χ⟩) t) fun χ _ _ t => ?_
  simpa only [i] using h _ _ t
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
def conjugateKernelPart (O : Subgroup Y.Q) (t : Finset (Subgroup Y.Q)) : Fa p O := fun ψ => ⨅ F ∈ t, ⨅ q, sat (Kf (F.map (conj q).toMonoidHom) O) ψ
theorem mem_conjugateKernelPart_iff {O : Subgroup Y.Q} {t ψ c} : c ∈ conjugateKernelPart O t ψ ↔ ∀ F ∈ t, ∀ q, c ∈ sat (Kf (F.map (conj q).toMonoidHom) O) ψ := by simp only [conjugateKernelPart, mem_iInf]
theorem comp_mem_saturation_conjugateKernelPart {O : Subgroup Y.Q} (o : IsOpenCharacteristicSubgroup O) (B : boundedStableUnderTwistedPullback p O) (t) (k : O →* O) (m : ⇑k ∈ rs ((⊤ : Subgroup Y.Q).map conj) O) : ∀ ψ, ∀ c ∈ sat (conjugateKernelPart O t) ψ, c ∘ k ∈ sat (conjugateKernelPart O t) (ψ.comp k) := by
  obtain ⟨_, ⟨g, -, rfl⟩, e⟩ := m
  let k' : O →* O := ((conj g⁻¹).toMonoidHom.comp O.subtype).codRestrict O fun y => o.2 _ (hasMultiplier_conj_one g⁻¹).1 _ y.2
  have c : Continuous k := continuous_induced_rng.2 (((hasMultiplier_conj_one g).1.comp continuous_subtype_val).congr fun y => (e y).symm)
  have c' : Continuous k' := ((hasMultiplier_conj_one g⁻¹).1.comp continuous_subtype_val).subtype_mk _
  have e1 : ∀ y, k (k' y) = y := fun y => Subtype.ext ((e _).trans (show conj g (conj g⁻¹ y.1) = y by simp [mul_assoc]))
  have e2 : ∀ y, k' (k y) = y := fun y => Subtype.ext (show conj g⁻¹ (k y).1 = y by simp [e, mul_assoc])
  refine comp_mem_saturation_of_comp_mem B c c' e1 e2 fun ψ d m => mem_conjugateKernelPart_iff.2 fun F f q => comp_mem_saturation_of_comp_mem B c c' e1 e2 (fun ψ => ?_) ψ d (mem_conjugateKernelPart_iff.1 m F f (g * q))
  rw [← map_conj_map_conj_eq_map_conj_mul]
  exact (span_le (p := comap (LinearMap.funLeft _ _ k) (Kf _ O (ψ.comp k)))).2 (by exact fun d ⟨a, s, b⟩ => subset_span ⟨comp_mem_zc_comp c a, s, fun y w => b _ ⟨y, w, (e y).symm⟩⟩)
theorem v4e_holds (ie : VirtuallySolubleAction.RanksWithAlgebraicConstants) (v3 : V3) : V4E := by
  classical
  intro p _ Y G cG inf fo nr
  refine ⟨2 * Y.g, fun O o s h u => ?_⟩
  obtain ⟨n, x, χ, w⟩ := u_as' universalStatement_holds Y O o.1
  have hn := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).2 n (fun i => x i) ⟨o.1, x, fun _ => rfl, w.2.1⟩).1
  have v := fv_holds₂ (ub_of_uv (proP_surfaceGroup Y) w)
  have := v.1
  have B : boundedStableUnderTwistedPullback p O := (boundedRingNoetherianFactorial_holds p O v).2.2.2.2.2 O
  have ks := fun M => u_as' (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) Y O (uc p O) M o.1 fun _ _ => rfl
  obtain ⟨Γ, g0, -, g2⟩ := exists_point_ker_vl_eq_bot v
  have Γ1 : Γ.1 ≠ 1 := fun e => u_as' not_mem_finiteOrderCharacters_of_ker_principal Y O o.1 Γ _ g0 (e ▸ one_mem_finiteOrderCharacters_point)
  have fd : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles Γ.1) := let ⟨_, _, _, _, x, _, _, _, d⟩ := v; i1_fd x d _
  have kz := sectionsFoxVectorsFibres_holds
  unfold VirtuallySolubleAction.SectionsFoxVectorsFibres VirtuallySolubleAction.ForAllCharacterFamilies at kz
  have z := (((u_as' kz Y O n x χ O w v (uc p O) ⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩).2.2 Γ Γ.1 (vl_comp_uc Γ).symm).2.1 Γ1).2
  have bK : ∀ t (ψ : Pt p O), Continuous ψ → TwistedCoboundaries ψ ≤ conjugateKernelPart O t ψ := fun t ψ _ c m => mem_conjugateKernelPart_iff.2 fun _ _ _ => mem_sup_left m
  have sK := fun t => (ks _ (bK t)).1
  have fK : ∀ t, FiniteDimensional ℂ_[p] (sat (conjugateKernelPart O t) Γ.1) := fun t => finiteDimensional_of_le (coboundaries_le_and_le_cocycles_of_sat_eq (sK t) Γ.2).2
  have dv : ∀ t, ∃ r, finrank ℂ_[p] (sat (conjugateKernelPart O t) Γ.1) = O.index * r + 1 := fun t => by
    obtain ⟨W, -, -, -, -, a⟩ := (ks _ (bK t)).2.1
    have a := (a _ fun _ => .rfl).1
    have b : finrank ℂ_[p] (sat (conjugateKernelPart O t) Γ.1) = finrank (Br p O) W := (g2 _ a :)
    have c := (finrank_coboundaries_eq_one₂ Γ1).ge.trans (finrank_mono (coboundaries_le_and_le_cocycles_of_sat_eq (sK t) Γ.2).1)
    obtain ⟨r, e⟩ := Nat.exists_eq_add_of_le' (c.trans b.le)
    rw [e] at a b
    unfold VirtuallySolubleAction.RanksWithAlgebraicConstants VirtuallySolubleAction.ForAllGroupsAndSublayers VirtuallySolubleAction.ForAllGroupsAndCharacteristicLayers at ie
    obtain ⟨r, rfl⟩ := v4_in ie Y ⊤ le_rfl ⟨isOpen_univ, fun _ _ _ _ => trivial⟩ O le_top o.1 _ r o (sK t) (fun k m ψ _ => comp_mem_saturation_conjugateKernelPart o B t k m ψ) a
    exact ⟨r, by rw [b, Subgroup.relIndex_top_right]⟩
  choose r hr using dv
  have st : ∀ t ⊆ s, r t + t.card ≤ r ∅ := fun t => by
    induction t using Finset.induction_on with
    | empty => exact fun _ => le_rfl
    | insert F t nF ih =>
      intro l
      have := ih ((Finset.subset_insert F t).trans l)
      obtain ⟨vF, nl⟩ := h F (l (Finset.mem_insert_self F t))
      have s1 := (ks (Kf F O) fun ψ c => span_le.2 (by rintro _ rfl; exact subset_span ⟨bc_le_zc c (sub_one_mem_bc ψ), 1, fun _ _ => (one_mul _).symm⟩)).1
      have s2 : sat (VertexPerpFamily F O) = VertexPerpFamily F O := (ks _ fun ψ c => le_iInf₂ fun χ e => bc_le_pq e c (coboundaries_le_and_le_cocycles_of_sat_eq s1 (continuous_of_mul_eq_one e c)).2).1
      have s3 : pp (VertexPerpFamily F O) = sat (Kf F O) := ((ks _ fun ψ c => (coboundaries_le_and_le_cocycles_of_sat_eq s1 c).1).2.2.2 _ s1 s1).2.2
      have l1 : VertexPerpFamily F O ≤ sat (conjugateKernelPart O t) := s2.ge.trans (i1_sat fun ψ c _ m => mem_conjugateKernelPart_iff.2 fun F' f q => ((v3 p Y G cG inf fo nr F _ O vF
        (vertex_map_mulAut (Subgroup.le_normalizer (cG.1 ⟨q, rfl⟩)) (h F' (l (Finset.mem_insert_of_mem f))).1) o.1).2 fun q' _ e => nF (u F (l (Finset.mem_insert_self F t)) F' (l (Finset.mem_insert_of_mem f)) (q⁻¹ * q')
          (by rw [← map_conj_map_conj_eq_map_conj_mul, ← e, map_conj_map_conj_eq_map_conj_mul, inv_mul_cancel, v4_m1]) ▸ f)).2 ψ m)
      have l2 : sat (conjugateKernelPart O (insert F t)) ≤ pp (VertexPerpFamily F O) := (i1_sat fun ψ c _ m => v4_m1 F ▸ mem_conjugateKernelPart_iff.1 m F (Finset.mem_insert_self F t) 1).trans (s1.trans s3.symm).le
      have l3 : sat (conjugateKernelPart O (insert F t)) ≤ sat (conjugateKernelPart O t) := i1_sat fun ψ c _ m => mem_conjugateKernelPart_iff.2 fun F' f => mem_conjugateKernelPart_iff.1 m F' (Finset.mem_insert_of_mem f)
      have := finrank_lt_finrank_of_lt (lt_of_le_not_ge (l3 Γ.1) fun e => nl (l1.trans ((((ks _ fun ψ c => (coboundaries_le_and_le_cocycles_of_sat_eq (sK t) c).1).2.2.2 _ (sK t) (sK _)).1 Γ.1 ⟨trivial, Γ.2, g2⟩ e).trans l2)))
      rw [hr, hr] at this
      have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right this)
      rw [Finset.card_insert_of_notMem nF]
      omega
  have a := st s le_rfl
  have b := finrank_mono (coboundaries_le_and_le_cocycles_of_sat_eq (sK ∅) Γ.2).2
  have := O.quotient_finite_of_isOpen o.1
  rw [hr, z, hn] at b
  have := Nat.le_of_mul_le_mul_left (show O.index * r ∅ ≤ O.index * (2 * (Y.g - 1)) by rw [mul_left_comm]; omega) (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  omega
end ProPGrothendieck.SO.U
