import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Lemmas.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups MvPowerSeries ProPGrothendieck.IR Filter Topology
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {k : ℕ} (G : CuspidalGraphOfGroups Q k 0) {D : Subgroup Q} {α : E →* MulAut Q}
include p2 hQ u in
theorem eval_comp_parts_mem_coboundaries {d : SurfacePowerSeriesRing p h} (mva : ∀ c ∈ ContinuousTwistedCocycles χ, ∃ a ∈ MemberwiseBoundingCocycles χ {D}, d • c - a ∈ MemberwiseBoundingCocycles χ (OtherVertexGroups G O D)) {b : ℕ}
    (k2 : ∀ s, (∃ c ∈ HomologyTrivialStabilizer₂ p {⇑(α s)} O, ∀ y, (c y).1 = α s y) → Kw α χ (MemberwiseBoundingCocycles χ {D}) (s ^ b) ∧ Kw α χ (MemberwiseBoundingCocycles χ (OtherVertexGroups G O D)) (s ^ b)) {e : E} (g : preservesAndLiftsToRing α χ e) :
    ∃ cM : O →* O, Continuous cM ∧ Function.Surjective cM ∧ (∀ y, (cM y).1 = α e y) ∧ ∀ (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]) (ψ : O →* ℂ_[p]), Continuous ev → ev.toMonoidHom.comp χ = ψ → ProjectorCommutes G D α ψ b → ProjectorCommutes G D α (ψ.comp cM) b →
      ψ.comp cM ≠ 1 → (∀ ev' : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev' → ev'.toMonoidHom.comp χ = ψ.comp cM → ev' d ≠ 0) →
      ∀ (w a' b' a'' b'' : O → SurfacePowerSeriesRing p h) (δ : SurfacePowerSeriesRing p h), w ∈ ContinuousTwistedCocycles χ → a' ∈ MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) {D}) → b' ∈ MemberwiseBoundingCocycles χ (subgroupFamilyImage (α e) (OtherVertexGroups G O D)) → δ • w = a' + b' → a'' ∈ MemberwiseBoundingCocycles χ {D} → b'' ∈ MemberwiseBoundingCocycles χ (OtherVertexGroups G O D) → d • b' = a'' + b'' →
        (w ∈ MemberwiseBoundingCocycles χ (OtherVertexGroups G O D) → ev ∘ a'' ∈ TwistedCoboundaries ψ) ∧ (w ∈ MemberwiseBoundingCocycles χ {D} → ev ∘ b'' ∈ TwistedCoboundaries ψ) := by
  obtain ⟨σ, σ', c, c', cσ, cσ', cc, cc', hc, hc', hσ, hσ', ss, ss'⟩ := g
  have c1 : ∀ y, c (c' y) = y := fun y => Subtype.ext (by rw [hc, hc', map_inv, MulAut.apply_inv_self])
  have c2 : ∀ y, c' (c y) = y := fun y => Subtype.ext (by rw [hc', hc, map_inv, MulAut.inv_apply_self])
  refine ⟨MonoidHom.mk' c (restricted_automorphism_map_mul hc), cc, fun y => ⟨c' y, c1 y⟩, hc, fun ev ψ cev hψ mb mb' n1 hd w a' b' a'' b'' δ hw ha' hb' e1 ha'' hb'' e2 => ?_⟩
  subst hψ
  have cev' : Continuous (ev.comp σ') := cev.comp cσ'
  have hev : (ev.comp σ').toMonoidHom.comp χ = (ev.toMonoidHom.comp χ).comp (MonoidHom.mk' c (restricted_automorphism_map_mul hc)) := MonoidHom.ext fun y => by
    have := hσ' (c y)
    rw [c2] at this
    exact congrArg ev this
  have d0 := hd _ cev' hev
  rw [← hev] at mb' n1
  have ee : ∀ y, ((ev.comp σ').toMonoidHom.comp χ) y = (ev.toMonoidHom.comp χ) (c y) := fun y => DFunLike.congr_fun hev y
  obtain ⟨π, hπ, -, s, hs, -, last⟩ := mb
  obtain ⟨π', hπ', nπ', -⟩ := mb'
  obtain ⟨T, T', t1, t2, hT, hT'⟩ := exists_inverse_linearMaps_cohomologyClass_comp cc cc' (restricted_automorphism_map_mul hc) (restricted_automorphism_map_mul hc') c1 c2 ee
  have zc := fun z (hz : z ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) => comp_hom_mem_cocycles₂ cc (restricted_automorphism_map_mul hc) ee hz
  have zc' := fun z (hz : z ∈ ContinuousTwistedCocycles ((ev.comp σ').toMonoidHom.comp χ)) => comp_hom_mem_cocycles₂ (ψ' := ev.toMonoidHom.comp χ) cc' (restricted_automorphism_map_mul hc') (fun y => by rw [ee, c1]) hz
  have nP : ∀ᶠ t in 𝓝 (1 : E), SurfaceElementCondition α (T' ∘ₗ π' ∘ₗ T) t := by
    have tend : Tendsto (fun t : E => e⁻¹ * t * e) (𝓝 1) (𝓝 1) := by
      have : Continuous fun t : E => e⁻¹ * t * e := (continuous_const.mul continuous_id).mul continuous_const
      simpa using this.tendsto 1
    filter_upwards [tend.eventually nπ'] with t ht κ A hκ hA
    exact commute_comp_of_commute_comp t1 t2 (ht (c' ∘ κ ∘ c) (T ∘ₗ A ∘ₗ T') (fun y => by simp only [Function.comp_apply, hc', hκ, hc, map_mul, MulAut.mul_apply]) (induced_operator_conj_transport hT hT' zc zc' hA))
  have bP : SurfaceElementCondition α (T' ∘ₗ π' ∘ₗ T) (s ^ b) := fun κ A hκ hA => by
    have tor := actsTriviallyOnHomology_conj (p := p) cc' hc hc' (actsTriviallyOnHomology_iff.2 hs)
    have K := k2 _ (actsTriviallyOnHomology_iff.1 tor)
    have tb : (e⁻¹ * s * e) ^ b = e⁻¹ * s ^ b * e := by simpa using conj_pow (a := e⁻¹) (b := s) (i := b)
    have lf : ∀ y, ((c' ∘ κ ∘ c) y).1 = α ((e⁻¹ * s * e) ^ b) y := fun y => by simp only [tb, Function.comp_apply, hc', hκ, hc, map_mul, MulAut.mul_apply]
    obtain ⟨κ0, l0, t0⟩ := actsTriviallyOnHomology_pow tor b
    have eq0 : c' ∘ κ ∘ c = κ0 := funext fun y => Subtype.ext ((lf y).trans (l0 y).symm)
    have cx : ∀ y, (RingHom.id (SurfacePowerSeriesRing p h)) (χ ((c' ∘ κ ∘ c) y)) = χ y := fun y => by rw [eq0]; exact character_comp_eq_of_padic_hom_invariant p2 hQ u t0 y
    exact commute_comp_of_commute_comp t1 t2 (commute_projector_of_preserves_families p2 hQ u mva cev' n1 d0 hπ' (fun v hv => K.1 (RingHom.id _) _ continuous_id (fun y => ⟨lf y, cx y⟩) v hv)
      (fun v hv => K.2 (RingHom.id _) _ continuous_id (fun y => ⟨lf y, cx y⟩) v hv) (induced_operator_conj_transport hT hT' zc zc' hA))
  have comm := last _ nP bP
  have zz : ∀ {𝓐 : Set (Subgroup Q)} {v : O → SurfacePowerSeriesRing p h}, v ∈ MemberwiseBoundingCocycles χ 𝓐 → ev ∘ v ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := fun hv => (mem_memberwiseBoundingCocycles_iff.1 (ringHom_comp_mem_boundingCocycles ev cev hv)).1
  have zw : ev ∘ w ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := zz (𝓐 := ∅) (mem_memberwiseBoundingCocycles_iff.2 ⟨hw, fun A m => (Set.notMem_empty A m).elim⟩)
  have tr : ∀ v : O → SurfacePowerSeriesRing p h, (ev ∘ v) ∘ c = (ev.comp σ') ∘ (σ ∘ v ∘ c) := fun v => funext fun y => by simp [ss]
  have Pa : (T' ∘ₗ π' ∘ₗ T) (k3c _ (ev ∘ a') (zz ha')) = 0 := by
    show T' (π' (T _)) = 0
    rw [hT _ _ (zc _ (zz ha'))]
    have m : (ev ∘ a') ∘ c ∈ MemberwiseBoundingCocycles ((ev.comp σ').toMonoidHom.comp χ) {D} := tr a' ▸ ringHom_comp_mem_boundingCocycles _ cev' (comp_comp_mem_boundingCocycles_of_mem_image hc hσ cσ cc ha')
    exact (congrArg T' ((hπ' ⟨_, zc _ (zz ha')⟩).1 m)).trans (map_zero T')
  have Pb : (T' ∘ₗ π' ∘ₗ T) (k3c _ (ev ∘ b') (zz hb')) = k3c _ (ev ∘ b') (zz hb') := by
    show T' (π' (T _)) = _
    rw [hT _ _ (zc _ (zz hb'))]
    have m : (ev ∘ b') ∘ c ∈ MemberwiseBoundingCocycles ((ev.comp σ').toMonoidHom.comp χ) (OtherVertexGroups G O D) := tr b' ▸ ringHom_comp_mem_boundingCocycles _ cev' (comp_comp_mem_boundingCocycles_of_mem_image hc hσ cσ cc hb')
    refine (congrArg T' ((hπ' ⟨_, zc _ (zz hb')⟩).2 m)).trans ?_
    exact (congrArg T' (hT _ (zz hb') _).symm).trans (t1 _)
  have E1 : ev δ • k3c _ (ev ∘ w) zw = k3c _ (ev ∘ a') (zz ha') + k3c _ (ev ∘ b') (zz hb') :=
    (cohomologyClass_smul _ _ zw (Submodule.smul_mem _ _ zw)).symm.trans ((cohomologyClass_congr _ (funext fun y => by simpa using congrArg ev (congrFun e1 y)) _ (add_mem (zz ha') (zz hb'))).trans (cohomologyClass_add _ _ _ _))
  have E2 : ev d • k3c _ (ev ∘ b') (zz hb') = k3c _ (ev ∘ a'') (zz ha'') + k3c _ (ev ∘ b'') (zz hb'') :=
    (cohomologyClass_smul _ _ (zz hb') (Submodule.smul_mem _ _ (zz hb'))).symm.trans ((cohomologyClass_congr _ (funext fun y => by simpa using congrArg ev (congrFun e2 y)) _ (add_mem (zz ha'') (zz hb''))).trans (cohomologyClass_add _ _ _ _))
  have PW : ev δ • (T' ∘ₗ π' ∘ₗ T) (k3c _ (ev ∘ w) zw) = k3c _ (ev ∘ b') (zz hb') := by rw [← map_smul, E1, map_add, Pa, Pb, zero_add]
  have π2 : ev d • π (k3c _ (ev ∘ b') (zz hb')) = k3c _ (ev ∘ b'') (zz hb'') := by
    rw [← map_smul, E2, map_add]
    exact (congrArg₂ (· + ·) ((hπ ⟨_, zz ha''⟩).1 (ringHom_comp_mem_boundingCocycles ev cev ha'')) ((hπ ⟨_, zz hb''⟩).2 (ringHom_comp_mem_boundingCocycles ev cev hb''))).trans (zero_add _)
  have cm : ∀ ξ, π ((T' ∘ₗ π' ∘ₗ T) ξ) = (T' ∘ₗ π' ∘ₗ T) (π ξ) := fun ξ => (DFunLike.congr_fun comm.eq ξ).symm
  refine ⟨fun hV => ?_, fun hD => ?_⟩
  · have f1 : π (k3c _ (ev ∘ w) zw) = k3c _ (ev ∘ w) zw := (hπ ⟨_, zw⟩).2 (ringHom_comp_mem_boundingCocycles ev cev hV)
    have f2 : π (k3c _ (ev ∘ b') (zz hb')) = k3c _ (ev ∘ b') (zz hb') := by
      conv_lhs => rw [← PW, map_smul, cm, f1, PW]
    rw [f2, E2] at π2
    exact (cohomologyClass_eq_zero_iff₂ _).1 (add_eq_right.1 π2)
  · have f1 : π (k3c _ (ev ∘ w) zw) = 0 := (hπ ⟨_, zw⟩).1 (ringHom_comp_mem_boundingCocycles ev cev hD)
    have f2 : π (k3c _ (ev ∘ b') (zz hb')) = 0 := by
      conv_lhs => rw [← PW, map_smul, cm, f1, map_zero, smul_zero]
    rw [f2, smul_zero] at π2
    exact (cohomologyClass_eq_zero_iff₂ _).1 π2.symm
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
