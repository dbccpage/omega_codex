import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenKernel

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.TowerLevels₃
theorem fg_and_center_trivial_of_hyperbolicProfinite {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {g n : ℕ} {a b : Fin g → Q}
    {x : Fin n → Q} (h : IsHyperbolicProfinitePresentation a b x) : OpenImageReduction.IsTopologicallyFinitelyGenerated₃ (⊤ : Subgroup Q) ∧ ∀ d : Q, (∀ v, d * v = v * d) → d = 1 := by
  have := OpenImageReduction.surfaceOrFreeGroupProperties_of_schreier OpenImageReduction.sc OpenImageReduction.sf p Set.univ Q ⟨hp, trivial, fun _ _ _ _ => trivial⟩ (by
    obtain ⟨h3, h⟩ := h
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · obtain rfl : x = ClosedSurfaceTowers.nil Q := funext fun c => c.elim0
      exact .inl ⟨g, a, b, ProSigmaSurfaceGroups.profiniteSurface_of_preAll (by omega) h⟩
    · obtain ⟨e, he⟩ := ProfiniteSurfaceGroupLocal.profiniteSurfaceGroupLocal_Fr Q g n a b x n0 h
      exact .inr ⟨_, e, by omega, fun G _ _ _ α => by simpa only [funext_iff, Function.comp] using he G α⟩)
  exact ⟨this.1, fun d hd => this.2.2.1 ⊤ d fun v _ => hd v⟩
theorem groupOfLevel_holds : GroupOfLevel := by
  intro p _ Q E _ _ _ _ _ _ _ _ _ _ _ j κ r g n a b x N hp cj ij hκ pa ma ⟨o, cr⟩
  obtain ⟨G, _, _, _, _, _, _, ν, g₁, n₁, a₁, b₁, y, cb, tb, up, pp, n0, hL, hI, -⟩ := exists_maxProPQuotient_hyperbolic_type p pa o
  have nN : N.Normal := ⟨fun u hu s => cr (MulAut.conj s) (by show Continuous fun v => s * v * s⁻¹; fun_prop) u hu⟩
  have : (ProfiniteSurfaceGroupLocal.QuotientKernel ν).Normal := Nq_eq_pResidual up ▸ pResidual_normal
  obtain ⟨O, le, hO⟩ := exists_finite_quotient_separating_cusps hp o up.1 pp
  obtain ⟨N', n1, n2, n3⟩ := exists_characteristic_openNormal_central_le (fg_and_center_trivial_of_hyperbolicProfinite hp pa).1 (fg_and_center_trivial_of_hyperbolicProfinite hp pa).2 O
  have ind := (cj.isClosedEmbedding ij).isInducing
  have kc : ∀ e, Continuous (κ e) := fun e => ind.continuous_iff.2 (((continuous_const.mul cj).mul continuous_const).congr fun q => (hκ e q).symm)
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by rw [hκ]; simp)
  obtain ⟨R, hR⟩ := exists_openSubgroup_inner_mod j κ kj (fun x => ind.continuous_iff.2 (Continuous.congr (by fun_prop) fun e => (hκ e x).symm)) N' (fun e => n3 _ (kc e)) N
  have jR : ∀ q, j q ∈ R ↔ q ∈ N := fun q => (hR _).trans ⟨fun ⟨o, a, b⟩ => by
    have := n1 (q⁻¹ * o) fun x => show _ ∈ N'.toOpenSubgroup by simpa [kj, mul_assoc] using N'.isNormal'.conj_mem _ (b x) q⁻¹
    simpa using N.mul_mem a (N.inv_mem (le this)), fun a => ⟨q, a, fun x => by simp [kj]⟩⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 R.isClosed.isCompact
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen o).isCompact
  let j' : N →* R.toSubgroup := (j.comp N.subtype).codRestrict _ fun u => (jR _).2 u.2
  have cj' : Continuous j' := (cj.comp continuous_subtype_val).subtype_mk _
  let Z := ν.ker.map j'
  have : Z.Normal := ⟨by
    rintro _ ⟨u, hu, rfl⟩ e
    exact ⟨⟨_, cr _ (kc e) _ u.2⟩, (maxProPQuotient_eq_one_iff_mem_pResidual up _).2 (map_mem_pResidual (κ e).toMonoidHom (kc e) (cr _ (kc e)) ((maxProPQuotient_eq_one_iff_mem_pResidual up u).1 hu)), Subtype.ext (hκ _ _)⟩⟩
  have cZ : IsClosed (Z : Set R.toSubgroup) := ((isClosed_singleton.preimage up.1).isCompact.image cj').isClosed
  let m := QuotientGroup.mk' Z
  have cm : Continuous m := continuous_quotient_mk'
  obtain ⟨j1, h1⟩ : ∃ j1 : G →* R.toSubgroup ⧸ Z, ∀ u, j1 (ν u) = m (j' u) :=
    ⟨ν.liftOfSurjective up.2.1 ⟨m.comp j', fun u hu => (QuotientGroup.eq_one_iff _).2 ⟨u, hu, rfl⟩⟩, fun u => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ u⟩
  have i1 : Function.Injective j1 := (injective_iff_map_eq_one _).2 fun y hy => by
    obtain ⟨u, rfl⟩ := up.2.1 y
    obtain ⟨v, a, b⟩ := (QuotientGroup.eq_one_iff _).1 ((h1 u).symm.trans hy)
    exact (Subtype.ext (ij (congrArg Subtype.val b)) : v = u) ▸ a
  have cv : ∀ (e : R.toSubgroup) (u v : N), v.1 = κ e u → j1 (ν v) = m e * j1 (ν u) * (m e)⁻¹ := fun e u v hv => by
    rw [h1, h1, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg m (Subtype.ext ((congrArg j hv).trans (hκ _ _)))
  have : j1.range.Normal := ⟨by
    rintro _ ⟨y, rfl⟩ e
    obtain ⟨u, rfl⟩ := up.2.1 y
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective Z e
    exact ⟨_, cv e u ⟨_, cr _ (kc e) _ u.2⟩ rfl⟩⟩
  let φ := MonoidHom.ofInjective i1
  obtain ⟨κ1, h2⟩ : ∃ κ1 : R.toSubgroup ⧸ Z →* MulAut G, ∀ e q, j1 (κ1 e q) = e * j1 q * e⁻¹ :=
    ⟨(MulAut.congr φ.symm).toMonoidHom.comp MulAut.conjNormal, fun e q => congrArg Subtype.val (φ.apply_symm_apply (MulAut.conjNormal e (φ q)))⟩
  have inn : ∀ (e : R.toSubgroup) (u v : N), v.1 = κ e u → ν v = κ1 (m e) (ν u) := fun e u v hv => i1 ((cv e u v hv).trans (h2 _ _).symm)
  refine ⟨G, R.toSubgroup ⧸ Z, _, _, ‹_›, ‹_›, ‹_›, ‹_›, _, _, inferInstance, inferInstance, inferInstance, ν, R, j1, κ1, m, g₁, n₁, a₁, b₁, y, up, pp, n0, level_cusp_eq_image_preimage o up hL hI, fun e c => ?_,
    (up.1.isClosedMap.isQuotientMap up.1 up.2.1).continuous_iff.2 ((cm.comp cj').congr fun u => (h1 u).symm), i1, h2, cm, QuotientGroup.mk'_surjective Z,
    fun e he => (hR e).2 ⟨1, one_mem _, fun v => by simp [show κ e = 1 from he]⟩, jR, fun e => ⟨fun h => ?_, fun u h => (congrArg m (Subtype.ext h)).trans (h1 u).symm⟩⟩
  · obtain ⟨uu, u1, u2⟩ := PuncturedLineInertia.proPPadicPowers_holds₂ p G (y c) pp.1
    obtain ⟨f, z, hz, hf⟩ := ma e (cb c)
    obtain rfl : z = κ e (x (cb c)) := ij (hz.trans (hκ _ _).symm)
    obtain ⟨t, ht⟩ := exists_level_cusp_conj_cyclotomic_power pp.1 o up.1 hL hI (κ e) (r e) (κ1 (m e)) (inn e) (cr _ (kc e)) c f (fun U a b => hf ⟨⟨U, b⟩, a⟩) (fun c' t ht => by
      obtain ⟨s, hs, h⟩ := (hR e).1 e.2
      let v : N := ⟨_, ProfiniteSurfaceGroupLocal.Malnormality.cu_mem_of_isOpen o (tb c) (x (cb c))⟩
      let w : N := ⟨_, cr _ (kc e) _ v.2⟩
      refine hO ((⟨s, hs⟩ : N)⁻¹ * w * ⟨s, hs⟩ * v⁻¹) (n2 (show _ ∈ N'.toOpenSubgroup by simpa [w, mul_assoc] using N'.isNormal'.conj_mem _ (N'.inv_mem (h v)) s⁻¹)) c c' ((ν ⟨s, hs⟩)⁻¹ * t) ?_
      rw [← hI c v rfl, ← inn e v w rfl, CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc] at ht
      rw [← hI c v rfl, CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc]
      simpa [mul_assoc] using ht) uu u1 u2
    exact ⟨t, _, ⟨uu, u1, u2, rfl⟩, ht⟩
  · obtain ⟨u, -, b⟩ := (QuotientGroup.eq_one_iff _).1 h
    exact ⟨u, congrArg Subtype.val b⟩
end ProPGrothendieck.MarkedSurfaceGroups
