import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.EdgeGroupDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OpenSubgroupSimpleExtension.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightsOfDouble.RationalCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
variable {Q E : Type} [Group Q] [Group E] {j : Q →* E} {κ : E →* MulAut Q} (hi : Function.Injective j) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹)
include hi hκ
theorem mem_normalizer_map_iff (D : Subgroup Q) (e : E) : e ∈ Subgroup.normalizer (D.map j : Set E) ↔ ∀ d, d ∈ D ↔ κ e d ∈ D := by
  have m : ∀ d, j d ∈ D.map j ↔ d ∈ D := fun d => Subgroup.mem_map_iff_mem hi
  rw [Subgroup.mem_normalizer_iff]
  refine ⟨fun h d => by rw [← m, h, ← hκ, m], fun h x => ⟨?_, fun ⟨d, a, b⟩ => ⟨κ e⁻¹ d, (h _).2 (by simpa using a), by rw [hκ, b]; group⟩⟩⟩
  rintro ⟨d, a, rfl⟩
  exact ⟨_, (h d).1 a, hκ e d⟩
theorem vertexGroup_normalizer_spec [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (hj : Continuous j)
    {p : ℕ} [Fact p.Prime] {k n : ℕ} (G : CuspidalGraphOfGroups Q k n) (v) (hD : IsClosed (G.D v : Set Q)) (rg : G.Rig) (nat : ∀ e, ∃ (u : ℤ_[p]ˣ) (I : _), G.NatBy p G (κ e) u I) (N : Subgroup E)
    (hN : N = Subgroup.normalizer ((G.D v).map j : Set E)) : IsClosed (N : Set E) ∧ (∀ q, j q ∈ N ↔ q ∈ G.D v) ∧ IsOpen ((N ⊔ j.range : Subgroup E) : Set E) ∧
      ∀ e ∈ N, ∀ x y : G.D v, y.1 = κ e x → x ∈ ⋃₀ VertexEdgeMarkGroups G v → y ∈ ⋃₀ VertexEdgeMarkGroups G v := by
  have nm : ∀ e, e ∈ N ↔ _ := hN ▸ mem_normalizer_map_iff hi hκ (G.D v)
  have ck := wd_orb j κ hj hi hκ
  have ce : ∀ d, Continuous fun e => κ e d := fun d => ck.comp (.prodMk_left d)
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun z => hi (by rw [hκ, MulAut.conj_apply, map_mul, map_mul, map_inv])
  have rig := rg.1
  have cl : IsClosed (N : Set E) := by
    have : (N : Set E) = ⋂ d ∈ G.D v, (fun e => κ e d) ⁻¹' G.D v ∩ (fun e => κ e⁻¹ d) ⁻¹' G.D v := by
      ext e
      simp only [SetLike.mem_coe, nm, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h d a => ⟨(h d).1 a, (h _).2 (by simpa using a)⟩, fun h d => ⟨fun a => (h d a).1, fun a => by simpa using (h _ a).2⟩⟩
    rw [this]
    exact isClosed_biInter fun d _ => (hD.preimage (ce d)).inter (hD.preimage ((ce d).comp continuous_inv))
  have no : j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, hκ e q⟩⟩
  refine ⟨cl, fun q => ⟨fun m => (rig v v q fun d hd => ((nm _).1 m _).2 (by simpa [kj, mul_assoc] using hd)).2, fun m => hN ▸ Subgroup.le_normalizer ⟨q, m, rfl⟩⟩, ?_, fun e m x y hy ⟨H, h1, h2⟩ => ?_⟩
  · choose u I f hf _ using nat
    refine NodalFibres.isOpen_of_isClosed_of_finite_cosets _ ?_ (fun e => (I e).σ v) fun a b e => ?_
    · rw [Subgroup.mul_normal]
      exact (cl.isCompact.mul (isCompact_range hj)).isClosed
    · have : a⁻¹ * j (f a v * (f b v)⁻¹) * b ∈ N := (nm _).2 fun d => by
        rw [hf b v, hf a v, e]; simp [kj, mul_assoc]
      rw [show a⁻¹ * b = a⁻¹ * j (f a v * (f b v)⁻¹) * b * (b⁻¹ * (j (f a v * (f b v)⁻¹))⁻¹ * b⁻¹⁻¹) by group]
      exact mul_mem (Subgroup.mem_sup_left this) (Subgroup.mem_sup_right (no.1 _ (inv_mem ⟨_, rfl⟩) _))
  rcases h1 with rfl | ⟨c, rfl, d, hd, rfl⟩
  · exact ⟨_, .inl rfl, Subtype.ext (by rw [hy, show x = 1 from h2]; simp)⟩
  obtain ⟨u, I, f, n1, n2⟩ := nat e
  replace m := (nm e).1 m
  obtain ⟨r1, r2⟩ := rig _ _ (f (G.vx c)) fun d hd => by simpa using (n1 _ (κ e⁻¹ d)).1 ((m _).2 (by simpa using hd))
  obtain ⟨s, s1, s2⟩ := n2 c
  rw [← r1] at r2 s1
  refine ⟨_, .inr ⟨I.τ c, (I.hvx c).trans r1.symm, κ e d * (f (G.vx c) * s), mul_mem ((m d).1 hd) (mul_mem r2 s1), rfl⟩, ?_⟩
  have := MarkedGraphOfGroups.cyc_eq_of_padicPower_unit (MarkedGraphOfGroups.padicPower_conj (κ e d * (f (G.vx c) * s)) s2)
  change y.1 ∈ Cyc _
  rw [← this, hy]
  simpa [mul_assoc] using map_mem_cyc_map₄ (κ e) (ck.comp (.prodMk_right e)) h2
end
theorem verticesAreCurves_holds : VerticesAreCurves := by
  intro p _ Y Z W Q E _ _ _ _ _ _ _ _ _ _ _ j π κ ρ u g n k y G x U v k₀ gd rg nat fk C
  obtain ⟨hρ, hj, hi, hπ, πo, hk, hκ, un⟩ := id u
  let N := Subgroup.normalizer ((G.D v).map j : Set E)
  obtain ⟨c1, jN, c3, c4⟩ := vertexGroup_normalizer_spec hi hκ hj G v (gd.1.1 v).1 rg nat N rfl
  have : CharZero W.Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) W.Ω).injective
  obtain ⟨sF, law⟩ := openSubgroup_simpleExtension_holds p _ Z W x
  have : CompactSpace N := isCompact_iff_compactSpace.1 c1.isCompact
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 (gd.1.1 v).1.isCompact
  have hr : ∀ e, ρ (W.π e) = Z.pr e := DFunLike.congr_fun hρ
  have bx : ∀ e z (σ : Qb p → Qb p), MovesPointTo₃ (π e) σ z z → e ∈ DecompositionPreimage W π z ∧ σ = ρ (π e) := fun e z σ m => by
    obtain ⟨f, hf⟩ := W.con.2.1 (π e)
    rw [← hf] at m
    obtain rfl : σ = Z.pr f := funext fun c => by
      have := m (algebraMap _ _ c) (algebraMap _ _ (Z.pr f c)) (W.pr _ c).symm
      rw [z.commutes, z.commutes] at this
      exact this.symm
    exact ⟨⟨f, (W.de _ _).2 m, hf⟩, by rw [← hf, hr]⟩
  let i : G.D v →* N := (j.comp (G.D v).subtype).codRestrict _ fun d => (jN _).2 d.2
  have ii : Function.Injective i := fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
  let π' := π.comp N.subtype
  have kr : π'.ker = i.range := Subgroup.ext fun e => (SetLike.ext_iff.1 hk e.1).trans
    ⟨fun ⟨q, a⟩ => ⟨⟨q, (jN q).1 (a ▸ e.2)⟩, Subtype.ext a⟩, fun ⟨d, a⟩ => ⟨d, congrArg Subtype.val a⟩⟩
  obtain ⟨κ', hκ'⟩ := exists_mulAut_conj_of_normal_range i ii (kr ▸ inferInstance)
  have kk : ∀ e d, (κ' e d).1 = κ e d := fun e d => hi ((congrArg Subtype.val (hκ' e d)).trans (hκ _ _).symm)
  have op : IsOpen (π'.range : Set (W.Ω ≃ₐ[W.F] W.Ω)) := by
    have := wd_open π hπ πo _ c3
    rwa [← Subgroup.coe_map, Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).2 hk.ge, sup_bot_eq, ← N.range_subtype, ← MonoidHom.range_comp] at this
  obtain ⟨L, fL, hL⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 U.mem_nhds_one
  have : CharZero k₀ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k₀).injective
  have : IsAlgClosure k₀ (Qb p) := ⟨inferInstance, inferInstance⟩
  obtain ⟨L', ρ', a1, a2, a3⟩ := NodalFibres.nodalOpenImage_holds p W.Ω (G.D v) Y.odd (emb p W.Ω W.F sF).1 W.F _ i π' κ' sF ⟨(hj.comp continuous_subtype_val).subtype_mk _, ii, hπ.comp continuous_subtype_val, op, kr, hκ'⟩
    {p} (VertexEdgeMarkGroups G v) ℚ_[p] (Qb p) _ _ rfl ⟨ℚ_[p], _, _, IntermediateField.fg_of_noetherian ⊤, ⟨RingHom.id _⟩⟩ law (by
      rintro _ ⟨z, mv⟩ ⟨e, rfl⟩
      obtain ⟨a, b⟩ := bx e z _ mv
      obtain ⟨q, c⟩ := un z e a (AlgEquiv.ext fun w => (congrFun b w).symm)
      exact ⟨⟨j q * e, (mem_normalizer_map_iff hi hκ _ _).2 fun d => by rw [c]; rfl⟩, (map_mul π _ _).trans (by rw [proj_comp_incl_eq_one u, one_mul]; rfl), MulEquiv.ext fun d => Subtype.ext ((kk _ d).trans (by rw [c]; rfl))⟩)
    (fun e x hx => c4 e e.2 x _ (kk e x) hx) ⟨k₀ ⊔ L, inferInstance, NodalFibres.nodalFibres_cb_holds p {p} _ k₀ _ ↥(k₀ ⊔ L) _ _ (IntermediateField.inclusion le_sup_left).toRingHom (.refl _) _ _ (fun _ => rfl) (by
      rintro σ σ' d h ⟨e, ⟨a, -⟩, rfl⟩
      obtain ⟨b, c⟩ := bx e x _ a
      exact ⟨e, ⟨b, hL ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun w m => (congrFun c w).symm.trans (σ'.commutes ⟨w, (le_sup_right : L ≤ k₀ ⊔ L) m⟩))⟩, (funext h).trans c, kk e⟩) C⟩
  exact ⟨L', i, ρ', a1, fun _ => rfl, a2, a3⟩
end ProPGrothendieck.MarkedSurfaceGroups
