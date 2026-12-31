import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCoreStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups IsPadicPower₄)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open scoped Pointwise Matrix
theorem markedSystem_comp {p : ℕ} [Fact p.Prime] {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F'] (ψ : F ≃* F') (c1 : Continuous ψ) (c2 : Continuous ψ.symm)
    {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (h : CuspedSurfaceGroupWeights.MarkSys p α β x) : CuspedSurfaceGroupWeights.MarkSys p (ψ ∘ α) (ψ ∘ β) (ψ ∘ x) := by
  refine ⟨h.1, h.2.1, ?_, fun P _ _ hP a b ξ e => ?_⟩
  · have := congrArg ψ h.2.2.1
    simpa only [CuspedSurfaceGroupWeights.rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, map_one] using this
  · obtain ⟨t, ⟨t1, t2, t3, t4⟩, u⟩ := h.2.2.2 P hP a b ξ e
    refine ⟨t.comp ψ.symm.toMonoidHom, ⟨t1.comp_continuous c2, by simpa using t2, by simpa using t3, by simpa using t4⟩, fun s ⟨s1, s2, s3, s4⟩ => ?_⟩
    rw [← u (s.comp ψ.toMonoidHom) ⟨s1.comp_continuous c1, s2, s3, s4⟩]
    ext z; simp
theorem nodalFibres_tg_holds : GraphTransport := by
  intro p _ F F' _ _ _ _ _ _ φ k g G c1 c2 ⟨h1, h2, h3, h4, h5, h6⟩
  let ψ := fun v => φ.subgroupMap (G.D v)
  have d1 : ∀ v, Continuous (ψ v) := fun v => (c1.comp continuous_subtype_val).subtype_mk _
  have d2 : ∀ v, Continuous (ψ v).symm := fun v => (c2.comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨G.r, fun v => (G.D v).map φ.toMonoidHom, G.vx, φ ∘ G.y, fun b => ⟨_, G.hy b, rfl⟩, φ ∘ G.t, G.gv, G.nv, fun v => ψ v ∘ G.α v, fun v => ψ v ∘ G.β v, fun v => ψ v ∘ G.z v, G.ev⟩,
    Equiv.refl _, ⟨⟨fun v => ⟨?_, markedSystem_comp (ψ v) (d1 v) (d2 v) (h1.1 v).2.1, fun j => ?_⟩, fun e => ?_, fun j => j.elim0⟩, ⟨fun e => ⟨maxCyc_map_mulEquiv φ c1 c2 (h2.1 e).1, fun ⟨i, _⟩ => i.elim0⟩, fun e e' n a => h2.2 e e' n ?_⟩,
      fun b b1 b2 b3 v v' f f' => ?_, h4, fun P _ _ hP χ s l m => ?_, h6.1.imp fun u h v j => ?_, fun j => j.elim0⟩, rfl, rfl, fun _ => rfl⟩
  · exact (Homeomorph.isClosedMap ⟨φ.toEquiv, c1, c2⟩) _ (h1.1 v).1
  · obtain ⟨d, a, b⟩ := (h1.1 v).2.2 j
    have := cyc_map_eq_of_cyc_eq φ c1 b
    rw [map_mul, map_mul, map_inv] at this
    exact ⟨φ d, ⟨d, a, rfl⟩, this⟩
  · have := congrArg φ (h1.2.1 e)
    rwa [map_mul, map_mul, map_mul, map_inv, map_one] at this
  · have := conjCyc_map_mulEquiv φ.symm c2 (c := φ (G.c e)) (d := φ (G.c e')) a
    simpa using this
  · have := h3 (fun v f => b v (φ f)) (fun v => (b1 v).comp_continuous c1) (fun v f d hd => by rw [map_mul]; exact b2 v _ _ ⟨d, hd, rfl⟩) (fun i f => by rw [map_mul]; exact b3 i _) v v' (φ.symm f) (φ.symm f')
    simpa using this
  · obtain ⟨⟨t, q⟩, ⟨t1, t2, t3, t4⟩, u⟩ := h5 P hP (fun v => (χ v).comp (ψ v).toMonoidHom) s (fun v => (l v).comp_continuous (d1 v)) m
    refine ⟨(t.comp φ.symm.toMonoidHom, q), ⟨t1.comp_continuous c2, t2, fun v d => ?_, fun e => (congrArg t (φ.symm_apply_apply _)).trans (t4 e)⟩, fun ⟨t', q'⟩ ⟨s1, s2, s3, s4⟩ => ?_⟩
    · obtain ⟨d, rfl⟩ := (ψ v).surjective d
      exact (congrArg t (φ.symm_apply_apply _)).trans (t3 v d)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (u (t'.comp φ.toMonoidHom, q') ⟨s1.comp_continuous c1, s2, fun v d => s3 v (ψ v d), s4⟩)
      exact Prod.ext (MonoidHom.ext fun z => by simp) rfl
  · obtain ⟨d, a, b⟩ := h v j
    have := MarkedGraphOfGroups.padicPower_map φ.toMonoidHom c1 b
    rw [map_mul, map_mul, map_inv] at this
    exact ⟨φ d, ⟨d, a, rfl⟩, this⟩
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y)
theorem maxCyc_kappa (e : Z.E) {c : Y.Q} (h : MaxCyc c) : MaxCyc (Z.κ e c) := maxCyc_map_mulEquiv (Z.κ e) (continuous_kappa₂ e) (by simpa using continuous_kappa₂ (Z := Z) e⁻¹) h
theorem conjCyc_of_maxCyc_mem_cyc_conj {c d q : Y.Q} (h : MaxCyc d) (m : d ∈ Cyc (q * c * q⁻¹)) : ConjCyc c d := ⟨q, le_antisymm (cyc_le_cyc_of_mem₄ m) (h.2 _ (cyc_le_cyc_of_mem₄ m))⟩
theorem exists_finset_conj_cyclic_of_finite_orbit {c : Y.Q} (hc : MaxCyc c) (h : PreservesCyclicConjugacyNearOne Z ⊤ c) : ∃ S : Finset Y.Q, ∀ γ, ∃ z ∈ S, ConjCyc z (Z.κ γ c) := by
  classical
  obtain ⟨U, hU⟩ := h
  have : Finite (Z.E ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have := Fintype.ofFinite (Z.E ⧸ U.toSubgroup)
  refine ⟨Finset.univ.image fun w : Z.E ⧸ U.toSubgroup => Z.κ w.out c, fun γ => ?_⟩
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup γ
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (γ : Z.E ⧸ U.toSubgroup)), ?_⟩
  rw [hu, map_mul]
  obtain ⟨q, hq⟩ := hU u trivial u.2
  exact conjCyc_of_conjCyc_of_conjCyc (conjCyc_map_mulEquiv (Z.κ γ) (continuous_kappa₂ γ) (conjCyc_of_maxCyc_mem_cyc_conj (maxCyc_kappa Z _ hc) hq)) (conjCyc_refl _)
theorem isOpen_of_isClosed_of_finite_cosets {E I : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Finite I] (H : Subgroup E) (h : IsClosed (H : Set E)) (z : E → I) (hz : ∀ a b, z a = z b → a⁻¹ * b ∈ H) : IsOpen (H : Set E) := by
  have : Finite (E ⧸ H) := Finite.of_injective (fun w => z w.out) fun a b e => by
    rw [← a.out_eq, ← b.out_eq]; exact QuotientGroup.eq.2 (hz _ _ e)
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ h
theorem mem_nm_iff (D : Subgroup Y.Q) (e : Z.E) : e ∈ ImageNormalizer Z D ↔ ∀ d, d ∈ D ↔ Z.κ e d ∈ D := by
  have m : ∀ d, Z.j d ∈ D.map Z.j ↔ d ∈ D := fun d => Subgroup.mem_map_iff_mem Z.con.2.1
  rw [Subgroup.mem_normalizer_iff]
  refine ⟨fun h d => by rw [← m, h, ← (Z.inn e d).1, m], fun h x => ⟨?_, fun ⟨d, a, b⟩ => ⟨Z.κ e⁻¹ d, (h _).2 (by simpa using a), by rw [(Z.inn _ _).1, b]; group⟩⟩⟩
  rintro ⟨d, a, rfl⟩
  exact ⟨_, (h d).1 a, (Z.inn e d).1⟩
theorem continuous_kappa_apply₃ (q : Y.Q) : Continuous fun e => Z.κ e q := by
  rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff, show (Z.j ∘ fun e => Z.κ e q) = fun e => e * Z.j q * e⁻¹ from funext fun e => (Z.inn e q).1]
  fun_prop
theorem isOpen_normaliser_sup_range {I : Type} [Finite I] (D : Subgroup Y.Q) (hD : IsClosed (D : Set Y.Q)) (B : I → Subgroup Y.Q) (h : ∀ e, ∃ i f, ∀ d, d ∈ D ↔ f⁻¹ * Z.κ e d * f ∈ B i) :
    IsClosed (ImageNormalizer Z D : Set Z.E) ∧ IsOpen ((ImageNormalizer Z D ⊔ Z.j.range : Subgroup Z.E) : Set Z.E) := by
  have cl : IsClosed (ImageNormalizer Z D : Set Z.E) := by
    have : (ImageNormalizer Z D : Set Z.E) = ⋂ d ∈ D, (fun e => Z.κ e d) ⁻¹' D ∩ (fun e => Z.κ e⁻¹ d) ⁻¹' D := by
      ext e
      simp only [SetLike.mem_coe, mem_nm_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun h d a => ⟨(h d).1 a, (h _).2 (by simpa using a)⟩, fun h d => ⟨fun a => (h d a).1, fun a => by simpa using (h _ a).2⟩⟩
    rw [this]
    exact isClosed_biInter fun d _ => (hD.preimage (continuous_kappa_apply₃ Z d)).inter (hD.preimage ((continuous_kappa_apply₃ Z d).comp continuous_inv))
  have no : Z.j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, (Z.inn e q).1⟩⟩
  choose i f hf using h
  refine ⟨cl, isOpen_of_isClosed_of_finite_cosets _ ?_ i fun a b e => ?_⟩
  · rw [Subgroup.mul_normal]
    exact (cl.isCompact.mul (isCompact_range Z.con.1)).isClosed
  · have : a⁻¹ * Z.j (f a * (f b)⁻¹) * b ∈ ImageNormalizer Z D := (mem_nm_iff Z D _).2 fun d => by
      rw [hf b, hf a, e]; simp [kappa_j_eq_mulAut_conj, mul_assoc]
    rw [show a⁻¹ * b = a⁻¹ * Z.j (f a * (f b)⁻¹) * b * (b⁻¹ * (Z.j (f a * (f b)⁻¹))⁻¹ * b⁻¹⁻¹) by group]
    exact mul_mem (Subgroup.mem_sup_left this) (Subgroup.mem_sup_right (no.1 _ (inv_mem ⟨_, rfl⟩) _))
end
theorem actionOnGraph_holds : ActionOnGraph := by
  intro p _ Y Z k G hG sb
  obtain ⟨-, hP, hS⟩ := sg_tp_generators Y
  have cj : ∀ e i, ∃ l, ConjCyc (G.c l) (Z.κ e (G.c i)) := fun e i => (sb e i).imp fun l ⟨q, h⟩ => conjCyc_of_maxCyc_mem_cyc_conj (maxCyc_kappa Z e (hG.2.1.1 i).1) h
  have nat := fun e => NodalSurfaceGroup.nodal_tree_functoriality p Y.odd _ _ _ _ _ _ _ _ k k G G (Z.κ e) hP hS hS hG hG (continuous_kappa₂ e) (cj e) fun i => (cj e⁻¹ i).imp fun l h => by
    have := conjCyc_map_mulEquiv (Z.κ e) (continuous_kappa₂ e) h
    exact conjCyc_of_conjCyc_of_conjCyc (by simpa using this) (conjCyc_refl _)
  have rig := (NodalSurfaceGroup.nodal_rigidity_theorem p Y.odd _ _ _ _ k G hP hS hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.2.1).1
  have mp : ∀ e c d, d ∈ Cyc c ↔ Z.κ e d ∈ Cyc (Z.κ e c) := fun e c d => ⟨map_mem_cyc_map₄ _ (continuous_kappa₂ e), fun a => by simpa using map_mem_cyc_map₄ _ (continuous_kappa₂ (Z := Z) e⁻¹) a⟩
  refine ⟨fun e h => ?_, fun i z hz => ?_, fun v => ?_⟩
  · obtain ⟨u, I, h1⟩ := nat e
    obtain ⟨l, l', a1, a2, a3⟩ := OpenSubgroupsFreeSurfaceProP.H2.h2_dual_pair p hS
    have h3 := (NodalSurfaceGroup.nodal_link_theorem p Y.odd _ _ _ _ k G _ u I hP hS hG (continuous_kappa₂ e) h1 l l' a1 a2).symm.trans (h l l' a1 a2)
    rw [a3, mul_one, mul_one] at h3
    exact ⟨I, h3 ▸ h1⟩
  · have no : Z.j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, (Z.inn e q).1⟩⟩
    refine ⟨⟨_, (isOpen_normaliser_sup_range Z (Cyc z) (isClosed_cyc z) (fun l => Cyc (G.c l)) fun e => ?_).2⟩, fun e _ m => ?_⟩
    · obtain ⟨l, h⟩ := cj e i
      obtain ⟨f, hf⟩ := conjCyc_of_conjCyc_of_conjCyc (conjCyc_of_conjCyc_of_conjCyc h (conjCyc_refl _)) (conjCyc_map_mulEquiv (Z.κ e) (continuous_kappa₂ e) hz)
      refine ⟨l, f, fun d => ?_⟩
      rw [mp e, hf, mp (Z.j f⁻¹), kappa_j_eq_mulAut_conj]; simp [mul_assoc]
    · have : e ∈ ((Z.j.range ⊔ ImageNormalizer Z (Cyc z) : Subgroup Z.E) : Set Z.E) := by rw [sup_comm]; exact m
      rw [Subgroup.normal_mul] at this
      obtain ⟨_, ⟨q, rfl⟩, n, a, rfl⟩ := this
      have := (mp (Z.j q) _ _).1 (((mem_nm_iff Z _ n).1 a z).1 (self_mem_cyc₇ z))
      exact ⟨q, by simpa [kappa_j_eq_mulAut_conj] using this⟩
  · obtain ⟨a, b⟩ := isOpen_normaliser_sup_range Z (G.D v) (hG.1.1 v).1 G.D fun e => by
      obtain ⟨u, I, f, h, -⟩ := nat e
      exact ⟨_, _, h v⟩
    refine ⟨a, le_antisymm (fun q m => ?_) fun q m => Subgroup.le_normalizer ⟨q, m, rfl⟩, b, fun e m x y hy ⟨H, h1, h2⟩ => ?_⟩
    · exact (rig v v q fun d hd => ((mem_nm_iff Z _ _).1 m _).2 (by simpa [kappa_j_eq_mulAut_conj, mul_assoc] using hd)).2
    · rcases h1 with rfl | ⟨c, rfl, d, hd, rfl⟩
      · exact ⟨_, .inl rfl, Subtype.ext (by rw [hy, show x = 1 from h2]; simp)⟩
      · obtain ⟨u, I, f, n1, n2⟩ := nat e
        replace m := (mem_nm_iff Z _ e).1 m
        obtain ⟨r1, r2⟩ := rig _ _ (f (G.vx c)) fun d hd => by simpa using (n1 _ (Z.κ e⁻¹ d)).1 ((m _).2 (by simpa using hd))
        obtain ⟨s, s1, s2⟩ := n2 c
        rw [← r1] at r2 s1
        refine ⟨_, .inr ⟨I.τ c, (I.hvx c).trans r1.symm, Z.κ e d * (f (G.vx c) * s), mul_mem ((m d).1 hd) (mul_mem r2 s1), rfl⟩, ?_⟩
        have := MarkedGraphOfGroups.cyc_eq_of_padicPower_unit (MarkedGraphOfGroups.padicPower_conj (Z.κ e d * (f (G.vx c) * s)) s2)
        change y.1 ∈ Cyc _
        rw [← this, hy]
        simpa [mul_assoc] using (mp e _ _).1 h2
end ProPGrothendieck.NodalFibres
