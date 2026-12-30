import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaCharacterStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Weights.Weights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.Frame
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.InertiaCharacter

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.C ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions (Fr)
open ProPGrothendieck.SenTheoryCharts (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem exists_open_map_to_frame_irreducible (g0 : IR.G0) (uf : IR.UniversalFrameExists) (fi : IR.IrreducibleLayersFiniteIndex) (Z : Ac Y) (χ : Z.E →* ℤ_[p]ˣ) (cχ : Continuous χ) (hχ : ∀ e (u : ℤ_[p]ˣ), NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (Z.κ e) u ↔ χ e = u)
    (gz : GeometricKernelIrreducibleLayers Z) (U : OpenSubgroup Z.E) : ∃ (X : Fr p) (φ : X.Q ≃* Y.Q) (hφ : _) (R : Subgroup Z.E) (pr : R →* (hdX X φ hφ).E)
    (G : Subgroup (hdX X φ hφ).E), IsOpen (R : Set Z.E) ∧ Function.Injective X.κ ∧ (∀ e ∈ R, ∃ q, ∃ u ∈ U, e = Z.j q * u) ∧ Continuous pr ∧ (∀ e, (pr e).2 = Z.pr e ∧ (hdX X φ hφ).κ (pr e) = Z.κ e ∧ X.χ (pr e).1 = χ e) ∧
      (∀ q, ∃ e : R, pr e = (hdX X φ hφ).j q ∧ e = Z.j q) ∧ (∀ x ∈ G, ∃ e, pr e = x ∧ Z.pr e = 1) ∧ IsClosed (G : Set (hdX X φ hφ).E) ∧ (hdX X φ hφ).j.range ≤ G ∧ G ≤ (hdX X φ hφ).χ.ker ∧ IrreducibleOnCofinalLayers p (ka G) := by
  obtain ⟨X, ⟨φ, hφ₁, hφ₂⟩, N, ki, H⟩ := uf p Y
  have hc := fun e => (hχ e _).2 rfl
  have χj : ∀ q, χ (Z.j q) = 1 := fun q => (hχ (Z.j q) 1).1 (by
    have := h2_j_mul q (1 : Z.E) (fun l l' _ _ => by simp)
    simpa [Ac.H2, (Z.inn 1 q).2] using this)
  have hφ : Continuous φ ∧ Continuous φ.symm := ⟨hφ₁, hφ₂⟩
  obtain ⟨cj, ij, cp⟩ := Z.con
  have i1 := fun e q => (Z.inn e q).1
  have ck : Continuous fun x : Z.E × Y.Q => Z.κ x.1 x.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, i1]; fun_prop)
  have c1 : ∀ e, Continuous (Z.κ e) := fun e => ck.comp (.prodMk_right e)
  obtain ⟨W, hW, eW⟩ := (cj.isClosedEmbedding ij).isInducing.isOpen_iff.1 N.isOpen
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hW.inter U.isOpen) ⟨by
    have : (1 : Y.Q) ∈ Z.j ⁻¹' W := eW ▸ N.one_mem
    simpa using this, U.one_mem⟩
  let R : Subgroup Z.E := Z.j.range ⊔ V.toSubgroup
  have oR : IsOpen (R : Set Z.E) := Subgroup.isOpen_mono le_sup_right V.isOpen
  have mR : ∀ e ∈ R, ∃ q, ∃ u ∈ V.toSubgroup, e = Z.j q * u := fun e m => by
    obtain ⟨_, ⟨q, rfl⟩, u, a, rfl⟩ := (Subgroup.mul_normal Z.j.range V.toSubgroup).le m
    exact ⟨q, u, a, rfl⟩
  have jR : ∀ q, Z.j q ∈ R := fun q => Subgroup.mem_sup_left ⟨q, rfl⟩
  choose s s1 s2 using fun e : R => show ∃ x, X.χ x = χ e ∧ ∀ q, φ (X.κ x q) = Z.κ e (φ q) by
    obtain ⟨q, u, m, o⟩ := mR e e.2
    obtain ⟨x, x1, x2⟩ := H _ _ (c1 _) (.inr ⟨q, (kappa_j_eq_conj Z q).symm⟩) (hc _)
    obtain ⟨y, y1, y2⟩ := H _ _ (c1 u) (.inl fun q => eW.le (hV (show _ ∈ V.toSubgroup by
      simpa [i1, mul_assoc] using V.toSubgroup.mul_mem m (V.isNormal'.conj_mem' _ (V.toSubgroup.inv_mem m) (Z.j q)))).1) (hc u)
    exact ⟨x * y, by simp [o, x1, y1], fun q => by rw [o, map_mul, map_mul]; exact (x2 _).trans (congrArg _ (y2 q))⟩
  have un : ∀ x y, (∀ q, φ (X.κ x q) = φ (X.κ y q)) → x = y := fun x y h => ki (MulEquiv.ext fun q => φ.injective (h q))
  let pr : R →* (hdX X φ hφ).E := (MonoidHom.mk' s fun a b => un _ _ fun q => by simp [s2]).prod (Z.pr.comp R.subtype)
  have cs : Continuous s := (Continuous.isClosedEmbedding (f := fun x q => φ (X.κ x q)) (continuous_pi fun q => hφ.1.comp (X.con.2.2.comp (.prodMk_left q)))
    fun x y h => un x y (congrFun h)).isInducing.continuous_iff.2 (continuous_pi fun q => (ck.comp (continuous_subtype_val.prodMk continuous_const)).congr fun e => (s2 e q).symm)
  have cr : Continuous pr := cs.prodMk (cp.comp continuous_subtype_val)
  have k : ∀ e, (hdX X φ hφ).κ (pr e) = Z.κ e := fun e => MulEquiv.ext fun q => (s2 e _).trans (congrArg _ (φ.apply_symm_apply q))
  have l : ∀ q, pr ⟨_, jR q⟩ = (hdX X φ hφ).j q := fun q => Prod.ext (un _ _ fun y => (s2 _ y).trans (by
    show Z.κ (Z.j q) _ = φ (X.κ (X.j (φ.symm q)) y)
    simp [kappa_j_eq_conj, (X.inn 1 _).2.1])) (Z.inn 1 q).2
  have : CompactSpace R := isCompact_iff_compactSpace.1 (R.isClosed_of_isOpen oR).isCompact
  refine ⟨X, φ, hφ, R, pr, ((Z.pr.comp R.subtype).ker ⊓ (χ.comp R.subtype).ker).map pr, oR, ki, fun e m => let ⟨q, u, a, b⟩ := mR e m; ⟨q, u, (hV a).2, b⟩, cr, fun e => ⟨rfl, k e, s1 e⟩, fun q => ⟨_, l q, rfl⟩,
    fun x ⟨e, a, b⟩ => ⟨e, b, a.1⟩, (((isClosed_eq (cp.comp continuous_subtype_val) continuous_const).inter (isClosed_eq (cχ.comp continuous_subtype_val) continuous_const)).isCompact.image cr).isClosed, by
      rintro _ ⟨q, rfl⟩
      exact ⟨_, ⟨(Z.inn 1 q).2, χj q⟩, l q⟩, by
      rintro _ ⟨e, m, rfl⟩
      exact (s1 e).trans m.2, ?_⟩
  have a : (MulAut.conj : Y.Q →* _).range ≤ ((Z.pr.ker ⊓ χ.ker) ⊓ R).map Z.κ := by
    rintro _ ⟨q, rfl⟩
    exact ⟨Z.j q, ⟨⟨(Z.inn 1 q).2, χj q⟩, jR q⟩, kappa_j_eq_conj Z q⟩
  have b := Subgroup.map_mono (f := Z.κ) (inf_le_left (a := Z.pr.ker ⊓ χ.ker) (b := R))
  have := fi p Y.Q Y.g Y.a Y.b ((Z.pr.ker ⊓ χ.ker).map Z.κ) Y.odd (fun U o _ => Y.pro ⟨U, o⟩) Y.sf (a.trans b) (by
    rintro _ ⟨e, m, rfl⟩
    exact ⟨c1 e, fun l l' u v => ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (hc e) l l' u v).trans (by rw [show χ e = 1 from m.2]; simp)⟩) _ b a (fun z => by
      rw [← Subgroup.relIndex_comap] at z
      have := Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) z
      have : R.FiniteIndex := have := Subgroup.quotient_finite_of_isOpen _ oR; Subgroup.finiteIndex_of_finite_quotient
      rw [Subgroup.inf_relIndex_left] at *
      exact Subgroup.FiniteIndex.index_ne_zero ‹_›) (by
      have := g0 p Y (Z.κ '' (Z.pr.ker : Set Z.E)) (by rintro _ ⟨e, -, rfl⟩; exact c1 e) (by rw [Set.image_image]; exact gz)
      convert this using 2
      ext c
      constructor
      · rintro ⟨e, m, rfl⟩
        exact ⟨⟨e, m.1, rfl⟩, (hχ e 1).2 m.2⟩
      · rintro ⟨⟨e, m, rfl⟩, n⟩
        exact ⟨e, ⟨m, (hχ e 1).1 n⟩, rfl⟩)
  convert this using 1
  ext c
  constructor
  · rintro ⟨_, ⟨e, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨e, ⟨m, e.2⟩, rfl⟩, congrArg _ (k e).symm⟩
  · rintro ⟨_, ⟨e, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨e, m.2⟩, m.1, rfl⟩, congrArg _ (k ⟨e, m.2⟩)⟩
theorem exists_mem_open_not_mem_closure_zpowers_conj (gg : IR.G0) (uf : IR.UniversalFrameExists) (fi : IR.IrreducibleLayersFiniteIndex) (nf : IR.NoCyclicClassFixedByOpen) (Z : Ac Y) (gz : GeometricKernelIrreducibleLayers Z) (x : Y.Q) (n : x ≠ 1) (U : OpenSubgroup Z.E) :
    ∃ e ∈ U, Z.pr e = 1 ∧ ∀ q, Z.κ e x ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure := by
  obtain ⟨χ, cχ, hχ⟩ := MarkedSurfaceGroups.hi_z Z
  obtain ⟨X, φ, hφ, R, pr, G, -, -, a, -, b, -, g0, g1, g2, g3, g4⟩ := exists_open_map_to_frame_irreducible gg uf fi Z χ cχ hχ gz U
  obtain ⟨_, m, -, k⟩ := nf p _ G g1 g2 g3 g4 x n ⊤
  obtain ⟨e, rfl, o⟩ := g0 _ m
  obtain ⟨q, u, w, z⟩ := a e e.2
  rw [(b e).2.1, z, map_mul, kappa_j_eq_conj] at k
  refine ⟨u, w, by simpa [z, (Z.inn 1 q).2] using o, fun y h => k (q * y) ?_⟩
  have := map_mem_cyc_map₄ (MulAut.conj q) (continuous_mulAut_conj₅ q) h
  rwa [MulAut.conj_apply q (_ * _), show q * (y * x * y⁻¹) * q⁻¹ = q * y * x * (q * y)⁻¹ by group] at this
theorem Nf_and_We_of_WW (gg : IR.G0) (uf : IR.UniversalFrameExists) (fi : IR.IrreducibleLayersFiniteIndex) (nf : IR.NoCyclicClassFixedByOpen) (ww : IR.WW) {Z : Ac Y} (W : HigherBaseExtension Z) (gz : GeometricKernelIrreducibleLayers Z) {x}
    (hx : Z.HoldsNearOne (W.De x) fun e => Z.pr e ∈ padicInertiaSubgroup p → Z.H2 e) : SurfaceActionLimitTower.HasNoFiniteCyclicOrbit Z.j ∧ Z.HasWeightsZeroOne₂ (W.De x) := by
  have A2 := exists_mem_open_not_mem_closure_zpowers_conj gg uf fi nf Z gz
  obtain ⟨χ, cχ, hχ⟩ := MarkedSurfaceGroups.hi_z Z
  obtain ⟨V, hV⟩ := hx
  have lo := (decompositionGroupConj_holds p Y Z W x).1.2.1
  obtain ⟨cπ, sπ, kπ⟩ := W.con
  have d : 1 ≤ W.d := by
    by_contra n
    have : IsEmpty (Fin W.d) := ⟨fun i => n (Nat.one_le_of_lt i.2)⟩
    have := W.tb.isEmpty_iff_isAlgebraic.1 this
    have s := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Qb p) (K := W.Ω)).2
    obtain ⟨t, ⟨-, t1, -⟩, -⟩ := Y.sf.2.2 (Multiplicative (ZMod p)) CurveSurfaceGroup.as_zmodp (fun _ => .ofAdd 1) 1 (by simp [rel])
    let i : Fin Y.g := ⟨0, by have := Y.sf.1; omega⟩
    obtain ⟨e, -, e1, e2⟩ := A2 (Y.a i) (fun o => one_ne_zero (ofAdd_eq_one.1 ((congrFun t1 i).symm.trans ((congrArg t o).trans (map_one t))))) ⊤
    obtain ⟨q, rfl⟩ := kπ.le (show W.π e = 1 from AlgEquiv.ext (s.forall.2 fun c => by rw [W.pr, e1]; rfl))
    exact e2 q (by rw [kappa_j_eq_conj]; exact self_mem_cyc₇ _)
  obtain ⟨r, hr, P⟩ := basePointGroupData_of_lineField pts_holds₂ decompositionGroupConj_holds (lineField_of_rationalPointProperties pts_holds₂) (m_lineChainsDenseConjugates pts_holds₂ spr_holds₂) p Y Z W d x
  replace hr : ∀ e, r (W.π e) = Z.pr e := DFunLike.congr_fun hr
  obtain ⟨X, φ, hφ, R, pr, G, oR, ki, mR, cr, b, lj, g0, g1, g2, g3, g4⟩ := exists_open_map_to_frame_irreducible gg uf fi Z χ cχ hχ gz V
  have : CompactSpace R := isCompact_iff_compactSpace.1 (R.isClosed_of_isOpen oR).isCompact
  have o := oR.isOpenMap_subtype_val
  have D : inertiaCharacterFrame r _ _ pr (W.π.comp R.subtype) (.snd _ _) := ⟨P, cr, cπ.comp continuous_subtype_val, continuous_snd, (isOpenMap_of_surjective_continuous sπ cπ).comp o, fun e => (b e).1.trans (hr e).symm,
    by
      rintro e ⟨c, m, u⟩ h
      change W.π c = W.π e at u
      change r (W.π e) ∈ _ at h
      obtain ⟨q, f, n, z⟩ := mR e e.2
      have v : W.π f = W.π e := by rw [z, map_mul, show W.π (Z.j q) = 1 from kπ.ge ⟨q, rfl⟩, one_mul]
      have : f ∈ W.De x := by simpa using mul_mem (lo (kπ.le (show f * c⁻¹ ∈ W.π.ker by simp [u, v]))) m
      have := h2_j_mul q f (hV f this n (by rwa [← hr, v]))
      rw [← z] at this
      exact (b e).2.2.trans (((hχ e _).1 this).trans (congrArg _ (hr e).symm)),
    fun _ => rfl, fun y u v => Prod.ext (ki (((MulAut.congr φ).map_eq_one_iff.1 u).trans (map_one _).symm)) v,
    fun q => (lj q).imp fun e k => ⟨k.1, kπ.ge ⟨q, k.2.symm⟩⟩, by
      rintro e ⟨y, u⟩
      have v : Z.pr e.1 = 1 := AlgEquiv.ext fun c => by simpa using u (algebraMap _ _ c) (algebraMap _ _ (Z.pr e.1 c)) (W.pr e.1 c).symm
      obtain ⟨q, z⟩ := W.unr y e.1 ((W.de y e.1).2 (by rw [v]; exact u)) v
      exact ⟨q, (b e).2.1.trans (z.trans ((hdX X φ hφ).inn 1 q).2.1.symm)⟩⟩
  refine ⟨fun x n U => ?_, we_of_cyclotomic_weights_le_one _ fun O f cf => Submodule.span_mono ?_ (cyclotomic_weights_le_one D ww G (fun y m => (g0 y m).imp fun e k => ⟨k.1, (hr e).trans k.2⟩) g1 g2 g3 g4 O f cf)⟩
  · obtain ⟨e, m, -, u⟩ := A2 x n U
    exact ⟨e, m, fun q ⟨y, k, l⟩ => u q (Z.con.2.1 (l.trans (Z.inn _ _).1.symm) ▸ k)⟩
  · rintro ψ ⟨u, v, m, w, z⟩
    obtain ⟨S, s1, s2, s3⟩ := mem_nhds_iff.1 (o.image_mem_nhds z)
    obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s2 s3
    refine ⟨u, v, m, w, U.toOpenSubgroup, fun e h l x y h3 => ?_⟩
    obtain ⟨e, t, rfl⟩ := s1 (k l)
    rw [← hr]
    exact t ⟨_, h, rfl⟩ x y (h3.trans (DFunLike.congr_fun (b e).2.1 _).symm)
theorem inertiaCharacterExtendsGlobally_of (g0 : ProPGrothendieck.IR.G0) (fi : ProPGrothendieck.IR.IrreducibleLayersFiniteIndex) (uf : ProPGrothendieck.IR.UniversalFrameExists) (nf : ProPGrothendieck.IR.NoCyclicClassFixedByOpen) (ww : ProPGrothendieck.IR.WW) (h1 : ProPGrothendieck.MarkedSurfaceGroups.H1) : ProPGrothendieck.IR.InertiaCharacterExtendsGlobally := by
  rintro p _ Y Z W gz ⟨x, hx⟩
  obtain ⟨n, w⟩ := Nf_and_We_of_WW g0 uf fi nf ww W gz hx
  exact MarkedSurfaceGroups.hi_gc W (higherDimensionalBase_kd_holds p Y Z W (fun y => weightsSpreadOverPoints_holds p Y Z W x y ⟨w, (h1 p Y Z _ (decompositionGroupConj_holds p Y Z W x).1 w).2 hx⟩) n)
end ProPGrothendieck.IR
