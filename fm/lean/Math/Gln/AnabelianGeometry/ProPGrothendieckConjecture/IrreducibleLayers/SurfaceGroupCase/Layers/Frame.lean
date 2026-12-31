import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.Weights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.WeightsInAnyDimension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.SurfaceGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceGroupOuterActions.C ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions (Fr)
open ProPGrothendieck.SenTheoryCharts (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
abbrev hdX (X : Fr p) (φ : X.Q ≃* Y.Q) (hφ : Continuous φ ∧ Continuous φ.symm) : Fr p where
  Q := Y.Q
  E := X.E × padicAbsGaloisGroup p
  g := X.g
  a := φ ∘ X.a
  b := φ ∘ X.b
  j := (X.j.comp φ.symm.toMonoidHom).prod 1
  κ := ((MulAut.congr φ).toMonoidHom.comp X.κ).comp (.fst _ _)
  G := X.G.comap (.fst _ _)
  χ := X.χ.comp (.fst _ _)
  odd := X.odd
  pro := fun U o _ => Y.pro ⟨U, o⟩
  sf := sf_comp_mulEquiv φ hφ.1 hφ.2 X.sf
  con := ⟨(X.con.1.comp hφ.2).prodMk continuous_const, X.con.2.1.comp continuous_fst,
    hφ.1.comp (X.con.2.2.comp (continuous_fst.fst.prodMk (hφ.2.comp continuous_snd)))⟩
  inn := fun e q => ⟨Prod.ext ((congrArg X.j (φ.symm_apply_apply _)).trans (X.inn e.1 _).1) (by simp), MulEquiv.ext fun y => by
    show φ (X.κ (X.j (φ.symm q)) (φ.symm y)) = _
    simp [(X.inn 1 _).2.1], (X.inn 1 _).2.2⟩
  geo := ⟨X.geo.1.comap _, X.geo.2.1.preimage continuous_fst, fun _ m => X.geo.2.2.1 m, by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 Prod.fst_surjective, ← MonoidHom.range_eq_map]
    exact X.geo.2.2.2⟩
  h2 := fun e l m u v => by simpa [om] using X.h2 e.1 (l.comp φ.toMonoidHom) (m.comp φ.toMonoidHom) (u.comp hφ.1) (v.comp hφ.1)
  sm := fun e l u q => by simpa using X.sm e.1 (l.comp φ.toMonoidHom) (u.comp hφ.1) (φ.symm q)
  op := X.op.imp fun N h u v x y => by
    obtain ⟨e, m, k⟩ := h (φ.symm ∘ u) (φ.symm ∘ v)
      (fun l m a b => by simpa [om] using x (l.comp φ.symm.toMonoidHom) (m.comp φ.symm.toMonoidHom) (a.comp hφ.2) (b.comp hφ.2))
      fun l a i => by simpa using y (l.comp φ.symm.toMonoidHom) (a.comp hφ.2) i
    exact ⟨(e, 1), m, fun l a i => by simpa using k (l.comp φ.toMonoidHom) (a.comp hφ.1) i⟩
theorem exists_open_map_to_frame (uf : IR.UniversalFrameExists) (fi : IR.IrreducibleLayersFiniteIndex) (Z : Ac Y) (hc : ∀ e, Z.H2 e) (gz : GeometricKernelIrreducibleLayers Z) (U : OpenSubgroup Z.E) : ∃ (X : Fr p) (φ : X.Q ≃* Y.Q) (hφ : _) (R : Subgroup Z.E) (pr : R →* (hdX X φ hφ).E)
    (G : Subgroup (hdX X φ hφ).E), IsOpen (R : Set Z.E) ∧ Function.Injective X.κ ∧ (∀ e ∈ R, ∃ q, ∃ u ∈ U, e = Z.j q * u) ∧ Continuous pr ∧ (∀ e, (pr e).2 = Z.pr e ∧ (hdX X φ hφ).κ (pr e) = Z.κ e ∧ X.χ (pr e).1 = padicCyclotomicChar (Z.pr e)) ∧
      (∀ q, ∃ e : R, pr e = (hdX X φ hφ).j q ∧ e = Z.j q) ∧ (∀ x ∈ G, ∃ e, pr e = x ∧ Z.pr e = 1) ∧ IsClosed (G : Set (hdX X φ hφ).E) ∧ (hdX X φ hφ).j.range ≤ G ∧ G ≤ (hdX X φ hφ).χ.ker ∧ IrreducibleOnCofinalLayers p (ka G) := by
  obtain ⟨X, ⟨φ, hφ₁, hφ₂⟩, N, ki, H⟩ := uf p Y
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
  choose s s1 s2 using fun e : R => show ∃ x, X.χ x = padicCyclotomicChar (Z.pr e) ∧ ∀ q, φ (X.κ x q) = Z.κ e (φ q) by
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
  refine ⟨X, φ, hφ, R, pr, (Z.pr.comp R.subtype).ker.map pr, oR, ki, fun e m => let ⟨q, u, a, b⟩ := mR e m; ⟨q, u, (hV a).2, b⟩, cr, fun e => ⟨rfl, k e, s1 e⟩, fun q => ⟨_, l q, rfl⟩,
    fun x ⟨e, a, b⟩ => ⟨e, b, a⟩, ((isClosed_eq (cp.comp continuous_subtype_val) continuous_const).isCompact.image cr).isClosed, by
      rintro _ ⟨q, rfl⟩
      exact ⟨_, (Z.inn 1 q).2, l q⟩, by
      rintro _ ⟨e, m, rfl⟩
      exact (s1 e).trans ((congrArg padicCyclotomicChar m).trans (map_one _)), ?_⟩
  have a : (MulAut.conj : Y.Q →* _).range ≤ (Z.pr.ker ⊓ R).map Z.κ := by
    rintro _ ⟨q, rfl⟩
    exact ⟨Z.j q, ⟨(Z.inn 1 q).2, jR q⟩, kappa_j_eq_conj Z q⟩
  have b := Subgroup.map_mono (f := Z.κ) (inf_le_left (a := Z.pr.ker) (b := R))
  have := fi p Y.Q Y.g Y.a Y.b (Z.pr.ker.map Z.κ) Y.odd (fun U o _ => Y.pro ⟨U, o⟩) Y.sf (a.trans b) (by
    rintro _ ⟨e, m, rfl⟩
    exact ⟨c1 e, fun l l' u v => ((h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 (hc e) l l' u v).trans (by rw [show Z.pr e = 1 from m]; simp)⟩) _ b a (fun z => by
      rw [← Subgroup.relIndex_comap] at z
      have := Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _) z
      have : R.FiniteIndex := have := Subgroup.quotient_finite_of_isOpen _ oR; Subgroup.finiteIndex_of_finite_quotient
      rw [Subgroup.inf_relIndex_left] at *
      exact Subgroup.FiniteIndex.index_ne_zero ‹_›) (by rw [Subgroup.coe_map, Set.image_image]; exact gz)
  convert this using 1
  ext c
  constructor
  · rintro ⟨_, ⟨e, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨e, ⟨m, e.2⟩, rfl⟩, congrArg _ (k e).symm⟩
  · rintro ⟨_, ⟨e, m, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨e, m.2⟩, m.1, rfl⟩, congrArg _ (k ⟨e, m.2⟩)⟩
theorem exists_not_mem_closure_zpowers_conj (uf : IR.UniversalFrameExists) (fi : IR.IrreducibleLayersFiniteIndex) (nf : IR.NoCyclicClassFixedByOpen) (Z : Ac Y) (hc : ∀ e, Z.H2 e) (gz : GeometricKernelIrreducibleLayers Z) (x : Y.Q) (n : x ≠ 1) (U : OpenSubgroup Z.E) :
    ∃ e ∈ U, Z.pr e = 1 ∧ ∀ q, Z.κ e x ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure := by
  obtain ⟨X, φ, hφ, R, pr, G, -, -, a, -, b, -, g0, g1, g2, g3, g4⟩ := exists_open_map_to_frame uf fi Z hc gz U
  obtain ⟨_, m, -, k⟩ := nf p _ G g1 g2 g3 g4 x n ⊤
  obtain ⟨e, rfl, o⟩ := g0 _ m
  obtain ⟨q, u, w, z⟩ := a e e.2
  rw [(b e).2.1, z, map_mul, kappa_j_eq_conj] at k
  refine ⟨u, w, by simpa [z, (Z.inn 1 q).2] using o, fun y h => k (q * y) ?_⟩
  have := map_mem_cyc_map₄ (MulAut.conj q) (continuous_mulAut_conj₅ q) h
  rwa [MulAut.conj_apply q (_ * _), show q * (y * x * y⁻¹) * q⁻¹ = q * y * x * (q * y)⁻¹ by group] at this
theorem noFixedClassAndWeightAtPoint_of (uf : ProPGrothendieck.IR.UniversalFrameExists) (fi : ProPGrothendieck.IR.IrreducibleLayersFiniteIndex) (nf : ProPGrothendieck.IR.NoCyclicClassFixedByOpen) (ww : ProPGrothendieck.IR.WW) : ProPGrothendieck.IR.NoFixedClassAndWeightAtPoint := by
  intro p _ Y Z W hc gz
  have A2 := exists_not_mem_closure_zpowers_conj uf fi nf Z hc gz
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
  obtain ⟨x⟩ := nonempty_px_of_isAlgClosed (Qb p) W.t
  obtain ⟨r, hr, P⟩ := basePointGroupData_of_lineField pts_holds₂ decompositionGroupConj_holds (lineField_of_rationalPointProperties pts_holds₂) (m_lineChainsDenseConjugates pts_holds₂ spr_holds₂) p Y Z W d x
  replace hr : ∀ e, r (W.π e) = Z.pr e := DFunLike.congr_fun hr
  obtain ⟨X, φ, hφ, R, pr, G, oR, ki, -, cr, b, lj, g0, g1, g2, g3, g4⟩ := exists_open_map_to_frame uf fi Z hc gz ⊤
  have : CompactSpace R := isCompact_iff_compactSpace.1 (R.isClosed_of_isOpen oR).isCompact
  have o := oR.isOpenMap_subtype_val
  have D : IsMapToFrame r _ _ pr (W.π.comp R.subtype) (.snd _ _) := ⟨P, cr, cπ.comp continuous_subtype_val, continuous_snd, (isOpenMap_of_surjective_continuous sπ cπ).comp o, fun e => (b e).1.trans (hr e).symm,
    fun e => (b e).2.2.trans (congrArg _ (hr e).symm), fun _ => rfl, fun y u v => Prod.ext (ki (((MulAut.congr φ).map_eq_one_iff.1 u).trans (map_one _).symm)) v,
    fun q => (lj q).imp fun e k => ⟨k.1, kπ.ge ⟨q, k.2.symm⟩⟩, by
      rintro e ⟨y, u⟩
      have v : Z.pr e.1 = 1 := AlgEquiv.ext fun c => by simpa using u (algebraMap _ _ c) (algebraMap _ _ (Z.pr e.1 c)) (W.pr e.1 c).symm
      obtain ⟨q, z⟩ := W.unr y e.1 ((W.de y e.1).2 (by rw [v]; exact u)) v
      exact ⟨q, (b e).2.1.trans (z.trans ((hdX X φ hφ).inn 1 q).2.1.symm)⟩⟩
  refine ⟨fun x n U => ?_, x, we_of_cyclotomic_weights_le_one _ fun O f cf => Submodule.span_mono ?_ (layer_cyclotomic_weights_le_one D ww G (fun y m => (g0 y m).imp fun e k => ⟨k.1, (hr e).trans k.2⟩) g1 g2 g3 g4 O f cf)⟩
  · obtain ⟨e, m, -, u⟩ := A2 x n U
    exact ⟨e, m, fun q ⟨y, k, l⟩ => u q (Z.con.2.1 (l.trans (Z.inn _ _).1.symm) ▸ k)⟩
  · rintro ψ ⟨u, v, m, w, z⟩
    obtain ⟨S, s1, s2, s3⟩ := mem_nhds_iff.1 (o.image_mem_nhds z)
    obtain ⟨U, k⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s2 s3
    refine ⟨u, v, m, w, U.toOpenSubgroup, fun e h l x y h3 => ?_⟩
    obtain ⟨e, t, rfl⟩ := s1 (k l)
    rw [← hr]
    exact t ⟨_, h, rfl⟩ x y (h3.trans (DFunLike.congr_fun (b e).2.1 _).symm)
end ProPGrothendieck.IR
