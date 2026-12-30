import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.Fibres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.MarkedGroups.ReferenceCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCoverNumberField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty

noncomputable section
namespace ProPGrothendieck.SO.M
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble Multiplicative
variable {p : ℕ} [Fact p.Prime] {Q R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
theorem map_mem_cyc_map₃ (f : Q →* R) (c : Continuous f) {x z : Q} (m : z ∈ Cyc x) : f z ∈ Cyc (f x) :=
  Subgroup.topologicalClosure_minimal _ (t := (Cyc (f x)).comap f) (Subgroup.zpowers_le.2 (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers (f x)))) ((Subgroup.isClosed_topologicalClosure _).preimage c) m
variable [CompactSpace Q] [T2Space R]
theorem image_cyc₂ (f : Q →* R) (c : Continuous f) (x : Q) : f '' Cyc x = Cyc (f x) := Set.Subset.antisymm (by rintro _ ⟨z, m, rfl⟩; exact map_mem_cyc_map₃ f c m)
  (Subgroup.topologicalClosure_minimal _ (t := (Cyc x).map f) (Subgroup.zpowers_le.2 ⟨x, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x), rfl⟩)
    ((Subgroup.isClosed_topologicalClosure _).isCompact.image c).isClosed)
theorem range_conj_padicLine_eq_cyc (c : Multiplicative ℤ_[p] →ₜ* R) (q : R) : (Set.range fun t => q * c t * q⁻¹) = Cyc (q * c (ofAdd 1) * q⁻¹) := by
  have e : (Cyc (ofAdd (1 : ℤ_[p])) : Set (Multiplicative ℤ_[p])) = Set.univ := Set.eq_univ_of_forall fun t =>
    PadicInt.denseRange_natCast.induction_on (p := fun s => ofAdd s ∈ Cyc (ofAdd (1 : ℤ_[p]))) (toAdd t) ((Subgroup.isClosed_topologicalClosure _).preimage continuous_ofAdd) fun n => by
      rw [← nsmul_one, ofAdd_nsmul]
      exact pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) n
  have := image_cyc₂ ((MulAut.conj q).toMonoidHom.comp c.toMonoidHom) ((continuous_const.mul c.continuous_toFun).mul continuous_const) (ofAdd 1)
  rw [e, Set.image_univ] at this
  exact this
variable [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_levels_of_curve (hp : p ≠ 2) {𝓘 : Set (Set Q)} (r : IR.IsHyperbolicCurveGroup p {p} 𝓘) : ∃ N : OpenNormalSubgroup Q, ∀ O ≤ N, ∃ l : TowerLevels₃.ProPLevel p (⋃₀ 𝓘), l.O = O := by
  obtain ⟨Ω, _, _, _, M, D, h, mc⟩ := r
  obtain ⟨-, k, _, _, _, T, h0, ty, rfl⟩ := TowerLevels₃.exists_tower_placeStabilizers_eq (k := PadicAlgCl p) (κ := PadicAlgCl p) (R := fun _ _ => False) TowerLevels₃.curveTower_F0 hp (P := {p}) rfl ⟨.id _⟩
    ⟨Ω, _, _, inferInstance, M, D, Algebra.ofId _ _, h, mc, fun _ _ _ _ o => o.elim⟩
  exact (TowerLevels₃.lv_of_f0 TowerLevels₃.curveTower_F0 p k Q hp h0 _ T ty).1
variable [CompactSpace R] [TotallyDisconnectedSpace R]
theorem curve_realization_of_same_type {g n : ℕ} {a b : Fin g → Q} {x : Fin (n + 1) → Q} {a' b' : Fin g → R} {y : Fin (n + 1) → R} (s : MarkSys p a b x) (s' : MarkSys p a' b' y) (u : ProP p Q) (u' : ProP p R)
    (r : IR.IsHyperbolicCurveGroup p {p} (MarkedSurfaceGroups.In x)) : IR.IsHyperbolicCurveGroup p {p} (MarkedSurfaceGroups.In y) := by
  obtain ⟨f, c, f1, f2, f3⟩ := dbl_markLim p a b x s R u' a' b' y s'.2.2.1
  obtain ⟨i, d, i1, i2, i3⟩ := dbl_markLim p a' b' y s' Q u a b x s.2.2.1
  have l : Function.LeftInverse i f := DFunLike.congr_fun (dbl_markUniq p a b x s Q u (i.comp f) (.id Q) (d.comp c) continuous_id (by simp [f1, i1]) (by simp [f2, i2]) (by simp [f3, i3]))
  have l' : Function.RightInverse i f := DFunLike.congr_fun (dbl_markUniq p a' b' y s' R u' (f.comp i) (.id R) (c.comp d) continuous_id (by simp [f1, i1]) (by simp [f2, i2]) (by simp [f3, i3]))
  have e : MarkedSurfaceGroups.In y = (f '' ·) '' MarkedSurfaceGroups.In x := by
    apply Set.Subset.antisymm
    · rintro _ (rfl | ⟨k, q, rfl⟩)
      · exact ⟨{1}, .inl rfl, by simp⟩
      · exact ⟨_, .inr ⟨k, i q, rfl⟩, (image_cyc₂ f c _).trans (by rw [map_mul, map_mul, map_inv, l', f3])⟩
    · rintro _ ⟨_, rfl | ⟨k, q, rfl⟩, rfl⟩
      · exact .inl (by simp)
      · exact .inr ⟨k, f q, (image_cyc₂ f c _).trans (by rw [map_mul, map_mul, map_inv, f3])⟩
  obtain ⟨Ω, _, _, _, M, D, h, m1, m2, m3, m4, m5, m6⟩ := r
  refine ⟨Ω, _, _, ‹_›, M, D, f.comp h, m1, c.comp m2, l'.surjective.comp m3, (MonoidHom.ker_comp_of_injective _ _ l.injective).trans m4, m5, ?_⟩
  rw [e, m6]
  ext H
  constructor
  · rintro ⟨_, ⟨V, v, rfl⟩, rfl⟩
    exact ⟨V, v, Set.image_image _ _ _⟩
  · rintro ⟨V, v, rfl⟩
    exact ⟨_, ⟨V, v, rfl⟩, Set.image_image _ _ _⟩
theorem curve_realization_genus_zero (hp : p ≠ 2) {n : ℕ} {a b : Fin 0 → R} {y : Fin (n + 1) → R} (s : MarkSys p a b y) (u : ProP p R) : IR.IsHyperbolicCurveGroup p {p} (MarkedSurfaceGroups.In y) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by have := s.2.1; omega⟩
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instIsAlgClosure ℚ
  obtain ⟨P, E, _, _, _, _, _, _, X, Ω, _, _, _, M, C, -, h, -, mc, -⟩ := AbsoluteGenusZero.puncturedLineExample_holds p n ℚ (AlgebraicClosure ℚ) hp
  refine curve_realization_of_same_type (a := X.S.a) (b := X.S.b) (x := fun c => X.S.c c (ofAdd 1)) ⟨by omega, by omega, X.S.one, X.S.univ⟩ s (fun N o _ => X.S.pro ⟨N, o⟩) u ?_
  have := IR.Rf_of_Mc_reference_curve hp (P := {p}) rfl (sp_of_numberField p ℚ) mc
  simpa only [AbsoluteGenusZero.CuspidalInertiaGroups, MarkedSurfaceGroups.In, range_conj_padicLine_eq_cyc] using this
end ProPGrothendieck.SO.M
