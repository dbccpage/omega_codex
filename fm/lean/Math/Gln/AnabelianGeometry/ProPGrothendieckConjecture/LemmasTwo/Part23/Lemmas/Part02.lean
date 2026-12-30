import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Levels.InnerOnDeeperLevel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Steps.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.TowerLevels₃ ProPGrothendieck.IR ProPGrothendieck.SO.M
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem finite_orbit_apply {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {α : E →* MulAut Q} (kc : ∀ e, Continuous (α e)) {x : Q}
    (h : SO.FiniteOrbits₃.HasFiniteCyclicOrbit α x) (e : E) : SO.FiniteOrbits₃.HasFiniteCyclicOrbit α (α e x) := by
  have c : Tendsto (fun d => e⁻¹ * d * e) (𝓝 1) (𝓝 1) := by
    have : Continuous fun d : E => e⁻¹ * d * e := by fun_prop
    simpa using this.tendsto 1
  refine (c.eventually h).mono fun d ⟨q, w⟩ => ⟨α e q, ?_⟩
  have := mk_mp (α e).toMonoidHom (kc e) (y := α e q * α e x * (α e q)⁻¹) (x := q * x * q⁻¹) (by simpa using self_mem_cyc₆ _) w
  simpa [mul_assoc] using this
theorem eventually_class_preserved_of_finite_classes {Q R : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [CompactSpace R] {κ : R →* MulAut Q}
    (cκ : Continuous fun z : R × Q => κ z.1 z.2) (y : Q) (T : Finset Q) (hT : ∀ k ∈ κ.range, ∃ t ∈ T, ConjCyc t (k y)) : ∀ᶠ e in 𝓝 (1 : R), ∃ q, κ e y ∈ Cyc (q * y * q⁻¹) := by
  have kc : ∀ e, Continuous (κ e) := fun e => cκ.comp (Continuous.prodMk_right e)
  obtain ⟨H, c, h⟩ := mk_H cκ y (O := ⊤) isClosed_univ fun _ _ _ => trivial
  choose f f1 q f2 using fun e => hT _ ⟨e, rfl⟩
  have : Finite (R ⧸ H) := .of_injective (fun s => (⟨_, f1 s.out⟩ : T)) fun s s' w => by
    rw [← s.out_eq', ← s'.out_eq']
    have := mem_cyc_conj_iff₅.1 ((f2 s'.out).le (self_mem_cyc₆ _))
    rw [← show f s.out = f s'.out from congrArg Subtype.val w] at this
    exact QuotientGroup.eq.2 ((h _).2 ⟨κ s.out⁻¹ (q s'.out * (q s.out)⁻¹), trivial, by
      simpa [mul_assoc] using mk_mp (κ s.out⁻¹).toMonoidHom (kc _) (y := y) (by simpa using self_mem_cyc₆ y) ((f2 s.out).ge ((mem_cyc_conj_iff₅ (z := q s.out * ((q s'.out)⁻¹ * κ s'.out y * q s'.out) * (q s.out)⁻¹)).2 (by simpa [mul_assoc] using this)))⟩)
  have := H.finiteIndex_of_finite_quotient
  exact mem_of_superset ((H.isOpen_of_isClosed_of_finiteIndex c).mem_nhds H.one_mem) fun e m => let ⟨s, _, v⟩ := (h e).1 m; ⟨s, mem_cyc_conj_iff₅.2 v⟩
theorem finite_orbits_orthogonal_family {p : ℕ} [Fact p.Prime] {M : MarkedSurfaceGroups.MarkedGroupWithDouble p} {E : Type} [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] {κ : E →* MulAut M.Q} (s1 : SO.FiniteOrbits₃.S1) (hx : MarkExponentIsMultiplier) (cκ : Continuous fun z : E × M.Q => κ z.1 z.2)
    (kj : MulAut.conj.range ≤ κ.range) (l : MarkedLevel M) (ko : IsStableUnderAction κ l.O) {α : E →* MulAut l.Y.Q} (ha : ∀ e, Continuous (α e) ∧ ∀ c, l.In (κ e) c ↔ c = α e) {χ : E → ℤ_[p]ˣ}
    (by' : ∀ᶠ e in 𝓝 1, ∃ τ, M.RaisesMarksToPower (κ e) (χ e) τ) (nt : ¬ ∀ᶠ e in 𝓝 1, χ e = 1) {x : l.Y.Q} (x1 : x ≠ 1) (fx : SO.FiniteOrbits₃.HasFiniteCyclicOrbit α x) : IsInvariantOrthogonalFamily (κ.range : Set (MulAut M.Q)) l {x | x ≠ 1 ∧ SO.FiniteOrbits₃.HasFiniteCyclicOrbit α x} := by
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have ac : ∀ e (s : l.O.toSubgroup), l.q ⟨_, ko e _ s.2⟩ = α e (l.q s) := fun e s => ((ha e).2 _).2 rfl s _ rfl
  have cα : Continuous fun z : E × l.Y.Q => α z.1 z.2 := ((continuous_id.prodMap l.con).isClosedMap.isQuotientMap (continuous_id.prodMap l.con) (Function.surjective_id.prodMap l.sur)).continuous_iff.2
    ((l.con.comp ((cκ.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _)).congr fun z => ac z.1 z.2)
  have inn : MulAut.conj.range ≤ α.range := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨q, rfl⟩ := l.sur q
    obtain ⟨e, he⟩ := kj ⟨q.1, rfl⟩
    exact ⟨e, MulEquiv.ext (l.sur.forall.2 fun s => by
      rw [← ac, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]; exact congrArg _ (Subtype.ext (DFunLike.congr_fun he s.1)))⟩
  rcases s1 p l.Y E α cα inn with h | h
  · refine (nt ((h.and by').mono fun e ⟨a, τ, b⟩ => ?_)).elim
    have h2 := hx p M l (κ e) (χ e) τ (α e) b (fun y => ⟨fun m => by simpa using ko e⁻¹ _ m, ko e y⟩) (((ha e).2 _).2 rfl)
    obtain ⟨u, hu⟩ := SO.H.exists_actsOnSecondHomologyBy (ha e).1
    exact Units.ext ((SO.N.multiplier_unique₂ (⟨(ha e).1, h2⟩ : SO.HasMultiplier₂ (α e) (χ e)) hu).symm.trans (SO.N.multiplier_unique₂ a hu))
  · refine ⟨⟨x, x1, fx⟩, fun a => a.1 rfl, fun a ha' b hb => h a b ha'.2 hb.2, ?_⟩
    rintro _ ⟨e, rfl⟩ u v w ⟨a, b⟩
    have ev : l.q v = α e (l.q u) := ((ha e).2 _).2 rfl u v w
    exact ⟨fun z => a (by rw [ev] at z; simpa using z), ev ▸ finite_orbit_apply (fun e => (ha e).1) b e⟩
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
