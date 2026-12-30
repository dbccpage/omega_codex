import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.HomTheorem.InducedMaps
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
theorem cocycleForm_comp {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t B} {Q R : Type} (π : X.Au → Q) (q : Q → R) (l : R → ℂ_[p]) : CocycleForm X t B (q ∘ π) 1 l = CocycleForm X t B π 1 (l ∘ q) := rfl
theorem th_core (co : RestrictionCompositionFormRules) (dd : DD) (fz : FZ) (rp : ExistsUnramifiedContinuousMap) (em : RetractOfSurfaceGroup) (lf : LF) (tp : CompleteTargetCase) (gu : LevelCompatibility) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {X X' : ClosedCurveField p} {M : IntermediateField (Qb p) X'.Ω} {C}
    {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {k : ProPGrothendieck.Ge M →* Q} (G : IsProPCurveGroup p C k) {t B J} {π : X.Au → Q} (mp : IsUnramifiedContinuousMap X t B J π)
    (na : ∃ s ∈ J, ∃ s' ∈ J, π s * π s' ≠ π s' * π s) : (∀ (O : OpenSubgroup Q) l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → (fun u : O.toSubgroup => l u) ∈ HodgeTateWeightZeroPart p k O.toSubgroup → CocycleForm X t B π 1 l = 0) ∧
      (∃ (O : OpenSubgroup Q) (l : _), NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l ∧ CocycleForm X t B π 1 l ≠ 0) ↔ ∃ θ, InducesGroupMap J π θ k := by
  obtain ⟨_, _, t', B', π', mp', id'⟩ := rp p X' hp M C Q k G
  have nq : ∃ a b : Q, a * b ≠ b * a := let ⟨_, _, _, _, h⟩ := na; ⟨_, _, h⟩
  obtain ⟨n, y, y1, lf⟩ := lf p X' hp M C Q k G nq
  have lv : ∀ {X : ClosedCurveField p} {t B J π}, IsUnramifiedContinuousMap X t B J π → ∀ (V : OpenNormalSubgroup Q) {L : IntermediateField (Qb p) X'.Ω} {Y : ClosedProPSurfaceGroup p} {k' : ProPGrothendieck.Ge L →* Y.Q} {q}, IsCompletedLevel k V.toSubgroup k' q →
      ∃ J', (∀ s, s ∈ J' ↔ s ∈ J ∧ π s ∈ V) ∧ IsUnramifiedContinuousMap X t B J' (q ∘ π) := fun {X t B J π} mp V _ Y _ q v =>
    let ⟨J', a, _, b⟩ := (co p X hp t B J Q π mp V.toOpenSubgroup).1
    ⟨J', a, b Y.Q q v.2.2.1 (th_mul G.2.2.1 v)⟩
  refine ⟨fun ⟨K, O, l, z, nz⟩ => ?_, fun ⟨θ, i⟩ => ⟨fun O l z => (fz p X hp t B J Q π mp X' M C k θ G i O l z).1, ?_⟩⟩
  swap
  · obtain ⟨V, L, Y, k', q, -, v, -⟩ := lf ⊤
    obtain ⟨l, z, nz⟩ := (tp p Y X' L k' v.2.1).1
    obtain ⟨J', a, b⟩ := lv mp V v
    exact ⟨V.toOpenSubgroup, l ∘ q, continuousHom_comp_of_map_mul z v.2.2.1 (th_mul G.2.2.1 v) fun _ _ => trivial, fun e => nz ((fz p X hp t B J' Y.Q _ b X' L ∅ k' θ v.2.1 (th_id v i a) ⊤ l z).2 e)⟩
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  obtain ⟨Y₀, S, ι, ρ, ci, cr, e⟩ := em p X' hp M C Q k G nq
  have inj : Function.Injective ι := Function.LeftInverse.injective e
  obtain ⟨J₀, a₀, -, b₀⟩ := (co p X hp t B J Q π mp ⊤).1
  obtain ⟨O₀, m, ur, li⟩ := dd p X t B J₀ Y₀ S (ι ∘ π) (b₀ _ ι ci.continuousOn fun a _ b _ => map_mul ι a b) n (ι ∘ y) (fun i h => y1 i (inj (h.trans ι.map_one.symm)))
    (let ⟨s, h, s', h', o⟩ := na; ⟨s, (a₀ s).2 ⟨h, trivial⟩, s', (a₀ s').2 ⟨h', trivial⟩, fun f => o (inj (by simpa using f))⟩)
    ⟨O.comap ρ cr, l ∘ ρ, continuousHom_comp_of_map_mul z cr.continuousOn (fun a _ b _ => map_mul ρ a b) fun _ h => h, fun f => nz (by
      rw [show l = (l ∘ ρ) ∘ ι from funext fun a => congrArg l (e a).symm]; exact f)⟩
  obtain ⟨V₁, L₁, Y₁, k₁, q₁, le₁, v₁, f₁⟩ := lf (O₀.toOpenSubgroup.comap ι ci)
  choose l₁ z₁ e₁ using fun i => f₁ (m i ∘ ι) ⟨continuousHom_comp_of_map_mul (ur i).1 ci.continuousOn (fun a _ b _ => map_mul ι a b) fun _ h => le₁ h, fun j u r h => by
    have := (ur i).2 j (ι u) r (by simpa using (le₁ h : ι _ ∈ O₀))
    simpa using this⟩
  refine (gu p X' hp M C Q k G nq X t B J π mp).2 V₁.toOpenSubgroup fun V L Y k' q J' le v hJ => ?_
  obtain ⟨J'', a, b⟩ := lv mp V v
  obtain rfl : J'' = J' := Subgroup.ext fun s => (a s).trans (hJ s).symm
  have mu := th_mul G.2.2.1 v
  refine (tp p Y X' L k' v.2.1).2 X t B J'' _ b (fun O l z h => ?_) ?_
  · obtain ⟨W, w⟩ := th_pre (V := V.toOpenSubgroup) v.2.2.1 mu O
    have z' : NodalCurveWithGroup.IsCharacterCocyclePair W.toSubgroup 1 (l ∘ q) := continuousHom_comp_of_map_mul z (v.2.2.1.mono fun x h => ((w x).1 h).1) (fun x h y o => mu x ((w x).1 h).1 y ((w y).1 o).1) fun x h => ((w x).1 h).2
    obtain ⟨J₁, c, d⟩ := lv mp' V v
    have o := (fz p X' hp t' B' J₁ Y.Q _ d X' L ∅ k' _ v.2.1 (th_id v id' c) O l z).1 h
    rw [cocycleForm_comp] at o ⊢
    exact K W _ z' ((fz p X' hp t' B' _ Q π' mp' X' M C k _ G id' W _ z').2 o)
  · obtain ⟨w, cw, ew⟩ := th_dn G.2.2.1 v v₁ le
    have z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l₁ i ∘ w) := fun i => continuousHom_comp_of_map_mul (z₁ i) cw.continuousOn (fun a _ b _ => map_mul w a b) fun _ _ => trivial
    refine ⟨⟨⊤, Subgroup.normal_top⟩, fun i => l₁ i ∘ w, fun i => ⟨z i, fun j => j.elim0⟩, ?_⟩
    convert li using 2 with i
    rw [cocycleForm_comp, cocycleForm_comp]
    exact ((co p X hp t B J Q π mp V.toOpenSubgroup).2 1 _ (continuousHom_comp_of_map_mul (z i) v.2.2.1 mu fun _ _ => trivial)).1 1 (m i ∘ ι) (fun _ _ => rfl)
      fun x h => (congrArg (l₁ i) (ew x h)).trans (e₁ i x (le h)).symm
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem th_of (co : ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules) (dd : ProPGrothendieck.HyperbolicCurves.DD) (fz : ProPGrothendieck.HyperbolicCurves.FZ) (rp : ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap) (em : ProPGrothendieck.HyperbolicCurves.RetractOfSurfaceGroup) (lf : ProPGrothendieck.HyperbolicCurves.LF) (tp : ProPGrothendieck.HyperbolicCurves.CompleteTargetCase) (gu : ProPGrothendieck.HyperbolicCurves.LevelCompatibility) : ProPGrothendieck.HyperbolicCurves.NonabelianMapGeometricIff := by
  intro p _ Ω P Q _ _ _ _ _ _ _ _ _ _ _ _ _ M M' C C' h h' φ hp G G' cφ ⟨x, y, na⟩
  have := G.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  have hd : Algebra.trdeg (Qb p) Ω = 1 := by rw [← trdeg_add_eq (Qb p) M (A := Ω), G.1.2.1, trdeg_eq_zero (R := M), add_zero]
  let X : ClosedCurveField p := { Ω := Ω, dim := hd, ζ := ζ, ep := hζ }
  obtain ⟨_, _, t, B, π, mp, i⟩ := rp p X hp M C P h G
  obtain ⟨J, a, -, b⟩ := (co p X hp t B _ P π mp ⊤).1
  obtain rfl : J = X.PointwiseFixingSubgroup M := Subgroup.ext fun s => (a s).trans (and_iff_left trivial)
  have mq := b Q φ cφ.continuousOn fun a _ b _ => map_mul φ a b
  have su : ∀ x, ∃ s ∈ X.PointwiseFixingSubgroup M, π s = x := G.2.2.1.forall.2 fun u => by
    have m : restrictScalarsAut₂ (X := X) u ∈ X.PointwiseFixingSubgroup M := mem_Fx_iff_forall_apply_eq.2 fun x o => u.1.commutes ⟨x, o⟩
    obtain ⟨w, c, d⟩ := i _ m
    exact ⟨_, m, d.symm.trans (congrArg h (Subtype.ext (AlgEquiv.ext c)).symm)⟩
  obtain ⟨s, m, rfl⟩ := su x
  obtain ⟨s', m', rfl⟩ := su y
  rw [map_mul, map_mul] at na
  have A : ∀ (O : OpenSubgroup Q) l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → (pl p φ O.toSubgroup (fun u => l u) ∈ HodgeTateWeightZeroPart p h _ ↔ CocycleForm X t B (φ ∘ π) 1 l = 0) := fun O l z =>
    fz p X hp t B _ P π mp X M C h _ G i (O.comap φ cφ) (l ∘ φ) (continuousHom_comp_of_map_mul z cφ.continuousOn (fun a _ b _ => map_mul φ a b) fun _ h => h)
  refine ((and_congr ⟨fun k O l z f => (A O l z).1 (k O _ f), fun k O ψ f => ?_⟩ ⟨fun ⟨O, ψ, c, d, f⟩ => ?_, fun ⟨O, l, z, f⟩ => ?_⟩).trans
    (th_core co dd fz rp em lf tp gu hp (X' := X) G' mq ⟨s, m, s', m', na⟩)).trans ⟨fun ⟨θ, j⟩ => ?_, fun ⟨f, ⟨θ, j⟩, _⟩ => ⟨θ, (th_geo i φ θ).2 ⟨f, j⟩⟩⟩
  · obtain ⟨l, z, rfl⟩ := th_ext.1 (th_fz (X' := X) f)
    exact (A O l z).2 (k O l z f)
  rotate_left
  · obtain ⟨l, z, rfl⟩ := th_ext.1 ⟨c, d⟩
    exact ⟨O, l, z, mt (A O l z).2 f⟩
  · have := th_ext.2 ⟨l, z, rfl⟩
    exact ⟨O, _, this.1, this.2, mt (A O l z).1 f⟩
  · obtain ⟨f, e⟩ := (th_geo i φ θ).1 j
    refine ⟨f, ⟨θ, e⟩, fun f' ⟨θ', e'⟩ => AlgHom.ext fun z => Subtype.ext ((e'.1 z).symm.trans (Eq.trans ?_ (e.1 z)))⟩
    exact (gu p X hp M' C' Q h' G' ⟨_, _, na⟩ X t B _ _ mq).1 θ' θ ((th_geo i φ θ').2 ⟨f', e'⟩) j z z.2
end ProPGrothendieck.HyperbolicCurves
