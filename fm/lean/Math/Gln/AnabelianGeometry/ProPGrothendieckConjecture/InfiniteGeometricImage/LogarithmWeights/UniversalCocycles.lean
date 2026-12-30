import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.LeafCommonField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix
open scoped Classical
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
attribute [local instance 2000] tR
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]} {h : ℕ} {z : _ → U} {χ : U →* SurfacePowerSeriesRing p h}
theorem l2_z {E} {ev : SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧} (e : ∀ y, ev (χ y) = E y) : PlaneCocycles E = ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := congrArg (Submodule.span _) (Set.ext fun _ => and_congr continuous_iff_continuous_cf.symm (forall_congr' fun y => e y ▸ .rfl))
omit [TopologicalSpace Q] in
theorem l2_c (t : U →* ℂ_[p]) (y) : constantCoeff (PlaneCharacter x a t y - 1) = .C (t y • rescale (x y) (exp ℂ_[p]) - 1) := by simp [PlaneCharacter, Polynomial.smul_C]
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter z χ)
include p2 hQ u
theorem l2_u (i) : ∃ (c : _ → U → SurfacePowerSeriesRing p h), (∀ e, c e ∈ ContinuousTwistedCocycles χ) ∧ ∀ (ev : SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧) E, Continuous ev → (∀ y, ev (χ y) = E y) → (∀ e, ev ∘ c e ∈ PlaneCocycles E) ∧ ∀ b ∈ PlaneCocycles E, ∑ e, b (z e) • ev ∘ c e = (E (z i) - 1) • b := by
  obtain ⟨s, hs⟩ : ∃ s : SurfacePowerSeriesRing p h, s * leD p h i.swap = χ (z i) - 1 := by cases i; exacts [⟨1, by simp [leD, u.2.2.2]⟩, ⟨-1, by simp [leD, u.2.2.2]⟩]
  choose c e using fun j => (fox_dotProduct_eq_zero_iff_exists_cocycle p2 hQ u (ev := .id _) continuous_id (Pi.single j (leD p h i.swap) - Pi.single i.swap (leD p h j))).1 (by simp [mul_comm])
  refine ⟨fun j => (s • c j).1, fun j => (s • c j).2, fun ev E k v => ⟨fun j => l2_z v ▸ le_map (s • c j).2 k, fun b m => ?_⟩⟩
  have := congrArg (fun w => ev s • (Submodule.subtype _ w)) (koszul_sum_smul_eq_smul_of_dotProduct_eq_zero _ (fun j => (⟨_, le_map (c j).2 k⟩ : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ))) (le_inj (ub_of_uv hQ u) _) (δ := ev ∘ leD p h) (i := i.swap) (fun j => funext fun l => (congrArg ev (congrFun (e j) l)).trans (by simp [Pi.single_apply, apply_ite ev]))
    ((fox_dotProduct_eq_zero_iff_exists_cocycle p2 hQ u k _).2 ⟨⟨b, (l2_z v).le m⟩, rfl⟩))
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul] at this
  rw [← v, ← map_one ev, ← map_sub, ← hs, map_mul]
  exact Eq.trans (Finset.sum_congr rfl fun j _ => funext fun y => show b (z j) * ev (s * (c j).1 y) = ev s * b (z j) * ev ((c j).1 y) by rw [map_mul]; ring) this
end
theorem l3_holds : ProPGrothendieck.SO.F.L3 := by
  intro p _ Q _ _ _ _ _ _ g a' b' G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 θ d U hs op x hx t ht o
  obtain ⟨h, z, χ, u⟩ := universalStatement_holds p Q g a' b' G₀ h1 h2 h3 h4 h5 U op
  obtain ⟨Ω, _, _, j, j', i, -, w, k⟩ := exists_common_field_on_leaf h2 h3 u hx (t := 1) (IsLocallyConstant.const 1) ht o
  refine ⟨Ω, _, _, j, j', (map_ne_zero_iff j i).2 X_ne_zero, w, fun a ⟨D, hD⟩ ha => ?_⟩
  obtain ⟨k1, k2⟩ := one_mul t ▸ k a D ha hD
  obtain ⟨ev, e1, e2, -⟩ := ev_ex hx ha (t := 1) (IsLocallyConstant.const 1) hD (ub_of_uv h2 u)
  obtain ⟨ev', f1, f2, -⟩ := ev_ex hx ha ht hD (ub_of_uv h2 u)
  refine ⟨k1, (fun c => (ev ∘ c, ev' ∘ c)) '' ContinuousTwistedCocycles χ, fun c m => or_iff_not_imp_right.2 fun n => ?_, Set.forall_mem_image.2 fun c m => ⟨l2_z e1 ▸ le_map m e2, l2_z f1 ▸ le_map m f2, (k2 ev ev' e2 f2 e1 f1 c m).imp_right fun v L l => v L fun k q =>
    (hs k (l.elim (fun e => Finset.mem_union_left _ (e ▸ q)) fun e => Finset.mem_union_right _ (Set.mem_singleton_iff.1 e ▸ q))).elim fun g e => e ▸ h7 g⟩⟩
  obtain ⟨i, v⟩ := not_forall.1 fun v => n (MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ (ub_of_uv h2 u) t.ker ((show IsLocallyConstant t from ht).isClosed_fiber 1) v))
  obtain ⟨b, b1, b2⟩ := l2_u h1 h2 u i
  refine (Submodule.smul_mem_iff_of_isUnit _ (r := PlaneCharacter x a t (z i) - 1) (isUnit_iff_constantCoeff.2 ?_)).1 (Set.mem_of_eq_of_mem ((b2 ev' _ f2 f1).2 c m).symm (Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, b1 e, rfl⟩, rfl⟩)))
  rw [l2_c]
  refine (isUnit_iff_constantCoeff.2 (Ne.isUnit ?_)).map Polynomial.C
  rw [← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_smul_rescale_exp]
  simpa [sub_eq_zero] using v
end ProPGrothendieck.SO.P
