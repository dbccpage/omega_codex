import Gln.GaussianModel.Cohomology.Field.Continuity
import Gln.GaussianModel.Cohomology.State.Main
noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent MeasureTheory
variable {k : Type} [Field k] [Infinite k] {X : Variety k} [X.Projective] [X.IsSmooth] {R L : Type} [OpField R] [Algebra k R] [OpField L] [Algebra k L]

instance instMeasurableSpaceAbsGal : MeasurableSpace (AbsGal R) := borel _
instance instBorelSpaceAbsGal : BorelSpace (AbsGal R) := ⟨rfl⟩
instance instMeasureSpaceAbsGal : MeasureSpace (AbsGal R) := ⟨.haarMeasure ⊤⟩
instance instIsHaarMeasureAbsGalVolume : (volume : Measure (AbsGal R)).IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
instance instIsProbabilityMeasureAbsGalVolume : IsProbabilityMeasure (volume : Measure (AbsGal R)) := ⟨Measure.haarMeasure_self⟩
instance instIsMulRightInvariantAbsGalVolume : (volume : Measure (AbsGal R)).IsMulRightInvariant := ⟨fun _ => Measure.isHaarMeasure_eq_of_isProbabilityMeasure ..⟩

namespace ClassSpace
variable (x : ClassSpace X (AlgClosure R))

@[fun_prop] protected theorem continuous_galois : Continuous fun g => map (galois k g).alg x := continuous_map_alg (continuous_galois (k := k)) x

theorem integrable_galois : Integrable fun g => map (galois k g).alg x := x.continuous_galois.integrable_of_hasCompactSupport (.of_compactSpace _)

variable (X R) in
def average : ClassSpace X (AlgClosure R) →L[ℝ] ClassSpace X (AlgClosure R) :=
  LinearMap.mkContinuous ⟨⟨fun x => ∫ g, map (galois k g).alg x, fun x y => by simpa using integral_add x.integrable_galois y.integrable_galois⟩,
    by simp [integral_smul]⟩ 1 fun x => by simpa using norm_integral_le_of_norm_le_const (μ := volume) (.of_forall fun g => norm_map_le (galois k g).alg x)

theorem average_apply : average X R x = ∫ g, map (galois k g).alg x := rfl

theorem average_galois (g) : average X R (map (galois k g).alg x) = average X R x := by
  simpa [average_apply, galois_mul] using integral_mul_right_eq_self (μ := volume) (fun g => map (galois k g).alg x) g

@[simp] theorem map_galois_toClosure (g) (y : ClassSpace X R) : map ((galois k g).alg.comp (toClosure k R).alg) y = map (toClosure k R).alg y := by
  rw [← Emb.alg_comp, galois_comp_toClosure]

theorem average_map (y : ClassSpace X R) : average X R (map (toClosure k R).alg y) = map (toClosure k R).alg y := by simp [average_apply]

theorem exists_mean : ∃ y, map (toClosure k R).alg y = ∫ g, map (galois k g).alg x :=
  (exists_rational _ (fun g x => average_galois x g) x).imp fun y => (average_map y).symm.trans

protected theorem mem_range_toClosure : x ∈ Set.range (map (toClosure k R).alg) ↔ ∀ g, map (galois k g).alg x = x :=
  ⟨by rintro ⟨y, rfl⟩; simp, fun h => by simpa [h] using x.exists_mean⟩

variable [IsHard (lin R)]

variable (X R) in
theorem exists_meanMap : ∃ T : ClassSpace X (AlgClosure R) →L[ℝ] ClassSpace X R, ∀ x, map (toClosure k R).alg (T x) = average X R x := by
  choose T e using exists_mean (X := X) (R := R)
  simp only [← average_apply] at e
  have i := isClosedEmbedding_map X (toClosure k R)
  exact ⟨⟨⟨⟨T, fun _ _ => i.injective (by simp [e])⟩, fun _ _ => i.injective (by simp [e])⟩,
    i.isEmbedding.continuous_iff.2 ((average X R).continuous.congr fun x => (e x).symm)⟩, e⟩

@[irreducible] def mean : ClassSpace X (AlgClosure R) →L[ℝ] ClassSpace X R := (exists_meanMap X R).choose

theorem map_mean : map (toClosure k R).alg (mean x) = ∫ g, map (galois k g).alg x := by rw [mean]; exact (exists_meanMap X R).choose_spec x

@[simp] theorem mean_map (y : ClassSpace X R) : mean (map (toClosure k R).alg y) = y := map_injective X (toClosure k R) ((map_mean _).trans (average_map y))

@[simp] theorem mean_galois (g) : mean (map (galois k g).alg x) = mean x :=
  map_injective X (toClosure k R) (by rw [map_mean, map_mean]; exact average_galois x g)

theorem apply_mean {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] (T : ClassSpace X (AlgClosure R) →L[ℝ] B) :
    T (map (toClosure k R).alg (mean x)) = ∫ g, T (map (galois k g).alg x) := by rw [map_mean, T.integral_comp_comm x.integrable_galois]

theorem exists_mean_le (T : ClassSpace X (AlgClosure R) →L[ℝ] ℝ) : ∃ g, T (map (toClosure k R).alg (mean x)) ≤ T (map (galois k g).alg x) := by
  rw [apply_mean]; exact exists_integral_le (T.integrable_comp x.integrable_galois)

theorem chi_mean_mul (y : ClassSpace X R) : chi (mean x * y) = chi (x * map (toClosure k R).alg y) := by
  have (g : AbsGal R) := (chi_map (galois k g).alg (x * map (toClosure k R).alg y))
  simp only [ClassSpace.map_mul, map_map, map_galois_toClosure] at this
  rw [← chi_map (toClosure k R).alg, ClassSpace.map_mul]
  simpa [this] using apply_mean x (chi ∘L (mulL X _).flip (map (toClosure k R).alg y))

theorem mem_range_iff_fixed {Δ : Type} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] {ρ : OpAction Δ L} {φ : R →ₒ[k] L}
    (gal : ρ.Over φ.toOpHom) {σ : Δ → L →ₐ[k] L} (e : ∀ d r, σ d r = ρ d r) {x : ClassSpace X L} : x ∈ Set.range (map φ.alg) ↔ ∀ d, map (σ d) x = x := by
  refine ⟨fun ⟨y, h⟩ d => ?_, fun h => ?_⟩
  · rw [← h, map_map, show (σ d).comp φ.alg = φ.alg from AlgHom.ext fun r => (e d _).trans (gal.fixes d r)]
  obtain ⟨τ, t⟩ : ∃ τ : L →ₒ[k] AlgClosure R, τ.comp φ = toClosure k R :=
    let ⟨τ, t⟩ := gal.isGalois.exists_lift (AlgClosure.emb R)
    ⟨⟨τ, fun c => φ.commutes' c ▸ DFunLike.congr_fun t _⟩, Emb.ext fun r => (DFunLike.congr_fun t r :)⟩
  obtain ⟨y, q⟩ := (map τ.alg x).mem_range_toClosure.2 fun g => by
    obtain ⟨d, c⟩ := gal.conjugate τ.toOpHom ((galois k g).comp τ).toOpHom (congrArg Emb.toOpHom (t ▸ galois_comp_toClosure (k := k) g))
    rw [map_map, show (galois k g).alg.comp τ.alg = τ.alg.comp (σ d) from AlgHom.ext fun r => by simpa [e] using DFunLike.congr_fun c r, ← map_map, h]
  have := φ.isHard
  exact ⟨y, map_injective X τ (by simpa [← t] using q)⟩

end ClassSpace
end GaussianCohomology
