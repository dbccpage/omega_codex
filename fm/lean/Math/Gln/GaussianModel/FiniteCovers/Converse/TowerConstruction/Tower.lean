import Gln.GaussianModel.FiniteCovers.Converse.TowerConstruction.FrobeniusChoice
import Gln.GaussianModel.FiniteCovers.Square.Construction.LieCoverPlane

noncomputable section
namespace FiniteCoverTheory.Converse.Build
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction GaussianFoundations.Integers GaussianFoundations.SlidingFunctions.Curves Filter MeasureTheory Set
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z Z' : Flow} {S : Stage L Z} {q : Onto Z Z'}
  {R : Realisation S.E.toCover L'} {p : Nat.Primes} {θ : PrimePlace L' → Z}

theorem ae_period (lie : Z'.Lie) (good : ∀ u ∈ S.T.inertia p, q u = 1) (k : ℤ) :
    ∀ᵐ v ∂placesOver S.Θ.primes p, ∀ u ∈ S.E.act.periods v, Z.pos u = k * Real.log p → q u = q (S.T.θ (p, v)) ^ k :=
  have := S.ground.large
  have ⟨_, r⟩ := exists_quotient S.E.toCover q
  (Square.Build.ae_period r lie good k).mono fun _ h u m e => h _ (r.period m) ((q.pos_hom u).trans e)

variable (R) in
theorem ae_unramified (lie : Z'.Lie) (good : ∀ u ∈ S.T.inertia p, q u = 1) :
    ∀ᵐ v ∂placesOver (R.ext.weak.primes S.Θ.primes) p, ∀ u ∈ R.curve.stab v, Z.pos u = 0 → q u = 1 :=
  have := S.ground.large
  ae_stab R 0 (T := {u | q u = 1}) (isClosed_eq q.hom.continuous continuous_const) (by simpa using ae_period lie good 0)

variable (H : Chooses (R.ext.weak.primes S.Θ.primes) R.curve θ)
include H

theorem Chooses.map_eq (good : ∀ u ∈ S.T.inertia p, q u = 1) :
    (placesOver (R.ext.weak.primes S.Θ.primes) p).map (fun v => q (θ (p, v))) = (placesOver S.Θ.primes p).map fun v => q (S.T.θ (p, v)) := by
  have := S.ground.large
  have m {Y} (q : Onto Z Y) : Measurable fun v => q (S.T.θ (p, v)) := q.hom.continuous.measurable.comp fun _ u => (S.T.isPart p u).1
  have m' {Y} (q : Onto Z Y) : Measurable fun v => q (θ (p, v)) := q.hom.continuous.measurable.comp fun _ u => (H.isPart p u).1
  have i {Y} (q : Onto Z Y) := isProbability_map (placesOver S.Θ.primes p) (m q)
  have i' {Y} (q : Onto Z Y) := isProbability_map (placesOver (R.ext.weak.primes S.Θ.primes) p) (m' q)
  refine eq_of_lie fun Y r lie => ?_
  rw [Measure.map_map r.measurePreserving.measurable (m q), Measure.map_map r.measurePreserving.measurable (m' q)]
  have h := ae_period (q := r.comp q) lie (fun u m => (congrArg r (good u m)).trans (map_one _)) 1
  change Measure.map (fun v => r.comp q _) _ = Measure.map (fun v => r.comp q _) _
  generalize r.comp q = q at h
  refine measure_eq_of_le fun U c => ?_
  have k := c.measurableSet.compl
  rw [← compl_compl U, prob_compl_eq_one_sub k, prob_compl_eq_one_sub k, Measure.map_apply (m q) k, Measure.map_apply (m' q) k]
  refine tsub_le_tsub_left (le_trans (measure_mono_ae ?_) ((measure_periods_le R S.Θ.primes p
    ((Crossings.isCompact_level (Real.log p)).inter_right (c.preimage q.hom.continuous))).trans (measure_mono_ae ?_))) _
  · exact h.mono fun v h n ⟨u, i, per⟩ => n (by beta_reduce; rw [← zpow_one (q _), ← h u per (by simpa using i.1)]; exact i.2)
  · exact (H.mem p).mono fun v h n i => n ⟨_, ⟨H.pos (p, v), i⟩, h⟩

theorem Chooses.measure_eq {U} (u : MeasurableSet U) (inv : ∀ z ∈ U, ∀ u ∈ S.T.inertia p, z * u ∈ U) :
    placesOver (R.ext.weak.primes S.Θ.primes) p {v | θ (p, v) ∈ U} = placesOver S.Θ.primes p {v | S.T.θ (p, v) ∈ U} := by
  have := S.T.normal p
  let π := Z.toQuotient _ (S.T.isClosed_inertia p) (S.T.pos_inertia p)
  have k := π.measurePreserving.measurable
  have sat : π ⁻¹' (π '' U) = U := (subset_preimage_image ..).antisymm' fun z ⟨y, i, e⟩ => by simpa using inv y i _ (Flow.toQuotient_eq.1 e)
  have w := (k.measurableSet_preimage_iff_of_surjective π.surjective).1 (sat.symm ▸ u)
  rw [← sat]
  exact (Measure.map_apply (k.comp fun _ u => (H.isPart p u).1) w).symm.trans <|
    congr($(H.map_eq (q := .ofHom π) fun _ => Flow.toQuotient_eq_one.2) (π '' U)).trans (Measure.map_apply (k.comp fun _ u => (S.T.isPart p u).1) w)

def Chooses.tower : SlidingFunctions.Tower (R.ext.weak.primes S.Θ.primes) Z where
  θ := θ
  measurable_θ := H.measurable
  pos_θ := H.pos
  isPart := H.isPart
  galois := S.T.galois
  surjective := S.T.surjective
  inertia := S.T.inertia
  normal := S.T.normal
  pos_inertia := S.T.pos_inertia
  galois_inertia := S.T.galois_inertia
  eventually_good := S.T.eventually_good
  isClosed_inertia := S.T.isClosed_inertia
  cls := S.T.cls
  pos_cls := S.T.pos_cls
  law p _ u inv := (H.measure_eq u inv).trans (S.T.law p u inv)
  isFrobenius p := by
    refine (H.measure_eq ((isClosed_frobenius p).preimage S.T.galois.continuous).measurableSet.compl ?_).trans (S.T.isFrobenius p)
    refine fun z n u m ⟨σ, f, i⟩ => n ⟨σ, f, ?_⟩
    simpa [mul_assoc] using mul_mem i (inv_mem (S.T.galois_inertia p u m))
  equidistributed := equidistributed_of_lie H.measurable H.pos fun _ q lie =>
    have := S.ground.large
    have := Crossings.arith (arithmetic R)
    have ⟨C, _, _, _, _, e, _⟩ := H.exists_curve (.ofHom q) lie
    e.subst C.equidistributed

end FiniteCoverTheory.Converse.Build
