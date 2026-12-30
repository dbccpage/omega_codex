import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.SmallDefectUnramified
import Gln.GaussianModel.FiniteCovers.Companions.RamifiedPlaces.NumberFields
import Gln.GaussianModel.FiniteCovers.Square.PlaneExistence

namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction Filter MeasureTheory Set
open GaussianFoundations.Integers (placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (S : Stage L Z)

theorem Branches.mono {D K p} {v : L.Place} {σ : Z} {c c'} (h : Branches D K p v σ c) (l : c' ≤ c) : Branches D K p v σ c' := fun w ψ α a b m m' t pt k =>
  (h w ψ α a b m m' t pt k).mono (by have := Integers.log_prime_pos p; have : 0 ≤ D.ord p v := Places.order_nonneg ..; gcongr)

theorem exists_settles [SlidingFunctions.Averaging L] (B : ℝ) {ρ ε h : ℝ} (r : 0 ≤ ρ) (pε : 0 < ε) (ph : 0 < h) {I : ℕ} (pI : 0 < I) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (Z₀ Z' : Flow) [Linear Z'] (q₀ : Onto Z Z₀) (q : Onto Z Z'), Z₀.Lie →
      (∃ ι, HasNoDiffusionPart (S.curve q (Linear.lie Z')).energy ι) → (∀ u ∈ S.T.inertia p, q₀ u = 1) → ∀ Δ : Finset Z', Δ.card ≤ I →
      (∀ u, q₀ u = 1 → q u ∈ Δ) → ∀ U : Subgroup GalQ, U.Normal → IsOpen (U : Set GalQ) → (∀ u, q u = 1 → S.T.galois u ∈ U) → ¬inertia p ≤ U →
        ∃ σ, q₀ σ = 1 ∧ S.T.galois σ ∉ U ∧ SmallDefectMovesLittle S.T q p σ B ρ h ε (53 * ε) := by
  classical
  filter_upwards [settles S.T B r pε (c := (3 * I)⁻¹) (by positivity) pI ph,
    Motives.eventually_primes_iff.2 ((eventually_ge_atTop (2 * I)).mono fun _ h _ => h)]
  rintro p law big Z₀ Z' _ q₀ q lie₀ ⟨ι, nd⟩ good Δ card sub U normal o below ramified
  have := S.ground.large; have lie := Linear.lie Z'
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := Integers.CoversAreCurves.out S.E.toCover
  obtain ⟨C, i, frob, energy, sharp, rules⟩ := exists_branched S.spread R (SlidingFunctions.Curves.choice S.E) q lie
  have same {ψ} (o : Rules.IsOpenProfile ψ) : C.energy ψ = (S.curve q lie).energy ψ := by
    obtain ⟨_, _, _, _, P, k⟩ := S.exists_plane' q lie
    obtain ⟨N, R', res, e, -⟩ := k.cover
    obtain ⟨_, b⟩ := S.ground.appendix.curves N lie
    rw [energy, k.energy, e, S.spread.energy_eq R res b.periods R' o]
  have curve : IsCurveOf S.T.toFrobenius q Neutral C :=
    { sharp
      frob := congrFun frob
      isPart p U m := frob ▸ S.T.isPart p (m.preimage q.measurePreserving.1)
      noDiffusion := ⟨ι, fun u o p => by rw [same o, ← nd.smul u o p]; exact same ((o.shift u).smul p.le),
        fun b => (nd.le b).imp fun _ k α m o => same o ▸ k α m o⟩
      translates g := q.surjective.forall.2 fun u =>
        ⟨_, (S.E.act u).toPartialRankEmbedding, fun _ n => ⟨S.E.act.constants_le n, S.E.act.const u n⟩, fun _ _ o m => ⟨Galois.SubField.perm_mem _ g (i.mem ..),
          ((S.E.act u).map_perm g (i.mem ..)).trans (congrArg (perm g ·) (i.act u o m))⟩⟩ }
  have tame : ∀ᵐ x ∂placesOver (R.ext.weak.primes S.Θ.primes) p, ∀ u ∈ R.curve.stab x, Z.pos u = 0 → q₀ u = 1 := by
    obtain ⟨N, res⟩ := exists_quotient S.E.toCover q₀
    exact ae_stab R 0 (isClosed_singleton.preimage q₀.hom.continuous) ((Square.Build.ae_period res lie₀ good 0).mono fun v k u m zero => by
      exact (k _ (res.period m) (by simpa [q₀.pos_hom])).trans (zpow_zero _))
  obtain ⟨apart, branch⟩ := rules p Δ (tame.mono fun _ k u m zero => sub u (k u m zero))
  obtain ⟨E, _, rfl⟩ := Conductors.exists_fixed o
  have := (InfiniteGalois.normal_iff_isGalois E).1 normal
  let J := Δ.filter fun x => ∃ σ, q₀ σ = 1 ∧ S.T.galois σ ∉ E.fixingSubgroup ∧ q σ = x
  have one : 1 ≤ ∑ σ ∈ J, (placesOver (R.ext.weak.primes S.Θ.primes) p).real {x | ∃ u ∈ R.curve.stab x, Z.pos u = 0 ∧ q u = σ} := by
    refine le_trans (((measureReal_congr (eventuallyEqSet_univ.2 ?_)).trans probReal_univ).ge) (measureReal_biUnion_finset_le ..)
    filter_upwards [tame, S.spread.ae_hasLength R p] with x k l
    by_contra no
    exact ramified (inertia_le_of_stab (SlidingFunctions.Curves.matches_galois S.spread S.E R) E l fun u m zero => by_contra fun n =>
      no (mem_biUnion (Finset.mem_filter.2 ⟨sub u (k u m zero), u, k u m zero, n, rfl⟩) ⟨u, m, zero, rfl⟩))
  obtain ⟨x, m, le⟩ := Finset.exists_le_of_sum_le (f := fun _ => (I : ℝ)⁻¹) (Finset.nonempty_of_sum_ne_zero (one_pos.trans_le one).ne') (one.trans' (by
    grw [Finset.sum_const, nsmul_eq_mul, (Finset.card_filter_le ..).trans card]; exact mul_inv_le_one))
  obtain ⟨σ, s, moves, rfl⟩ := (Finset.mem_filter.1 m).2
  have : 0 < Δ.card := Finset.card_pos.2 ⟨_, sub σ s⟩
  exact ⟨σ, s, moves, law Z' q C curve Δ card apart σ (by simp [← q₀.pos_hom, s]) <| le.trans <| ENNReal.toReal_mono (by finiteness) <|
    (branch (by norm_cast; lia) _ (mt (below σ) moves)).trans (measure_mono fun _ k => Branches.mono k (by gcongr))⟩

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ramified
