import Gln.GaussianModel.FiniteCovers.Square.Defs
import Gln.GaussianModel.FiniteCovers.Square.Construction.CurveRestriction
import Gln.GaussianModel.FiniteCovers.Square.Construction.PrimeParts
import Gln.GaussianModel.FiniteCovers.AmbientClosure

noncomputable section
namespace FiniteCoverTheory.Square.Build
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction GaussianFoundations.Integers Filter MeasureTheory Set

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z Z' : Flow} {S : Stage L Z} {q : Onto Z Z'}
  {N : Cover S.Θ Z'} (r : Restricts S.E.toCover N q) (R : Realisation N L') {p : Nat.Primes}

def choice : Choice S.Θ.primes N := ⟨q ∘ S.T.θ, fun p => q.hom.continuous.measurable.comp ((SlidingFunctions.Curves.choice S.E).measurable p),
  fun _ => (q.pos_hom _).trans (S.E.pos_θ _), fun p => (S.E.period p).mono fun _ => r.period⟩

variable (S q) in
theorem eventually_good (lie : Z'.Lie) : ∀ᶠ p in cofinite, ∀ u ∈ S.T.inertia p, q u = 1 :=
  ((S.ground.old S.E).curve q lie).eventually_good.mono fun p => ((S.ground.old S.E).good_iff q lie p).1

include r in
theorem ae_period (lie : Z'.Lie) (good : ∀ u ∈ S.T.inertia p, q u = 1) (k : ℤ) :
    ∀ᵐ v ∂placesOver S.Θ.primes p, ∀ u ∈ N.act.periods v, Z'.pos u = k * Real.log p → u = q (S.T.θ (p, v)) ^ k := by
  obtain ⟨M, b, res⟩ := S.ground.belongsTo S.E q lie
  filter_upwards [b.periods p (((S.ground.old S.E).good_iff q lie p).2 good)] with v e u per pos
  have : u ∈ M.act.periods v := fun ι _ X m => by
    obtain ⟨u, rfl⟩ := q.surjective u
    have n := r.mem.2 ((res ι X).1.1 m)
    rw [(res ι X).2 m, ← r.act n]; exact per ι X n
  rw [e, (S.ground.old S.E).frob_curve] at this
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 this
  rw [Z'.pos_zpow, q.pos_hom, (S.ground.old S.E).pos_frob] at pos
  rw [Int.cast_injective (mul_right_cancel₀ (Crossings.log_pos p).ne' pos)]; rfl

include r in
theorem ae_unramified (lie : Z'.Lie) (good : ∀ u ∈ S.T.inertia p, q u = 1) :
    ∀ᵐ v ∂placesOver (R.ext.weak.primes S.Θ.primes) p, ∀ u ∈ R.curve.stab v, Z'.pos u = 0 → u = 1 :=
  have := S.ground.large
  ae_stab R 0 (T := {1}) isClosed_singleton (by simpa using ae_period r lie good 0)

include r in
theorem exists_plane (lie : Z'.Lie) (Λ : Local Z') (good : ∀ p ∈ Λ.good, ∀ u ∈ S.T.inertia p, q u = 1)
    (cls : ∀ p ∈ Λ.good, IsConj (q (S.T.cls p)) (Λ.cls p)) :
    ∃ P : Plane L' Z', P.toLocal = Λ ∧ P.c = R.curve ∧ P.D = R.ext.weak.primes S.Θ.primes := by
  classical
  have := S.ground.large
  have := Crossings.arith (arithmetic R)
  obtain ⟨M, sites, K, energy, iff, per⟩ := exists_full R.curve (S.spread.ord_eq R) lie
  have le : Λ.good ⊆ M.good := fun p g => (iff p).2 (ae_unramified r R lie (good p g))
  let θ (x : PrimePlace L') := if x.1 ∈ Λ.good then M.frob x else Z'.real (Real.log x.1)
  have e p (g : p ∈ Λ.good) v : θ (p, v) = M.frob (p, v) := ite_eq_left g
  have m p : Measurable fun v => θ (p, v) := by
    by_cases g : p ∈ Λ.good <;> simp only [θ, g, ite_true, ite_false]
    exacts [M.measurable_frob.comp measurable_prodMk_left, measurable_const]
  have pos x : Z'.pos (θ x) = Real.log x.1 := by simp [θ, apply_ite, M.pos_frob]
  obtain ⟨C, -, a, b, c, d, f⟩ := exists_restrict M le Λ.eventually_good (measurable_from_prod_countable_right m) pos e
  have stab p (g : p ∈ Λ.good) := (per p (le g)).mono fun v h => h.trans (congrArg _ (e p g v).symm)
  have down p (g : p ∈ Λ.good) := by simpa only [Int.cast_one, one_mul, zpow_one] using ae_period r lie (good p g) 1
  have up p (g : p ∈ Λ.good) := (stab p g).mono fun v h => h.ge (Subgroup.mem_zpowers _)
  refine ⟨{
    toLocal := Λ, lie, c := R.curve, arithmetic := arithmetic R, D := _, ord_eq := S.spread.ord_eq R, θ, stab_eq := stab
    isConj p g := ae_mem R ((choice r).measurable p) (m p) (fun v => pos (p, v)) (down p g) (up p g)
      (SlidingFunctions.Curves.isClosed_isConj _).measurableSet ((SlidingFunctions.Curves.ae_isConj S.T q (good p g)).mono fun _ => (cls p g).symm.trans)
    isPart p U u := ?_
    full := ⟨C, a, b, c.trans sites, d.trans K, f.trans energy⟩
    origin := ⟨L, _, ‹_›, S.ground.readings, R.ext, R.keeps, fun _ _ _ => R.const⟩ }, rfl, rfl, rfl⟩
  by_cases g : p ∈ Λ.good
  · exact isPart R ((choice r).measurable p) (m p) (fun v => pos (p, v)) (down p g) (up p g) u (S.T.isPart p (q.hom.continuous.measurable u))
  refine ⟨m p u, ?_⟩
  by_cases i : Z'.real (Real.log p) ∈ U
  · exact ⟨_, (R.ext.weak.primes S.Θ.primes).div_nonneg p, .of_forall fun _ => (indicator_of_mem (by simp [θ, g, i]) _).symm⟩
  · exact ⟨0, le_rfl, by simpa [θ, g, i] using Places.order_smul (V := (0 : L'.Div)) le_rfl (le_refl (0 : ℝ))⟩

include r in
theorem exists_copy (lie : Z'.Lie) : ∃ C : FullCurve S.Θ.primes Z', (∀ x, C.frob x = q (S.T.θ x)) ∧
    C.good = {p | ∀ u ∈ S.T.inertia p, q u = 1} ∧ C.energy = R.curve.energy ∧ C.Sharp ∧ Inside S.E.act q C ∧
      ∀ w ψ u, q u = 1 → S.E.act u (C.K w ψ) = C.K w ψ := by
  have := S.ground.large
  obtain ⟨M, inside, frob, -, energy, good, sharp, -⟩ := SlidingFunctions.Curves.exists_sharp S.spread R (choice r) (same Z') lie
  obtain ⟨C, s, a, b, -, K, e⟩ := exists_restrict M (G := {p | ∀ u ∈ S.T.inertia p, q u = 1})
    (fun p g => (good p).2 (ae_unramified r R lie g)) (eventually_good S q lie) M.measurable_frob M.pos_frob fun _ _ _ => rfl
  refine ⟨C, fun x => by rw [b, frob]; rfl, a, e.trans (funext energy), s sharp, ⟨fun w ψ => ?_, fun u w ψ o m => ?_⟩, fun w ψ => ?_⟩ <;> rw [K]
  exacts [(r.mem.1 (inside.mem w ψ)).1, (r.act (inside.mem w ψ) u).symm.trans (inside.act _ o m), (r.mem.1 (inside.mem w ψ)).2]

end FiniteCoverTheory.Square.Build
