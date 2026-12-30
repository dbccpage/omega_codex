import Gln.GaussianModel.FiniteCovers.Assembly.LinearQuotients
import Gln.GaussianModel.FiniteCovers.Square.QuotientHypothesis
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Plane

namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction GaussianFoundations.Integers Filter MeasureTheory Set Square.Build

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] {Z Z' : Flow} {S : Stage L Z} {q : Onto Z Z'}
  {P P' : Plane L' Z'} {Λ : Local Z'}

theorem TrueClasses.exists_plane (t : TrueClasses S Λ q) {C} (h : S.Realises q P C) : ∃ P' : Plane L' Z', P'.toLocal = Λ ∧ P'.c = P.c := by
  classical
  obtain ⟨N, R, r, curve, -⟩ := h.cover
  have := S.ground.large
  have := Crossings.arith (arithmetic R)
  have free p (g : p ∈ Λ.good) : ∀ᵐ v ∂placesOver S.Θ.primes p, ∀ u ∈ N.act.periods v, Z'.pos u = 0 → u = 1 := (t p g).mono fun v h u m pos => by
    obtain ⟨u, i, rfl⟩ := r.lift m
    exact h.2 u i (q.pos_hom u ▸ pos)
  obtain ⟨M, sites, K, energy, iff, per⟩ := exists_full R.curve (S.spread.ord_eq R) P.lie
  have le : Λ.good ⊆ M.good := fun p g => (iff p).2 (ae_stab R 0 (T := {1}) isClosed_singleton (free p g))
  let θ (x : PrimePlace L') := if x.1 ∈ Λ.good then M.frob x else Z'.real (Real.log x.1)
  have e p (g : p ∈ Λ.good) v : θ (p, v) = M.frob (p, v) := ite_eq_left g
  have m p : Measurable fun v => θ (p, v) := by
    by_cases g : p ∈ Λ.good <;> simp only [θ, g, ite_true, ite_false]
    exacts [M.measurable_frob.comp measurable_prodMk_left, measurable_const]
  have pos x : Z'.pos (θ x) = Real.log x.1 := by simp [θ, apply_ite, M.pos_frob]
  obtain ⟨C, -, a, b, c, d, f⟩ := exists_restrict M le Λ.eventually_good (measurable_from_prod_countable_right m) pos e
  have stab p (g : p ∈ Λ.good) := (per p (le g)).mono fun v h => h.trans (congrArg _ (e p g v).symm)
  have down p (g : p ∈ Λ.good) : ∀ᵐ v ∂placesOver S.Θ.primes p, ∀ u ∈ N.act.periods v, Z'.pos u = Real.log p → u = q (S.T.θ (p, v)) := by
    filter_upwards [free p g, S.E.period p] with v free per u m e
    exact div_eq_one.1 (free _ ((Maass.Legs.CoverPoint.place N v).periods.div_mem m (r.period per)) (by rw [Z'.pos_div, e, q.pos_hom, S.T.pos_θ, sub_self]))
  have up p (g : p ∈ Λ.good) := (stab p g).mono fun v h => h.ge (Subgroup.mem_zpowers _)
  refine ⟨{
    toLocal := Λ, lie := P.lie, c := R.curve, arithmetic := arithmetic R, D := _, ord_eq := S.spread.ord_eq R, θ, stab_eq := stab
    isConj p g := ae_mem R ((choice r).measurable p) (m p) (fun v => pos (p, v)) (down p g) (up p g)
      (SlidingFunctions.Curves.isClosed_isConj _).measurableSet ((t p g).mono fun _ => And.left)
    isPart p U u := ?_
    full := ⟨C, a, b, c.trans sites, d.trans K, f.trans energy⟩
    origin := ⟨L, _, ‹_›, S.ground.readings, R.ext, R.keeps, fun _ _ _ => R.const⟩ }, rfl, curve.symm⟩
  by_cases g : p ∈ Λ.good
  · exact isPart R ((choice r).measurable p) (m p) (fun v => pos (p, v)) (down p g) (up p g) u (S.T.isPart p (q.hom.continuous.measurable u))
  refine ⟨m p u, ?_⟩
  by_cases i : Z'.real (Real.log p) ∈ U
  · exact ⟨_, (R.ext.weak.primes S.Θ.primes).div_nonneg p, .of_forall fun _ => (indicator_of_mem (by simp [θ, g, i]) _).symm⟩
  · exact ⟨0, le_rfl, by simpa [θ, g, i] using Places.order_smul (V := (0 : L'.Div)) le_rfl (le_refl (0 : ℝ))⟩

theorem keeps_infinity (c : P'.c = P.c) (i : P'.ι = P.ι) : (P.HasInfinity → P'.HasInfinity) ∧ (Isolation.LegsAreBounded P → Isolation.LegsAreBounded P') := by
  obtain ⟨⟨⟩⟩ := P'
  dsimp only at c i
  subst c i
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, id⟩

theorem TrueClasses.weilAt {q : Z.Hom Z'} {Λ' R} (t : TrueClasses S Λ q) (h : S.HasClasses (.ofHom q) Λ') (lie : Z'.Lie)
    (w : WeilOn S.E.toCover (comap R q)) : ∃ E, ∀ᶠ p in cofinite, ∀ z, Λ.IsPower p z → WeilAt R E z := w.imp fun E w => by
  filter_upwards [w.2, eventually_isPower h lie, Λ.eventually_good, Λ'.eventually_good] with p w power g g' y ⟨r, pos, c⟩
  obtain ⟨v, ⟨a, -⟩, b⟩ := ((t p g).and (SlidingFunctions.Curves.ae_isConj S.T (.ofHom q) (h.good p g'))).exists
  obtain ⟨z, f, r, pos, rfl⟩ := (power y).1 ⟨r, pos, ((((h.cls p g').symm.trans b).trans a.symm).pow r).trans c⟩
  exact (weilAt_comap R q).1 (w z f r pos)

theorem exists_above (q : Z.Hom Z') (lie : Z'.Lie) {d} (π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ (Y : Flow) (_ : Linear Y) (r : Z.Hom Y) (f : Y.Hom Z'), q = f.comp r ∧ ∀ z, r z = 1 → π z = 1 := by
  obtain ⟨V, n, h⟩ := lie
  obtain ⟨W, m, k⟩ := lie_unitary d
  obtain ⟨_, f, lie, small⟩ := exists_lie_hom (inter_mem (q.1.continuous.tendsto' 1 1 (map_one q) n) (π.continuous.tendsto' 1 1 (map_one π) m))
  obtain ⟨Y, _, g, inj⟩ := exists_linear_of_lie lie
  have ker z (e : g.comp f z = 1) : f z = 1 := inj (e.trans (map_one g).symm)
  generalize g.comp f = r at ker
  have o : IsOpenMap r := r.1.1.isOpenMap_of_sigmaCompact r.surjective r.1.continuous
  obtain ⟨s, e : ∀ z, s (r z) = q z⟩ := LanglandsGroupTheory.exists_comp_of_ker r.1 (o.isQuotientMap r.1.continuous r.surjective) q.1
    fun z e => (h (f.1.1.ker.map q.1.1) (by rintro _ ⟨y, i, rfl⟩; exact (small y i).1)).le ⟨z, ker z e, rfl⟩
  exact ⟨Y, ‹_›, r, ⟨s, q.surjective.forall.2 fun z => ⟨_, e z⟩, r.surjective.forall.2 fun z => (congrArg Z'.pos (e z)).trans (by simp),
    fun t => r.map_real t ▸ (e _).trans (q.map_real t)⟩, DFunLike.ext _ _ fun z => (e z).symm,
    fun z e => (k (f.1.1.ker.map π.1) (by rintro _ ⟨y, i, rfl⟩; exact (small y i).2)).le ⟨z, ker z e, rfl⟩⟩

end FiniteCoverTheory.Join
