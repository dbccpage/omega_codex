import Gln.GaussianModel.FiniteCovers.Assembly.CoverTheorems

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology LanglandsGroupTheory FiniteCoverTheory.Statement
open Maass.Legs (CoverPoint Restricts ConstantOrbits)
open GaussianFoundations.Motives (GalQ)

variable {L L' Ω : Lin} [World L] [World L'] [Tensor Ω] {Θ : Integers.Theta L} {Y Z : Flow} {N : Cover Θ Z} {M : Cover Θ Y} {p : Nat.Primes}

theorem exists_linear_kernel (f : Z →ₜ* Y) (pos : ∀ z, Y.pos (f z) = Z.pos z) (lie : Y.Lie) :
    ∃ (Z' : Flow) (_ : Linear Z') (q : Z.Hom Z'), ∀ z, q z = 1 ↔ f z = 1 := by
  obtain ⟨Y', _, g, inj⟩ := exists_linear_of_lie lie
  obtain ⟨Z', _, q, ker⟩ := exists_linear ((Linear.π.comp g.1).comp (f.comp ⟨Z.phase, Z.continuous_phase⟩)) fun t =>
    show Linear.π (g (f (Z.phase _))) = 1 by simp [Z.phase_apply, Z.real_neg]
  refine ⟨Z', ‹_›, q, fun z => (ker z).trans ⟨fun ⟨p, (e : Linear.π (g (f (Z.phase z))) = 1)⟩ => inj (dist_eq_zero.1 ?_), fun e => ?_⟩⟩
  · rw [Z.phase_apply, p, neg_zero, Z.real_zero, one_mul] at e
    simp [Linear.dist_eq, e, pos, p]
  · have p : Z.pos z = 0 := by rw [← pos, e, Y.pos_one]
    exact ⟨p, show Linear.π (g (f (Z.phase z))) = 1 by simp [Z.phase_apply, p, e]⟩

theorem ae_hasLength [Sheaves L] [Places L] (S : Stage L Z) (p : Nat.Primes) : ∀ᵐ v ∂placesOver S.Θ.primes p,
    Z.HasLength (CoverPoint.place S.E.toCover v).periods (Real.log p) := by
  obtain ⟨M, b, res⟩ := S.ground.belongsTo S.E (.ofHom Z.toLine) Flow.line.lie
  filter_upwards [b.periods p (((S.ground.old S.E).good_iff _ _ p).2 fun u m => Flow.line.ext (by simpa using! S.T.pos_inertia p u m)), S.E.period p]
    with v e per
  refine ⟨Crossings.log_pos p, ⟨_, per, S.T.pos_θ _⟩, fun u per => ?_⟩
  have : Z.toLine u ∈ M.act.periods v := fun ι _ X m => (congrArg _ ((res ι X).2 m u)).trans (per ι X ((res ι X).1.1 m).1)
  obtain ⟨n, k⟩ := Subgroup.mem_zpowers_iff.1 (e.le this)
  exact ⟨n, by rw [← Z.toLine.pos_map, ← k, Flow.pos_zpow, Motives.Curve.pos_frob]⟩

variable [Integers.Large L] [Integers.Large L']

theorem unramified (h : IsGood M p) (y : CoverPoint M Ω) (l : Y.HasLength y.periods (Real.log p)) : y.Unramified := fun u m pos => by
  obtain ⟨_, _, x, k, free⟩ := h
  obtain ⟨g, e⟩ := x.exists_conj y k free l
  simpa [mul_assoc, inv_mul_eq_one] using free (g⁻¹ * u * g) ((e _).2 (by simpa [mul_assoc])) (by simp [Y.pos_mul, pos])

theorem isConj_of_good (h : IsGood M p) {z z'} (f : IsFrobenius M p z) (f' : IsFrobenius M p z') : IsConj z z' := by
  obtain ⟨_, _, x, m, l⟩ := f.point
  obtain ⟨_, _, y, n, k⟩ := f'.point
  obtain ⟨g, e⟩ := x.exists_conj y l (unramified h x l) k
  exact isConj_iff.2 ⟨g, inv_mul_eq_one.1 (unramified h y k _ (mul_mem (inv_mem ((e z).1 m)) n) (by simp [Y.pos_mul, f.pos, f'.pos]))⟩

theorem exists_point {φ : Ext L L'} {N'} (e : Enlarges N φ N') (x : CoverPoint N' Ω) (l : Z.HasLength x.periods (Real.log p)) :
    ∃ y : CoverPoint N Ω, x.periods ≤ y.periods ∧ Z.HasLength y.periods (Real.log p) := by
  obtain ⟨z, m, pos⟩ := l.mem
  let y : CoverPoint N Ω := x.comp (.ofPEmb (φ.toPartialRankEmbedding _) N.act.constants_le fun g X _ => φ.map_perm g X) (fun _ _ _ => φ.neutral_iff.2)
    fun _ _ X a => e.field_eq.ge (SubField.sup_right ⟨X, a, rfl⟩)
  have period : x.periods ≤ y.periods := fun z m ι _ X a => (congrArg (x ·) (e.act z a)).symm.trans (m ι _ (e.field_eq.ge (SubField.sup_right ⟨X, a, rfl⟩)))
  let K := (Θ.map φ.weak).cover
  have act u {X : L.Sub Unit} (a : Θ.field X) : K.act u (φ X) = φ (Θ.cover.act u X) := Absolute.act_ext K.toAbove u a
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out K
  obtain ⟨v, length, -⟩ := Maass.Legs.Frozen.exists_place (Motives.GaloisCurveConstruction.arithmetic R) p
  obtain ⟨X, a, u, ne⟩ := Group.exists_moves (Θ := Θ) (Motives.GaloisCurveConstruction.arithmetic R) (R.ext.comp φ)
    (fun _ a => ⟨R.alg (Absolute.theta_mem a), fun u => (R.tr_ext (Absolute.theta_mem a) u).trans (congrArg (R.ext ·) (act u a))⟩) length
  obtain ⟨g, meet⟩ := ConstantOrbits.meet _ x.base (Group.hasLength_point R length) (CoverPoint.unramified_line _) (x.hasLength_base l)
  have b := Θ.cover.act.mem g⁻¹ a
  refine ⟨y, period, hasLength_of_moves (u := Z.real (Flow.line.pos u)) pos y (period m) b fun same => ne ?_⟩
  rw [N.apply_eq Θ.cover.toAbove (u' := u) (Z.pos_real _) b, Θ.cover.act.apply_apply _ _ a, mul_comm'] at same
  have key u : ∃ C, Neutral C ∧ Places.val v (R.ext (φ (Θ.cover.act (u * g) X))) = Places.val v (R.ext C) ∧ y (Θ.cover.act u X) = x C := by
    have b := Θ.cover.act.mem u a
    rw [Θ.cover.act.mul_apply _ _ a, ← act g b]; exact meet _ _ (Absolute.theta_mem b)
  obtain ⟨C, c, h, k⟩ := key (u * g⁻¹)
  obtain ⟨C', c', h', k'⟩ := key g⁻¹
  obtain rfl := (x.const.eq_iff c c').1 (k.symm.trans (same.trans k'))
  simpa [Θ.cover.act.one_apply a] using h.trans h'.symm

theorem exists_trueFrobenius [Sheaves L] [Places L] (h : Equipped L) (abs : IsAbsolute N) : ∃ M : Cover Θ (.prod GalQ), Motives.TrueFrobenius M := by
  obtain ⟨_, _, _, _, S, -, m, -⟩ := exists_stage h abs
  let q : Motives.Onto Z (.prod GalQ) := ⟨ContinuousMonoidHom.prod ⟨Z.posHom, Z.continuous_pos⟩ S.T.galois, fun y => by
    obtain ⟨z, e⟩ := S.T.surjective (Flow.snd GalQ y)
    exact ⟨Z.real ((Flow.prod GalQ).pos y - Z.pos z) * z, Flow.prod_ext (show Z.pos _ = _ by simp [Z.pos_mul, Z.pos_real])
      (show S.T.galois _ = _ by rw [map_mul, SlidingFunctions.Packets.galois_real, one_mul, e])⟩, fun _ => rfl⟩
  obtain ⟨M, r⟩ := Motives.GaloisCurveConstruction.exists_quotient N q
  refine ⟨M, fun U n => ?_⟩
  obtain ⟨V, n, mul⟩ := exists_nhds_one_split n
  obtain ⟨Y, π, lie, small⟩ := exists_lie_hom (S.T.galois.continuous.tendsto' 1 1 (map_one S.T.galois) n)
  filter_upwards [likely_isFrobenius N, likely_period_unique N π.1 lie, tendsto_fst_likely.eventually (eventually_galois m n)]
    with x ⟨⟨z, per, pos⟩, frob⟩ unique gal
  refine (gal z (frob z per pos)).imp fun σ => .imp_right fun near y i e => ?_
  obtain ⟨u, k, rfl⟩ := r.lift i
  have same : π z = π u := unique z per u k (pos.trans e.symm)
  show σ⁻¹ * S.T.galois u ∈ U
  simpa [mul_assoc] using mul _ near (S.T.galois _) (small (z⁻¹ * u) (by simp [same]))

theorem exists_stage_above (h : Equipped L) (M : Cover Θ Y) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (Z : Flow) (S : Stage L' Z) (f : Motives.Onto Z Y), Equipped L' ∧
      ∀ ⦃p : Nat.Primes⦄ ⦃Ω : Lin⦄ [Tensor Ω] (x : CoverPoint S.E.toCover Ω), Z.HasLength x.periods (Real.log p) →
        ∃ y : CoverPoint M Ω, (∀ u ∈ x.periods, f u ∈ y.periods) ∧ Y.HasLength y.periods (Real.log p) := by
  obtain ⟨L', _, _, _, φ, D, keeps, _, _, s⟩ := SteinbergRankThree.Full.exists_spread_keeps Θ Integers.Large.swaps
  have := (h.map φ).readings
  obtain ⟨M', e⟩ := exists_enlarges M keeps.slopes
  obtain ⟨Z, N, abs⟩ := CountablyMany.exists_absolute (Θ.map φ.weak)
  obtain ⟨f, r⟩ := abs.exists_restricts M'
  obtain ⟨M₀, t⟩ := exists_trueFrobenius (h.map φ) abs
  obtain ⟨Θ', F, same, spread, ground, ext⟩ := exists_spread_ground s t
  obtain ⟨⟨N', Fr, _, _, _⟩, rfl, -⟩ := ext N (Motives.GaloisCurveConstruction.exists_restricts N M₀ (abs.le M₀)).choose_spec
  refine ⟨L', _, _, _, Z, ⟨Θ', F, ground, ⟨same.cover N, Fr, ‹_›, ‹_›, ‹_›⟩, by rw [same.field]; exact abs, spread, ‹_›⟩,
    ⟨f, r.surjective, r.pos_eq⟩, h.map φ, fun p Ω _ x l => ?_⟩
  obtain ⟨y, k, per⟩ := exists_point_below r x l
  exact (exists_point e y k).imp fun _ => .imp_left fun le u m => le (per u m)

variable [FiniteCoverConverse.HasInfinite]

theorem setting : Covers.Setting where
  world := exists_equipped
  closure := CountablyMany.exists_absolute
  infinite {_ _ _ Θ _} M h := by
    obtain ⟨Z, N, abs⟩ := CountablyMany.exists_absolute Θ
    obtain ⟨_, _, _, _, S, -, m, -⟩ := exists_stage h abs
    exact ⟨_, ((FiniteCoverConverse.HasInfinite.out S).choose_spec.map m).map (.of_restricts (abs.exists_restricts M).choose_spec)⟩
  good M lie := (eventually_unramified M (.id _) lie).mono fun p h =>
    have ⟨Ω, _, x, _, l⟩ := (isFrobenius_frob M p).point; ⟨Ω, _, x, l, h x l⟩
  frobenius := exists_frobenius
  labels _ _ _ _ _ _ _ h abs _ F _ _ := by
    obtain ⟨_, _, _, _, S, -, m, named⟩ := exists_stage h abs
    have := S.ground.large
    obtain ⟨k, _, ⟨e⟩⟩ := exists_subfield F
    exact ⟨⟨(named F k e).choose.comap (symm_id m) Function.surjective_id⟩, fun Λ => ⟨Λ.eventually_exists, fun _ ρ => exists_eigenvalues ρ⟩⟩

theorem goodPrimes [FiniteCoverConverse.NoLegs] [FiniteCoverConverse.EveryPrime] : Covers.GoodPrimes := fun L _ _ Θ Y M ι H d a ρ h lie i o w => by
  obtain ⟨L', _, _, _, Z, S, f, equipped, points⟩ := exists_stage_above h M
  have := S.ground.large
  have down {p z} (k : IsFrobenius S.E.toCover p z) : IsFrobenius M p (f z) :=
    have ⟨Ω, _, x, m, l⟩ := k.point; ⟨(f.pos_hom z).trans k.pos, Ω, _, (points x l).imp fun _ => .imp_left (· z m)⟩
  obtain ⟨ι', i'⟩ := FiniteCoverConverse.HasInfinite.out S
  obtain ⟨g, conj⟩ := i.exists_conj (i'.map (.of_exists (f := f.hom) f.pos_hom (.of_forall fun p => ⟨_, isFrobenius_frob _ p, down (isFrobenius_frob _ p)⟩)))
  let π : Unitary (H.comap f.hom.1) d := ρ.comp (Automorphic.Tower.restrict f.hom H)
  replace o : IsOpen (H.comap f.hom.1 : Set Z) := o.preimage f.hom.continuous
  replace w : HasWeight ι' π a := fun y => (w (f y * g)).imp fun _ => .imp_right <| forall_imp fun u ⟨x, e, tr⟩ => by
    refine ⟨⟨_, conj_mem o (ι'.comp toWeil) y u⟩, rfl, .trans (congrArg (fun x => _ * (ρ x).1.trace) (Subtype.ext ?_)) tr⟩
    have : f.hom (ι' (toWeil u)) = _ := conj u
    show f.hom (y * ι' (toWeil u) * y⁻¹) = x
    simp [e, this, mul_assoc]
  have s : Still π := noFlow equipped (N := S.E.toCover) S.absolute i' _ _ _ _ o w
  obtain ⟨Z', _, q, ker⟩ := exists_linear_kernel f.hom f.pos_hom lie
  obtain ⟨R, eq⟩ := exists_comap q (toRep o s a) fun x u (e : q x = q u) =>
    have k : f.hom x = f.hom u := by simpa [e, inv_mul_eq_one] using ker (x.1⁻¹ * u)
    ⟨show f.hom u ∈ H from k ▸ x.2, congrArg ρ (Subtype.ext k.symm)⟩
  let Λ : Local Z' := ⟨{p | IsGood M p}, setting.good M lie, fun p => q (frob S.E.toCover p), fun p => (q.pos_map _).trans (isFrobenius_frob _ p).pos,
    q.1.comp (ι'.comp toWeil), fun u => (q.pos_map _).trans (i'.pos_toWeil u)⟩
  have true : TrueClasses S Λ q := fun p good => by
    filter_upwards [ae_hasLength S p, S.E.period p] with v l per
    obtain ⟨y, le, k⟩ := points _ l
    refine ⟨?_, fun u m pos => (ker u).2 (unramified good y k _ (le u m) ((f.pos_hom u).trans pos))⟩
    obtain ⟨x, e⟩ := f.surjective.exists.1 (isConj_iff.1 (isConj_of_good good (down (isFrobenius_frob _ p)) (down ⟨S.T.pos_θ (p, v), _, _, .place _ v, per, l⟩)))
    have := (ker (x * frob S.E.toCover p * x⁻¹ / S.T.θ (p, v))).2 (by simpa [div_eq_one] using e)
    exact isConj_iff.2 ⟨q x, by simpa [div_eq_one] using this⟩
  refine (FiniteCoverConverse.EveryPrime.out i' true rfl ((isAlgebraic_comap R q).1 (eq ▸ (isAlgebraic_toRep i' o s).2 w))).imp fun E => .imp_right ?_
  intro all p θ n x good frobenius pos pow
  obtain ⟨y, e⟩ := f.surjective.exists.1 (isConj_iff.1 (isConj_of_good good (down (isFrobenius_frob _ p)) frobenius))
  let z := y * frob S.E.toCover p * y⁻¹
  obtain ⟨_, m⟩ := x
  obtain rfl : _ = f.hom (z ^ n) := pow.trans (by simp [z, ← e])
  have size : size a (z ^ n) = √p ^ (a * n) := by rw [size_pow, size_conj, size_eq (mod_cast p.2.pos) (isFrobenius_frob _ p).pos, pow_mul]
  have := charpoly_of_weilAt (R := toRep o s a) (E := E) (z := z ^ n) m fun r l => by
    rw [eq, weilAt_comap, ← pow_mul, map_pow]
    exact all p good _ ⟨_, mul_pos pos l, .pow _ (isConj_iff.2 ⟨q y, by simp [z, Λ]⟩)⟩
  rwa [theta_of_mem (toRep o s a) m, show Join.size (toRep o s a).a _ = _ from size] at this

end FiniteCoverTheory.Join
