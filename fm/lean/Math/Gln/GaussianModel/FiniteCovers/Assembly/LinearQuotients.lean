import Gln.GaussianModel.FiniteCovers.Assembly.Defs
import Gln.GaussianModel.FiniteCovers.Assembly.RealRepresentations
import Gln.GaussianModel.FiniteCovers.Cells.LinearFlows

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations GaussianFoundations.Integers Filter Topology LanglandsGroupTheory

variable {Z Z' : Flow} (R : Rep Z') (q : Z.Hom Z')

def comap : Rep Z where
  H := R.H.comap q.1.1 q.1.continuous
  d := R.d
  ρ := R.ρ.comp (Automorphic.Tower.restrict q.1 R.H.1)
  ρ_real t h := (congrArg R.ρ (Subtype.ext (q.map_real t))).trans (R.ρ_real t (q.map_real t ▸ h))
  a := R.a

theorem theta_comap (z) : (comap R q).Θ z = R.Θ (q z) := by
  unfold Rep.Θ; rw [q.pos_map]; rfl

theorem tr_comap (z) : (comap R q).tr z = R.tr (q z) := congrArg Matrix.trace (theta_comap R q z)

theorem charpoly_comap (z) : ((comap R q).Θ z).charpoly = (R.Θ (q z)).charpoly := congrArg Matrix.charpoly (theta_comap R q z)

theorem isAlgebraic_comap {ι} : (comap R q).IsAlgebraic ι ↔ R.IsAlgebraic (q.1.comp ι) := by
  simp only [isAlgebraic_iff, tr_comap, q.surjective.forall, map_mul, map_inv]; rfl

theorem lie_unitary (d : ℕ) : Galois.NoSmallSubgroups (Matrix.unitaryGroup (Fin d) ℂ) := Motives.Local.noSmall_unitary

theorem exists_comap (R : Rep Z) (through : Automorphic.Tower.Through (G := R.H.1) q.1.1 R.ρ) : ∃ R', R = comap R' q := by
  obtain ⟨H, d, ρ, real, a⟩ := R
  have o : IsOpenMap q := q.1.1.isOpenMap_of_sigmaCompact q.surjective q.1.continuous
  obtain ⟨H', rfl⟩ : ∃ H' : OpenSubgroup Z', H = H'.comap q.1.1 q.1.continuous :=
    ⟨⟨H.1.map q.1.1, o _ H.isOpen⟩, OpenSubgroup.ext fun z => ⟨fun m => ⟨z, m, rfl⟩, fun ⟨y, m, e⟩ => (through ⟨y, m⟩ z e).1⟩⟩
  obtain ⟨ρ', e⟩ := exists_comp_of_ker (Automorphic.Tower.restrict q.1 H'.1)
    ((o.isQuotientMap q.1.continuous q.surjective).restrictPreimage_isOpen H'.isOpen) ρ fun g h =>
      (through 1 g ((map_one _).trans (congrArg Subtype.val h).symm)).2.trans (map_one ρ)
  obtain rfl : ρ'.comp (Automorphic.Tower.restrict q.1 H'.1) = ρ := DFunLike.ext _ _ e
  exact ⟨⟨H', d, ρ', fun t h => (congrArg ρ' (Subtype.ext (q.map_real t).symm)).trans (real t (show q _ ∈ H' by rwa [q.map_real])), a⟩, rfl⟩

theorem exists_quotient (R : Rep Z) {d} (π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ (Z' : Flow) (_ : Linear Z') (q : Z.Hom Z') (R' : Rep Z'), R = comap R' q ∧ ∀ z, q z = 1 → π z = 1 := by
  obtain ⟨V, n, h⟩ := Automorphic.Tower.exists_through (G := R.H.1) R.H.isOpen R.ρ (lie_unitary _)
  obtain ⟨W, m, k⟩ := lie_unitary d
  obtain ⟨Y, f, lie, small⟩ := exists_lie_hom (inter_mem n (π.continuous.tendsto' 1 1 (map_one π) m))
  obtain ⟨Z', _, g, inj⟩ := exists_linear_of_lie lie
  have ker z (e : g.comp f z = 1) : f z = 1 := inj (e.trans (map_one g).symm)
  obtain ⟨R', e⟩ := exists_comap (g.comp f) R (h _ fun z e => (small z (ker z e)).1)
  exact ⟨Z', ‹_›, _, R', e, fun z e => (k (f.1.1.ker.map π.1) (by rintro _ ⟨y, i, rfl⟩; exact (small y i).2)).le ⟨z, ker z e, rfl⟩⟩

variable {L : Lin} [World L]

def WeilAt (R : Rep Z) (E : Subfield ℂ) (z : Z) : Prop :=
  R.tr z ∈ E ∧ ∀ α ∈ (R.Θ z).charpoly.roots, IsIntegral ℤ α ∧ ∀ α' ∈ (minpoly ℚ α).aroots ℂ, ‖α'‖ = ‖α‖

def WeilOn {Θ : Integers.Theta L} (N : Cover Θ Z) (R : Rep Z) : Prop :=
  ∃ E : Subfield ℂ, NumberField E ∧ ∀ᶠ p in cofinite, ∀ z, IsFrobenius N p z → ∀ r > 0, WeilAt R E (z ^ (r : ℕ))

theorem weilAt_comap {E z} : WeilAt (comap R q) E z ↔ WeilAt R E (q z) := by rw [WeilAt, tr_comap, charpoly_comap]; rfl

variable [Sheaves L] [Places L] {S : Stage L Z} {Λ : Local Z'} {R q}

variable (S Λ) in
def TrueClasses (q : Z → Z') : Prop := ∀ p ∈ Λ.good, ∀ᵐ v ∂placesOver S.Θ.primes p,
  IsConj (Λ.cls p) (q (S.T.θ (p, v))) ∧ ∀ u ∈ S.E.act.periods v, Z.pos u = 0 → q u = 1

theorem eventually_isPower (h : S.HasClasses (.ofHom q) Λ) (lie : Z'.Lie) :
    ∀ᶠ p in cofinite, ∀ y, Λ.IsPower p y ↔ ∃ z, IsFrobenius S.E.toCover p z ∧ ∃ r > 0, q (z ^ (r : ℕ)) = y := by
  have := S.ground.large
  filter_upwards [Λ.eventually_good, S.eventually_inClass, eventually_conj S.E.toCover q.1 lie] with p good ⟨θ, ⟨g, i⟩, frob⟩ conj y
  have e : q (_ * _) = 1 := h.good p good _ i
  have c : IsConj (Λ.cls p) (q θ) := (h.cls p good).symm.trans (isConj_iff.2 ⟨q g, by rwa [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul, map_inv] at e⟩)
  refine ⟨fun ⟨r, pos, k⟩ => ?_, ?_⟩
  · obtain ⟨x, e⟩ := q.surjective.exists.1 (isConj_iff.1 ((c.symm.pow r).trans k))
    exact ⟨_, frob.conj x, r, pos, by simpa [conj_pow] using e⟩
  · rintro ⟨z, f, r, pos, rfl⟩
    obtain ⟨x, e : q z = q _⟩ := conj θ z frob f
    exact ⟨r, pos, map_pow q z r ▸ (c.trans (isConj_iff.2 ⟨q x, by simp [e]⟩)).pow r⟩

theorem weilOn_comap (h : S.HasClasses (.ofHom q) Λ) (lie : Z'.Lie) (w : R.IsWeil Λ) : WeilOn S.E.toCover (comap R q) := by
  obtain ⟨E, n, tr⟩ := w.rational
  refine ⟨E, n, ?_⟩
  filter_upwards [Λ.eventually_good, w.pure, eventually_isPower h lie] with p good pure power z f r pos
  have k := (power _).2 ⟨z, f, r, pos, rfl⟩
  exact (weilAt_comap R q).2 ⟨tr p good _ k, fun α m => ⟨w.integral p good _ k α m, pure _ k α m⟩⟩

theorem WeilOn.exists_local (w : WeilOn S.E.toCover (comap R q)) (lie : Z'.Lie) (ι : ℂˣ →ₜ* Z') (pos : ∀ u, Z'.pos (ι u) = Real.log (‖u.1‖ ^ 2)) :
    ∃ Λ, S.HasClasses (.ofHom q) Λ ∧ Λ.ι = ι ∧ R.IsWeil Λ := by
  obtain ⟨E, n, w⟩ := w
  have good : ∀ᶠ p in cofinite, ∀ u ∈ S.T.inertia p, q u = 1 := by
    obtain ⟨V, m, k⟩ := lie
    exact (SlidingFunctions.Packets.inertia_small S.T (q.1.continuous.tendsto' 1 1 (map_one q) m)).mono fun p l u i =>
      (k ((S.T.inertia p).map q.1.1) (Set.image_subset_iff.2 l)).le ⟨u, i, rfl⟩
  let Λ : Local Z' := ⟨{p | ∀ u ∈ S.T.inertia p, q u = 1}, good, fun p => q (S.T.cls p), by simp [S.T.pos_cls], ι, pos⟩
  have h : S.HasClasses (.ofHom q) Λ := ⟨q.map_real, fun _ => id, fun _ _ => .refl _⟩
  have all : ∀ᶠ p in cofinite, p ∈ {p ∈ Λ.good | ∀ y, Λ.IsPower p y → WeilAt R E y} := by
    filter_upwards [good, w, eventually_isPower h lie] with p good w power
    exact ⟨good, fun y k => have ⟨z, f, r, pos, e⟩ := (power y).1 k; e ▸ (weilAt_comap R q).1 (w z f r pos)⟩
  exact ⟨{ Λ with good := _, eventually_good := all }, ⟨h.real, fun _ => And.left, fun _ _ => .refl _⟩, rfl, ⟨E, n, fun _ g y k => (g.2 y k).1⟩,
    fun _ g y k α m => ((g.2 y k).2 α m).1, all.mono fun _ g y k α m => ((g.2 y k).2 α m).2⟩

end FiniteCoverTheory.Join
