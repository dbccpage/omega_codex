import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.CurvePlacesDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Reduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ConjugateOnInvariants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.ClosedFieldFrame

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical
theorem exists_ringHom_fraction_extension_of_ker_eq {R L : Type} [CommRing R] [Field L] (l f : R →+* L) (fr : ∀ z : L, ∃ a b, l b ≠ 0 ∧ z * l b = l a) (h : ∀ a, f a = 0 ↔ l a = 0) :
    ∃ g : L →+* L, ∀ a, g (l a) = f a := by
  have : IsFractionRing l.range L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, b, n, e⟩ := fr z
    exact ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, eq_div_of_mul_eq n e⟩
  let f' : l.range →+* L := l.rangeRestrict.liftOfSurjective l.rangeRestrict_surjective ⟨f, fun a m => (h a).2 (congrArg Subtype.val m)⟩
  have e : ∀ a, f' (l.rangeRestrict a) = f a := fun a => RingHom.liftOfSurjective_comp_apply _ _ _ a
  have i : Function.Injective f' := (injective_iff_map_eq_zero _).2 fun x m => by
    obtain ⟨a, rfl⟩ := l.rangeRestrict_surjective x
    exact Subtype.ext ((h a).1 ((e a).symm.trans m))
  exact ⟨IsFractionRing.lift i, fun a => (IsFractionRing.lift_algebraMap i (l.rangeRestrict a)).trans (e a)⟩
theorem exists_decomposition_action_on_residue {K Ω L k : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω] [Field L] [CharZero L] [Field k] [Algebra k L]
    (R : Subring Ω) (hR : ∀ s : Ω ≃ₐ[K] Ω, ∀ x ∈ R, s x ∈ R) (l : R →+* L) (fr : ∀ z : L, ∃ a b, l b ≠ 0 ∧ z * l b = l a) (S : Set L)
    (h1 : ∀ z ∈ S ∪ Set.range (algebraMap k L), ∃ a : R, (∀ s : Ω ≃ₐ[K] Ω, s a = a) ∧ l a = z)
    (h2 : ∀ a : R, (∀ s : Ω ≃ₐ[K] Ω, s a = a) → l a ∈ Subfield.closure (S ∪ Set.range (algebraMap k L))) :
    ∃ (D : Subgroup (Ω ≃ₐ[K] Ω)) (φ : D →* (L ≃ₐ[k] L)), IsClosed (D : Set (Ω ≃ₐ[K] Ω)) ∧ (∀ s, s ∈ D ↔ ∀ a b : R, b.1 = s a → (l b = 0 ↔ l a = 0)) ∧
      (∀ (s : D) (a b : R), b.1 = s.1 a → l b = φ s (l a)) ∧ φ.range = fixingSubgroup _ S ∧ ∀ z, IsOpen {s | φ s z = z} := by
  let a : (Ω ≃ₐ[K] Ω) → R →+* R := fun s => (s : Ω →+* Ω).restrict R R (hR s)
  have am : ∀ s u x, a s (a u x) = a (s * u) x := fun s u x => rfl
  have a1 : ∀ x, a 1 x = x := fun x => rfl
  let D : Subgroup (Ω ≃ₐ[K] Ω) := {
    carrier := {s | ∀ x, l (a s x) = 0 ↔ l x = 0}
    one_mem' := fun _ => Iff.rfl
    mul_mem' := fun {s u} hs hu x => (hs (a u x)).trans (hu x)
    inv_mem' := fun {s} hs x => by rw [← hs, am, mul_inv_cancel, a1] }
  have un : ∀ g g' : L ≃ₐ[k] L, (∀ x, g (l x) = g' (l x)) → g = g' := fun g g' h => AlgEquiv.ext fun z => by
    obtain ⟨x, y, n, e⟩ := fr z
    rw [eq_div_of_mul_eq n e, map_div₀, map_div₀, h, h]
  have ex : ∀ s : D, ∃ g : L ≃ₐ[k] L, ∀ x, g (l x) = l (a s x) := fun s => by
    obtain ⟨g, hg⟩ := exists_ringHom_fraction_extension_of_ker_eq l (l.comp (a s)) fr s.2
    have su : Function.Surjective g := fun z => by
      obtain ⟨x, y, n, e⟩ := fr z
      refine ⟨l (a s⁻¹ x) / l (a s⁻¹ y), ?_⟩
      simp only [map_div₀, hg, RingHom.comp_apply, am, mul_inv_cancel, a1]
      exact (eq_div_of_mul_eq n e).symm
    refine ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective g ⟨g.injective, su⟩) fun c => ?_, hg⟩
    obtain ⟨x, m, e⟩ := h1 _ (.inr ⟨c, rfl⟩)
    rw [← e]
    exact (hg x).trans (congrArg l (Subtype.ext (m s)))
  choose f hf using ex
  let φ : D →* (L ≃ₐ[k] L) := MonoidHom.mk' f fun s u => un _ _ fun x => by
    rw [AlgEquiv.mul_apply, hf, hf, hf]; rfl
  refine ⟨D, φ, ?_, fun s => ⟨fun m x y e => by rw [show y = a s x from Subtype.ext e]; exact m x, fun m x => m x _ rfl⟩,
    fun s x y e => by rw [show y = a s x from Subtype.ext e]; exact (hf s x).symm, le_antisymm ?_ fun g m => ?_, fun z => ?_⟩
  · refine ⟨isOpen_iff_forall_mem_open.2 fun s m => ?_⟩
    obtain ⟨x, m⟩ := not_forall.1 m
    refine ⟨(fun u => s⁻¹ * u) ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[K] Ω) x.1), fun u o n => m ?_,
      (stabilizer_isOpen_of_isIntegral x.1).preimage (continuous_const.mul continuous_id), by simp⟩
    have o : a (s⁻¹ * u) x = x := Subtype.ext o
    have : a u x = a s x := by conv_rhs => rw [← o, am, mul_inv_cancel_left]
    rw [← this]; exact n x
  · rintro _ ⟨s, rfl⟩ ⟨z, m⟩
    obtain ⟨x, o, rfl⟩ := h1 z (.inl m)
    exact (hf s x).trans (congrArg l (Subtype.ext (o s)))
  · have k : Subfield.closure (S ∪ Set.range (algebraMap k L)) ≤ RingHom.eqLocusField (g : L →+* L) (RingHom.id _) := Subfield.closure_le.2 (by
      rintro _ (h | ⟨c, rfl⟩)
      exacts [m ⟨_, h⟩, g.commutes _])
    obtain ⟨s, hs⟩ := A.homs_conjugate_of_agree_on_invariants R hR l ((g : L →+* L).comp l) fun x o => k (h2 x o)
    have hs : ∀ x, g (l x) = l (a s x) := hs
    exact ⟨⟨s, fun x => by rw [← hs, map_eq_zero]⟩, un _ _ fun x => (hf _ x).trans (hs x).symm⟩
  · obtain ⟨x, y, n, e⟩ := fr z
    refine Subgroup.isOpen_mono (H₁ := (MulAction.stabilizer (Ω ≃ₐ[K] Ω) x.1 ⊓ MulAction.stabilizer (Ω ≃ₐ[K] Ω) y.1).subgroupOf D)
      (H₂ := (MulAction.stabilizer (L ≃ₐ[k] L) z).comap φ) (fun s m => ?_)
      (((stabilizer_isOpen_of_isIntegral x.1).inter (stabilizer_isOpen_of_isIntegral y.1)).preimage continuous_subtype_val)
    change f s z = z
    rw [eq_div_of_mul_eq n e, map_div₀, hf, hf, show a s x = x from Subtype.ext m.1, show a s y = y from Subtype.ext m.2]
theorem lineField_of_invariantValuesFiniteType : CurveIntegralElementsPointsPlaces → LF → InvariantValuesFiniteType → RationalPointProperties → LineField₂ := by
  intro cl lf bd pts p _ Y Z W P i hP
  have := uncountable_algebraic_closure (p := p)
  have := charZero_ambient_field W
  have : CharZero W.F := (algebraMap W.F W.Ω).charZero
  have : IsAlgClosure W.F W.Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois W.F W.Ω := inferInstance
  obtain ⟨L, _, _, _, l, hk, tb, hr, fr⟩ := lf (Qb p) W.d W.Ω W.t W.tb P i hP
  let _ : Algebra ℚ_[p] L := ((algebraMap (Qb p) L).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (Qb p) L).injective
  have hd : Algebra.trdeg (Qb p) L = 1 := by simpa using tb.cardinalMk_eq_trdeg.symm
  have tr : Transcendental (Qb p) (l (tA _ _ i)) := tb.1.transcendental 0
  obtain ⟨c1, c2, -⟩ := cl p (frameOfTrdegOne p L hd) Y.odd _ tr
  obtain ⟨S, s1, s2⟩ := bd p Y Z W L l
  have hR : ∀ s : W.Ω ≃ₐ[W.F] W.Ω, ∀ x ∈ (CoordinateIntegralClosure (Qb p) W.t).toSubring, s x ∈ (CoordinateIntegralClosure (Qb p) W.t).toSubring := fun s => by
    obtain ⟨e, rfl⟩ := W.con.2.1 s
    exact ((pts (Qb p) W.d W.Ω W.t W.tb).2.1 (W.π e) (Z.pr e) (m_t W _) (W.pr e)).1
  obtain ⟨D, φ, d1, d2, d3, d4, d5⟩ := exists_decomposition_action_on_residue (k := ℚ_[p]) _ hR l.toRingHom fr (insert (l (tA _ _ i)) (l '' S)) (by
    rintro _ ((rfl | ⟨a, m, rfl⟩) | ⟨c, rfl⟩)
    · exact ⟨tA _ _ i, fun s => m_t W s i, rfl⟩
    · exact ⟨a, (InfiniteGalois.mem_range_algebraMap_iff_fixed _).1 (s1 a m), rfl⟩
    · refine ⟨algebraMap (Qb p) (CoordinateIntegralClosure (Qb p) W.t) (algebraMap _ _ c), (InfiniteGalois.mem_range_algebraMap_iff_fixed _).1 ?_, l.commutes _⟩
      have : algebraMap (Qb p) W.Ω (algebraMap _ _ c) ∈ (algebraMap W.F W.Ω).fieldRange := W.gen ▸ Subfield.subset_closure (.inr ⟨c, rfl⟩)
      exact this) fun a m => Subfield.closure_mono (by
        rintro _ (h | ⟨c, rfl⟩)
        exacts [.inl (.inr h), .inr ⟨c, (l.commutes _).symm⟩]) (s2 a ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 m))
  refine ⟨frameOfTrdegOne p L hd, l, hk, tr, fun z => hr ▸ c1 z, fun x hx => ?_, D, φ, _, d1, by rw [← hk]; exact d2, d3, (S.finite_toSet.image l).insert _, .inl rfl, d4, d5⟩
  let l' : CoordinateIntegralClosure (Qb p) W.t →ₐ[Qb p] CoordinateIntegralClosure (Qb p) ![l (tA _ _ i)] := l.codRestrict _ fun a => hr ▸ ⟨a, rfl⟩
  have su : Function.Surjective l' := fun z => by
    obtain ⟨a, e⟩ : z.1 ∈ l.range := hr.ge z.2
    exact ⟨a, Subtype.ext e⟩
  obtain ⟨V, v1, v2⟩ := c2 (l'.liftOfSurjective su x fun a m => hx a (hk ▸ congrArg Subtype.val m))
  exact ⟨V, v1, fun a => (AlgHom.liftOfSurjective_apply _ _ _ _ a).symm.trans (v2 (l' a))⟩
end ProPGrothendieck.SurfaceActionLimitTower.M
