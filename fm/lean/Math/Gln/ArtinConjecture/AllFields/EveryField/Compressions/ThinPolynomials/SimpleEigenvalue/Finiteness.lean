import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.SimpleEigenvalue.ComplementaryConstituents
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.SeparationDefs
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.LocalRings
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials.SimpleEigenvalueOperator
open IsLocalRing Polynomial
open MonoidAlgebra (single)
variable {P : Type*} [Monoid P] {T R : Type} [CommRing T] [CommRing R] {v : P → R} {k : ℕ} (α : Fin k → P → P → R)

theorem finite_alg [IsNoetherianRing T] [Algebra T R] (h : ∀ f, ∃ t : Fin k → T, ∀ a b, v (a * f * b) = ∑ i, t i • α i a b) :
    Module.Finite R (_ ⧸ ann (ev v)) ∧ ∀ f : P, ∃ Q : T[X], Q.Monic ∧ aeval (single f 1) (Q.map (algebraMap T R)) ∈ ann (ev v) := by
  let π := Ideal.Quotient.mkₐ R (ann (ev v))
  obtain ⟨j, hj⟩ : ∃ j : (_ ⧸ ann (ev v)) →ₗ[R] P → P → R, ∀ F a b, j (π F) a b = ev (fun f => v (a * f * b)) F :=
    ⟨((ann (ev v)).restrictScalars R).liftQ (.pi fun a => .pi fun b => ev fun f => v (a * f * b)) fun _ m => funext₂ (mem_ann.1 m), fun _ _ _ => rfl⟩
  have su : Function.Surjective π := Ideal.Quotient.mk_surjective
  have inj : Function.Injective j := (injective_iff_map_eq_zero j).2 <| su.forall.2 fun F z =>
    Ideal.Quotient.eq_zero_iff_mem.2 (mem_ann.2 fun a b => by rw [← hj, z]; rfl)
  let M := MonoidHom.mrange (π.toRingHom.toMonoidHom.comp (MonoidAlgebra.of R P))
  have fg : (Submodule.span T (SetLike.coe M)).FG := by
    refine Submodule.fg_of_fg_map_injective (j.restrictScalars T) inj ((Submodule.fg_span (Set.finite_range α)).of_le ((Submodule.map_span_le ..).2 ?_))
    rintro _ ⟨f, rfl⟩
    obtain ⟨t, e⟩ := h f
    exact (Submodule.mem_span_range_iff_exists_fun T).2 ⟨t, funext₂ fun a b => .trans (by simp [e]) (hj (single f 1) a b).symm⟩
  refine ⟨?_, fun f => ?_⟩
  · obtain ⟨s, e⟩ := fg
    refine ⟨s, Submodule.eq_top_iff'.2 (su.forall.2 fun F => ?_)⟩
    induction F using MonoidAlgebra.induction_on with
    | of f => exact Submodule.span_subset_span T R _ (e.ge (Submodule.subset_span ⟨f, rfl⟩))
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | smul r _ a => rw [map_smul]; exact Submodule.smul_mem _ r a
  · obtain ⟨Q, mo, z⟩ := IsIntegral.of_mem_of_fg (Algebra.adjoin T (SetLike.coe M)) (by rwa [Algebra.adjoin_eq_span, M.closure_eq]) (π (single f 1))
      (Algebra.subset_adjoin ⟨f, rfl⟩)
    rw [← aeval_def, ← aeval_map_algebraMap R, aeval_algHom_apply] at z
    exact ⟨Q, mo, Ideal.Quotient.eq_zero_iff_mem.1 z⟩

theorem finite_of {y : T →+* R} (I : Ideal T) [IsNoetherianRing (T ⧸ I)] (l : ∀ a ∈ I, y a = 0)
    (h : ∀ f, ∃ t : Fin k → T, ∀ a b, v (a * f * b) = ∑ i, y (t i) * α i a b) :
    Module.Finite R (_ ⧸ ann (ev v)) ∧ ∀ f : P, ∃ Q : T[X], Q.Monic ∧ aeval (single f 1) (Q.map y) ∈ ann (ev v) := by
  let := (Ideal.Quotient.lift I y l).toAlgebra
  refine (finite_alg (v := v) α fun f => let ⟨t, e⟩ := h f; ⟨fun i => Ideal.Quotient.mk I (t i), e⟩).imp_right fun H f => ?_
  obtain ⟨Q, mo, m⟩ := H f
  obtain ⟨Q, rfl, -, mo⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective Ideal.Quotient.mk_surjective Q) mo
  rw [Polynomial.map_map] at m
  exact ⟨Q, mo, m⟩

theorem exists_poly {Ω : Type*} [Ring Ω] {P : Subring Ω} (x : T →+* R) (val : Ω → R) {f : Ω →₀ T} (su : ∀ t ∈ f.support, t ∈ P)
    (th : Thin P val (f.mapRange x x.map_zero)) : ∃ F : MonoidAlgebra T P, ev (fun t : P => val t.1) (mp x F) = (f.sum fun t a => x a * val t) ∧
      (IsUnit (ev (fun t : P => val t.1) (mp x F)) → IsRankOneElement (ev fun t : P => val t.1) (mp x F)) := by
  obtain ⟨F, e⟩ : ∃ F : MonoidAlgebra T P, ∀ a b : P, ev (fun t : P => val t.1) (single a 1 * mp x F * single b 1) = f.sum fun t c => x c * val (a * t * b) :=
    ⟨∑ t ∈ f.support.attach, single ⟨t.1, su _ t.2⟩ (f t), fun a b => by rw [Finsupp.sum, ← f.support.sum_attach]; simp [Finset.mul_sum, Finset.sum_mul]⟩
  refine ⟨F, by simpa [← MonoidAlgebra.one_def] using e 1 1, fun u => slim_ev_of_rank_one_identity u fun a b => ?_⟩
  have := th a a.2 b b.2
  simp only [Finsupp.sum_mapRange_index, zero_mul, implies_true, ← P.coe_one, ← e] at this
  simpa only [← MonoidAlgebra.one_def, one_mul, mul_one] using this

variable [IsLocalRing R]

theorem nat_mem {p : ℕ} [Fact p.Prime] {𝔮 : Ideal R} (q : 𝔮.IsPrime) (m : (p : R) ∈ maximalIdeal R) (n : (p : R) ∉ 𝔮) (s : ℕ) (h : (s : R) ∈ 𝔮) : s = 0 := by
  by_contra ne
  have pr : p.Prime := Fact.out
  obtain ⟨e, t, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ne p pr.ne_one
  push_cast at h
  obtain ⟨a, b, E⟩ := (pr.coprime_iff_not_dvd.2 nd).cast (R := R)
  have := add_mem (Ideal.mul_mem_left _ a m) (Ideal.mul_mem_left _ b (le_maximalIdeal q.ne_top ((q.mem_or_mem h).resolve_left (mt (q.mem_of_pow_mem _) n))))
  exact this (E ▸ isUnit_one)

theorem exists_sub {w : T} {G Y m} (rb : IsRibbon w G Y) [IsNoetherianRing (T ⧸ G m)] {x : T →+* R} (c : (maximalIdeal R).comap x = Y) (k : RingHom.ker x = G m) :
    ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsLocalRing Λ) (_ : IsNoetherianRing Λ) (y : T →+* Λ) (φ : Λ →+* R), IsLocalHom φ ∧ Function.Injective φ ∧ φ.comp y = x ∧
      (maximalIdeal Λ).comap y = Y ∧ G m ≤ RingHom.ker y ∧ (∀ t, ∃ a b, IsUnit (y b) ∧ y b * t = y a) ∧ (∀ r ∈ maximalIdeal Λ, y w ∣ r) ∧ IsNilpotent (y w) := by
  obtain ⟨Λ, _, _, _, y, φ, g, inj, e⟩ := ParallelLoci.RegularCompressions.exists_sub rb c k rb.prime le_rfl
  have nil : IsNilpotent (y w) := ⟨m, by simpa using g.zero ((rb.pow_mul m 0 1).2 (rb.zero.ge trivial))⟩
  have hw (r) (h : r ∈ maximalIdeal Λ) : y w ∣ r := by
    obtain ⟨r, t, ht, rfl⟩ := g.assoc r
    obtain ⟨u, hu, s, e⟩ := rb.flat m r (rb.one.ge (by_contra fun n => h (ht.mul (g.unit.2 n))))
    exact ((g.unit.2 hu).dvd_mul_left.1 ⟨y s, by simpa [sub_eq_zero] using g.zero e⟩).mul_left t
  refine ⟨Λ, _, ‹_›, ‹_›, y, φ, ⟨fun r u => by_contra fun n => (nil.map φ).not_isUnit (isUnit_of_dvd_unit (_root_.map_dvd φ (hw r n)) u)⟩, inj, e, ParallelLoci.RegularCompressions.germ_comap g,
    fun _ => g.zero, fun t => ?_, hw, nil⟩
  obtain ⟨a, b, n, e⟩ := g.surj t
  exact ⟨a, b, g.unit.2 n, e⟩

end ArtinAllFields.EF.Rat.ThinPolynomials.SimpleEigenvalueOperator
