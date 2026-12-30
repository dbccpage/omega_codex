import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.ToricCharacterSums
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TestFunctions.LargestPole
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.SlopeDecomposition.DegreeCharacter
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
open HE HR DegreeCharacterDensity
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [hp : Fact C.p.Prime] {S : ValuationSubringSet K}
theorem charP_cl_of_ok (h : IsAdmissibleCurveCoordinates C ka S) : CharP (Cl K) C.p := have := (chr h).2.1; TestFunctionExceptionalSet.cp
theorem exists_residue_ringHom_mem_constants (h : IsAdmissibleCurveCoordinates C ka S) (s : ValuationSubring (Cl K)) (hs : s ≠ ⊤) : ∃ r : s →+* Cl K, (∀ x, r x ∈ kSet (K := K) C.p ∧ s.valuation (x - r x) < 1) ∧
    ∀ (x : s) c, c ∈ kSet (K := K) C.p → s.valuation (x - c) < 1 → r x = c := by
  have := (chr h).2.1
  have := charP_cl_of_ok h
  have := h.2.2.1
  obtain ⟨l, hl, hl'⟩ := Nat.exists_infinite_primes (C.p + 1)
  have := Fact.mk hl'
  obtain ⟨r, hr, -⟩ := (FermatCoverSystems.pc_holds₂ C.p l (by omega) ka K h.2.2.2.1 ⟨⊥, ∅⟩ s inferInstance hs).1
  refine ⟨(kF (K := K) C.p).subtype.comp r, fun x => ⟨LabelledCurveModuli.mem_constants_of_mem_constantField (r x).2, hr x⟩, fun x c hc h => ?_⟩
  by_contra hne
  have h1 := LabelledCurveModuli.valuation_constant_eq_one₆ (u := s) (LabelledCurveModuli.sub_mem_constants₂ (LabelledCurveModuli.mem_constants_of_mem_constantField (r x).2) hc) (sub_ne_zero.2 hne)
  have h2 := s.valuation.map_sub_lt h (hr x)
  rw [sub_sub_sub_cancel_left, h1] at h2
  exact h2.false
omit hp in
theorem mem_regularFixedFunctions_iff {e : ℕ} {x : Cl K} : x ∈ RegularFixedFunctions C S e ↔ (∀ s : ValuationSubring (Cl K), below s ∉ S → x ∈ s) ∧ ∀ g ∈ ConstantExtensionFixingSubgroup C e, g x = x := by
  simp only [RegularFixedFunctions, Subring.mem_inf, Subring.mem_iInf]
  exact and_congr Iff.rfl ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩
theorem mem_valuationSubring_of_monic_root₅ (s : ValuationSubring (Cl K)) (P : Polynomial (Cl K)) (hP : P.Monic) (h : ∀ i, P.coeff i ∈ s) {x : Cl K} (hx : P.eval x = 0) : x ∈ s := by
  obtain ⟨Q, rfl, -, hQ⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap s (Cl K)) ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, h i⟩, rfl⟩) hP
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := s) (K := Cl K)).1 ⟨Q, hQ, by rwa [Polynomial.eval_map] at hx⟩
  exact y.2
private theorem int' (s : ValuationSubring (Cl K)) (x : Cl K) (h : ∀ i, (minpoly K x).coeff i ∈ below s) : x ∈ s :=
  mem_valuationSubring_of_monic_root₅ s _ ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) x)).map (algebraMap K _)) (fun i => by rw [Polynomial.coeff_map]; exact h i)
    (by rw [Polynomial.eval_map_algebraMap, minpoly.aeval])
theorem mem_valuationSubring_of_pow_mem₃ {s : ValuationSubring (Cl K)} {x : Cl K} {n : ℕ} (hn : n ≠ 0) (h : x ^ n ∈ s) : x ∈ s := by
  rwa [← s.valuation_le_one_iff, map_pow, pow_le_one_iff hn, s.valuation_le_one_iff] at h
private theorem poles (h : IsAdmissibleCurveCoordinates C ka S) (x : Cl K) : ∃ T : ValuationSubringSet K, T.Finite ∧ ∀ s, below s ∉ T → x ∈ s := by
  have := h.2.2.1
  have := (chr h).1
  refine ⟨⋃ i ∈ (minpoly K x).support, Subtype.val '' {V : B.HPlace ka K | (minpoly K x).coeff i ∉ V.1},
    (Finset.finite_toSet _).biUnion fun i _ => (FunctionFieldLFunctionRoots.finite_places_not_mem₄ h.2.2.2.1 _).image _, fun s hs => int' s x fun i => ?_⟩
  by_contra hc
  refine hs (Set.mem_biUnion (x := i) (Polynomial.mem_support_iff.2 fun e => hc (e ▸ zero_mem _))
    ⟨⟨below s, FunctionFieldLFunctionRoots.algebraMap_finiteField_mem_valuationSubring₃ h.1 _, fun e => hc (e ▸ trivial)⟩, hc, rfl⟩)
theorem dworkApproximation_val (h : IsAdmissibleCurveCoordinates C ka S) {e : ℕ} (he : 1 ≤ e) {z : ClosureCoordinateTuple C} {s : ValuationSubring (Cl K)} (hs : ValuationLiesOverPoint C s z) (hS : below s ∉ S) {r : s →+* Cl K}
    (hr : ∀ (x : s) c, c ∈ kSet (K := K) C.p → s.valuation (x - c) < 1 → r x = c) {b f} (hf : Val C S e z b f) (x : RegularFixedFunctions C S e) :
    f x = r ⟨x, (mem_regularFixedFunctions_iff.1 x.2).1 s hS⟩ ^ C.p ^ (C.f * b) := by
  obtain ⟨s', h1, h2⟩ := hf
  obtain ⟨g, hg, rfl⟩ := h.2.2.2.2.2.2 s s' z hs h1
  obtain ⟨a, b⟩ := h2 x
  have gx : g x = x := (mem_regularFixedFunctions_iff.1 x.2).2 g (mem_gc.2 fun y hy => hg.2 y ⟨_, Nat.mul_pos (chr h).2.2 he, hy⟩)
  rw [FrobeniusConjugation₂.valuation_act_lt_one_iff₂, ← gx, ← hg.2 _ a, ← map_pow, ← map_sub, ← AlgEquiv.mul_apply, inv_mul_cancel] at b
  rw [← map_pow]
  refine (hr _ _ a ?_).symm
  exact b
omit hp in
theorem dworkApproximation_fr {s : ValuationSubring (Cl K)} {r : s →+* Cl K} (h1 : ∀ x, r x ∈ kSet (K := K) C.p ∧ s.valuation (x - r x) < 1)
    (hr : ∀ (x : s) c, c ∈ kSet (K := K) C.p → s.valuation (x - c) < 1 → r x = c) (x y : s) (h : s.valuation (x - y : Cl K) < 1) : r x = r y :=
  hr _ _ (h1 y).1 (by simpa using s.valuation.map_add_lt h (h1 y).2)
theorem perfectRingExhaustion_holds : PerfectRingExhaustion := by
  intro ka K _ _ _ C hp S e h he
  have := charP_cl_of_ok h
  have hi := PerfectRing.bijective_frobenius (R := Cl K) (p := C.p)
  refine ⟨this, ⟨exists_pair_ne _, mul_comm, fun {x} hx => ?_⟩, fun S' => ⟨fun x y h => Subtype.ext (hi.1 (congrArg Subtype.val h)), fun x => ?_⟩, fun T hT => ?_, fun n hn hen z hz => ?_⟩
  · refine ⟨⟨x⁻¹, mem_regularFixedFunctions_iff.2 ⟨fun s hs => int' s _ fun i => ?_, fun g hg => ?_⟩⟩, Subtype.ext (mul_inv_cancel₀ fun h => hx (Subtype.ext h))⟩
    · rw [show below s = ⊤ by simpa using hs]; trivial
    · rw [map_inv₀, (mem_regularFixedFunctions_iff.1 x.2).2 g hg]
  · obtain ⟨y, hy⟩ := hi.2 x
    have hy' : y ^ C.p = x := hy
    obtain ⟨a, b⟩ := mem_regularFixedFunctions_iff.1 x.2
    refine ⟨⟨y, mem_regularFixedFunctions_iff.2 ⟨fun s hs => mem_valuationSubring_of_pow_mem₃ hp.out.ne_zero (hy' ▸ a s hs), fun g hg => hi.1 ?_⟩⟩, Subtype.ext hy⟩
    show g y ^ C.p = y ^ C.p
    rw [← map_pow, hy', b g hg]
  · choose P a b using poles h
    refine ⟨S ∪ ⋃ x ∈ T, (P x ∪ P x⁻¹), Set.subset_union_left, h.2.2.2.2.1.union (T.finite_toSet.biUnion fun x _ => (a _).union (a _)), fun x hx => ?_⟩
    have c := (mem_regularFixedFunctions_iff.1 (hT x hx)).2
    exact ⟨mem_regularFixedFunctions_iff.2 ⟨fun s hs => b _ s fun h => hs (Or.inr (Set.mem_biUnion hx (Or.inl h))), c⟩,
      mem_regularFixedFunctions_iff.2 ⟨fun s hs => b _ s fun h => hs (Or.inr (Set.mem_biUnion hx (Or.inr h))), fun g hg => by rw [map_inv₀, c g hg]⟩⟩
  · obtain ⟨s, g, hs, hg⟩ := ex_fr h hn hz
    have hS := off h hz hs
    obtain ⟨r, r1, r2⟩ := exists_residue_ringHom_mem_constants h s hs.1
    have v := fun b f => dworkApproximation_val h he hs hS r2 (b := b) (f := f)
    refine ⟨fun b => existsUnique_of_exists_of_unique ?_ fun f f' a a' => RingHom.ext fun x => (v _ _ a x).trans (v _ _ a' x).symm, fun b f f' a a' x => ?_⟩
    · let i : RegularFixedFunctions C S e →+* s := (RegularFixedFunctions C S e).subtype.codRestrict s fun x => (mem_regularFixedFunctions_iff.1 x.2).1 s hS
      refine ⟨(iterateFrobenius _ C.p (C.f * b)).comp (r.comp i), s, hs, fun x => ?_⟩
      have := r1 (i x ^ C.p ^ (C.f * b))
      rw [map_pow] at this
      exact this
    · rw [v _ _ a, v _ _ a', mul_zero, pow_zero, pow_one]
      refine ⟨rfl, ?_⟩
      rw [Fx, ← map_pow]
      obtain ⟨c, d⟩ := mem_regularFixedFunctions_iff.1 x.2
      have := hg.2.2 x (c s hS)
      rw [d g ((fr_mem h he hg).2 (mul_dvd_mul_left _ hen))] at this
      exact (dworkApproximation_fr r1 r2 _ _ this).symm
end PadicSections.G.FunctionFieldLanglands.DworkTheory
