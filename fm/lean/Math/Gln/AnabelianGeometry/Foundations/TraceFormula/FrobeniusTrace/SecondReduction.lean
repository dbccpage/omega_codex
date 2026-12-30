import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.Roots
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.SubspaceTraces
import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part01
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.AveragedTraces
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.Part02
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusTraceSecondReduction
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
open MultisetOfRthRoots SubspaceTraces Polynomial
theorem np (hB : IsFunctionFieldCharPrimeToEll l p ka K) : ‖(p : PadicAlgClosure₃ l)‖ = 1 := by
  simpa using TopologicallyUnipotent.geom (l := l) 1 (by simp) p fun h => hB.2.1 ((Nat.prime_dvd_prime_iff_eq Fact.out hB.1).1 h)
theorem tpw (h : IsMultiplicativeOn₄ H f) (hF : F ∈ H) {T} (hT : TT p H Z f F T) (k : ℕ) : TT p H Z f (F ^ k) (T ^ k) := by
  induction k with
  | zero => intro z g; simp [dualRep_map_one h]
  | succ k ih => intro z g; rw [pow_succ, Module.End.mul_apply, ih, hT, dualRep_mulVec_dualRep_mulVec h (H.pow_mem hF k) hF, pow_succ]; simp [mul_assoc]
theorem nm (hB : IsFunctionFieldCharPrimeToEll l p ka K) {A : Multiset (PadicAlgClosure₃ l)} (h : ∀ b ∈ A, ‖b‖ = 1) (r : ℕ) : ∀ b ∈ A.map ((p : PadicAlgClosure₃ l) ^ r * ·), ‖b‖ = 1 := fun b hb => by
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
  rw [norm_mul, norm_pow, np hB, h c hc, one_pow, one_mul]
theorem n0 {A : Multiset (PadicAlgClosure₃ l)} (h : ∀ b ∈ A, ‖b‖ = 1) : 0 ∉ A := fun k => by simpa using h 0 k
theorem _root_.PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.traceFormulaOfCocycleTrace_holds : TraceFormulaOfCocycleTrace := by
  intro hM h3 _ h1 hF3 l p _ ka K _ _ _ hB H Z d f hH hZ hV hR
  obtain ⟨F, hF, r, r1, r2, r3, r4, a1, a2⟩ := h1 l p ka K hB H Z d f hH hR
  obtain ⟨_, m⟩ := hM l p ka K hB H Z d f hH hZ hV hR
  obtain ⟨T, hT, -⟩ := m F hF r r r1 r2 r3
  replace a1 := nm hB a1 r
  replace a2 := nm hB (a2 T hT) r
  have nr : ∀ A : Multiset (PadicAlgClosure₃ l), (∀ b ∈ A, ‖b‖ = 1) → ∀ b ∈ rt r A, ‖b‖ = 1 := fun A h b hb => by
    have := h _ ((mem_rootMultiset_iff r1).1 hb)
    rwa [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)] at this
  have key : ∀ n, 1 ≤ n → sn p H Z (fun g => (f g).trace) n = psm (rt r ((du f F).charpoly.roots.map ((p : PadicAlgClosure₃ l) ^ r * ·))) n -
      psm (rt r (T.charpoly.roots.map ((p : PadicAlgClosure₃ l) ^ r * ·))) n := fun n hn => by
    rw [powerSum_rootMultiset r1 (n0 a1), powerSum_rootMultiset r1 (n0 a2)]
    split_ifs with q
    · obtain ⟨k, rfl⟩ := q
      have k1 : 1 ≤ k := Nat.pos_of_mul_pos_left hn
      obtain ⟨T', hT', e⟩ := m _ (H.pow_mem hF k) _ r hn (actsAsFrobeniusPow_pow_mul r2 k) r3
      obtain rfl : T' = T ^ k := LinearMap.ext fun z => Subtype.ext (funext fun g => (hT' z g).trans (tpw hR.1 hF hT k z g).symm)
      rw [e, Nat.mul_div_cancel_left _ r1, psm_map_mul₂, psm_map_mul₂, ptr _ k1, TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ k k1, AveragedTraces.hpow (hm_du hR.1) hF]; ring
    · rw [sub_zero]
      exact finsum_eq_zero_of_forall_eq_zero fun o => finsum_eq_if.trans (if_neg fun h => q ((r4 _ h.1.1).trans h.2))
  have b1 := nr _ a1
  have b2 := nr _ a2
  by_cases q : ∀ v, (∀ g ∈ barPart p H, Matrix.vecMul v (f g) = v) → v = 0
  swap
  · exact ⟨_, _, ⟨fun b hb => (Multiset.mem_add.1 hb).elim (b2 b) (b1 b), key⟩, fun h => absurd h q⟩
  have dv := fun R Y h1 h2 (h3 : ∀ s ≠ ⊤, IsInertiaInvariantRoots p H f s (Y s)) => hF3 l p ka K hB H Z d f hH hR R Y F r T ⟨hH, le_rfl,
    fun g hg h hh => H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg), fun _ h => h.1, hZ, hR, hF, r1, r2⟩ r3 (fun s hs => ⟨r4 s hs, h3 s hs⟩) h1 h2 hT q
  rw [← reciprocalPoly_rootMultiset_eq_expand r1 (n0 a1), ← reciprocalPoly_rootMultiset_eq_expand r1 (n0 a2)] at dv
  choose! Y _ hY _ using fun s hs => h3 l p ka K hB H s d f hH hs ⟨hR.1, hR.2.1, hR.2.2.1, fun g _ ⟨s, h, _⟩ => absurd trivial h.2⟩
  obtain ⟨B, e⟩ := Multiset.le_iff_exists_add.1 (le_of_reciprocalPoly_dvd (n0 b1) (n0 b2) ((dvd_mul_left _ _).trans (dv ∅ Y (Set.empty_subset _) (by simpa using hV) hY)))
  rw [e] at dv key b2
  refine ⟨B, 0, ⟨fun b hb => b2 b (Multiset.mem_add.2 (.inr (by simpa using hb))), fun n hn => by rw [key n hn, psm_add_eq]; simp [psm]⟩, fun _ => ⟨rfl, fun R Y x y z => ?_⟩⟩
  have := dv R Y x y z
  rwa [reciprocalPoly_add, mul_comm, mul_dvd_mul_iff_left (reciprocalPoly_ne_zero (n0 b1))] at this
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusTraceSecondReduction
