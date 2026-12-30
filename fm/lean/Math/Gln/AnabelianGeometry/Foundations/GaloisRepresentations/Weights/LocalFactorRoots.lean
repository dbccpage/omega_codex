import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
import Gln.AnabelianGeometry.Foundations.LFunctions.ProductFormula.RootsAtPlace
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Roots
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.LocalFactorRoots
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues ProductFormulaPart04 CongruenceComparison MultisetOfRthRoots
variable {l p d r : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Z : ValuationSubringSet K}
theorem le_rootMultiset_map_pow (hr : 1 ≤ r) (B : Multiset (ProductFormulaTraceTheory.PadicAlgClosure₃ l)) : B ≤ rt r (B.map (· ^ r)) := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    rw [Multiset.map_cons, rt, Multiset.cons_bind, ← Multiset.singleton_add]
    exact add_le_add (Multiset.singleton_le.2 ((mem_nthRoots hr).2 rfl)) ih
theorem exists_powerSum_sub_eq_rootMultiset_sub (hr : 1 ≤ r) {B B' : Multiset (ProductFormulaTraceTheory.PadicAlgClosure₃ l)} (h : ∀ b ∈ B + B', ‖b‖ = 1) (e : ∀ n, ¬ r ∣ n → psm B' n - psm B n = 0) :
    ∃ A A', 0 ∉ A ∧ 0 ∉ A' ∧ (∀ b ∈ rt r A + rt r A', ‖b‖ = 1) ∧ ∀ n, psm B' n - psm B n = psm (rt r A') n - psm (rt r A) n := by
  obtain ⟨E, hE⟩ := Multiset.le_iff_exists_add.1 (le_rootMultiset_map_pow hr B')
  have n1 : ∀ b ∈ rt r (B'.map (· ^ r)), ‖b‖ = 1 := fun b hb => by
    obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 ((mem_rootMultiset_iff hr).1 hb)
    have := congrArg norm e
    rw [norm_pow, norm_pow, h c (by simp [hc]), one_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this.symm
  have n2 : ∀ b ∈ B + E, ‖b‖ = 1 := fun b hb => (Multiset.mem_add.1 hb).elim (fun k => h b (by simp [k])) fun k => n1 b (by simp [hE, k])
  have z : 0 ∉ B'.map (· ^ r) := fun k => by simpa using n1 0 ((mem_rootMultiset_iff hr).2 (by rwa [zero_pow (by omega)]))
  obtain ⟨A, a1, a2⟩ := back hr (B := B + E) (fun k => by simpa using n2 0 k) fun n hn => by
    have := powerSum_rootMultiset hr z n
    rw [if_neg hn, hE, psm_add_eq] at this
    rw [psm_add_eq, ← sub_eq_zero.1 (e n hn), this]
  refine ⟨A, _, a1, z, fun b hb => (Multiset.mem_add.1 hb).elim (fun k => n2 b (a2 ▸ k)) (n1 b), fun n => ?_⟩
  rw [← a2, hE, psm_add_eq, psm_add_eq]; ring
theorem core (hT : LFunctionRationality) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hr : Nat.card ka = p ^ r) {f : ProductFormulaTraceTheory.MatrixValuedFunction (GK K) (ProductFormulaTraceTheory.PadicAlgClosure₃ l) d} (hZ : Z.Finite) (hZ' : ∃ V ∈ Z, V ≠ ⊤) (hf : IsEllAdicRepUnramifiedOff ⊤ Z f)
    {A : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l)} (hA : ∀ x : P ka K, x.1 ∉ Z → A x = (f (FunctionFieldLFunctionRoots.frX x)⁻¹).charpoly.roots) :
    ∃ B B', 0 ∉ B' ∧ TraceSumsEqPowerSumDifference p ⊤ Z f (rt r B) (rt r B') ∧ A.IsPartialLFunction₄ Z B B' := by
  obtain ⟨B, B', hR, -⟩ := hT l p ka K hB ⊤ Z d f isOpen_univ hZ hZ' hf
  obtain ⟨b, hb⟩ := p0 l p ka K hB r hr
  have r0 := r1 hB hr
  have e : ∀ n, 1 ≤ n → psm B' n - psm B n = ∑ᶠ (x : P ka K) (_ : x.1 ∉ Z ∧ r * x.deg ∣ n), (r : ProductFormulaTraceTheory.PadicAlgClosure₃ l) * (x.deg * psm (A x) (n / (r * x.deg))) := fun n hn => by
    have := hR.2 n hn
    rw [sn, fsm (q := fun o : PlaceOrbitQuotient ⊤ => o.out = ⊤) b _ fun o ho => by simp [IsPlaceOff, ho]] at this
    refine this.symm.trans (finsum_congr fun x => ?_)
    obtain ⟨a1, a2⟩ := hb x
    obtain ⟨-, a2, a3⟩ := a2 _ a1
    have a4 := (lo (H := ⊤) hB isOpen_univ (b x).2).2
    rw [a2] at a4 ⊢
    refine finsum_congr_Prop (by rw [IsPlaceOff, a1, and_iff_right (b x).2]) fun hx => ?_
    rw [hA x hx.1, auxCountIdentity hB hf.1 (fun s hs i hi => hf.2.2.2 i trivial ⟨s, ⟨RankOneTwistsMain.nt (hs ▸ x.2.2), hs ▸ hx.1⟩, hi⟩) (fx hB x) ⟨_, a1, (a3 _).2 a4⟩,
      TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ _ (Nat.div_pos (Nat.le_of_dvd hn hx.2) a4.1), AveragedTraces.hpow hf.1 trivial, Nat.cast_mul, mul_assoc]
  obtain ⟨E, E', c1, c2, c3, c4⟩ := exists_powerSum_sub_eq_rootMultiset_sub r0 hR.1 fun n hn => by
    rw [e n (Nat.pos_of_ne_zero fun z => hn (z ▸ dvd_zero r))]
    exact finsum_eq_zero_of_forall_eq_zero fun x => by rw [finsum_eq_if, if_neg fun h => hn (dvd_of_mul_right_dvd h.2)]
  refine ⟨E, E', c2, ⟨c3, fun n hn => (hR.2 n hn).trans (c4 n)⟩, c1, fun n hn => mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.ne_of_gt r0)) ?_⟩
  have := (c4 _).symm.trans (e _ (Nat.mul_pos r0 hn))
  rw [powerSum_rootMultiset r0 c1, powerSum_rootMultiset r0 c2] at this
  simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ r0, Nat.mul_dvd_mul_iff_left r0, Nat.mul_div_mul_left _ _ r0] at this
  rw [Sat.sn, mul_sub, this]; simp [psm, ← smul_eq_mul (r : ProductFormulaTraceTheory.PadicAlgClosure₃ l), smul_finsum, -smul_eq_mul]
theorem finite_places_deg_dvd₃ (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hr : Nat.card ka = p ^ r) {n : ℕ} (hn : 1 ≤ n) : {x : P ka K | x.deg ∣ n}.Finite := by
  obtain ⟨b, hb⟩ := p0 l p ka K hB r hr
  refine ((KroneckerEigenvalues.fin (H := ⊤) hB isOpen_univ ∅ (r * n + 1)).preimage (f := fun x => (b x).1) (Subtype.val_injective.comp b.injective).injOn).subset fun x hx => ⟨⟨(b x).2, id⟩, ?_⟩
  rw [((hb x).2 _ (hb x).1).2.1]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd hn hx))
theorem snf {n : ℕ} (F : {x : P ka K | x.deg ∣ n}.Finite) (A : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l)) (Z : ValuationSubringSet K) :
    A.sn Z n = ∑ x ∈ F.toFinset.filter (·.1 ∉ Z), x.deg * psm (A x) (n / x.deg) := by
  rw [← finsum_mem_finset_eq_sum, Sat.sn]
  exact finsum_congr fun x => finsum_congr_Prop (by simp [and_comm]) fun _ => rfl
def DD (T : Finset (P ka K)) (Y : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l)) : Multiset (ProductFormulaTraceTheory.PadicAlgClosure₃ l) := ∑ x ∈ T, rt x.deg (Y x)
theorem memD (hB : IsFunctionFieldCharPrimeToEll l p ka K) {T : Finset (P ka K)} {Y : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l)} {b} (h : b ∈ DD T Y) : ∃ x : P ka K, b ^ x.deg ∈ Y x := by
  obtain ⟨x, -, h⟩ := Multiset.mem_sum.1 h
  exact ⟨x, (mem_rootMultiset_iff (d1 hB x)).1 h⟩
theorem nzD (hB : IsFunctionFieldCharPrimeToEll l p ka K) {T : Finset (P ka K)} {Y : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l)} (h : ∀ x, 0 ∉ Y x) : 0 ∉ DD T Y := fun k => by
  obtain ⟨x, e⟩ := memD hB k
  rw [zero_pow (Nat.ne_of_gt (d1 hB x))] at e
  exact h x e
theorem ppD (hB : IsFunctionFieldCharPrimeToEll l p ka K) (T : Finset (P ka K)) {Y : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l)} (h : ∀ x, 0 ∉ Y x) : loc l ka T Y = pp (DD T Y) := by
  unfold loc DD
  induction T using Finset.induction_on with
  | empty => simp [pp]
  | insert x T hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, reciprocalPoly_add, ih, reciprocalPoly_rootMultiset_eq_expand (d1 hB x) (h x)]
    simp [pp, map_multiset_prod]
theorem psD (hB : IsFunctionFieldCharPrimeToEll l p ka K) (T : Finset (P ka K)) {Y : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l)} (h : ∀ x, 0 ∉ Y x) (n : ℕ) :
    psm (DD T Y) n = ∑ x ∈ T, if x.deg ∣ n then x.deg * psm (Y x) (n / x.deg) else 0 := by
  unfold DD
  induction T using Finset.induction_on with
  | empty => simp [psm]
  | insert x T hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, psm_add_eq, ih, powerSum_rootMultiset (d1 hB x) (h x)]
theorem mS {T : Finset (P ka K)} {x : P ka K} : x.1 ∈ B2.sS T ↔ x ∈ T := ⟨fun ⟨_, h, e⟩ => Subtype.ext e ▸ h, fun h => ⟨x, h, rfl⟩⟩
theorem full (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hr : Nat.card ka = p ^ r) (T : Finset (P ka K)) {Y : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l)} (h : ∀ x, 0 ∉ Y x) {B B'}
    (L : Y.IsPartialLFunction₄ (B2.sS T) B B') : Y.IsPartialLFunction₄ ∅ B (B' + DD T Y) := ⟨L.1, fun n hn => by
  have F := finite_places_deg_dvd₃ hB hr hn
  rw [psm_add_eq, add_sub_right_comm, ← L.2 n hn, snf F, snf F, psD hB T h, ← Finset.sum_filter]
  convert (Finset.sum_filter_not_add_sum_filter F.toFinset (fun x : P ka K => x.1 ∈ B2.sS T) fun x => (x.deg : ProductFormulaTraceTheory.PadicAlgClosure₃ l) * psm (Y x) (n / x.deg)).symm using 2
  · ext; simp
  · congr
  congr 1
  ext x; rw [Finset.mem_filter, Finset.mem_filter, mS, Set.Finite.mem_toFinset, and_comm]; rfl⟩
theorem hm (σ : Gal K l d) : IsMultiplicativeOn₄ ⊤ fun g => (σ.ρ g).val := ⟨by simp, fun _ _ _ _ => by simp⟩
theorem isY (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hr : Nat.card ka = p ^ r) (σ : Gal K l d) {x : P ka K} {y} (h : σ.HasInertiaInvariantRoots x y) {s} (hs : below s = x.1) :
    IsInertiaInvariantRoots p ⊤ (fun g => (σ.ρ g).val) s y := by
  obtain ⟨b, hb⟩ := p0 l p ka K hB r hr
  obtain ⟨t, g, ht, hg, k, c, M, h1, h2, h3, h4⟩ := h
  obtain ⟨u, rfl⟩ := InfinitelyManyPlacesLemmas.conj _ _ (ht.trans hs.symm)
  have t0 : t ≠ ⊤ := RankOneTwistsMain.nt (ht ▸ x.2.2)
  refine mv (H := ⊤) hB isOpen_univ (hm σ) t0 ⟨k, c, M, h1, fun v => (h2 v).trans (by simp), ?_, h4⟩ trivial
  obtain ⟨-, a2, a3⟩ := (hb x).2 _ ht
  have a4 := (lo (H := ⊤) hB isOpen_univ t0).2
  rw [a2] at a4
  rw [← h3]
  refine Matrix.ext_iff_mulVec.2 fun v => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_lhs => rw [← (h2 _).1 ⟨v, rfl⟩ _ (dif hB a4 ((a3 g).1 hg)), Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel_left]
end PadicSections.G.PurityGeneralLinear.LocalFactorRoots
