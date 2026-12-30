import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.CosetSums
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionFieldPoleBound.AugmentationRepresentation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Part06
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.CommonElement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.LFunctionPoleBound
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues CongruenceComparison MultisetOfRthRoots LocalFactorRoots AugmentationRepresentation
variable {l p d d' f : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {σ : Gal K l d} {τ : Gal K l d'} {S T : Finset (P ka K)}
  {A A' : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l)} {io : ProductFormulaTraceTheory.PadicAlgClosure₃ l →+* ℂ} {B B' Z Z' : Multiset (ProductFormulaTraceTheory.PadicAlgClosure₃ l)}
theorem bs [Finite ka] (hK : PadicSections.B.IsFunField ka K) (hl : (l : ka) ≠ 0) (hp : p.Prime) (h : (p : K) = 0) : IsFunctionFieldCharPrimeToEll l p ka K ∧ ∃ f, Nat.card ka = p ^ f := by
  have : CharP ka p := (CharP.charP_iff_prime_eq_zero hp).2 ((algebraMap ka K).injective (by simpa using h))
  exact ⟨⟨hp, fun e => hl (e ▸ CharP.cast_eq_zero ka p), ‹_›, ‹_›, hK⟩, (CommonElement.card ka p).imp fun _ e => e.2⟩
theorem pmul (h : IsPureOffSet σ S A io) (h' : IsPureOffSet τ S A' io) {π : Gal K l (d * d')}
    (e : ∀ g, (π.ρ g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) (σ.ρ g).val (τ.ρ g).val)) : IsPureOffSet π S (A.mul A') io :=
  ⟨h.1, fun V hV => ⟨⟨fun s hs g hg => Units.ext (by rw [e, (h.2 V hV).1.1 s hs g hg, (h'.2 V hV).1.1 s hs g hg]; simp), fun s hs g hg => by
    rw [e, Matrix.charpoly_reindex, kr (Units.isUnit _) (Units.isUnit _), (h.2 V hV).1.2 s hs g hg, (h'.2 V hV).1.2 s hs g hg]; rfl⟩, fun x hx => by
    obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.1 hx
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    rw [map_mul, norm_mul, (h.2 V hV).2 a ha, (h'.2 V hV).2 b hb, mul_one]⟩⟩
theorem isPure_dual (hP : IsPureOffSet σ S A io) {τ : Gal K l d} (hτ : ∀ g, (τ.ρ g).val = (σ.ρ g⁻¹).val.transpose) : IsPureOffSet τ S A.inv io :=
  ⟨hP.1, fun V hV => ⟨⟨fun s hs g hg => Units.ext (by simp [hτ, (hP.2 V hV).1.1 s hs g hg]), fun s hs g hg => by
    rw [hτ, Matrix.charpoly_transpose, map_inv, Matrix.coe_units_inv, TopologicallyUnipotent.roots_inv _ (Units.isUnit _), (hP.2 V hV).1.2 s hs g hg]; rfl⟩, fun a ha => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
    simp [(hP.2 V hV).2 c hc]⟩⟩
theorem isPure_of_finite_image (hB : IsFunctionFieldCharPrimeToEll l p ka K) {N : Subgroup (GK K)} [N.Normal] [N.FiniteIndex] (hS : S.Nonempty) (hz : InertiaOff₂ (B2.sS S) ⊆ N) (h : ∀ g ∈ N, σ.ρ g = 1) :
    IsPureOffSet σ S (fun V => (σ.ρ (FunctionFieldLFunctionRoots.frX V)⁻¹).val.charpoly.roots) io := ⟨hS, fun V hV => by
  have u : σ.Unr V := fun s hs g hg => h g (hz ⟨s, ⟨RankOneTwistsMain.nt (hs ▸ V.2.2), hs ▸ mt mS.1 hV⟩, hg⟩)
  refine ⟨⟨u, fun s hs g hg => congrArg _ (auxCountIdentity hB (hm σ) (fun s hs i hi => congrArg Units.val (u s hs i hi)) ⟨s, hs, hg⟩ (fx hB V))⟩, fun a ha => ?_⟩
  refine (io.toMonoidHom.isOfFinOrder ((CommonElement.hasFiniteOrderEigenvalues_pow_iff _ (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := N)))).1 ?_ a ha)).norm_eq_one
  rw [← map_pow, h _ (N.pow_index_mem _)]
  exact CommonElement.hasFiniteOrderEigenvalues_one⟩
theorem eq (h1 : 0 ∉ B) (h2 : 0 ∉ B') (h3 : 0 ∉ Z) (h4 : 0 ∉ Z') (h : ∀ n, 1 ≤ n → psm B' n - psm B n = psm Z' n - psm Z n) : B' + Z = Z' + B :=
  inj (by simp [*]) (by simp [*]) fun n hn => by rw [psm_add_eq, psm_add_eq]; linear_combination h n hn
theorem le (h1 : 0 ∉ B) (h2 : ∀ x ∈ B, x ∉ B') (h3 : 0 ∉ Z) (h4 : 0 ∉ Z') (h : ∀ n, 1 ≤ n → psm B' n - psm B n = psm Z' n - psm Z n) : B ≤ Z := by
  have e := eq (B' := B'.filter (· ≠ 0)) h1 (by simp) h3 h4 fun n hn => by
    rw [← h n hn]; congr 1
    conv_rhs => rw [← B'.filter_add_not (· ≠ 0), psm_add_eq]
    rw [left_eq_add]
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    rw [not_not.1 (Multiset.mem_filter.1 hy).2, zero_pow (by omega)]
  refine Multiset.le_iff_count.2 fun x => ?_
  by_cases k : x ∈ B
  · have := congrArg (Multiset.count x) e
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.2 fun c => h2 x k (Multiset.mem_of_mem_filter c)] at this
    omega
  · simp [k]
theorem zero_not_mem_of_norm_eq_pos {q : ℝ} (hq : 0 < q) (h : ∀ b ∈ B, ‖io b‖ = q) : 0 ∉ B := fun k => by simpa [hq.ne] using h 0 k
theorem card_eq_of_trivialZeroRoots (hB : IsFunctionFieldCharPrimeToEll l p ka K) {V : P ka K} {a} (h : σ.HasFrobeniusRootsAt V a) : a.card = d := by
  rw [(iv_and_eq_charpoly_roots_of_rt hB h).2, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
theorem pb (hB : IsFunctionFieldCharPrimeToEll l p ka K) (h : IsPureOffSet σ S A io) {V} (hV : V ∉ S) (n : ℕ) : ‖io (psm (A V) n)‖ ≤ d := by
  simpa [← map_psm, card_eq_of_trivialZeroRoots hB (h.2 V hV).1] using bd (c := 1) ((A V).map io) (Multiset.forall_mem_map_iff.2 fun a ha => ((h.2 V hV).2 a ha).le) n
theorem ext (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hr : Nat.card ka = p ^ f) (hT : S ⊆ T) (h : ∀ V ∉ S, 0 ∉ A V) :
    ∃ D, 0 ∉ D ∧ ∀ n, 1 ≤ n → A.sn (B2.sS S) n = A.sn (B2.sS T) n + psm D n := by
  have z : ∀ V, 0 ∉ (if V ∈ S then 0 else A V) := fun V => by by_cases k : V ∈ S <;> simp [k, h]
  refine ⟨_, nzD (T := T) hB z, fun n hn => ?_⟩
  have F := finite_places_deg_dvd₃ hB hr hn
  rw [snf F, snf F, psD hB T z, ← Finset.sum_filter, show T.filter (·.deg ∣ n) = F.toFinset.filter (· ∈ T) by ext; simp [and_comm]]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib, mS]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases a : x ∈ S
  · simp [a, hT a, psm]
  · by_cases b : x ∈ T <;> simp [a, b]
theorem poles (wg : LFunctionRootPoleBounds) [Finite ka] (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hr : Nat.card ka = p ^ f) (hl : (l : ka) ≠ 0) {sq : ProductFormulaTraceTheory.PadicAlgClosure₃ l} (hq : sq ^ 2 = Nat.card ka) (S : Finset (P ka K)) :
    ∃ c : ℕ, ∀ d (σ : Gal K l d) A io, IsPureOffSet σ S A io → ∃ B B', A.IsPartialLFunction₄ (B2.sS S) B B' ∧ 0 ∉ B' ∧ B'.card ≤ d * c := by
  by_cases k : S.Nonempty ∧ Nonempty (ProductFormulaTraceTheory.PadicAlgClosure₃ l →+* ℂ)
  swap
  · exact ⟨0, fun _ _ _ io h => (k ⟨h.1, ⟨io⟩⟩).elim⟩
  obtain ⟨hS, ⟨j⟩⟩ := k
  let o : Gal K l 1 := ⟨1, continuous_const, ⊥, inferInstance, fun g i j => by
    rw [Subsingleton.elim j i]; simpa using one_mem _⟩
  have po : IsPureOffSet o S (fun _ => {1}) j := ⟨hS, fun V _ => ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ => by
    simp only [o, MonoidHom.one_apply, Units.val_one, Matrix.charpoly_one, Fintype.card_fin, pow_one]
    rw [← C_1, roots_X_sub_C]⟩, by simp⟩⟩
  obtain ⟨E, E', e1, e2, e3⟩ := wg ka K l sq 1 hB.2.2.2.2 hl hq o S _ j po
  refine ⟨E'.card, fun d σ A io h => ?_⟩
  obtain ⟨B, B', b1, b2, b3⟩ := wg ka K l sq d hB.2.2.2.2 hl hq σ S A io h
  have q0 : (0 : ℝ) < Nat.card ka := Nat.cast_pos.2 Nat.card_pos
  refine ⟨B, B', b1, zero_not_mem_of_norm_eq_pos q0 b3, ?_⟩
  simpa using pole q0 (d := d) (Multiset.forall_mem_map_iff.2 b3) (Multiset.forall_mem_map_iff.2 b2) (Multiset.forall_mem_map_iff.2 e3) (Multiset.forall_mem_map_iff.2 e2) fun n hn => by
    have F := finite_places_deg_dvd₃ hB hr hn
    simp only [← map_psm, ← map_sub, ← b1.2 n hn, ← e1.2 n hn, snf F]
    simp only [show ∀ m, psm ({1} : Multiset (ProductFormulaTraceTheory.PadicAlgClosure₃ l)) m = 1 by simp [psm], mul_one]
    rw [← Nat.cast_sum, map_natCast, Complex.norm_natCast, Nat.cast_sum, Finset.mul_sum, map_sum]
    refine norm_sum_le_of_le _ fun x k => ?_
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right (pb hB h (mt mS.2 ((@Finset.mem_filter _ _ (_) _ _).1 k).2) _) (Nat.cast_nonneg _)
end PadicSections.G.PurityGeneralLinear.LFunctionPoleBound
