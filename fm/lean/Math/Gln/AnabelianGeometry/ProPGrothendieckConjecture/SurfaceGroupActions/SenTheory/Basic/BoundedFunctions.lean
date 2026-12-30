import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ResidueValues

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
instance instCharZeroOmega : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap (Qb p) X.Ω).injective
theorem c_eq_algebraMap₂ (a : Qb p) : X.c a = algebraMap (Qb p) X.Ω a := rfl
theorem isAlgebraic_padic_iff_mem_Cs {x : X.Ω} : IsAlgebraic ℚ_[p] x ↔ x ∈ X.ConstantField₃ := by
  refine ⟨fun h => ?_, fun ⟨a, h⟩ => h ▸ (Algebra.IsAlgebraic.isAlgebraic a).algebraMap⟩
  have h' : IsIntegral (Qb p) x := (h.tower_top (Qb p)).isIntegral
  exact minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h'))
theorem isAlgebraic_Qb_iff_mem_Cs {x : X.Ω} : IsAlgebraic (Qb p) x ↔ x ∈ X.ConstantField₃ :=
  ⟨fun h => minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral)), fun ⟨a, h⟩ => h ▸ isAlgebraic_algebraMap a⟩
theorem Pl_iff_ne_top_and_c_mem {V : X.ValuationRings} : IsPlaceTrivialOnConstants ℚ_[p] V ↔ V ≠ ⊤ ∧ ∀ a, X.c a ∈ V := by
  simp only [IsPlaceTrivialOnConstants, isAlgebraic_padic_iff_mem_Cs]; exact and_congr_right fun _ => Set.forall_mem_range
theorem Pl_Qb_iff_Pl_padic {V : X.ValuationRings} : IsPlaceTrivialOnConstants (Qb p) V ↔ IsPlaceTrivialOnConstants ℚ_[p] V := by simp only [IsPlaceTrivialOnConstants, isAlgebraic_padic_iff_mem_Cs, isAlgebraic_Qb_iff_mem_Cs]
theorem mem_Fx_iff_forall_apply_eq {S : Set X.Ω} {s : X.Au} : s ∈ X.PointwiseFixingSubgroup S ↔ ∀ x ∈ S, s x = x := mem_fixingSubgroup_iff _
theorem mem_Fx_insert_Cs_iff {t : X.Ω} {s : X.Au} : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) ↔ s t = t ∧ ∀ a, s (X.c a) = X.c a := by
  simp only [mem_Fx_iff_forall_apply_eq, Set.forall_mem_insert, ClosedCurveField.ConstantField₃, Set.forall_mem_range]
theorem Fx_le_Fx_of_subset {S T : Set X.Ω} (h : S ⊆ T) : X.PointwiseFixingSubgroup T ≤ X.PointwiseFixingSubgroup S := fun _ hs => mem_Fx_iff_forall_apply_eq.2 fun x hx => mem_Fx_iff_forall_apply_eq.1 hs x (h hx)
theorem c_res_eq_apply_c (s : X.Au) (a : Qb p) : X.c (X.res s a) = s (X.c a) := AlgEquiv.restrictNormal_commutes s _ a
theorem res_eq_one_iff_fixes_Cs {s : X.Au} : X.res s = 1 ↔ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := by
  simp only [mem_Fx_iff_forall_apply_eq, ClosedCurveField.ConstantField₃, Set.forall_mem_range, ← c_res_eq_apply_c, X.c.injective.eq_iff, AlgEquiv.ext_iff]; rfl
theorem norm_padicAbsGaloisGroup_apply (σ : padicAbsGaloisGroup p) (a : Qb p) : ‖σ a‖ = ‖a‖ := (spectralNorm_eq_of_equiv σ a).symm
theorem apply_mem_smul_valuationSubring_iff {s : X.Au} {V : X.ValuationRings} {f : X.Ω} : s f ∈ s • V ↔ f ∈ V := ValuationSubring.smul_mem_pointwise_smul_iff
theorem mem_smul_valuationSubring_iff_inv_apply_mem {s : X.Au} {V : X.ValuationRings} {f : X.Ω} : f ∈ s • V ↔ s⁻¹ f ∈ V := ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem
theorem smul_valuationSubring_eq_iff₂ {s : X.Au} {V W : X.ValuationRings} : s • V = W ↔ ∀ f, s f ∈ W ↔ f ∈ V :=
  ⟨fun h f => h ▸ apply_mem_smul_valuationSubring_iff, fun h => by ext f; rw [mem_smul_valuationSubring_iff_inv_apply_mem, ← h]; simp⟩
theorem Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem {V : X.ValuationRings} {f : X.Ω} : V.valuation f < 1 ↔ f = 0 ∨ f⁻¹ ∉ V := by
  by_cases h : f = 0
  · simp [h]
  · rw [← V.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv₀ (zero_lt_iff.2 (by simpa))]; simp [h]
theorem valuation_smul_apply_lt_one_iff {s : X.Au} {V : X.ValuationRings} {f : X.Ω} : (s • V).valuation (s f) < 1 ↔ V.valuation f < 1 := by
  rw [Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, ← map_inv₀, apply_mem_smul_valuationSubring_iff, map_eq_zero]
section
variable {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {f g : X.Ω}
include v
theorem c_mem_valuationSubring (a : Qb p) : X.c a ∈ V := (Pl_iff_ne_top_and_c_mem.1 v).2 a
theorem valuation_c_lt_one_iff {a : Qb p} : V.valuation (X.c a) < 1 ↔ a = 0 := by
  rw [Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, ← map_inv₀, map_eq_zero]; exact or_iff_left (not_not.2 (c_mem_valuationSubring v _))
theorem valuation_c_eq_one {a : Qb p} (h : a ≠ 0) : V.valuation (X.c a) = 1 :=
  ((V.valuation_le_one_iff _).2 (c_mem_valuationSubring v a)).eq_of_not_lt fun l => h ((valuation_c_lt_one_iff v).1 l)
theorem Pl_smul_valuationSubring (s : X.Au) : IsPlaceTrivialOnConstants ℚ_[p] (s • V) :=
  Pl_iff_ne_top_and_c_mem.2 ⟨fun h => v.1 (eq_top_iff.2 fun f _ => (apply_mem_smul_valuationSubring_iff (s := s)).1 (h ▸ trivial)), fun a => by rw [mem_smul_valuationSubring_iff_inv_apply_mem, ← c_res_eq_apply_c]; exact c_mem_valuationSubring v _⟩
theorem valuation_sub_placeValue_lt_one (h : f ∈ V) : V.valuation (f - X.c (X.ev V f)) < 1 := by
  obtain ⟨⟨c, hc⟩, e⟩ := MarkedLine.exists_algebraicClosure_valuation_sub_lt_one X.dim (Pl_Qb_iff_Pl_padic.2 v) h
  obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (mem_algebraicClosure_iff.1 hc)
  exact Classical.epsilon_spec (p := fun a => V.valuation (f - X.c a) < 1) ⟨a, e⟩
theorem mem_of_valuation_sub_c_lt_one {a : Qb p} (h : V.valuation (f - X.c a) < 1) : f ∈ V := by
  simpa using add_mem ((V.valuation_le_one_iff _).1 h.le) (c_mem_valuationSubring v a)
theorem ev_eq_of_valuation_sub_c_lt_one {a : Qb p} (h : V.valuation (f - X.c a) < 1) : X.ev V f = a := by
  have := V.valuation.map_sub_lt h (valuation_sub_placeValue_lt_one v (mem_of_valuation_sub_c_lt_one v h))
  rwa [sub_sub_sub_cancel_left, ← map_sub, valuation_c_lt_one_iff v, sub_eq_zero] at this
theorem mem_and_ev_eq_iff_valuation_sub_c_lt_one {a : Qb p} : f ∈ V ∧ X.ev V f = a ↔ V.valuation (f - X.c a) < 1 :=
  ⟨fun h => h.2 ▸ valuation_sub_placeValue_lt_one v h.1, fun h => ⟨mem_of_valuation_sub_c_lt_one v h, ev_eq_of_valuation_sub_c_lt_one v h⟩⟩
theorem placeValue_const (a : Qb p) : X.ev V (X.c a) = a := ev_eq_of_valuation_sub_c_lt_one v (by simp)
theorem place_ev_zero : X.ev V 0 = 0 := ev_eq_of_valuation_sub_c_lt_one v (by simp)
theorem placeValue_one : X.ev V 1 = 1 := ev_eq_of_valuation_sub_c_lt_one v (by simp)
theorem place_ev_add (h : f ∈ V) (k : g ∈ V) : X.ev V (f + g) = X.ev V f + X.ev V g :=
  ev_eq_of_valuation_sub_c_lt_one v (by rw [map_add, add_sub_add_comm]; exact V.valuation.map_add_lt (valuation_sub_placeValue_lt_one v h) (valuation_sub_placeValue_lt_one v k))
theorem place_ev_mul (h : f ∈ V) (k : g ∈ V) : X.ev V (f * g) = X.ev V f * X.ev V g := by
  refine ev_eq_of_valuation_sub_c_lt_one v ?_
  rw [map_mul, show ∀ a b : X.Ω, f * g - a * b = (f - a) * g + a * (g - b) from fun a b => by ring]
  refine V.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 k)).trans_lt (valuation_sub_placeValue_lt_one v h)
  · exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 (c_mem_valuationSubring v _))).trans_lt (valuation_sub_placeValue_lt_one v k)
end
def placeValueRingHom {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) : V →+* Qb p where
  toFun f := X.ev V f
  map_one' := placeValue_one v
  map_zero' := place_ev_zero v
  map_add' f g := place_ev_add v f.2 g.2
  map_mul' f g := place_ev_mul v f.2 g.2
section
variable {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {f g : X.Ω}
include v
theorem placeValueRingHom_apply (f : V) : placeValueRingHom v f = X.ev V f := rfl
theorem place_ev_neg (h : f ∈ V) : X.ev V (-f) = -X.ev V f := map_neg (placeValueRingHom v) ⟨f, h⟩
theorem place_ev_sub (h : f ∈ V) (k : g ∈ V) : X.ev V (f - g) = X.ev V f - X.ev V g := map_sub (placeValueRingHom v) ⟨f, h⟩ ⟨g, k⟩
theorem place_ev_pow (h : f ∈ V) (n : ℕ) : X.ev V (f ^ n) = X.ev V f ^ n := map_pow (placeValueRingHom v) ⟨f, h⟩ n
theorem place_ev_c_mul (a : Qb p) (h : f ∈ V) : X.ev V (X.c a * f) = a * X.ev V f := by rw [place_ev_mul v (c_mem_valuationSubring v a) h, placeValue_const v]
theorem place_ev_sum {ι : Type*} (s : Finset ι) (f : ι → X.Ω) (h : ∀ i ∈ s, f i ∈ V) : X.ev V (∑ i ∈ s, f i) = ∑ i ∈ s, X.ev V (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using place_ev_zero v
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons, Finset.sum_cons, place_ev_add v h.1 (sum_mem h.2), ih h.2]
theorem place_ev_prod {ι : Type*} (s : Finset ι) (f : ι → X.Ω) (h : ∀ i ∈ s, f i ∈ V) : X.ev V (∏ i ∈ s, f i) = ∏ i ∈ s, X.ev V (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using placeValue_one v
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.prod_cons, Finset.prod_cons, place_ev_mul v h.1 (prod_mem h.2), ih h.2]
theorem ev_eq_zero_iff_valuation_lt_one (h : f ∈ V) : X.ev V f = 0 ↔ V.valuation f < 1 := by simpa [h] using mem_and_ev_eq_iff_valuation_sub_c_lt_one v (f := f) (a := 0)
theorem valuation_eq_one_iff_mem_and_ev_ne_zero : V.valuation f = 1 ↔ f ∈ V ∧ X.ev V f ≠ 0 :=
  ⟨fun h => have m := (V.valuation_le_one_iff _).1 h.le; ⟨m, fun e => ((ev_eq_zero_iff_valuation_lt_one v m).1 e).ne h⟩,
    fun h => ((V.valuation_le_one_iff _).2 h.1).eq_of_not_lt fun l => h.2 ((ev_eq_zero_iff_valuation_lt_one v h.1).2 l)⟩
theorem inv_mem_and_ev_inv (h : f ∈ V) (k : X.ev V f ≠ 0) : f⁻¹ ∈ V ∧ X.ev V f⁻¹ = (X.ev V f)⁻¹ := by
  have u := (valuation_eq_one_iff_mem_and_ev_ne_zero v).2 ⟨h, k⟩
  have m : f⁻¹ ∈ V := (V.valuation_le_one_iff _).1 (by simp [u])
  have z : f ≠ 0 := fun e => by simp [e] at u
  exact ⟨m, eq_inv_of_mul_eq_one_right (by rw [← place_ev_mul v h m, mul_inv_cancel₀ z, placeValue_one v])⟩
theorem div_mem_and_ev_div (h : f ∈ V) (k : g ∈ V) (n : X.ev V g ≠ 0) : f / g ∈ V ∧ X.ev V (f / g) = X.ev V f / X.ev V g := by
  rw [div_eq_mul_inv, div_eq_mul_inv, place_ev_mul v h (inv_mem_and_ev_inv v k n).1, (inv_mem_and_ev_inv v k n).2]; exact ⟨mul_mem h (inv_mem_and_ev_inv v k n).1, rfl⟩
theorem zpow_mem_and_ev_zpow (h : f ∈ V) (k : X.ev V f ≠ 0) (n : ℤ) : f ^ n ∈ V ∧ X.ev V (f ^ n) = X.ev V f ^ n := by
  cases n with
  | ofNat n => simpa using ⟨pow_mem h n, place_ev_pow v h n⟩
  | negSucc n =>
    simp only [zpow_negSucc, ← place_ev_pow v h]
    exact inv_mem_and_ev_inv v (pow_mem h _) (by rw [place_ev_pow v h]; exact pow_ne_zero _ k)
theorem inv_mem_and_ev_inv_eq_zero_of_notMem (h : f ∉ V) : f⁻¹ ∈ V ∧ X.ev V f⁻¹ = 0 := (mem_and_ev_eq_iff_valuation_sub_c_lt_one v).2 (by rw [map_zero, sub_zero, Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem, inv_inv]; exact .inr h)
theorem aeval_mem_and_ev_aeval (h : f ∈ V) (q : (Qb p)[X]) : aeval f q ∈ V ∧ X.ev V (aeval f q) = q.eval (X.ev V f) := by
  have m : ∀ i, X.c (q.coeff i) * f ^ i ∈ V := fun i => mul_mem (c_mem_valuationSubring v _) (pow_mem h i)
  rw [aeval_def, eval₂_eq_sum_range, eval_eq_sum_range]
  exact ⟨sum_mem fun i _ => m i, (place_ev_sum v _ _ fun i _ => m i).trans (Finset.sum_congr rfl fun i _ => by rw [place_ev_c_mul v _ (pow_mem h i), place_ev_pow v h])⟩
theorem ev_smul_apply_eq_res_ev (s : X.Au) (h : f ∈ V) : X.ev (s • V) (s f) = X.res s (X.ev V f) :=
  ev_eq_of_valuation_sub_c_lt_one (Pl_smul_valuationSubring v s) (by rw [c_res_eq_apply_c, ← map_sub, valuation_smul_apply_lt_one_iff]; exact valuation_sub_placeValue_lt_one v h)
theorem ev_smul_apply_of_fixes_c {s : X.Au} (hs : ∀ a, s (X.c a) = X.c a) (h : f ∈ V) : X.ev (s • V) (s f) = X.ev V f :=
  X.c.injective (by rw [ev_smul_apply_eq_res_ev v s h, c_res_eq_apply_c, hs])
end
theorem mem_PP_iff₂ {t : X.Ω} {Z : Set (Qb p)} {V : X.ValuationRings} : V ∈ X.PP t Z ↔ IsPlaceTrivialOnConstants ℚ_[p] V ∧ t ∈ V ∧ X.ev V t ∈ Z := Iff.rfl
theorem PP_mono {t : X.Ω} {Z Z' : Set (Qb p)} (h : Z ⊆ Z') : X.PP t Z ⊆ X.PP t Z' := fun _ m => ⟨m.1, m.2.1, h m.2.2⟩
theorem smul_mem_PP_of_mem_Fx_insert_Cs {t : X.Ω} {Z : Set (Qb p)} {V : X.ValuationRings} {s : X.Au} (hs : s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (h : V ∈ X.PP t Z) : s • V ∈ X.PP t Z := by
  obtain ⟨a, b⟩ := mem_Fx_insert_Cs_iff.1 hs
  have := ev_smul_apply_of_fixes_c h.1 b h.2.1
  have m := (apply_mem_smul_valuationSubring_iff (s := s)).2 h.2.1
  rw [a] at this m
  exact ⟨Pl_smul_valuationSubring h.1 s, m, this ▸ h.2.2⟩
section
variable {c : AnnulusChart X} {f g : X.Ω} {M N : ℝ}
theorem Y0_subset_Y : c.Y0 ⊆ c.Y := PP_mono Set.sdiff_subset
theorem tau_add_pow_prime_pow_eq_tau (c : AnnulusChart X) (m j : ℕ) : c.τ (m + j) ^ p ^ j = c.τ m := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, ← add_assoc, c.rt, ih]
theorem chart_Bd_mono (h : c.Bd f M) (l : M ≤ N) : c.Bd f N := fun V m => ⟨(h V m).1, (h V m).2.trans l⟩
theorem chart_Bd_c_norm (a : Qb p) : c.Bd (X.c a) ‖a‖ := fun _ m => ⟨c_mem_valuationSubring m.1 a, by rw [placeValue_const m.1]⟩
theorem chart_Bd_zero (h : 0 ≤ M) : c.Bd 0 M := fun _ m => ⟨zero_mem _, by rwa [place_ev_zero m.1, norm_zero]⟩
theorem chart_Bd_one : c.Bd 1 1 := fun _ m => ⟨one_mem _, by rw [placeValue_one m.1, norm_one]⟩
theorem chart_Bd_tau_zero_one : c.Bd (c.τ 0) 1 := fun _ m => ⟨m.2.1, m.2.2.2.1⟩
theorem chart_Bd_add (h : c.Bd f M) (k : c.Bd g M) : c.Bd (f + g) M := fun V m => ⟨add_mem (h V m).1 (k V m).1, by
  rw [place_ev_add m.1 (h V m).1 (k V m).1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h V m).2 (k V m).2)⟩
theorem chart_Bd_neg (h : c.Bd f M) : c.Bd (-f) M := fun V m => ⟨neg_mem (h V m).1, by rw [place_ev_neg m.1 (h V m).1, norm_neg]; exact (h V m).2⟩
theorem chart_Bd_sub (h : c.Bd f M) (k : c.Bd g M) : c.Bd (f - g) M := sub_eq_add_neg f g ▸ chart_Bd_add h (chart_Bd_neg k)
theorem chart_Bd_mul (h : c.Bd f M) (k : c.Bd g N) : c.Bd (f * g) (M * N) := fun V m => ⟨mul_mem (h V m).1 (k V m).1, by
  rw [place_ev_mul m.1 (h V m).1 (k V m).1, norm_mul]; exact mul_le_mul (h V m).2 (k V m).2 (norm_nonneg _) ((norm_nonneg _).trans (h V m).2)⟩
theorem chart_Bd_pow (h : c.Bd f M) (n : ℕ) : c.Bd (f ^ n) (M ^ n) := fun V m => ⟨pow_mem (h V m).1 n, by
  rw [place_ev_pow m.1 (h V m).1, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h V m).2 n⟩
theorem chart_Bd_sum {ι : Type*} (s : Finset ι) (f : ι → X.Ω) (z : 0 ≤ M) (h : ∀ i ∈ s, c.Bd (f i) M) : c.Bd (∑ i ∈ s, f i) M :=
  Finset.sum_induction f (c.Bd · M) (fun _ _ => chart_Bd_add) (chart_Bd_zero z) h
theorem chart_Bd_prod {ι : Type*} (s : Finset ι) (f : ι → X.Ω) (M : ι → ℝ) (h : ∀ i ∈ s, c.Bd (f i) (M i)) : c.Bd (∏ i ∈ s, f i) (∏ i ∈ s, M i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using chart_Bd_one
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.prod_cons, Finset.prod_cons]; exact chart_Bd_mul h.1 (ih h.2)
theorem mem_chartGroup_iff_fixes_coord {s : X.Au} : s ∈ c.G ↔ s (c.τ 0) = c.τ 0 := by simp [mem_Fx_iff_forall_apply_eq]
theorem galois_apply_mem_Z (σ : padicAbsGaloisGroup p) {z : Qb p} (h : z ∈ c.Z) : σ z ∈ c.Z := by
  have : aeval (σ z) c.g = σ (aeval z c.g) := aeval_algHom_apply (σ.toRingEquiv.toRingHom.toIntAlgHom) z c.g
  simpa only [AnnulusChart.Z, Set.mem_ofPred_eq, this, norm_padicAbsGaloisGroup_apply] using h
theorem smul_mem_Y_of_mem_G {s : X.Au} (hs : s ∈ c.G) {V : X.ValuationRings} (h : V ∈ c.Y) : s • V ∈ c.Y := by
  have := ev_smul_apply_eq_res_ev h.1 s h.2.1
  have m := (apply_mem_smul_valuationSubring_iff (s := s)).2 h.2.1
  rw [mem_chartGroup_iff_fixes_coord.1 hs] at this m
  exact ⟨Pl_smul_valuationSubring h.1 s, m, this ▸ galois_apply_mem_Z _ h.2.2⟩
theorem smul_mem_Y0_of_mem_G {s : X.Au} (hs : s ∈ c.G) {V : X.ValuationRings} (h : V ∈ c.Y0) : s • V ∈ c.Y0 := by
  have := ev_smul_apply_eq_res_ev h.1 s h.2.1
  have m := smul_mem_Y_of_mem_G hs (Y0_subset_Y h)
  rw [mem_chartGroup_iff_fixes_coord.1 hs] at this
  exact ⟨m.1, m.2.1, m.2.2, by simpa [this] using h.2.2.2⟩
theorem Bd_apply_of_mem_G {s : X.Au} (hs : s ∈ c.G) (h : c.Bd f M) : c.Bd (s f) M := fun V m => by
  have k := smul_mem_Y_of_mem_G (inv_mem hs) m
  have e := ev_smul_apply_eq_res_ev k.1 s (h _ k).1
  have r := (apply_mem_smul_valuationSubring_iff (s := s)).2 (h _ k).1
  rw [smul_inv_smul] at e r
  exact ⟨r, by rw [e, norm_padicAbsGaloisGroup_apply]; exact (h _ k).2⟩
end
end ProPGrothendieck.SenTheoryCharts
