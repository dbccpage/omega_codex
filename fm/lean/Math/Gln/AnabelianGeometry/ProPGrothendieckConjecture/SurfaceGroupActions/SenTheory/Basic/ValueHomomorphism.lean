import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem bas_norm_gal (σ : padicAbsGaloisGroup p) (a : Qb p) : ‖σ a‖ = ‖a‖ := isom_bar σ a
theorem bas_c_inj : Function.Injective X.c := X.c.injective
theorem bas_s_c (s : X.Au) (a : Qb p) : s (X.c a) = X.c (X.res s a) := (AlgEquiv.restrictNormal_commutes s (Qb p) a).symm
theorem mem_pointwiseFixer_iff₂ {S : Set X.Ω} {s : X.Au} : s ∈ X.PointwiseFixingSubgroup S ↔ ∀ x ∈ S, s x = x := mem_fixingSubgroup_iff _
theorem bas_res_eq_one {s : X.Au} : X.res s = 1 ↔ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := by
  rw [mem_pointwiseFixer_iff₂]
  constructor
  · rintro h _ ⟨a, rfl⟩; rw [bas_s_c, h]; rfl
  · intro h; ext a; exact bas_c_inj (by rw [← bas_s_c]; exact h _ ⟨a, rfl⟩)
theorem bas_smul_mem {V : X.ValuationRings} {s : X.Au} {f : X.Ω} : s f ∈ s • V ↔ f ∈ V := ValuationSubring.smul_mem_pointwise_smul_iff
theorem bas_c_mem {V : X.ValuationRings} (hV : IsPlaceTrivialOnConstants ℚ_[p] V) (a : Qb p) : X.c a ∈ V :=
  hV.2 _ ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a).algebraMap)
theorem bas_val_c {V : X.ValuationRings} (hV : IsPlaceTrivialOnConstants ℚ_[p] V) {a : Qb p} (ha : a ≠ 0) : V.valuation (X.c a) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (bas_c_mem hV a)
  have h2 := (V.valuation_le_one_iff _).2 (bas_c_mem hV a⁻¹)
  have h0 : V.valuation (X.c a) ≠ 0 := by simpa using ha
  rw [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h0)] at h2
  exact le_antisymm h1 h2
theorem bas_inv_mem {V : X.ValuationRings} {f : X.Ω} (h : V.valuation f = 1) : f ∈ V ∧ f⁻¹ ∈ V :=
  ⟨(V.valuation_le_one_iff _).1 h.le, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
theorem bas_mem_of_pow {V : X.ValuationRings} {f : X.Ω} {n : ℕ} (hn : n ≠ 0) (h : f ^ n ∈ V) : f ∈ V := by
  rw [← V.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff hn).1 h
end
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {V : X.ValuationRings} (hV : IsPlaceTrivialOnConstants ℚ_[p] V) {f g : X.Ω}
def bas_e : V →+* Qb p := ((ev p X hp).1 V hV).1.choose
theorem bas_e_apply (f : V) : bas_e ev hp hV f = X.ev V f := (((ev p X hp).1 V hV).1.choose_spec f).1
include ev hp hV
theorem bas_ev_spec (hf : f ∈ V) : V.valuation (f - X.c (X.ev V f)) < 1 := by
  have h := ((ev p X hp).1 V hV).1.choose_spec ⟨f, hf⟩
  rw [h.1] at h; exact h.2
theorem bas_ev_c (a : Qb p) : X.ev V (X.c a) = a := ((ev p X hp).1 V hV).2.1 a
theorem bas_ev_zero : X.ev V 0 = 0 := by simpa using bas_ev_c ev hp hV 0
theorem bas_ev_one : X.ev V 1 = 1 := by simpa using bas_ev_c ev hp hV 1
theorem bas_ev_add (hf : f ∈ V) (hg : g ∈ V) : X.ev V (f + g) = X.ev V f + X.ev V g := by
  have h := map_add (bas_e ev hp hV) ⟨f, hf⟩ ⟨g, hg⟩
  simp only [bas_e_apply] at h
  exact h
theorem bas_ev_sub (hf : f ∈ V) (hg : g ∈ V) : X.ev V (f - g) = X.ev V f - X.ev V g := by
  have h := map_sub (bas_e ev hp hV) ⟨f, hf⟩ ⟨g, hg⟩
  simp only [bas_e_apply] at h
  exact h
theorem bas_ev_neg (hf : f ∈ V) : X.ev V (-f) = -X.ev V f := by
  have h := map_neg (bas_e ev hp hV) ⟨f, hf⟩
  simp only [bas_e_apply] at h
  exact h
theorem bas_ev_mul (hf : f ∈ V) (hg : g ∈ V) : X.ev V (f * g) = X.ev V f * X.ev V g := by
  have h := map_mul (bas_e ev hp hV) ⟨f, hf⟩ ⟨g, hg⟩
  simp only [bas_e_apply] at h
  exact h
theorem bas_ev_pow (hf : f ∈ V) (n : ℕ) : X.ev V (f ^ n) = X.ev V f ^ n := by
  have h := map_pow (bas_e ev hp hV) ⟨f, hf⟩ n
  simp only [bas_e_apply] at h
  exact h
theorem bas_ev_c_mul (a : Qb p) (hf : f ∈ V) : X.ev V (X.c a * f) = a * X.ev V f := by
  rw [bas_ev_mul ev hp hV (bas_c_mem hV a) hf, bas_ev_c ev hp hV]
theorem bas_ev_sum {ι : Type*} (s : Finset ι) {u : ι → X.Ω} (hu : ∀ i ∈ s, u i ∈ V) : X.ev V (∑ i ∈ s, u i) = ∑ i ∈ s, X.ev V (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bas_ev_zero ev hp hV
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ V := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bas_ev_add ev hp hV (hu a (Finset.mem_insert_self _ _)) (sum_mem hs), ih hs]
theorem bas_ev_prod {ι : Type*} (s : Finset ι) {u : ι → X.Ω} (hu : ∀ i ∈ s, u i ∈ V) : X.ev V (∏ i ∈ s, u i) = ∏ i ∈ s, X.ev V (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bas_ev_one ev hp hV
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, u i ∈ V := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, bas_ev_mul ev hp hV (hu a (Finset.mem_insert_self _ _)) (prod_mem hs), ih hs]
theorem bas_ev_inv (h : V.valuation f = 1) : X.ev V f⁻¹ = (X.ev V f)⁻¹ := by
  have h0 : f ≠ 0 := by rintro rfl; simp at h
  have := bas_ev_mul ev hp hV (bas_inv_mem h).1 (bas_inv_mem h).2
  rw [mul_inv_cancel₀ h0, bas_ev_one ev hp hV] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem bas_ev_zpow (h : V.valuation f = 1) (n : ℤ) : X.ev V (f ^ n) = X.ev V f ^ n := by
  cases n with
  | ofNat n => simpa using bas_ev_pow ev hp hV (bas_inv_mem h).1 n
  | negSucc n => rw [zpow_negSucc, zpow_negSucc, bas_ev_inv ev hp hV (by rw [map_pow, h, one_pow]), bas_ev_pow ev hp hV (bas_inv_mem h).1]
theorem bas_ev_ne_zero (hf : f ∈ V) : X.ev V f ≠ 0 ↔ V.valuation f = 1 := by
  have hs := bas_ev_spec ev hp hV hf
  constructor
  · intro h
    have h1 := bas_val_c hV h
    have := Valuation.map_add_eq_of_lt_right V.valuation (h1 ▸ hs)
    rwa [sub_add_cancel, h1] at this
  · intro h h0
    rw [h0, map_zero, sub_zero, h] at hs
    exact lt_irrefl _ hs
theorem bas_ev_eq_zero (hf : f ∈ V) : X.ev V f = 0 ↔ V.valuation f < 1 := by
  rw [← not_iff_not, ← Ne, bas_ev_ne_zero ev hp hV hf, not_lt]
  exact ⟨fun h => h.ge, le_antisymm ((V.valuation_le_one_iff _).2 hf)⟩
theorem bas_ev_eq_iff (hf : f ∈ V) {a : Qb p} : X.ev V f = a ↔ V.valuation (f - X.c a) < 1 := by
  rw [← bas_ev_eq_zero ev hp hV (sub_mem hf (bas_c_mem hV a)), bas_ev_sub ev hp hV hf (bas_c_mem hV a), bas_ev_c ev hp hV, sub_eq_zero]
theorem bas_ev_of_lt {a : Qb p} (h : V.valuation (f - X.c a) < 1) : f ∈ V ∧ X.ev V f = a := by
  have hf : f ∈ V := by simpa using add_mem ((V.valuation_le_one_iff _).1 h.le) (bas_c_mem hV a)
  exact ⟨hf, (bas_ev_eq_iff ev hp hV hf).2 h⟩
theorem bas_ev_aeval (hf : f ∈ V) (q : (Qb p)[X]) : aeval f q ∈ V ∧ X.ev V (aeval f q) = q.eval (X.ev V f) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add, eval_add, bas_ev_add ev hp hV ha.1 hb.1, ha.2, hb.2]; exact ⟨add_mem ha.1 hb.1, rfl⟩
  | monomial n a =>
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem (bas_c_mem hV a) (pow_mem hf n), (bas_ev_c_mul ev hp hV a (pow_mem hf n)).trans (by rw [bas_ev_pow ev hp hV hf])⟩
theorem isPlace_smul₂ (s : X.Au) : IsPlaceTrivialOnConstants ℚ_[p] (s • V) := (((ev p X hp).1 V hV).2.2.1 s).1
theorem bas_ev_smul (s : X.Au) (hf : f ∈ V) : X.ev (s • V) (s f) = X.res s (X.ev V f) := (((ev p X hp).1 V hV).2.2.1 s).2 f hf
theorem bas_eq_of_pow (hf : f ∈ V) (hg : g ∈ V) {n : ℕ} (hn : n ≠ 0) (h : f ^ n = g ^ n) (he : X.ev V f = X.ev V g) (h0 : X.ev V g ≠ 0) : f = g := by
  have h1 := geom_sum₂_mul f g n
  rw [h, sub_self, mul_eq_zero, sub_eq_zero] at h1
  refine h1.resolve_left fun h2 => ?_
  have h3 := bas_ev_sum ev hp hV (Finset.range n) (u := fun i => f ^ i * g ^ (n - 1 - i)) fun i _ => mul_mem (pow_mem hf _) (pow_mem hg _)
  rw [h2, bas_ev_zero ev hp hV, Finset.sum_congr rfl fun i _ => by
    rw [bas_ev_mul ev hp hV (pow_mem hf _) (pow_mem hg _), bas_ev_pow ev hp hV hf, bas_ev_pow ev hp hV hg, he], geom_sum₂_self] at h3
  exact mul_ne_zero (Nat.cast_ne_zero.2 hn) (pow_ne_zero _ h0) h3.symm
end
theorem bas_res_infinite {K : Type*} [Field K] [IsAlgClosed K] (O : ValuationSubring K) : Infinite (IsLocalRing.ResidueField O) := by
  rw [← not_finite_iff_infinite]
  intro hf
  have := Fintype.ofFinite (IsLocalRing.ResidueField O)
  set q := Fintype.card (IsLocalRing.ResidueField O)
  have hq : 1 < q := Fintype.one_lt_card
  have hd : (X ^ q - (X + 1) : K[X]).degree = q := by
    rw [degree_sub_eq_left_of_degree_lt] <;> rw [degree_X_pow]
    rw [← C_1, degree_X_add_C]; exact_mod_cast hq
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ q - (X + 1) : K[X]) (by rw [hd]; exact_mod_cast (by omega : q ≠ 0))
  have hz : z ^ q = z + 1 := by simpa [sub_eq_zero] using hz
  have hm : z ∈ O := by
    rw [← O.valuation_le_one_iff]
    by_contra h
    push Not at h
    have h1 : O.valuation (z + 1) = O.valuation z := Valuation.map_add_eq_of_lt_left _ (by simpa using h)
    rw [← hz, map_pow] at h1
    have := pow_lt_pow_right₀ h hq
    rw [h1, pow_one] at this
    exact lt_irrefl _ this
  have h2 : (⟨z, hm⟩ : O) ^ q = ⟨z, hm⟩ + 1 := Subtype.ext hz
  have h3 := congrArg (IsLocalRing.residue O) h2
  rw [map_pow, map_add, map_one, FiniteField.pow_card] at h3
  simp at h3
theorem bas_units_infinite {p : ℕ} [Fact p.Prime] (g : ℤ[X]) (hg : ∃ i, ¬ (p : ℤ) ∣ g.coeff i) : {z : Qb p | ‖z‖ = 1 ∧ ‖aeval z g‖ = 1}.Infinite := by
  let O := (NormedField.valuation (K := Qb p)).valuationSubring
  have := bas_res_infinite O
  have hn : ∀ z : O, IsLocalRing.residue O z ≠ 0 ↔ ‖(z : Qb p)‖ = 1 := fun z => by
    have h1 : ‖(z : Qb p)‖₊ ≤ 1 := z.2
    rw [Ne, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, not_lt]
    change 1 ≤ ‖(z : Qb p)‖₊ ↔ _
    exact ⟨fun h => congrArg NNReal.toReal (le_antisymm h1 h), fun h => h.ge⟩
  let G := X * g.map (Int.castRingHom (IsLocalRing.ResidueField O))
  have hG : G ≠ 0 := by
    refine mul_ne_zero X_ne_zero fun h => ?_
    obtain ⟨i, hi⟩ := hg
    have h1 := congrArg (coeff · i) h
    simp only [coeff_map, eq_intCast, coeff_zero] at h1
    refine (hn (g.coeff i : O)).2 ?_ (by rw [map_intCast, h1])
    have h2 : ((g.coeff i : O) : Qb p) = algebraMap ℚ_[p] _ (g.coeff i) := by simp
    rw [h2, norm_algebraMap']
    exact le_antisymm (Padic.norm_int_le_one _) (not_lt.1 (mt Padic.norm_intCast_lt_one_iff.1 hi))
  have h1 : {x | ¬ G.IsRoot x}.Infinite := (G.finite_setOfPred_isRoot hG).infinite_compl
  have h2 := h1.preimage (f := IsLocalRing.residue O) (by rw [IsLocalRing.residue_surjective.range_eq]; exact Set.subset_univ _)
  refine (h2.image Subtype.val_injective.injOn).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, G, IsRoot.def, eval_mul, eval_X, mul_eq_zero, not_or] at hz
  refine ⟨(hn z).1 hz.1, ?_⟩
  have h3 : aeval (z : Qb p) g = (aeval z g : O) := aeval_algHom_apply O.subtype.toIntAlgHom z g
  rw [h3, ← hn]
  have h4 := aeval_algHom_apply (IsLocalRing.residue O).toIntAlgHom z g
  intro h
  apply hz.2
  rw [eval_map]
  exact h4.trans h
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (c : AnnulusChart X)
theorem bas_norm_ζ (m : ℕ) : ‖X.ζ m‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero m (Fact.out : p.Prime).ne_zero)).1 (by rw [← norm_pow, (X.ep m).1.pow_eq_one, norm_one])
theorem bas_norm_ϖ : ‖c.ϖ‖ ≤ 1 := by
  rcases c.rad with h | h <;> rw [h]
  · simp
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [bas_norm_ζ])
theorem chart_unitCircle_infinite : {z ∈ c.Z | ‖z‖ = 1}.Infinite :=
  (bas_units_infinite c.g c.un.1).mono fun _ h => ⟨⟨(bas_norm_ϖ c).trans h.1.ge, h.1.le, h.2⟩, h.1⟩
theorem bas_Z0_infinite : (c.Z \ {0}).Infinite := ((chart_unitCircle_infinite c).mono fun _ h => h.1).sdiff (Set.finite_singleton 0)
theorem bas_Z_gal (σ : padicAbsGaloisGroup p) {z : Qb p} (h : z ∈ c.Z) : σ z ∈ c.Z := by
  have h1 : aeval (σ z) c.g = σ (aeval z c.g) := aeval_algHom_apply (σ : Qb p →+* Qb p).toIntAlgHom z c.g
  simpa only [AnnulusChart.Z, Set.mem_ofPred_eq, h1, bas_norm_gal] using h
theorem chart_Y0_subset_Y : c.Y0 ⊆ c.Y := fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩
theorem bas_mem_G {s : X.Au} : s ∈ c.G ↔ s (c.τ 0) = c.τ 0 := by simp [mem_pointwiseFixer_iff₂]
theorem bas_τ_pow_add (m j : ℕ) : c.τ (m + j) ^ p ^ j = c.τ m := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', pow_mul, ← add_assoc, c.rt, ih]
theorem bas_τ_pow (m : ℕ) : c.τ m ^ p ^ m = c.τ 0 := by simpa using bas_τ_pow_add c 0 m
theorem bas_τ_ne (m : ℕ) : c.τ m ≠ 0 := fun h => c.tr (by
  rw [← bas_τ_pow c m, h, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)]; exact isAlgebraic_zero)
theorem bas_τ_mem {V : X.ValuationRings} (hV : V ∈ c.Y) (m : ℕ) : c.τ m ∈ V :=
  bas_mem_of_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero) (bas_τ_pow c m ▸ hV.2.1)
def unramifiedSubfield : Subfield X.Ω where
  carrier := c.UnramifiedElements
  mul_mem' ha hb V hV s hs h := by rw [map_mul, ha V hV s hs h, hb V hV s hs h]
  add_mem' ha hb V hV s hs h := by rw [map_add, ha V hV s hs h, hb V hV s hs h]
  one_mem' _ _ s _ _ := map_one s
  zero_mem' _ _ s _ _ := map_zero s
  neg_mem' ha V hV s hs h := by rw [map_neg, ha V hV s hs h]
  inv_mem' _ ha V hV s hs h := by rw [map_inv₀, ha V hV s hs h]
theorem mem_unramifiedSubfield {f : X.Ω} : f ∈ unramifiedSubfield c ↔ f ∈ c.UnramifiedElements := Iff.rfl
theorem coe_unramifiedSubfield : (unramifiedSubfield c : Set X.Ω) = c.UnramifiedElements := rfl
theorem const_mem_unramified (a : Qb p) : X.c a ∈ c.UnramifiedElements := fun _ _ _ hs _ => mem_pointwiseFixer_iff₂.1 hs _ (Or.inr ⟨a, rfl⟩)
theorem constants_subset_unramified : X.ConstantField₃ ⊆ c.UnramifiedElements := by rintro _ ⟨a, rfl⟩; exact const_mem_unramified c a
variable {c} {f g : X.Ω} {M N : ℝ}
theorem bas_Bd_mono (h : c.Bd f M) (hM : M ≤ N) : c.Bd f N := fun V hV => ⟨(h V hV).1, (h V hV).2.trans hM⟩
variable (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2)
include ev hp
theorem placesOver_point_nonempty (z : Qb p) : (X.PP (c.τ 0) {z}).Nonempty := (((ev p X hp).2 _ c.tr).2.1 z).1
variable (c) in
theorem chart_Y0_nonempty : c.Y0.Nonempty := by
  obtain ⟨z, hz⟩ := (bas_Z0_infinite c).nonempty
  obtain ⟨V, h⟩ := placesOver_point_nonempty (c := c) ev hp z
  exact ⟨V, h.1, h.2.1, h.2.2 ▸ hz⟩
variable (c) in
theorem bas_Y_nonempty : c.Y.Nonempty := (chart_Y0_nonempty c ev hp).mono (chart_Y0_subset_Y c)
theorem bas_ev_T_smul {s : X.Au} (hs : s ∈ c.G) {V : X.ValuationRings} (hV : V ∈ c.Y) : c.τ 0 ∈ s • V ∧ X.ev (s • V) (c.τ 0) = X.res s (X.ev V (c.τ 0)) := by
  have h1 := bas_ev_smul ev hp hV.1 s hV.2.1
  have h2 := (bas_smul_mem (s := s)).2 hV.2.1
  rw [(bas_mem_G c).1 hs] at h1 h2
  exact ⟨h2, h1⟩
theorem bas_smul_Y {s : X.Au} (hs : s ∈ c.G) {V : X.ValuationRings} (hV : V ∈ c.Y) : s • V ∈ c.Y :=
  ⟨isPlace_smul₂ ev hp hV.1 s, (bas_ev_T_smul ev hp hs hV).1, (bas_ev_T_smul ev hp hs hV).2 ▸ bas_Z_gal c _ hV.2.2⟩
theorem smul_mem_chart_Y0 {s : X.Au} (hs : s ∈ c.G) {V : X.ValuationRings} (hV : V ∈ c.Y0) : s • V ∈ c.Y0 := by
  have h := bas_smul_Y ev hp hs (chart_Y0_subset_Y c hV)
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  rw [(bas_ev_T_smul ev hp hs (chart_Y0_subset_Y c hV)).2]
  simpa using hV.2.2.2
theorem bas_ev_τ {V : X.ValuationRings} (hV : V ∈ c.Y) (m : ℕ) : X.ev V (c.τ m) ^ p ^ m = X.ev V (c.τ 0) := by
  rw [← bas_ev_pow ev hp hV.1 (bas_τ_mem c hV m), bas_τ_pow]
theorem bas_ev_τ_ne {V : X.ValuationRings} (hV : V ∈ c.Y0) (m : ℕ) : X.ev V (c.τ m) ≠ 0 := fun h => hV.2.2.2 (by
  rw [← bas_ev_τ ev hp (chart_Y0_subset_Y c hV) m, h, zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)]; rfl)
theorem bas_Bd_nonneg (h : c.Bd f M) : 0 ≤ M := by
  obtain ⟨V, hV⟩ := bas_Y_nonempty c ev hp
  exact (norm_nonneg _).trans (h V hV).2
theorem bas_Bd_add (hf : c.Bd f M) (hg : c.Bd g N) : c.Bd (f + g) (max M N) := fun V hV => ⟨add_mem (hf V hV).1 (hg V hV).1, by
  rw [bas_ev_add ev hp hV.1 (hf V hV).1 (hg V hV).1]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hf V hV).2 (hg V hV).2)⟩
theorem bas_Bd_add' (hf : c.Bd f M) (hg : c.Bd g M) : c.Bd (f + g) M := by simpa using bas_Bd_add ev hp hf hg
theorem bas_Bd_neg (hf : c.Bd f M) : c.Bd (-f) M := fun V hV => ⟨neg_mem (hf V hV).1, by
  rw [bas_ev_neg ev hp hV.1 (hf V hV).1, norm_neg]; exact (hf V hV).2⟩
theorem bas_Bd_sub (hf : c.Bd f M) (hg : c.Bd g N) : c.Bd (f - g) (max M N) := sub_eq_add_neg f g ▸ bas_Bd_add ev hp hf (bas_Bd_neg ev hp hg)
theorem bas_Bd_sub' (hf : c.Bd f M) (hg : c.Bd g M) : c.Bd (f - g) M := by simpa using bas_Bd_sub ev hp hf hg
theorem bas_Bd_mul (hf : c.Bd f M) (hg : c.Bd g N) : c.Bd (f * g) (M * N) := fun V hV => ⟨mul_mem (hf V hV).1 (hg V hV).1, by
  rw [bas_ev_mul ev hp hV.1 (hf V hV).1 (hg V hV).1, norm_mul]
  exact mul_le_mul (hf V hV).2 (hg V hV).2 (norm_nonneg _) (bas_Bd_nonneg ev hp hf)⟩
theorem bas_Bd_c (a : Qb p) : c.Bd (X.c a) ‖a‖ := fun V hV => ⟨bas_c_mem hV.1 a, by rw [bas_ev_c ev hp hV.1]⟩
theorem bas_Bd_c_iff {a : Qb p} : c.Bd (X.c a) M ↔ ‖a‖ ≤ M := by
  obtain ⟨V, hV⟩ := bas_Y_nonempty c ev hp
  exact ⟨fun h => bas_ev_c ev hp hV.1 a ▸ (h V hV).2, bas_Bd_mono (bas_Bd_c ev hp a)⟩
theorem bas_Bd_zero (hM : 0 ≤ M) : c.Bd 0 M := by simpa using (bas_Bd_c_iff (c := c) ev hp (a := 0)).2 (by simpa using hM)
theorem bas_Bd_one : c.Bd 1 1 := by simpa using bas_Bd_c (c := c) ev hp 1
theorem bas_Bd_c_mul (a : Qb p) (hf : c.Bd f M) : c.Bd (X.c a * f) (‖a‖ * M) := bas_Bd_mul ev hp (bas_Bd_c ev hp a) hf
theorem bas_Bd_pow (hf : c.Bd f M) (n : ℕ) : c.Bd (f ^ n) (M ^ n) := by
  induction n with
  | zero => simpa using bas_Bd_one ev hp
  | succ n ih => rw [pow_succ, pow_succ]; exact bas_Bd_mul ev hp ih hf
theorem bas_Bd_sum {ι : Type*} (s : Finset ι) {u : ι → X.Ω} (hM : 0 ≤ M) (hu : ∀ i ∈ s, c.Bd (u i) M) : c.Bd (∑ i ∈ s, u i) M :=
  Finset.sum_induction u (c.Bd · M) (fun _ _ => bas_Bd_add' ev hp) (bas_Bd_zero ev hp hM) hu
theorem bas_Bd_prod {ι : Type*} (s : Finset ι) {u : ι → X.Ω} {m : ι → ℝ} (hu : ∀ i ∈ s, c.Bd (u i) (m i)) : c.Bd (∏ i ∈ s, u i) (∏ i ∈ s, m i) := fun V hV =>
  ⟨prod_mem fun i hi => (hu i hi V hV).1, by
    rw [bas_ev_prod ev hp hV.1 s fun i hi => (hu i hi V hV).1, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => (hu i hi V hV).2⟩
theorem bas_Bd_of_pow {n : ℕ} (hn : n ≠ 0) (hM : 0 ≤ M) (h : c.Bd (f ^ n) (M ^ n)) : c.Bd f M := fun V hV => by
  have h1 := bas_mem_of_pow hn (h V hV).1
  have h2 := (h V hV).2
  rw [bas_ev_pow ev hp hV.1 h1, norm_pow] at h2
  exact ⟨h1, (pow_le_pow_iff_left₀ (norm_nonneg _) hM hn).1 h2⟩
theorem bas_Bd_τ (m : ℕ) : c.Bd (c.τ m) 1 := bas_Bd_of_pow ev hp (pow_ne_zero m (Fact.out : p.Prime).ne_zero) zero_le_one (by
  rw [bas_τ_pow, one_pow]; exact fun V hV => ⟨hV.2.1, hV.2.2.2.1⟩)
theorem bas_Bd_smul {s : X.Au} (hs : s ∈ c.G) (h : c.Bd f M) : c.Bd (s f) M := fun V hV => by
  have h1 := bas_smul_Y ev hp (inv_mem hs) hV
  have h2 := bas_ev_smul ev hp h1.1 s (h _ h1).1
  have h3 := (bas_smul_mem (s := s)).2 (h _ h1).1
  rw [smul_inv_smul] at h2 h3
  exact ⟨h3, by rw [h2, bas_norm_gal]; exact (h _ h1).2⟩
theorem bas_Bd_smul_iff {s : X.Au} (hs : s ∈ c.G) : c.Bd (s f) M ↔ c.Bd f M :=
  ⟨fun h => by simpa using bas_Bd_smul ev hp (inv_mem hs) h, bas_Bd_smul ev hp hs⟩
theorem map_mem_unramified {s : X.Au} (hs : s ∈ c.G) (h : f ∈ c.UnramifiedElements) : s f ∈ c.UnramifiedElements := fun V hV t ht hVt => by
  have h1 := h _ (smul_mem_chart_Y0 ev hp (inv_mem hs) hV) (s⁻¹ * t * s) (mem_pointwiseFixer_iff₂.2 ?_) (by rw [mul_smul, mul_smul, smul_inv_smul, hVt])
  · simpa using congrArg s h1
  · rintro _ (rfl | ⟨a, rfl⟩)
    · have h2 := (bas_mem_G c).1 hs
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2, mem_pointwiseFixer_iff₂.1 ht _ (Or.inl rfl), (bas_mem_G c).1 (inv_mem hs)]
    · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, bas_s_c, mem_pointwiseFixer_iff₂.1 ht _ (Or.inr ⟨_, rfl⟩), ← bas_s_c]; simp
theorem tau_mem_unramified (m : ℕ) : c.τ m ∈ c.UnramifiedElements := fun V hV s hs h => by
  have hm := bas_τ_mem c (chart_Y0_subset_Y c hV) m
  have h1 := bas_ev_smul ev hp hV.1 s hm
  have h2 := (bas_smul_mem (s := s)).2 hm
  rw [h] at h1 h2
  rw [bas_res_eq_one.2 (mem_pointwiseFixer_iff₂.2 fun x hx => mem_pointwiseFixer_iff₂.1 hs x (Or.inr hx))] at h1
  refine bas_eq_of_pow ev hp hV.1 h2 hm (pow_ne_zero m (Fact.out : p.Prime).ne_zero) ?_ h1 (bas_ev_τ_ne ev hp hV m)
  rw [← map_pow, bas_τ_pow, mem_pointwiseFixer_iff₂.1 hs _ (Or.inl rfl)]
theorem const_mem_boundedUnramified (a : Qb p) : X.c a ∈ c.Rb := ⟨const_mem_unramified c a, _, bas_Bd_c ev hp a⟩
theorem tau_mem_boundedUnramified (m : ℕ) : c.τ m ∈ c.Rb := ⟨tau_mem_unramified ev hp m, _, bas_Bd_τ ev hp m⟩
theorem map_mem_boundedUnramified {s : X.Au} (hs : s ∈ c.G) (h : f ∈ c.Rb) : s f ∈ c.Rb := ⟨map_mem_unramified ev hp hs h.1, h.2.imp fun _ => bas_Bd_smul ev hp hs⟩
variable (c) in
def boundedUnramifiedSubring₂ : Subring X.Ω where
  carrier := c.Rb
  mul_mem' := fun ⟨h, _, h'⟩ ⟨k, _, k'⟩ => ⟨(unramifiedSubfield c).mul_mem h k, _, bas_Bd_mul ev hp h' k'⟩
  add_mem' := fun ⟨h, _, h'⟩ ⟨k, _, k'⟩ => ⟨(unramifiedSubfield c).add_mem h k, _, bas_Bd_add ev hp h' k'⟩
  one_mem' := ⟨(unramifiedSubfield c).one_mem, _, bas_Bd_one ev hp⟩
  zero_mem' := ⟨(unramifiedSubfield c).zero_mem, _, bas_Bd_zero ev hp le_rfl⟩
  neg_mem' := fun ⟨h, _, h'⟩ => ⟨(unramifiedSubfield c).neg_mem h, _, bas_Bd_neg ev hp h'⟩
theorem mem_boundedUnramifiedSubring : f ∈ boundedUnramifiedSubring₂ c ev hp ↔ f ∈ c.Rb := Iff.rfl
theorem coe_boundedUnramifiedSubring : (boundedUnramifiedSubring₂ c ev hp : Set X.Ω) = c.Rb := rfl
end
end ProPGrothendieck.SenTheoryCharts
