import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.V
open Polynomial
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable (K) in
def integralCoefficientSubring : Subring K where
  carrier := {a | ‖a‖ ≤ 1}
  mul_mem' := fun {a b} h h' => by simpa using mul_le_one₀ h (norm_nonneg b) h'
  one_mem' := by simp
  add_mem' := fun {a b} h h' => (IsUltrametricDist.norm_add_le_max a b).trans (max_le h h')
  zero_mem' := by simp
  neg_mem' := fun {a} h => by simpa using h
theorem t0_lift {F : Type} [Field F] (A : Subring F) {P : F[X]} : (∀ m, P.coeff m ∈ A) ↔ P ∈ lifts A.subtype := by
  rw [lifts_iff_coeff_lifts]; simp
theorem t0_eval {F : Type} [Field F] (A : Subring F) {P : F[X]} (h : ∀ m, P.coeff m ∈ A) {x : F} (hx : x ∈ A) : P.eval x ∈ A := by
  rw [eval_eq_sum_range]; exact A.sum_mem fun i _ => A.mul_mem (h i) (A.pow_mem hx i)
theorem t0_div {F : Type} [Field F] (A : Subring F) {P G : F[X]} (hm : P.Monic) (hP : ∀ m, P.coeff m ∈ A) (hG : ∀ m, G.coeff m ∈ A) : (∀ m, (G /ₘ P).coeff m ∈ A) ∧ ∀ m, (G %ₘ P).coeff m ∈ A := by
  obtain ⟨P', rfl, -, hm'⟩ := lifts_and_degree_eq_and_monic ((t0_lift A).1 hP) hm
  obtain ⟨G', rfl⟩ := (t0_lift A).1 hG
  simp only [coe_mapRingHom]
  rw [← map_divByMonic _ hm', ← map_modByMonic _ hm']
  exact ⟨fun m => by simp, fun m => by simp⟩
theorem t0_dvd {P G : K[X]} (hm : P.Monic) (hP : ∀ m, P.coeff m ∈ integralCoefficientSubring K) (hG : ∀ m, G.coeff m ∈ integralCoefficientSubring K) (h : P ∣ G) {x : K} (hx : ‖x‖ ≤ 1) : ‖G.eval x‖ ≤ ‖P.eval x‖ := by
  have h1 := t0_eval _ (t0_div _ hm hP hG).1 hx
  obtain ⟨Q, rfl⟩ := h
  rw [mul_divByMonic_cancel_left _ hm] at h1
  rw [eval_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h1
variable [IsAlgClosed K]
theorem t0_int {P : K[X]} (hm : P.Monic) (h : ∀ r, P.IsRoot r → ‖r‖ ≤ 1) : ∀ m, P.coeff m ∈ integralCoefficientSubring K := by
  rw [t0_lift, (IsAlgClosed.splits P).eq_prod_roots_of_monic hm]
  refine Subsemiring.multiset_prod_mem _ _ fun Q hQ => ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hQ
  exact ⟨X - C ⟨r, h r (isRoot_of_mem_roots hr)⟩, by simp⟩
omit [IsUltrametricDist K] in
theorem t0_near {P : K[X]} (hm : P.Monic) (hd : P.natDegree ≠ 0) {x : K} {δ : ℝ} (h0 : 0 < δ) (h : ‖P.eval x‖ ≤ δ ^ P.natDegree) : ∃ r, P.IsRoot r ∧ ‖x - r‖ ≤ δ := by
  by_contra hc
  push Not at hc
  have hcard := (IsAlgClosed.splits P).natDegree_eq_card_roots
  have e : ‖P.eval x‖ = (P.roots.map fun r => ‖x - r‖).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hm]
    rw [eval_multiset_prod, ← normHom_apply, map_multiset_prod]; simp
  have : (P.roots.map fun _ => δ).prod < (P.roots.map fun r => ‖x - r‖).prod :=
    Multiset.prod_map_lt_prod_map (by rw [← Multiset.card_pos, ← hcard]; omega) _ _ (fun _ _ => h0) fun r hr => hc r (isRoot_of_mem_roots hr)
  simp only [Multiset.map_const', Multiset.prod_replicate, ← hcard, ← e] at this
  exact absurd h (not_le.2 this)
omit [IsAlgClosed K] in
theorem t0_conj [CompleteSpace K] {E : Subfield K} (hc : IsClosed (E : Set K)) {π : K} (hπ : π ∈ E) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) {r s : K} (hr : IsIntegral E r) (hs : aeval s (minpoly E r) = 0) : ‖s‖ = ‖r‖ := by
  let : NontriviallyNormedField E := NontriviallyNormedField.ofNormNeOne ⟨⟨π, hπ⟩, fun h => h0 (congrArg Subtype.val h), h1.ne⟩
  have : CompleteSpace E := hc.completeSpace_coe
  have hs' : IsIntegral E s := ⟨_, minpoly.monic hr, hs⟩
  let : NormedAlgebra E (algebraicClosure E K) := { norm_smul_le := fun a b => (norm_mul (a : K) (b : K)).le }
  have key : ∀ a (h : IsIntegral E a), ‖a‖ = spectralValue (minpoly E a) := fun a h => by
    have := NormedAlgebra.norm_eq_spectralNorm E (⟨a, mem_algebraicClosure_iff'.2 h⟩ : algebraicClosure E K)
    rw [spectralNorm, IntermediateField.minpoly_eq] at this
    exact this
  rw [key r hr, key s hs', minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hr) hs (minpoly.monic hr)]
omit [IsUltrametricDist K] in
theorem t0_min {E : Subfield K} {x : K} (h : IsThinOver E x) {δ : ℝ} (h0 : 0 < δ) : ∃ r : K, IsIntegral E r ∧ ‖aeval x (minpoly E r)‖ ≤ δ ^ (minpoly E r).natDegree := by
  obtain ⟨P, hm, hd, hE, hP⟩ := h δ h0
  obtain ⟨P, rfl, -, hm'⟩ := lifts_and_degree_eq_and_monic ((t0_lift E.toSubring).1 hE) hm
  rw [hm'.natDegree_map] at hd hP
  have hP' : ‖aeval x (P : E[X])‖ ≤ δ ^ P.natDegree := by rw [aeval_def, eval₂_eq_eval_map]; exact hP
  clear hP hE hm
  induction' hn : P.natDegree using Nat.strong_induction_on with n ih generalizing P
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_aeval_eq_zero K (P : E[X]) (fun h => hd (natDegree_eq_of_degree_eq_some h))
  have hi : IsIntegral E r := ⟨_, hm', hr⟩
  obtain ⟨Q, hQ⟩ := minpoly.dvd E r hr
  by_cases hh : ‖aeval x (minpoly E r)‖ ≤ δ ^ (minpoly E r).natDegree
  · exact ⟨r, hi, hh⟩
  have mQ : Q.Monic := (minpoly.monic hi).of_mul_monic_left (hQ ▸ hm')
  have dQ : P.natDegree = (minpoly E r).natDegree + Q.natDegree := by rw [hQ]; exact (minpoly.monic hi).natDegree_mul mQ
  have pos := minpoly.natDegree_pos hi
  rw [dQ, pow_add, hQ, map_mul, norm_mul] at hP'
  refine ih Q.natDegree (by omega) Q (fun h => hh ?_) mQ ?_ rfl
  · rw [mQ.natDegree_eq_zero.1 h] at hP'; rw [map_one, norm_one, mul_one, natDegree_one, pow_zero, mul_one] at hP'; exact hP'
  · by_contra h2
    exact absurd hP' (not_le.2 (mul_lt_mul'' (not_le.1 hh) (not_le.1 h2) (by positivity) (by positivity)))
omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem t0_smul {E : Subfield K} {x a : K} (h : IsThinOver E x) (ha : a ∈ E) : IsThinOver E (a * x) := fun δ h0 => by
  obtain ⟨P, hm, hd, hE, hP⟩ := h (δ / (‖a‖ + 1)) (by positivity)
  refine ⟨P.scaleRoots a, (monic_scaleRoots_iff a).2 hm, by simpa, fun m => by simpa using E.mul_mem (hE m) (E.pow_mem ha _), ?_⟩
  rw [scaleRoots_eval_mul, natDegree_scaleRoots, norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_
  rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem t0_small {π : K} (h1 : ‖π‖ < 1) (x : K) : ∀ᶠ n in Filter.atTop, ‖π ^ n * x‖ < 1 := by
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one h1).mul_const x).norm
  simpa using this.eventually (gt_mem_nhds (by simp))
variable [CompleteSpace K] {E : Subfield K} (hc : IsClosed (E : Set K)) {π : K} (hπ : π ∈ E) (h0 : π ≠ 0) (h1 : ‖π‖ < 1)
include hc hπ h0 h1
theorem minpoly_coeff_mem_of_norm_le_one {r : K} (hr : IsIntegral E r) (h : ‖r‖ ≤ 1) : ∀ m, ((minpoly E r).map (algebraMap E K)).coeff m ∈ integralCoefficientSubring K :=
  t0_int ((minpoly.monic hr).map _) fun s hs => by rw [t0_conj hc hπ h0 h1 hr (by rwa [IsRoot, eval_map_algebraMap] at hs)]; exact h
theorem t0_min' {x : K} (h : IsThinOver E x) {δ : ℝ} (hδ : 0 < δ) : ∃ r : K, IsIntegral E r ∧ ‖aeval x (minpoly E r)‖ ≤ δ ^ (minpoly E r).natDegree ∧ ‖r‖ = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0, isIntegral_zero, by simp [hx, hδ.le], by simp [hx]⟩
  have px : 0 < ‖x‖ := norm_pos_iff.2 hx
  have pm : 0 < min δ (‖x‖ / 2) := lt_min hδ (by positivity)
  obtain ⟨r, hr, hP⟩ := t0_min h pm
  obtain ⟨s, hs, hn⟩ := t0_near ((minpoly.monic hr).map (algebraMap E K)) (by rw [natDegree_map]; exact (minpoly.natDegree_pos hr).ne') (x := x) pm (by rwa [natDegree_map, eval_map_algebraMap])
  refine ⟨r, hr, hP.trans (pow_le_pow_left₀ pm.le (min_le_left _ _) _), ?_⟩
  rw [← t0_conj hc hπ h0 h1 hr (by rwa [IsRoot, eval_map_algebraMap] at hs)]
  have : ‖-(x - s)‖ < ‖x‖ := by rw [norm_neg]; linarith [min_le_right δ (‖x‖ / 2)]
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm this.ne'
  rw [max_eq_left this.le] at e; simpa using e
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem isThinOver_aeval_of_norm_coeff_le_one {x : K} (h : IsThinOver E x) (hx : ‖x‖ ≤ 1) (P : E[X]) (hP : ∀ m, ‖(P.coeff m : K)‖ ≤ 1) : IsThinOver E (aeval x P) := fun δ hδ => by
  have pm : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨r, hr, hb, hn⟩ := t0_min' hc hπ h0 h1 h pm
  have hPO : ∀ m, (P.map (algebraMap E K)).coeff m ∈ integralCoefficientSubring K := fun m => by rw [coeff_map]; exact hP m
  have r1 : ‖r‖ ≤ 1 := hn ▸ hx
  have := IntermediateField.adjoin.finiteDimensional hr
  let s : IntermediateField.adjoin E {r} := aeval (IntermediateField.AdjoinSimple.gen E r) P
  have es : (s : K) = aeval r P := (aeval_algebraMap_apply K (IntermediateField.AdjoinSimple.gen E r) P).symm
  have hs : IsIntegral E (aeval r P) := es ▸ (IsIntegral.of_finite E s).algebraMap
  have hd : (minpoly E (aeval r P)).natDegree ≤ (minpoly E r).natDegree := by
    rw [← es, ← IntermediateField.minpoly_eq, ← IntermediateField.adjoin.finrank hr]; exact minpoly.natDegree_le s
  have s1 : ‖aeval r P‖ ≤ 1 := by rw [← eval_map_algebraMap]; exact t0_eval _ hPO r1
  refine ⟨(minpoly E (aeval r P)).map (algebraMap E K), (minpoly.monic hs).map _, by rw [natDegree_map]; exact (minpoly.natDegree_pos hs).ne', fun m => by rw [coeff_map]; exact Subtype.property _, ?_⟩
  have hdv : minpoly E r ∣ (minpoly E (aeval r P)).comp P := minpoly.dvd _ _ (by rw [aeval_comp, minpoly.aeval])
  have hG : ∀ m, (((minpoly E (aeval r P)).comp P).map (algebraMap E K)).coeff m ∈ integralCoefficientSubring K := by
    obtain ⟨A, hA⟩ := (t0_lift _).1 (minpoly_coeff_mem_of_norm_le_one hc hπ h0 h1 hs s1)
    obtain ⟨B, hB⟩ := (t0_lift _).1 hPO
    rw [t0_lift, map_comp, ← hA, ← hB]; exact ⟨A.comp B, by simp [map_comp]⟩
  have := t0_dvd ((minpoly.monic hr).map _) (minpoly_coeff_mem_of_norm_le_one hc hπ h0 h1 hr r1) hG (Polynomial.map_dvd _ hdv) hx
  rw [eval_map_algebraMap, eval_map_algebraMap, aeval_comp] at this
  rw [eval_map_algebraMap, natDegree_map]
  exact this.trans (hb.trans ((pow_le_pow_of_le_one pm.le (min_le_right _ _) hd).trans (pow_le_pow_left₀ pm.le (min_le_left _ _) _)))
theorem t0_poly {x : K} (h : IsThinOver E x) (P : K[X]) (hP : ∀ m, P.coeff m ∈ E) : IsThinOver E (P.eval x) := by
  obtain ⟨P, rfl⟩ := (t0_lift E.toSubring).1 hP
  obtain ⟨n, hn⟩ := (t0_small h1 x).exists
  let a : E := ⟨π, hπ⟩ ^ n
  have a0 : a ≠ 0 := pow_ne_zero _ fun h => h0 (congrArg Subtype.val h)
  let Q : E[X] := (P : E[X]).comp (C a⁻¹ * X)
  obtain ⟨m, hm⟩ := ((Filter.eventually_all_finset Q.support).2 fun i _ => t0_small h1 (Q.coeff i : K)).exists
  have := t0_smul (isThinOver_aeval_of_norm_coeff_le_one hc hπ h0 h1 (t0_smul h a.2) hn.le (C (⟨π, hπ⟩ ^ m) * Q) fun i => by
    by_cases hi : i ∈ Q.support
    · simpa using (hm i hi).le
    · simp [notMem_support_iff.1 hi]) (E.inv_mem (E.pow_mem hπ m))
  convert this using 1
  have a1 : (a : K) ≠ 0 := by simpa using a0
  simp only [Q, map_mul, aeval_C, aeval_comp, aeval_X, coe_mapRingHom]
  rw [show algebraMap E K a⁻¹ * (a * x) = x by simp [Subfield.algebraMap_ofSubfield, a1], show algebraMap E K (⟨π, hπ⟩ ^ m) = π ^ m from rfl, inv_mul_cancel_left₀ (pow_ne_zero _ h0), aeval_def, eval₂_eq_eval_map]; rfl
omit [IsAlgClosed K] [IsUltrametricDist K] in
theorem t0_closed (F : IntermediateField E K) [FiniteDimensional E F] : IsClosed (F.toSubfield : Set K) := by
  let : NontriviallyNormedField E := NontriviallyNormedField.ofNormNeOne ⟨⟨π, hπ⟩, fun h => h0 (congrArg Subtype.val h), h1.ne⟩
  have : CompleteSpace E := hc.completeSpace_coe
  let : NormedSpace E K := { norm_smul_le := fun a b => (norm_mul (a : K) b).le }
  have : FiniteDimensional E F.toSubmodule := ‹_›
  exact F.toSubmodule.closed_of_finiteDimensional
theorem t0_desc (F : IntermediateField E K) [FiniteDimensional E F] {x : K} (h : IsThinOver F.toSubfield x) : IsThinOver E x := by
  have πF : π ∈ F.toSubfield := F.algebraMap_mem ⟨π, hπ⟩
  have cF := t0_closed hc hπ h0 h1 F
  wlog hx : ‖x‖ ≤ 1 generalizing x
  · obtain ⟨n, hn⟩ := (t0_small h1 x).exists
    simpa [pow_ne_zero _ h0] using t0_smul (this (t0_smul h (F.toSubfield.pow_mem πF n)) hn.le) (E.inv_mem (E.pow_mem hπ n))
  intro δ hδ
  have pm : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨r, hr, hb, hn⟩ := t0_min' cF πF h0 h1 h (pow_pos pm (Module.finrank E F))
  have r1 : ‖r‖ ≤ 1 := hn ▸ hx
  have i1 := minpoly_coeff_mem_of_norm_le_one cF πF h0 h1 hr r1
  change IsIntegral F r at hr
  change ‖aeval x (minpoly F r)‖ ≤ _ ^ (minpoly F r).natDegree at hb
  change ∀ m, ((minpoly F r).map (algebraMap F K)).coeff m ∈ _ at i1
  have hs : IsIntegral E r := isIntegral_trans r hr
  have := IntermediateField.adjoin.finiteDimensional hr
  have : FiniteDimensional E (IntermediateField.adjoin F {r}) := FiniteDimensional.trans E F _
  have hd : (minpoly E r).natDegree ≤ Module.finrank E F * (minpoly F r).natDegree := by
    have : Module.Free F (IntermediateField.adjoin F {r}) := Module.Free.of_divisionRing _ _
    have : Module.Free E F := Module.Free.of_divisionRing _ _
    rw [← IntermediateField.adjoin.finrank hr, Module.finrank_mul_finrank]
    have := minpoly.natDegree_le (A := E) (IntermediateField.AdjoinSimple.gen F r)
    have _ : IsScalarTower E (IntermediateField.adjoin F {r}) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rwa [← minpoly.algebraMap_eq (B' := K) Subtype.val_injective] at this
  refine ⟨(minpoly E r).map (algebraMap E K), (minpoly.monic hs).map _, by rw [natDegree_map]; exact (minpoly.natDegree_pos hs).ne', fun m => by rw [coeff_map]; exact Subtype.property _, ?_⟩
  have hdv := Polynomial.map_dvd (algebraMap F K) (minpoly.dvd_map_of_isScalarTower E F r)
  rw [map_map, ← IsScalarTower.algebraMap_eq] at hdv
  refine (t0_dvd ((minpoly.monic hr).map _) i1 (minpoly_coeff_mem_of_norm_le_one hc hπ h0 h1 hs r1) hdv hx).trans ?_
  rw [eval_map_algebraMap, natDegree_map]
  refine hb.trans ?_
  rw [← pow_mul]
  exact (pow_le_pow_of_le_one pm.le (min_le_right _ _) hd).trans (pow_le_pow_left₀ pm.le (min_le_left _ _) _)
theorem t0_aff {x a b : K} (ha : IsAlgebraic E a) (hb : IsAlgebraic E b) (h : IsThinOver E x) : IsThinOver E (a * x + b) := by
  have := IntermediateField.finiteDimensional_adjoin_pair ha.isIntegral hb.isIntegral
  refine t0_desc hc hπ h0 h1 (IntermediateField.adjoin E {a, b}) ?_
  have le : ∀ z ∈ E, z ∈ (IntermediateField.adjoin E {a, b}).toSubfield := fun z hz => IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : E)
  have := t0_poly (t0_closed hc hπ h0 h1 (IntermediateField.adjoin E {a, b})) (le π hπ) h0 h1 (x := x) (fun δ hδ => (h δ hδ).imp fun P hP => ⟨hP.1, hP.2.1, fun m => le _ (hP.2.2.1 m), hP.2.2.2⟩) (C a * X + C b)
    ((t0_lift (IntermediateField.adjoin E {a, b}).toSubfield.toSubring).2 ⟨C ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ * X + C ⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩, by rw [coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, map_C, map_C, map_X]; rfl⟩)
  simpa using this
omit hc hπ h0 h1 [IsAlgClosed K] [IsUltrametricDist K] [CompleteSpace K] in
theorem t0_alg {x : K} (h : IsAlgebraic E x) : IsThinOver E x := fun δ hδ =>
  ⟨(minpoly E x).map (algebraMap E K), (minpoly.monic h.isIntegral).map _, by rw [natDegree_map]; exact (minpoly.natDegree_pos h.isIntegral).ne', fun m => by rw [coeff_map]; exact Subtype.property _, by
    rw [eval_map_algebraMap, minpoly.aeval, norm_zero]; positivity⟩
omit hc hπ h0 h1 in
theorem t0_holds : T0 := by
  intro p K _ _ _ _ _ π hp _ h0 h1 E x hE hπ h
  have := Fact.mk hp
  refine ⟨fun δ hδ => ?_, fun y hy δ hδ => ?_, t0_poly hE.1 hπ h0 h1 h⟩
  · obtain ⟨r, hr, hb, hn⟩ := t0_min' hE.1 hπ h0 h1 h hδ
    refine ⟨(minpoly E r).map (algebraMap E K), (minpoly.monic hr).map _, by rw [natDegree_map]; exact (minpoly.natDegree_pos hr).ne', fun m => by rw [coeff_map]; exact Subtype.property _, by rwa [natDegree_map, eval_map_algebraMap], fun s hs => ?_⟩
    rw [t0_conj hE.1 hπ h0 h1 hr (by rwa [IsRoot, eval_map_algebraMap] at hs), hn]
  · obtain ⟨P, hm, hd, hP, hb⟩ := h (δ ^ p) (by positivity)
    refine ⟨P.comp (X ^ p), hm.comp (monic_X_pow p) (by simpa using hp.ne_zero), by simp [natDegree_comp, hd, hp.ne_zero], ?_, by simpa [natDegree_comp, hy, pow_mul'] using hb⟩
    obtain ⟨A, rfl⟩ := (t0_lift E.toSubring).1 hP
    exact (t0_lift E.toSubring).2 ⟨A.comp (X ^ p), by simp [map_comp]⟩
end ProPGrothendieck.CurveTowers.U.V
