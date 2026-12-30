import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TransferCuspidality.PlacesOfExtension
section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem liesOver_of {v : Pl F} {w : Pl K} (h : w.under (𝓞 F) = v) : w.asIdeal.LiesOver v.asIdeal :=
  ⟨by rw [← h]; rfl⟩

theorem liesOver_under (w : Pl K) : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := liesOver_of rfl

theorem fibFinite (v : Pl F) : {w : Pl K | w.under (𝓞 F) = v}.Finite := by
  have h := IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)
  refine Set.Finite.of_injOn (f := fun w : Pl K => w.asIdeal) ?_ ?_ h
  · intro w hw
    have := liesOver_of (F := F) (K := K) hw
    exact ⟨w.isPrime, this⟩
  · intro w _ w' _ e
    exact HeightOneSpectrum.ext e

theorem fibSurj (v : Pl F) : ∃ w : Pl K, w.under (𝓞 F) = v := by
  have hm : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  have hb : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P
  refine ⟨⟨P, hP.isPrime, hb⟩, ?_⟩
  apply HeightOneSpectrum.ext
  exact hl.over.symm

theorem upEv (p : Pl F → Prop) (h : ∀ᶠ v in cofinite, p v) : ∀ᶠ w : Pl K in cofinite, p (w.under (𝓞 F)) := by
  rw [eventually_cofinite] at h ⊢
  have : {w : Pl K | ¬ p (w.under (𝓞 F))} ⊆ ⋃ v ∈ {v | ¬ p v}, {w : Pl K | w.under (𝓞 F) = v} := by
    intro w hw
    simp only [Set.mem_iUnion]
    exact ⟨_, hw, rfl⟩
  exact (h.biUnion fun v _ => fibFinite v).subset this

theorem downEv (p : Pl K → Prop) (h : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v : Pl F in cofinite, ∀ w : Pl K, w.under (𝓞 F) = v → p w := by
  rw [eventually_cofinite] at h ⊢
  have : {v : Pl F | ¬ ∀ w : Pl K, w.under (𝓞 F) = v → p w} ⊆ (fun w : Pl K => w.under (𝓞 F)) '' {w | ¬ p w} := by
    intro v hv
    simp only [Set.mem_ofPred_eq, not_forall] at hv
    obtain ⟨w, e, hw⟩ := hv
    exact ⟨w, hw, e⟩
  exact (h.image _).subset this

theorem unrEv : ∀ᶠ v : Pl F in cofinite, ∀ w : Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  apply downEv
  filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))).compl_mem_cofinite] with w hw
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)

theorem degPos (w : Pl K) : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos _ _

theorem qEq (w : Pl K) : q w = q (w.under (𝓞 F)) ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  have := liesOver_under (F := F) w
  have e := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 F) (w.under (𝓞 F)).asIdeal w.asIdeal
  simp only [q]
  rw [← e]; push_cast; rfl

def fib (K : Type) [Field K] [NumberField K] [Algebra F K] (v : Pl F) : Finset (Pl K) := (fibFinite v).toFinset

theorem mem_fib {v : Pl F} {w : Pl K} : w ∈ fib K v ↔ w.under (𝓞 F) = v := by simp [fib]

theorem sum_ramification_mul_inertia_eq_finrank (v : Pl F) : ∑ w ∈ fib K v, w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) =
    Module.finrank F K := by
  have hm : v.asIdeal.IsMaximal := v.isMaximal
  rw [← Ideal.sum_ramification_inertia (𝓞 K) F K v.ne_bot]
  refine Finset.sum_bij (fun w _ => w.asIdeal) ?_ ?_ ?_ ?_
  · intro w hw
    have := liesOver_of (mem_fib.mp hw)
    exact (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot _).mpr ⟨w.isPrime, this⟩
  · intro w _ w' _ e
    exact HeightOneSpectrum.ext e
  · intro P hP
    obtain ⟨h1, h2⟩ := (IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot _).mp hP
    have hb : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P
    refine ⟨⟨P, h1, hb⟩, mem_fib.mpr ?_, rfl⟩
    apply HeightOneSpectrum.ext
    exact h2.over.symm
  · intro w hw
    have e := mem_fib.mp hw
    have := liesOver_of e
    have hwm : w.asIdeal.IsMaximal := w.isMaximal
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot,
      Ideal.inertiaDeg'_eq_inertiaDeg v.asIdeal w.asIdeal]

theorem degLe (w : Pl K) : w.asIdeal.inertiaDeg (𝓞 F) ≤ Module.finrank F K := by
  have hw : w ∈ fib K (w.under (𝓞 F)) := mem_fib.mpr rfl
  rw [← sum_ramification_mul_inertia_eq_finrank (w.under (𝓞 F))]
  have h1 : 0 < w.asIdeal.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos _ _
  calc w.asIdeal.inertiaDeg (𝓞 F) ≤ w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) :=
        Nat.le_mul_of_pos_left _ h1
    _ ≤ _ := Finset.single_le_sum (f := fun w : Pl K => w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F))
        (fun _ _ => Nat.zero_le _) hw

theorem sum_inertiaDeg_fibre_eq_finrank {v : Pl F} (h : ∀ w : Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ w ∈ fib K v, w.asIdeal.inertiaDeg (𝓞 F) = Module.finrank F K := by
  rw [← sum_ramification_mul_inertia_eq_finrank v]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [h w (mem_fib.mp hw), one_mul]

end
end TransferCuspidality.PlacesOfExtension
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TransferCuspidality.PlacesOfExtension

theorem cardRoots (f : ℕ) (a : ℂ) : (nthRoots f a).card = f := by
  rw [nthRoots, IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C]

theorem rootsZero {f : ℕ} (hf : 0 < f) : nthRoots f (0 : ℂ) = Multiset.replicate f 0 := by
  refine Multiset.eq_replicate.mpr ⟨cardRoots f 0, fun r hr => ?_⟩
  have := (mem_nthRoots hf).mp hr
  exact pow_eq_zero_iff hf.ne' |>.mp this

theorem rootsNodup {f : ℕ} (hf : 0 < f) {z : ℂ} (hz : z ≠ 0) : (nthRoots f z).Nodup :=
  (Complex.isPrimitiveRoot_exp f hf.ne').nthRoots_nodup hz

theorem rootsMap {f : ℕ} (hf : 0 < f) {z z' : ℂ} (g : ℂ → ℂ) (hz : z = 0 ↔ z' = 0) (h0 : g 0 = 0)
    (hg : ∀ r, r ^ f = z → g r ^ f = z') (hi : Function.Injective g) :
    nthRoots f z' = (nthRoots f z).map g := by
  by_cases h : z = 0
  · have h' := hz.mp h
    subst h; subst h'
    rw [rootsZero hf, Multiset.map_replicate, h0]
  · have h' : z' ≠ 0 := fun e => h (hz.mpr e)
    symm
    refine Multiset.eq_of_le_of_card_le ?_ ?_
    · refine (Multiset.le_iff_subset ((rootsNodup hf h).map hi)).mpr fun x hx => ?_
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
      exact (mem_nthRoots hf).mpr (hg r ((mem_nthRoots hf).mp hr))
    · rw [Multiset.card_map, cardRoots, cardRoots]

theorem rootsMul {f : ℕ} (hf : 0 < f) (z y : ℂ) : nthRoots f (z * y ^ f) = (nthRoots f z).map (· * y) := by
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow hf.ne', mul_zero, rootsZero hf]
    simp only [mul_zero]
    rw [Multiset.map_const', cardRoots]
  · refine rootsMap hf _ ?_ (by simp) ?_ (mul_left_injective₀ hy)
    · simp [hy, hf.ne']
    · rintro r rfl
      rw [mul_pow]

theorem rootsInv {f : ℕ} (hf : 0 < f) (z : ℂ) : nthRoots f z⁻¹ = (nthRoots f z).map (·⁻¹) :=
  rootsMap hf _ (by simp) (by simp) (fun r h => by rw [inv_pow, h]) inv_injective

theorem rootsDiv {f : ℕ} (hf : 0 < f) (z y : ℂ) : nthRoots f (z / y ^ f) = (nthRoots f z).map (· / y) := by
  have := rootsMul hf z y⁻¹
  rw [inv_pow] at this
  simpa only [div_eq_mul_inv] using this

theorem rootsDivR {f : ℕ} (hf : 0 < f) (z y : ℂ) : nthRoots f (y ^ f / z) = (nthRoots f z).map (y / ·) := by
  have e : y ^ f / z = z⁻¹ * y ^ f := by rw [div_eq_mul_inv, mul_comm]
  rw [e, rootsMul hf, rootsInv hf, Multiset.map_map]
  refine Multiset.map_congr rfl fun r _ => ?_
  simp only [Function.comp_apply]
  rw [div_eq_mul_inv, mul_comm]

theorem pairsSumL {ι : Type} (op : ℂ → ℂ → ℂ) (s : Finset ι) (g : ι → Multiset ℂ) (c : Multiset ℂ) :
    pairs op (∑ i ∈ s, g i) c = ∑ i ∈ s, pairs op (g i) c := by
  induction s using Finset.induction_on with
  | empty => simp [pairs]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [pairs, Multiset.add_bind]

theorem pairsSumR {ι : Type} (op : ℂ → ℂ → ℂ) (s : Finset ι) (g : ι → Multiset ℂ) (c : Multiset ℂ) :
    pairs op c (∑ i ∈ s, g i) = ∑ i ∈ s, pairs op c (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [pairs]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [pairs, Multiset.map_add, Multiset.bind_add]

theorem mapSum {ι : Type} (g : ℂ → ℂ) (s : Finset ι) (h : ι → Multiset ℂ) :
    (∑ i ∈ s, h i).map g = ∑ i ∈ s, (h i).map g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Multiset.map_add]

theorem pairsRootsL {f : ℕ} (op : ℂ → ℂ → ℂ) (hop : ∀ z y, nthRoots f (op z (y ^ f)) = (nthRoots f z).map (op · y))
    (s c : Multiset ℂ) :
    pairs op (s.bind (nthRoots f)) c = (pairs op s (c.map (· ^ f))).bind (nthRoots f) := by
  simp only [pairs, Multiset.bind_assoc]
  refine Multiset.bind_congr fun z _ => ?_
  rw [Multiset.bind_map_comm]
  simp only [Multiset.map_map, Multiset.bind_map, Function.comp_apply, hop]

theorem pairsRootsR {f : ℕ} (op : ℂ → ℂ → ℂ) (hop : ∀ z y, nthRoots f (op (y ^ f) z) = (nthRoots f z).map (op y))
    (s c : Multiset ℂ) :
    pairs op c (s.bind (nthRoots f)) = (pairs op (c.map (· ^ f)) s).bind (nthRoots f) := by
  simp only [pairs, Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, hop]

theorem pairsMap (op : ℂ → ℂ → ℂ) (g : ℂ → ℂ) (h : ∀ x y, g (op x y) = op (g x) (g y)) (a b : Multiset ℂ) :
    (pairs op a b).map g = pairs op (a.map g) (b.map g) := by
  simp only [pairs, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, h]

end TransferCuspidality.PlacesOfExtension
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace TransferCuspidality.PlacesOfExtension
section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem aiE (b : Fam K) (v : Pl F) :
    automorphicInductionSatake F b v = ∑ w ∈ fib K v, (b w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 F))) :=
  finsum_mem_eq_finite_toFinset_sum _ (fibFinite v)

theorem mem_induction_iff {b : Fam K} {v : Pl F} {r : ℂ} : r ∈ automorphicInductionSatake F b v ↔
    ∃ w : Pl K, w.under (𝓞 F) = v ∧ ∃ z ∈ b w, r ^ w.asIdeal.inertiaDeg (𝓞 F) = z := by
  rw [aiE, Multiset.mem_sum]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨z, hz, hr⟩ := Multiset.mem_bind.mp h
    exact ⟨w, mem_fib.mp hw, z, hz, (mem_nthRoots (degPos w)).mp hr⟩
  · rintro ⟨w, hw, z, hz, hr⟩
    exact ⟨w, mem_fib.mpr hw, Multiset.mem_bind.mpr ⟨z, hz, (mem_nthRoots (degPos w)).mpr hr⟩⟩

theorem iso_baseChangeSatake (a a' : Fam F) (h : Iso a a') : Iso (bc K a) (bc K a') :=
  (upEv _ h).mono fun w e => by simp only [bc]; rw [e]

theorem baseChange_dual' (a : Fam F) : bc K (dual a) = dual (bc K a) := by
  funext w
  simp only [bc, dual, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => inv_pow _ _

theorem rank_baseChangeSatake' (a : Fam F) (n : ℕ) (h : Rank a n) : Rank (bc K a) n :=
  (upEv _ h).mono fun w e => by simpa [bc] using e

theorem tempered_baseChange_iff' (a : Fam F) : IsTemperedFamily₂ (bc K a) ↔ IsTemperedFamily₂ a := by
  constructor
  · intro h
    refine (downEv _ h).mono fun v e z hz => ?_
    obtain ⟨w, hw⟩ := fibSurj (K := K) v
    have h1 := e w hw (z ^ w.asIdeal.inertiaDeg (𝓞 F)) (by
      simp only [bc]
      rw [hw]
      exact Multiset.mem_map_of_mem _ hz)
    rw [norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (degPos w).ne').mp h1
  · intro h
    refine (upEv _ h).mono fun w e z hz => ?_
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hz
    rw [norm_pow, e x hx, one_pow]

theorem iso_automorphicInductionSatake (b b' : Fam K) (h : Iso b b') : Iso (automorphicInductionSatake F b) (automorphicInductionSatake F b') :=
  (downEv _ h).mono fun v e => by
    rw [aiE, aiE]
    exact Finset.sum_congr rfl fun w hw => by rw [e w (mem_fib.mp hw)]

theorem aiAdd' (b b' : Fam K) : automorphicInductionSatake F (b + b') = automorphicInductionSatake F b + automorphicInductionSatake F b' := by
  funext v
  change automorphicInductionSatake F (b + b') v = automorphicInductionSatake F b v + automorphicInductionSatake F b' v
  rw [aiE, aiE, aiE, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => by rw [Pi.add_apply, Multiset.add_bind]

theorem inductionSatake_zero' : automorphicInductionSatake F (0 : Fam K) = 0 := by
  funext v
  rw [aiE]
  simp

theorem induction_dual' (b : Fam K) : automorphicInductionSatake F (dual b) = dual (automorphicInductionSatake F b) := by
  funext v
  change automorphicInductionSatake F (dual b) v = (automorphicInductionSatake F b v).map (·⁻¹)
  rw [aiE, aiE, mapSum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [dual, Multiset.bind_map, Multiset.map_bind, rootsInv (degPos w)]

theorem rank_induction' (b : Fam K) (n : ℕ) (h : Rank b n) : Rank (automorphicInductionSatake F b) (n * Module.finrank F K) := by
  refine ((downEv (F := F) _ h).and (unrEv (K := K))).mono fun v e => ?_
  obtain ⟨e1, e2⟩ := e
  rw [aiE, Multiset.card_sum]
  have : ∀ w ∈ fib K v, ((b w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))).card =
      n * w.asIdeal.inertiaDeg (𝓞 F) := by
    intro w hw
    rw [Multiset.card_bind]
    simp only [Function.comp_def, cardRoots]
    rw [Multiset.map_const', Multiset.sum_replicate, e1 w (mem_fib.mp hw), smul_eq_mul]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, sum_inertiaDeg_fibre_eq_finrank e2]

theorem tempered_induction_iff' (b : Fam K) : IsTemperedFamily₂ (automorphicInductionSatake F b) ↔ IsTemperedFamily₂ b := by
  constructor
  · intro h
    refine (upEv _ h).mono fun w e z hz => ?_
    have hf := degPos (F := F) w
    have hc : (nthRoots (w.asIdeal.inertiaDeg (𝓞 F)) z).card ≠ 0 := by rw [cardRoots]; exact hf.ne'
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero hc)
    have hr' := (mem_nthRoots hf).mp hr
    have := e r (mem_induction_iff.mpr ⟨w, rfl, z, hz, hr'⟩)
    rw [← hr', norm_pow, this, one_pow]
  · intro h
    refine (downEv _ h).mono fun v e r hr => ?_
    obtain ⟨w, hw, z, hz, hrz⟩ := mem_induction_iff.mp hr
    have h1 := e w hw z hz
    rw [← hrz, norm_pow] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg r) (degPos w).ne').mp h1

theorem proj' (a : Fam F) (b : Fam K) : tensorSatake (automorphicInductionSatake F b) a = automorphicInductionSatake F (tensorSatake b (bc K a)) := by
  funext v
  change pairs (· * ·) (automorphicInductionSatake F b v) (a v) = automorphicInductionSatake F (tensorSatake b (bc K a)) v
  rw [aiE, aiE, pairsSumL]
  refine Finset.sum_congr rfl fun w hw => ?_
  change _ = (pairs (· * ·) (b w) ((a (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))).bind _
  rw [mem_fib.mp hw]
  exact pairsRootsL _ (fun z y => rootsMul (degPos w) z y) _ _

theorem homL' (a : Fam F) (b : Fam K) : hom (automorphicInductionSatake F b) a = automorphicInductionSatake F (hom b (bc K a)) := by
  funext v
  change pairs (· / ·) (automorphicInductionSatake F b v) (a v) = automorphicInductionSatake F (hom b (bc K a)) v
  rw [aiE, aiE, pairsSumL]
  refine Finset.sum_congr rfl fun w hw => ?_
  change _ = (pairs (· / ·) (b w) ((a (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))).bind _
  rw [mem_fib.mp hw]
  exact pairsRootsL _ (fun z y => rootsDiv (degPos w) z y) _ _

theorem hom_automorphicInductionSatake (a : Fam F) (b : Fam K) : hom a (automorphicInductionSatake F b) = automorphicInductionSatake F (hom (bc K a) b) := by
  funext v
  change pairs (· / ·) (a v) (automorphicInductionSatake F b v) = automorphicInductionSatake F (hom (bc K a) b) v
  rw [aiE, aiE, pairsSumR]
  refine Finset.sum_congr rfl fun w hw => ?_
  change _ = (pairs (· / ·) ((a (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) (b w)).bind _
  rw [mem_fib.mp hw]
  exact pairsRootsR _ (fun z y => rootsDivR (degPos w) z y) _ _

theorem pow_factorial_eq_one_of_mem_zeta (v : Pl F) (z : ℂ) (hz : z ∈ zeta F K v) : z ^ (Module.finrank F K).factorial = 1 := by
  obtain ⟨w, -, x, hx, hr⟩ := mem_induction_iff.mp hz
  obtain rfl : x = 1 := Multiset.mem_singleton.mp hx
  obtain ⟨k, e⟩ := Nat.dvd_factorial (degPos (F := F) w) (degLe w)
  rw [e, pow_mul, hr, one_pow]

theorem fix' (c : Pl F → ℂ) (b : Fam K) (h : Iso (bc K (sing c)) triv) : Iso (tw c (automorphicInductionSatake F b)) (automorphicInductionSatake F b) := by
  refine (downEv (F := F) _ h).mono fun v e => ?_
  change (automorphicInductionSatake F b v).map (c v * ·) = automorphicInductionSatake F b v
  rw [aiE, mapSum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have ew := mem_fib.mp hw
  have hc : c v ^ w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
    have := e w ew
    simpa [bc, sing, triv, ew] using this
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun z _ => ?_
  have h1 := rootsMul (degPos (F := F) w) z (c v)
  rw [hc, mul_one] at h1
  exact (Multiset.map_congr rfl fun r _ => mul_comm _ _).trans h1.symm

end
end TransferCuspidality.PlacesOfExtension
namespace TransferCuspidality
open PlacesOfExtension

theorem extension_family_identities : TransferCuspidality.Ext TransferCuspidality.BaseChangeSatakeIdentities := fun F K _ _ _ _ _ =>
  { up := upEv
    down := downEv
    surj := fibSurj
    fin := fibFinite
    unr := unrEv
    deg := fun w => ⟨degPos w, degLe w, qEq w⟩
    bcI := iso_baseChangeSatake
    bcAdd := fun a a' => by
      funext w
      simp [bc, Multiset.map_add]
    baseChangeSatake_zero := by
      funext w
      simp [bc]
    baseChange_tensor := fun a a' => by
      funext w
      exact pairsMap _ _ (fun x y => mul_pow x y _) _ _
    bcHom := fun a a' => by
      funext w
      exact pairsMap _ _ (fun x y => div_pow x y _) _ _
    baseChange_dual := baseChange_dual'
    bcOne := by
      funext w
      simp [bc, triv]
    rank_baseChangeSatake := rank_baseChangeSatake'
    tempered_baseChange_iff := tempered_baseChange_iff'
    aiI := iso_automorphicInductionSatake
    aiAdd := aiAdd'
    inductionSatake_zero := inductionSatake_zero'
    induction_dual := induction_dual'
    rank_induction := rank_induction'
    tempered_induction_iff := tempered_induction_iff'
    proj := proj'
    homL := homL'
    homR := hom_automorphicInductionSatake
    zetaE := rfl
    zetaR := pow_factorial_eq_one_of_mem_zeta
    fix := fix' }

end TransferCuspidality
end
end
