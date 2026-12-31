import Gln.Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace BlockAlternantCharacters
variable {n : ℕ}

abbrev dl (n : ℕ) : W n := del (fun _ : Fin n => 0)
abbrev A (μ : W n) : IntLaurentPolynomialRing n := alt (fun _ : Fin n => 0) μ

theorem A_eq (μ : W n) : A μ = ∑ s : Perm (Fin n), (s.sign : ℤ) • laurentMonomial₃ (pw s μ) := by
  simp [A, alt]

theorem staircase_apply (i : Fin n) : dl n i = ((n - 1 - i.val : ℕ) : ℤ) := by
  simp only [dl, del]
  rw [← Fin.card_Ioi]
  congr 2
  ext j; simp

theorem strictAnti_dl : StrictAnti (dl n) := by
  intro i j hij
  rw [staircase_apply, staircase_apply]
  have := j.isLt
  have := Fin.lt_def.1 hij
  omega

theorem alternant_permWeight₂ (r : Perm (Fin n)) (μ : W n) : A (pw r μ) = (r.sign : ℤ) • A μ := by
  rw [A_eq, A_eq, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight r) _ _ fun s => ?_
  rw [Equiv.coe_mulRight, permWeight_mul, smul_smul, Perm.sign_mul]
  congr 1
  rcases Int.units_eq_one_or r.sign with h | h <;> simp [h]

theorem A_eq_zero {μ : W n} {i j : Fin n} (hij : i ≠ j) (h : μ i = μ j) : A μ = 0 := by
  have hp : pw (swap i j) μ = μ := by
    ext k
    simp only [permWeight_apply₂, swap_inv, swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact h.symm
    · subst h2; exact h
    · rfl
  have h2 := alternant_permWeight₂ (swap i j) μ
  rw [hp, Perm.sign_swap hij] at h2
  have h3 : (2 : ℤ) • A μ = 0 := by
    rw [two_smul]; nth_rewrite 1 [h2]; simp
  exact (smul_eq_zero.1 h3).resolve_left (by norm_num)

theorem gap {ν : W n} (hν : StrictAnti ν) :
    ∀ (d : ℕ) (i j : Fin n), j.val = i.val + d → (d : ℤ) ≤ ν i - ν j := by
  intro d
  induction d with
  | zero => intro i j h; have : i = j := Fin.ext (by omega); subst this; simp
  | succ d ih =>
    intro i j h
    have h1 := ih i ⟨j.val - 1, by omega⟩ (show j.val - 1 = i.val + d by omega)
    have h2 : ν j < ν ⟨j.val - 1, by omega⟩ := hν (Fin.lt_def.2 (show j.val - 1 < j.val by omega))
    push_cast; linarith

theorem anti_sub {ν : W n} (hν : StrictAnti ν) : Antitone (ν - dl n) := by
  intro i j hij
  have h0 := Fin.le_def.1 hij
  have := gap hν (j.val - i.val) i j (by omega)
  simp only [Pi.sub_apply]
  rw [staircase_apply, staircase_apply]
  have := j.isLt
  push_cast at *
  omega

theorem A_normal (μ : W n) : A μ = 0 ∨ ∃ (e : ℤ) (l : Dominant n),
    ∑ i, l.1 i = ∑ i, μ i - ∑ i, dl n i ∧ A μ = e • A (l.1 + dl n) := by
  let σ := Tuple.sort (-μ)
  have hm : Monotone ((-μ) ∘ σ) := Tuple.monotone_sort _
  let ν : W n := μ ∘ σ
  have hν : Antitone ν := fun i j h => by
    have := hm h; simp only [Function.comp, Pi.neg_apply, neg_le_neg_iff] at this; exact this
  have hμ : pw σ ν = μ := by ext i; simp [ν]
  have hA : A μ = (σ.sign : ℤ) • A ν := by rw [← alternant_permWeight₂, hμ]
  by_cases hi : Function.Injective ν
  · right
    have hs : StrictAnti ν := hν.strictAnti_of_injective hi
    refine ⟨σ.sign, ⟨ν - dl n, anti_sub hs⟩, ?_, ?_⟩
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      congr 1
      exact Equiv.sum_comp σ μ
    · simp only [sub_add_cancel]; exact hA
  · left
    obtain ⟨i, j, h, hij⟩ := Function.not_injective_iff.1 hi
    rw [hA, A_eq_zero hij h, smul_zero]

theorem sym_mul_A (w : W n) : (∑ s : Perm (Fin n), laurentMonomial₃ (pw s w)) * A (dl n) =
    ∑ u : Perm (Fin n), A (pw u w + dl n) := by
  calc (∑ s : Perm (Fin n), laurentMonomial₃ (pw s w)) * A (dl n)
        = ∑ s : Perm (Fin n), ∑ r : Perm (Fin n), (r.sign : ℤ) • laurentMonomial₃ (pw s w + pw r (dl n)) := by
          rw [A_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_smul_comm, laurentMonomial_add]
    _ = ∑ r : Perm (Fin n), ∑ s : Perm (Fin n), (r.sign : ℤ) • laurentMonomial₃ (pw s w + pw r (dl n)) := Finset.sum_comm
    _ = ∑ r : Perm (Fin n), ∑ u : Perm (Fin n), (r.sign : ℤ) • laurentMonomial₃ (pw (r * u) w + pw r (dl n)) :=
          Finset.sum_congr rfl fun r _ => (Fintype.sum_equiv (Equiv.mulLeft r) _ _ fun u => rfl).symm
    _ = ∑ u : Perm (Fin n), ∑ r : Perm (Fin n), (r.sign : ℤ) • laurentMonomial₃ (pw (r * u) w + pw r (dl n)) := Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [A_eq]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_add, permWeight_mul]

theorem eq_of_permWeight_eq_of_strictAnti {a b : W n} (ha : StrictAnti a) (hb : StrictAnti b) {s r : Perm (Fin n)}
    (h : pw s a = pw r b) : s = r ∧ a = b := by
  let g : Perm (Fin n) := s⁻¹ * r
  have hg : ∀ j, b j = a (g j) := fun j => by
    have := congrFun h (r j)
    simp only [permWeight_apply₂] at this
    rw [show r⁻¹ (r j) = j from r.symm_apply_apply j] at this
    rw [this.symm]; rfl
  have hmono : StrictMono g := fun i j hij => by
    have h1 : b j < b i := hb hij
    rw [hg, hg] at h1
    exact lt_of_not_ge fun hle => absurd h1 (not_lt.2 (ha.antitone hle))
  have hid : ∀ x, g x = x := fun x => by
    have := Subsingleton.elim (StrictMono.orderIsoOfSurjective g hmono g.surjective) (OrderIso.refl _)
    exact congrArg (fun e : Fin n ≃o Fin n => e x) this
  have g1 : g = 1 := Equiv.ext fun j => hid j
  have hsr : s = r := by
    have := g1; simp only [g, inv_mul_eq_one] at this; exact this
  refine ⟨hsr, funext fun j => ?_⟩
  rw [hg, g1]; rfl

theorem coeff_A_bar {a b : W n} (ha : StrictAnti a) (hb : StrictAnti b) :
    (A a * bar (A b)).coeff 0 = if a = b then (n.factorial : ℤ) else 0 := by
  have key : ∀ s r : Perm (Fin n), (pw s a + -pw r b = 0) ↔ (s = r ∧ a = b) := fun s r => by
    constructor
    · intro h; exact eq_of_permWeight_eq_of_strictAnti ha hb (add_neg_eq_zero.1 h)
    · rintro ⟨rfl, rfl⟩; exact add_neg_cancel _
  have hprod : A a * bar (A b) = ∑ s : Perm (Fin n), ∑ r : Perm (Fin n),
      ((s.sign : ℤ) * r.sign) • laurentMonomial₃ (pw s a + -pw r b) := by
    rw [A_eq, A_eq, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_zsmul, bar_laurentMonomial, smul_mul_smul_comm, laurentMonomial_add]
  have e : ∀ s r : Perm (Fin n), (((s.sign : ℤ) * r.sign) • laurentMonomial₃ (pw s a + -pw r b)).coeff 0 =
      if s = r ∧ a = b then (s.sign : ℤ) * r.sign else 0 := fun s r => by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_laurentMonomial]
    by_cases h : s = r ∧ a = b
    · rw [if_pos h, if_pos ((key s r).2 h)]; simp
    · rw [if_neg h, if_neg (fun h' => h ((key s r).1 h'))]; simp
  have h2 : (A a * bar (A b)).coeff 0 = ∑ s : Perm (Fin n), ∑ r : Perm (Fin n),
      if s = r ∧ a = b then (s.sign : ℤ) * r.sign else 0 := by
    rw [hprod, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun r _ => e s r
  rw [h2]
  by_cases hab : a = b
  · subst hab; simp [Fintype.card_perm]
  · simp [hab]

theorem A_ne_zero {a : W n} (ha : StrictAnti a) : A a ≠ 0 := by
  intro h
  have := coeff_A_bar ha ha
  rw [h, zero_mul] at this
  simp at this
  exact Nat.factorial_ne_zero n (by exact_mod_cast this.symm)

theorem symmetrized_monomial_eq_sum_character (hGT : GelfandTsetlinWeylFormula) (w : W n) : ∃ (c : Perm (Fin n) → ℤ) (l : Perm (Fin n) → Dominant n),
    (∀ u, c u ≠ 0 → ∑ i, (l u).1 i = ∑ i, w i) ∧
    ∑ s : Perm (Fin n), laurentMonomial₃ (pw s w) = ∑ u, c u • ch (l u).1 := by
  have : ∀ u : Perm (Fin n), ∃ (c : ℤ) (l : Dominant n), (c ≠ 0 → ∑ i, l.1 i = ∑ i, w i) ∧
      A (pw u w + dl n) = c • A (l.1 + dl n) := fun u => by
    rcases A_normal (pw u w + dl n) with h | ⟨e, l, hl, h⟩
    · exact ⟨0, ⟨0, antitone_const⟩, fun h => (h rfl).elim, by rw [h, zero_smul]⟩
    · refine ⟨e, l, fun _ => ?_, h⟩
      rw [hl]
      simp only [Pi.add_apply, Finset.sum_add_distrib, add_sub_cancel_right, permWeight_apply₂]
      exact Equiv.sum_comp u⁻¹ w
  choose c l hc using this
  refine ⟨c, l, fun u => (hc u).1, ?_⟩
  apply mul_right_cancel₀ (A_ne_zero (strictAnti_dl (n := n)))
  rw [sym_mul_A, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [(hc u).2, smul_mul_assoc]
  congr 1
  exact (hGT n (l u)).symm

end BlockAlternantCharacters
end SchurFunctorLifts
end
end
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SatakeDensityComparison
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F]

theorem unif_ex (v : Pl F) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  have h0 : (π : v.adicCompletion F) ≠ 0 := by
    intro h
    have := v.valuedAdicCompletion_eq_valuation' π
    rw [h, map_zero, hπ] at this
    exact WithZero.exp_ne_zero this.symm
  refine ⟨Units.mk0 _ h0, ?_⟩
  show Valued.v (π : v.adicCompletion F) = _
  rw [v.valuedAdicCompletion_eq_valuation' π, hπ]

theorem q_pos (v : Pl F) : 0 < q v := by
  unfold q
  have : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

theorem multiset_eq_of_esymm_eq₃ {a b : Multiset ℂ} (hc : a.card = b.card) (he : ∀ i ≤ a.card, a.esymm i = b.esymm i) : a = b := by
  have hp : (a.map fun r => X + C r).prod = (b.map fun r => X + C r).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, ← hc]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have e : ∀ s : Multiset ℂ, (s.map fun r => X + C r).prod = ((s.map Neg.neg).map fun r => X - C r).prod := by
    intro s
    rw [Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp [sub_eq_add_neg]
  have := congrArg Polynomial.roots hp
  rw [e, e, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this
  exact Multiset.map_injective neg_injective this

theorem satake_parameter_unique : SatakeParameterUnique := fun F _ _ f v a b ha hb => by
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨g, hg⟩ : ∃ g, f.φ g ≠ 0 := Function.ne_iff.1 f.cusp.ne
  refine multiset_eq_of_esymm_eq₃ (ha.1.trans hb.1.symm) fun i hi => ?_
  have hi' : i ≤ f.n := ha.1 ▸ hi
  have e := (ha.2.2 ϖ hϖ i hi' g).symm.trans (hb.2.2 ϖ hϖ i hi' g)
  have hq : (√(RamanujanSelberg.q v) : ℂ) ^ (i * (f.n - i)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (q_pos v)).ne')
  exact mul_left_cancel₀ hq (mul_right_cancel₀ hg e)

end SatakeDensityComparison
end SchurFunctorLifts
end
end
section
open NumberField IsDedekindDomain Filter Topology Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SatakeDensityComparison
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem infinite_places₃ : Infinite (RamanujanSelberg.Pl F) := by
  choose v hv hl using fun p : Nat.Primes => have : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 p.2).irreducible
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) (Ideal.span {(p : ℤ)})
  refine Infinite.of_injective (fun p : Nat.Primes => (⟨v p, (hv p).isPrime, have := hl p
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)}) (by simpa using p.2.ne_zero) _⟩ : RamanujanSelberg.Pl F)) fun p q e => ?_
  have e' : v p = v q := congrArg (·.asIdeal) e
  have := (hl p).over.trans (e' ▸ (hl q).over.symm)
  rw [Ideal.span_singleton_eq_span_singleton, Int.associated_iff_natAbs] at this
  exact Subtype.ext (by simpa using this)

theorem ex_perm {f g : Fin n → ℂ} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Perm (Fin n), f = g ∘ σ := by
  refine ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq ?_, funext fun i => (Equiv.ofFiberEquiv_map _ i).symm⟩
  have := congrArg (Multiset.count c) h
  simp only [Multiset.count_map] at this
  simp only [Fintype.card_subtype, eq_comm (b := c)]
  exact this

theorem map_univ_comp_perm (g : Fin n → ℂ) (σ : Perm (Fin n)) :
    Finset.univ.val.map (g ∘ σ) = Finset.univ.val.map g := by
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem fin_le (hP : CyclicBaseChange.PlN) (X : ℝ) : {v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ X}.Finite := by
  refine (CyclicBaseChange.PlacesOfNormLe F ⌊X⌋₊).finite_toSet.subset fun v hv => ?_
  rw [Finset.mem_coe, ((hP F).2.1 _ v)]
  exact Nat.le_floor (by exact hv)

theorem ncard_top (hP : CyclicBaseChange.PlN) :
    Tendsto (fun X : ℝ => (({v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ X}.ncard : ℕ) : ℝ)) atTop atTop := by
  have : Infinite (RamanujanSelberg.Pl F) := infinite_places₃
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.2 fun N => ?_)
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (RamanujanSelberg.Pl F) N
  refine ⟨∑ v ∈ s, RamanujanSelberg.q v, fun X hX => ?_⟩
  rw [← hs, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun v hv => ?_) (fin_le hP X)
  exact le_trans (Finset.single_le_sum (fun w _ => (q_pos w).le) hv) hX

theorem null_of_sub (hP : CyclicBaseChange.PlN) {A B : Set (RamanujanSelberg.Pl F)} (S : Finset (RamanujanSelberg.Pl F)) (hAB : A ⊆ B ∪ ↑S)
    (hB : Tendsto (fun X : ℝ => ({v ∈ B | RamanujanSelberg.q v ≤ X}.ncard : ℝ) / {v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ X}.ncard) atTop (𝓝 0)) :
    Tendsto (fun X : ℝ => ((A ∩ {v | RamanujanSelberg.q v ≤ X}).ncard : ℝ) / {v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ X}.ncard) atTop (𝓝 0) := by
  have hS : Tendsto (fun X : ℝ => (S.card : ℝ) / {v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ X}.ncard) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (ncard_top hP)
  refine squeeze_zero (fun X => by positivity) (fun X => ?_) (by simpa using hB.add hS)
  rw [← add_div]
  gcongr
  have h1 : A ∩ {v | RamanujanSelberg.q v ≤ X} ⊆ {v ∈ B | RamanujanSelberg.q v ≤ X} ∪ ↑S := fun v ⟨ha, hq⟩ =>
    (hAB ha).elim (fun hb => Or.inl ⟨hb, hq⟩) Or.inr
  calc ((A ∩ _).ncard : ℝ) ≤ (({v ∈ B | RamanujanSelberg.q v ≤ X} ∪ ↑S).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard h1 (((fin_le hP X).subset fun v hv => hv.2).union S.finite_toSet)
    _ ≤ _ := by
        have := Set.ncard_union_le {v ∈ B | RamanujanSelberg.q v ≤ X} (↑S : Set (RamanujanSelberg.Pl F))
        rw [Set.ncard_coe_finset] at this
        exact_mod_cast this

theorem summable_norm_rpow_neg₃ (hFI : AnalyticInputsForForms F) (s : ℝ) (hs : 1 < s) : Summable fun v : RamanujanSelberg.Pl F => RamanujanSelberg.q v ^ (-s) := by
  have h := (hFI.2.2.2 ∅).1.2 s hs
  let e : Out F ∅ ≃ RamanujanSelberg.Pl F := Equiv.subtypeUnivEquiv fun v => Finset.notMem_empty v
  exact (e.summable_iff (f := fun v : RamanujanSelberg.Pl F => RamanujanSelberg.q v ^ (-s))).1 h

theorem upperDens_eq_zero_of_subset_upperDirichlet (hFI : AnalyticInputsForForms F) {P B : Set (RamanujanSelberg.Pl F)} (hBP : B ⊆ P) (h : SatoTateFromGenericity.UpperDir0 P) : upperDens B = 0 := by
  have key : ∀ᶠ s in 𝓝[>] (1 : ℝ), (∑' v : B, ENNReal.ofReal (RamanujanSelberg.q v.1 ^ (-s))) / ENNReal.ofReal (Real.log (1 / (s - 1)))
      ≤ ENNReal.ofReal ((∑' v : P, RamanujanSelberg.q v.1 ^ (-s)) / Real.log (1 / (s - 1))) := by
    filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 2 by norm_num)] with s hs
    have hl : 0 < Real.log (1 / (s - 1)) :=
      Real.log_pos (by rw [lt_div_iff₀ (by linarith [hs.1])]; linarith [hs.2])
    have hsP : Summable fun v : P => RamanujanSelberg.q v.1 ^ (-s) := (summable_norm_rpow_neg₃ hFI s hs.1).subtype P
    rw [ENNReal.ofReal_div_of_pos hl, ENNReal.ofReal_tsum_of_nonneg (fun v => Real.rpow_nonneg (q_pos _).le _) hsP]
    gcongr
    exact ENNReal.tsum_mono_subtype (fun v => ENNReal.ofReal (RamanujanSelberg.q v ^ (-s))) hBP
  have lim : Tendsto (fun s => ENNReal.ofReal ((∑' v : P, RamanujanSelberg.q v.1 ^ (-s)) / Real.log (1 / (s - 1))))
      (𝓝[>] 1) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h
  refine le_antisymm ?_ bot_le
  calc upperDens B ≤ limsup (fun s => ENNReal.ofReal ((∑' v : P, RamanujanSelberg.q v.1 ^ (-s)) / Real.log (1 / (s - 1))))
        (𝓝[>] 1) := limsup_le_limsup key
    _ = 0 := lim.limsup_eq

end SatakeDensityComparison
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology MeasureTheory Equiv
open scoped Classical Pointwise
noncomputable section
namespace SchurFunctorLifts
namespace SatakeDensityComparison
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem smul_Icc01 {r : ℝ} (hr : 0 < r) : r • Set.Icc (0 : Fin n → ℝ) 1 = Set.Icc 0 fun _ => r := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne', Set.mem_Icc, Set.mem_Icc, Pi.le_def, Pi.le_def, Pi.le_def,
    Pi.le_def]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.one_apply]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun i => ?_)
  · exact mul_nonneg_iff_of_pos_left (inv_pos.2 hr)
  · rw [inv_mul_le_iff₀ hr, mul_one]

theorem prod_Ioi (a : Fin n → ℝ) (i : Fin n) : ∏ j ∈ Finset.Ioi i, a j = ∏ j, if i < j then a j else 1 := by
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

theorem weyl_eq (f : (Fin n → ℂ) → ℂ) :
    weylIntegral (fun y : Fin n → Circle => f fun i => y i) =
      ∫ θ in Set.Icc (0 : Fin n → ℝ) 1, f (fun i => SatoTateFromGenericity.e (θ i)) * (SatoTateFromGenericity.weyl n θ : ℂ) := by
  set G : (Fin n → ℝ) → ℂ := fun θ => f (fun i => (Circle.exp (θ i) : ℂ)) *
    ((∏ i, ∏ j ∈ Finset.Ioi i, ‖(Circle.exp (θ i) : ℂ) - Circle.exp (θ j)‖ ^ 2 : ℝ) : ℂ) with hG
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 := Measure.setIntegral_comp_smul_of_pos volume G (Set.Icc (0 : Fin n → ℝ) 1) hpi
  rw [smul_Icc01 hpi, Module.finrank_fin_fun] at h1
  have h2 : ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), G θ =
      ((2 * Real.pi) ^ n : ℝ) • ∫ θ in Set.Icc (0 : Fin n → ℝ) 1, G ((2 * Real.pi) • θ) := by
    rw [h1, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hpi.ne'), one_smul]
  show ((n.factorial : ℂ) * (2 * Real.pi) ^ n)⁻¹ * ∫ θ in _, G θ = _
  rw [h2, ← integral_smul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  have hexp : ∀ t : ℝ, Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * t) := fun t => by push_cast; ring_nf
  simp only [hG, SatoTateFromGenericity.weyl, SatoTateFromGenericity.e, Pi.smul_apply, smul_eq_mul, Circle.coe_exp, Complex.real_smul, hexp, prod_Ioi]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hp : ((2 * Real.pi : ℝ) : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpi.ne')
  push_cast at hp ⊢
  field_simp

theorem sum_cmp (hP : CyclicBaseChange.PlN) (S : Finset (RamanujanSelberg.Pl F)) (g h : RamanujanSelberg.Pl F → ℂ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ v, ‖g v‖ ≤ C) (hgh : ∀ v ∉ S, h v = g v) {L : ℂ}
    (hL : Tendsto (fun X : ℝ => (∑ᶠ v ∈ {v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ X}, g v) /
      ({v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ X}.ncard : ℂ)) atTop (𝓝 L)) :
    Tendsto (fun X : ℝ => (∑ᶠ v ∈ {v : RamanujanSelberg.Pl F | v ∉ S ∧ RamanujanSelberg.q v ≤ X}, h v) /
      ({v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ X}.ncard : ℂ)) atTop (𝓝 L) := by
  have key : ∀ X : ℝ, (∑ᶠ v ∈ {v : RamanujanSelberg.Pl F | v ∉ S ∧ RamanujanSelberg.q v ≤ X}, h v) =
      (∑ᶠ v ∈ {v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ X}, g v) - ∑ v ∈ (fin_le hP X).toFinset.filter (fun v : RamanujanSelberg.Pl F => v ∈ S), g v := by
    intro X
    have hf := fin_le (F := F) hP X
    have hf' : {v : RamanujanSelberg.Pl F | v ∉ S ∧ RamanujanSelberg.q v ≤ X}.Finite := hf.subset fun v hv => hv.2
    have e : hf'.toFinset = hf.toFinset.filter (· ∉ S) := by
      ext v
      simp [and_comm]
    rw [finsum_mem_eq_finite_toFinset_sum _ hf, finsum_mem_eq_finite_toFinset_sum _ hf', e,
      Finset.sum_congr rfl fun v hv => hgh v (Finset.mem_filter.1 hv).2,
      ← Finset.sum_filter_add_sum_filter_not hf.toFinset (· ∈ S)]
    ring
  have herr : Tendsto (fun X : ℝ => (∑ v ∈ (fin_le hP X).toFinset.filter (fun v : RamanujanSelberg.Pl F => v ∈ S), g v) /
      ({v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ X}.ncard : ℂ)) atTop (𝓝 0) := by
    have hb : Tendsto (fun X : ℝ => (S.card * C) / (({v : RamanujanSelberg.Pl F | RamanujanSelberg.q v ≤ X}.ncard : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (ncard_top hP)
    refine squeeze_zero_norm (fun X => ?_) hb
    rw [norm_div, Complex.norm_natCast]
    gcongr
    calc ‖∑ v ∈ (fin_le hP X).toFinset.filter (fun v : RamanujanSelberg.Pl F => v ∈ S), g v‖
        ≤ ∑ v ∈ (fin_le hP X).toFinset.filter (fun v : RamanujanSelberg.Pl F => v ∈ S), ‖g v‖ := norm_sum_le _ _
      _ ≤ ∑ v ∈ (fin_le hP X).toFinset.filter (fun v : RamanujanSelberg.Pl F => v ∈ S), C := Finset.sum_le_sum fun v _ => hC v
      _ = ((fin_le hP X).toFinset.filter (fun v : RamanujanSelberg.Pl F => v ∈ S)).card * C := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S.card * C := by
        have hc : ((fin_le hP X).toFinset.filter (fun v : RamanujanSelberg.Pl F => v ∈ S)).card ≤ S.card :=
          Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2
        gcongr
  have := hL.sub herr
  rw [sub_zero] at this
  exact this.congr fun X => by rw [key, sub_div]

end SatakeDensityComparison
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SatakeDensityComparison
open LaurentMonomialExponents
variable {n : ℕ}

theorem alt0 (μ : W n) : alt (fun _ => 0) μ = ∑ s : Perm (Fin n), (s.sign : ℤ) • laurentMonomial₃ (pw s μ) := by
  rw [alt, Finset.filter_true_of_mem fun _ _ _ => rfl]

theorem del_zero_apply (i : Fin n) : del (fun _ : Fin n => 0) i = ((n - 1 - i.val : ℕ) : ℤ) := by
  rw [del]
  congr 1
  rw [← Fin.card_Ioi]
  congr 1
  ext j
  simp

theorem del_zero_injective : Function.Injective (del (fun _ : Fin n => 0)) := fun i j h => by
  rw [del_zero_apply, del_zero_apply] at h
  have hi := i.2
  have hj := j.2
  exact Fin.ext (by omega)

theorem alt_ne {μ : W n} (hμ : Function.Injective μ) : alt (fun _ => 0) μ ≠ 0 := by
  intro h
  have := congrArg (fun f : IntLaurentPolynomialRing n => f.coeff μ) h
  simp only [alt0, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply] at this
  rw [Finset.sum_eq_single (1 : Perm (Fin n))] at this
  · simp [coeff_laurentMonomial] at this
  · intro s _ hs
    have : pw s μ ≠ μ := fun e => hs (Equiv.ext fun i => by
      have h0 : μ (s⁻¹ i) = μ i := congrFun e i
      have h1 := hμ h0
      rw [Perm.one_apply]
      calc s i = s (s⁻¹ i) := by rw [h1]
        _ = i := by simp)
    rw [Finsupp.smul_apply, coeff_laurentMonomial, if_neg this, smul_zero]
  · simp

theorem alt_del_ne : alt (fun _ => 0) (del fun _ : Fin n => 0) ≠ 0 := alt_ne del_zero_injective

theorem act_alt (s : Perm (Fin n)) (μ : W n) : act s (alt (fun _ => 0) μ) = (s.sign : ℤ) • alt (fun _ => 0) μ := by
  rw [alt0, map_sum, Finset.smul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun t => ?_)
  simp only [map_zsmul, act_laurentMonomial, Equiv.coe_mulLeft, permWeight_mul, smul_smul, Perm.sign_mul, Units.val_mul]
  rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

theorem alt_shift (μ : W n) (c : ℤ) : alt (fun _ => 0) (μ + fun _ => c) = laurentMonomial₃ (fun _ => c) * alt (fun _ => 0) μ := by
  rw [alt0, alt0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul_comm, map_add, ← laurentMonomial_add, add_comm]
  rfl

theorem polyToLaurent_alternant (e : Fin n → ℕ) : pl (SatoTateFromGenericity.alt e) = alt (fun _ => 0) (fun j => (e j : ℤ)) := by
  rw [SatoTateFromGenericity.alt, Matrix.det_apply, alt0, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, map_prod]
  simp only [Matrix.of_apply, map_pow, polyToLaurent_X₂]
  congr 1
  simp only [← laurent_monomial_nsmul, ← laurent_monomial_sum]
  congr 1
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, er, Pi.single_apply, permWeight_apply₂, smul_eq_mul, mul_ite, mul_one,
    mul_zero, nsmul_eq_mul]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · simp
  · intro j _ hj
    have : i ≠ σ j := fun h => hj (by rw [h]; simp)
    simp [Pi.single_apply, this]
  · simp

end SatakeDensityComparison
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SatakeDensityComparison
open LaurentMonomialExponents
variable {n : ℕ}

theorem gt_nonneg : ∀ (n : ℕ) (l : Fin n → ℤ), (∀ i, 0 ≤ l i) → ∀ w ∈ gelfandTsetlinWeights n l, ∀ i, 0 ≤ w i
  | 0, _, _, _, _, i => i.elim0
  | n + 1, l, hl, w, hw, i => by
    simp only [gelfandTsetlinWeights, Multiset.mem_bind, Multiset.mem_map, Finset.mem_val, Fintype.mem_piFinset,
      Finset.mem_Icc] at hw
    obtain ⟨m, hm, w', hw', rfl⟩ := hw
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.sum_univ_castSucc, sub_nonneg]
      have : ∑ i : Fin n, m i ≤ ∑ i : Fin n, l i.castSucc := Finset.sum_le_sum fun i _ => (hm i).2
      linarith [hl (Fin.last n)]
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact gt_nonneg n m (fun i => (hl i.succ).trans (hm i).1) w' hw' j

def polOf (l : Fin n → ℤ) : MvPolynomial (Fin n) ℤ :=
  ((gelfandTsetlinWeights n l).map fun w => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (w i).toNat) 1).sum

theorem polyToLaurent_polOf_eq_ch (l : Fin n → ℤ) (hl : ∀ i, 0 ≤ l i) : pl (polOf l) = ch l := by
  rw [polOf, map_multiset_sum, Multiset.map_map, ch]
  congr 1
  refine Multiset.map_congr rfl fun w hw => ?_
  simp only [Function.comp_apply, polyToLaurent_monomial, one_smul]
  congr 1
  ext i
  simp [ew, Int.toNat_of_nonneg (gt_nonneg n l hl w hw i)]

theorem inf_le (l : Fin n → ℤ) (i : Fin n) : (⨅ j, l j) ≤ l i := ciInf_le (Set.finite_range l).bddBelow i

def sh (l : Dominant n) : Dominant n := ⟨fun i => l.1 i - ⨅ j, l.1 j, fun _ _ h => sub_le_sub_right (l.2 h) _⟩

theorem character_eq_monomial_mul_character_shift (hG : GelfandTsetlinWeylFormula) (l : Dominant n) : ch l.1 = laurentMonomial₃ (fun _ => ⨅ j, l.1 j) * ch (sh l).1 := by
  apply mul_right_cancel₀ (alt_del_ne (n := n))
  rw [hG n l, mul_assoc, hG n (sh l), ← alt_shift]
  congr 1
  ext i
  simp only [sh, Pi.add_apply]
  ring

theorem schur_spec (hG : GelfandTsetlinWeylFormula) (l : Dominant n) : pl (SatoTateFromGenericity.schur l.1) = ch (sh l).1 := by
  have E1 : (fun j : Fin n => ((n - 1 - j.val : ℕ) : ℤ)) = del fun _ => 0 := funext fun j => (del_zero_apply j).symm
  have E2 : (fun j : Fin n => (((l.1 j - ⨅ i, l.1 i).toNat + (n - 1 - j.val) : ℕ) : ℤ)) =
      (sh l).1 + del fun _ => 0 := funext fun j => by
    rw [Nat.cast_add, Int.toNat_of_nonneg (sub_nonneg.2 (inf_le _ j)), Pi.add_apply, del_zero_apply]
    rfl
  have ex : ∃ P : MvPolynomial (Fin n) ℤ, P * SatoTateFromGenericity.alt (fun j => n - 1 - j.val) =
      SatoTateFromGenericity.alt (fun j => (l.1 j - ⨅ i, l.1 i).toNat + (n - 1 - j.val)) := by
    refine ⟨polOf (sh l).1, polyToLaurent_injective ?_⟩
    rw [map_mul, polyToLaurent_polOf_eq_ch (sh l).1 fun i => sub_nonneg.2 (inf_le l.1 i), polyToLaurent_alternant, polyToLaurent_alternant, E1, E2]
    exact hG n (sh l)
  have hs : SatoTateFromGenericity.schur l.1 * SatoTateFromGenericity.alt (fun j => n - 1 - j.val) =
      SatoTateFromGenericity.alt (fun j => (l.1 j - ⨅ i, l.1 i).toNat + (n - 1 - j.val)) := Classical.epsilon_spec ex
  have := congrArg pl hs
  rw [map_mul, polyToLaurent_alternant, polyToLaurent_alternant, E1, E2, ← hG n (sh l)] at this
  exact mul_right_cancel₀ (alt_del_ne (n := n)) this

theorem evalPolynomial_eq_complexEval (x : Fin n → ℂˣ) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (x i : ℂ)) p = evC x (pl p) := by
  have : MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => (x i : ℂ)) = (evC x).comp pl :=
    MvPolynomial.ringHom_ext (fun r => by simp) (fun i => by
      simp [polyToLaurent_X₂, evalUnits_monomial, er, Pi.single_apply])
  exact congrArg (fun φ : MvPolynomial (Fin n) ℤ →+* ℂ => φ p) this

theorem chi_eq (hG : GelfandTsetlinWeylFormula) (hG2 : GT2) (l : Dominant n) (x : Fin n → ℂˣ) :
    SatoTateFromGenericity.chi l.1 (fun i => x i) = (eig l fun i => x i).sum := by
  have h := ((hG2 hG).2.2.1 n l).2.2.2.2.2 x
  rw [← h.1, SatoTateFromGenericity.chi, evalPolynomial_eq_complexEval, schur_spec hG, character_eq_monomial_mul_character_shift hG l, map_mul, evalUnits_monomial]
  congr 1
  simp [Finset.prod_zpow]

theorem act_character₂ (hG : GelfandTsetlinWeylFormula) (l : Dominant n) (s : Perm (Fin n)) : act s (ch l.1) = ch l.1 := by
  have h := congrArg (act s) (hG n l)
  rw [map_mul, act_alt, act_alt, mul_smul_comm] at h
  have h2 := congrArg (fun f => (s.sign : ℤ) • f) h
  simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at h2
  exact mul_right_cancel₀ (alt_del_ne (n := n)) (h2.trans (hG n l).symm)

theorem eig_perm (hG : GelfandTsetlinWeylFormula) (hG2 : GT2) (l : Dominant n) (x : Fin n → ℂˣ) (s : Perm (Fin n)) :
    (eig l fun i => (x (s i) : ℂ)).sum = (eig l fun i => (x i : ℂ)).sum := by
  have h := fun y => (((hG2 hG).2.2.1 n l).2.2.2.2.2 y).1
  rw [← h x, ← act_character₂ hG l s, evalUnits_perm_act, h]
  rfl

end SatakeDensityComparison
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace SatakeDensityComparison
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem M_eq (n : ℕ) : SatoTateFromGenericity.M n = expo n := by
  have h : (Finset.range (n + 1)).sup (fun j => n.choose j) = n.choose (n / 2) :=
    le_antisymm (Finset.sup_le fun j _ => Nat.choose_le_middle j n)
      (Finset.le_sup (f := fun j => n.choose j) (Finset.mem_range.2 (by omega)))
  rw [SatoTateFromGenericity.M, expo, primorial, h]

theorem ex_ord (a : Multiset ℂ) (h : a.card = n) : ∃ t : Fin n → ℂ, Finset.univ.val.map t = a := by
  subst h
  refine ⟨fun i => a.toList.get (i.cast (Multiset.length_toList a).symm), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList a]
  congr 1
  apply List.ext_get <;> simp

theorem mon_add {x : Fin n → ℂ} (hx : ∀ i, x i ≠ 0) (w w' : Fin n → ℤ) : mon x (w + w') = mon x w * mon x w' := by
  simp only [mon, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

theorem mon_pow (x : Fin n → ℂ) (w : Fin n → ℤ) (k : ℕ) : mon x w ^ k = mon (x ^ k) w := by
  simp only [mon, Pi.pow_apply, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast (x i) k, ← zpow_mul, ← zpow_mul, mul_comm]

theorem fs_sum {M : Type*} [AddCommMonoid M] (s : Multiset (Fin n → ℤ)) (g : (Fin n → ℤ) → M) :
    (Multiset.toFinsupp s).sum (fun ν k => k • g ν) = (s.map g).sum := by
  rw [Finset.sum_multiset_map_count, Finsupp.sum, Multiset.toFinsupp_support]
  rfl

theorem chi_one (hG : GelfandTsetlinWeylFormula) (hG2 : GT2) (L : Dominant n) : SatoTateFromGenericity.chi L.1 1 = ((gelfandTsetlinWeights n L.1).card : ℂ) := by
  have := chi_eq hG hG2 L 1
  simp only [Pi.one_apply, Units.val_one] at this
  refine this.trans ?_
  rw [eig, show (mon fun _ : Fin n => (1 : ℂ)) = fun _ => 1 from funext fun w => by simp [mon],
    Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]

theorem chi_eq' (hG : GelfandTsetlinWeylFormula) (hG2 : GT2) (L : Dominant n) {α : Fin n → ℂ} (hα : ∀ i, α i ≠ 0) :
    SatoTateFromGenericity.chi L.1 α = (eig L α).sum := chi_eq hG hG2 L fun i => Units.mk0 (α i) (hα i)

theorem eig_perm' (hG : GelfandTsetlinWeylFormula) (hG2 : GT2) (L : Dominant n) {x : Fin n → ℂ} (hx : ∀ i, x i ≠ 0) (s : Perm (Fin n)) :
    (eig L (x ∘ s)).sum = (eig L x).sum := eig_perm hG hG2 L (fun i => Units.mk0 (x i) (hx i)) s

theorem equid (hP : CyclicBaseChange.PlN) (π : RamanujanSelberg.Form F) (S : Finset (RamanujanSelberg.Pl F)) (t : RamanujanSelberg.Pl F → Fin π.n → ℂ)
    (ht : ∀ v ∉ S, RamanujanSelberg.Sat v π.φ (Finset.univ.val.map (t v))) (hu : ∀ v ∉ S, ∀ i, ‖t v i‖ = 1)
    (hE : HaarEquidistributed S t) : SatoTateFromGenericity.HaarEquidistributedPU π S := by
  intro f hf hperm hsc α hα
  have hx : ∀ v, ∃ y : Fin π.n → Circle, v ∉ S → ∀ i, t v i = y i := fun v => by
    by_cases hv : v ∉ S
    · exact ⟨fun i => ⟨t v i, mem_sphere_zero_iff_norm.2 (hu v hv i)⟩, fun _ _ => rfl⟩
    · exact ⟨1, fun h => (hv h).elim⟩
  choose x hx using hx
  set Φ : (Fin π.n → Circle) → ℂ := fun y => f fun i => y i with hΦ
  have hc : Continuous Φ := hf.comp (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  have hcl : IsClass Φ := ⟨hc, fun s y => hperm s (fun i => (y i : ℂ)),
    fun c y => hsc (c : ℂ) (fun i => y i) (Circle.norm_coe c)⟩
  have h := hE x hx Φ hcl
  rw [weyl_eq] at h
  let B := BoundedContinuousFunction.mkOfCompact (⟨Φ, hc⟩ : C(Fin π.n → Circle, ℂ))
  refine sum_cmp hP S (fun v => Φ (x v)) (fun v => f (α v)) ‖B‖ (norm_nonneg _)
    (fun v => B.norm_coe_le_norm (x v)) (fun v hv => ?_) h
  obtain ⟨σ, hσ⟩ := ex_perm (satake_parameter_unique F π v _ _ (hα v hv) (ht v hv))
  show f (α v) = f fun i => (x v i : ℂ)
  rw [hσ, hperm, ← funext (hx v hv)]

end SatakeDensityComparison
end SchurFunctorLifts
end
end
section
open NumberField Filter Topology Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
open SatakeDensityComparison

theorem satUq : SatakeParameterUnique := satake_parameter_unique

theorem bridge : Bridge := by
  intro hG hG2 _ hFI _ hPN hT1 F _ _ _ π S hn hsat hgen
  have ht0 : ∀ v, ∃ tv : Fin π.n → ℂ, v ∉ S → RamanujanSelberg.Sat v π.φ (Finset.univ.val.map tv) := fun v => by
    by_cases hv : v ∉ S
    · obtain ⟨b, hb⟩ := hsat v hv
      obtain ⟨tv, htv⟩ := ex_ord b hb.1
      exact ⟨tv, fun _ => htv ▸ hb⟩
    · exact ⟨fun _ => 1, fun h => (hv h).elim⟩
  choose t ht using ht0
  have hgen' : SatakeRelationsDensityZero S t := fun β hβ hs => by
    refine upperDens_eq_zero_of_subset_upperDirichlet (hFI F) ?_ (hgen β hs hβ)
    rintro v ⟨hvS, s, hs1⟩
    exact ⟨t v ∘ s, by rw [SatoTateFromGenericity.ms, map_univ_comp_perm]; exact ht v hvS, hs1⟩
  obtain ⟨htemp, hu, P, a, hPa, -, hLR, hNoRootOfUnityRatio, hExc, hNull, hEq⟩ := hT1 F π S t hn ht hgen'
  let P' : (Fin π.n → ℤ) → RamanujanSelberg.Form F := fun l => if hl : Antitone l then P ⟨l, hl⟩ else P ⟨0, antitone_const⟩
  have hP' : ∀ m : Dominant π.n, P' m.1 = P m := fun m => dif_pos m.2
  have hSU := satUq
  have hunit : ∀ v ∉ S, ∀ i, t v i ≠ 0 := fun v hv i h => by simpa [h] using hu v hv i
  have hperm : ∀ v ∉ S, ∀ α, RamanujanSelberg.Sat v π.φ (SatoTateFromGenericity.ms α) → ∃ σ : Perm (Fin π.n), α = t v ∘ σ :=
    fun v hv α h => ex_perm (hSU F π v _ _ h (ht v hv))
  have hEsub : SatoTateFromGenericity.E π ⊆ ExceptionalPlaces S t ∪ ↑S := fun v ⟨α, hα, i, j, hij, hM⟩ => by
    by_cases hv : v ∈ S
    · exact Or.inr hv
    · obtain ⟨σ, rfl⟩ := hperm v hv α hα
      exact Or.inl ⟨hv, σ i, σ j, σ.injective.ne hij, by rw [← M_eq]; exact hM⟩
  refine ⟨htemp, P', fun l hl => ?_, null_of_sub hPN S hEsub hNull, equid hPN π S t ht hu hEq⟩
  set L : Dominant π.n := ⟨l, hl⟩ with hL
  have hPL : P' l = P L := hP' L
  refine ⟨?_, fun v hv => ⟨a L v, hPL ▸ (hPa L).2 v hv⟩, fun κ hκ => ?_, fun v hv α b hα hb hc => ?_⟩
  · rw [hPL]
    exact (congrArg Nat.cast (hPa L).1).trans (chi_one hG hG2 L).symm
  · set K : Dominant π.n := ⟨κ, hκ⟩ with hK
    obtain ⟨N, hN, hNa⟩ := hLR L K
    refine ⟨Multiset.toFinsupp (N.map Subtype.val), fun ν hν => ?_, fun α hα => ?_, fun v hv b b' B hb hb' hB => ?_⟩
    · rw [Multiset.toFinsupp_support, Multiset.mem_toFinset, Multiset.mem_map] at hν
      obtain ⟨m, -, rfl⟩ := hν
      exact m.2
    · simp_rw [← nsmul_eq_mul]
      rw [fs_sum, Multiset.map_map, show SatoTateFromGenericity.chi l α = (eig L α).sum from chi_eq' hG hG2 L hα,
        show SatoTateFromGenericity.chi κ α = (eig K α).sum from chi_eq' hG hG2 K hα]
      have hY : ∀ w, (((gelfandTsetlinWeights π.n K.1).map (w + ·)).map (mon α)).sum = mon α w * (eig K α).sum := fun w => by
        rw [Multiset.map_map, eig, ← Multiset.sum_map_mul_left]
        exact congrArg Multiset.sum (Multiset.map_congr rfl fun w' _ => mon_add hα w w')
      have e := congrArg (fun s => (s.map (mon α)).sum) hN
      simp only [Multiset.map_bind, Multiset.sum_bind, hY] at e
      rw [Multiset.sum_map_mul_right] at e
      refine e.trans (congrArg Multiset.sum (Multiset.map_congr rfl fun m _ => ?_))
      exact (chi_eq' hG hG2 m hα).symm
    · rw [hPL] at hb
      have hKe : P' κ = P K := hP' K
      rw [hKe] at hb'
      rw [fs_sum, Multiset.map_map, hSU F _ v _ _ hb ((hPa L).2 v hv), hSU F _ v _ _ hb' ((hPa K).2 v hv), hNa v hv]
      show (N.map fun m => a m v).sum = _
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun m hm => ?_)
      have hm' : m.1 ∈ (Multiset.toFinsupp (N.map Subtype.val)).support := by
        rw [Multiset.toFinsupp_support, Multiset.mem_toFinset]
        exact Multiset.mem_map_of_mem _ hm
      have := hB m.1 hm'
      rw [hP' m] at this
      exact hSU F _ v _ _ ((hPa m).2 v hv) this
  · obtain ⟨σ, rfl⟩ := hperm v hv α hα
    rw [hPL] at hb
    have hbe : b = a L v := hSU F _ v _ _ hb ((hPa L).2 v hv)
    have hae : a L v = eig L (t v) := by
      rcases hc with hc | hc
      · refine hNoRootOfUnityRatio v hv (fun i j hij => ?_) L
        obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 hij
        have := hc (σ⁻¹ i) (σ⁻¹ j) k hk (by simpa using hk1)
        simpa using this
      · refine hExc v hv (fun hx => hc ⟨t v, ht v hv, ?_⟩) L
        obtain ⟨-, i, j, hij, h⟩ := hx
        exact ⟨i, j, hij, by rw [M_eq]; exact h⟩
    subst hbe
    rw [hae]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [eig, Multiset.card_map]
      exact (chi_one hG hG2 L).symm
    · have hu' : ∀ i, ((t v ∘ σ) ^ k) i ≠ 0 := fun i => pow_ne_zero _ (hunit v hv _)
      rw [show SatoTateFromGenericity.chi l ((t v ∘ σ) ^ k) = (eig L ((t v ∘ σ) ^ k)).sum from chi_eq' hG hG2 L hu',
        show (t v ∘ σ) ^ k = (t v ^ k) ∘ σ from rfl,
        eig_perm' hG hG2 L (x := t v ^ k) (fun i => pow_ne_zero _ (hunit v hv i)) σ, eig, eig, Multiset.map_map]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun w _ => mon_pow (t v) w k)

end SchurFunctorLifts
end
end
