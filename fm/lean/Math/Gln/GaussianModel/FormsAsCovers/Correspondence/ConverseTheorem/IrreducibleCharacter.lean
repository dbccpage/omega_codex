import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.ConverseHypotheses
import Gln.GaussianModel.FormsAsCovers.Correspondence.RankinSelberg
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.GL3.IrreducibleUniqueness
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.UnitarySpectra

namespace FormsAsCovers.Close.Converse

open Filter MeasureTheory ComplexConjugate AutomorphicGLn.Statement
open Automorphic (IsChar Weil Residue)
open Automorphic.Curve (Schur char_induction)
open SteinbergRankThree.Analysis (HasMean)
open SteinbergRankThree.Full.Cases (isChar_of_inv large_iff large_place)

variable {k G : Type} [Field k] [NumberField k] [Group G] [TopologicalSpace G] [MeasurableSpace G] {W : Weil k G} {d : ℕ} {f : G → ℂ} {F : Forms k}
  {α β : Place k → Multiset ℂ}

theorem Matches.unique (a : Matches W f α) (b : Matches W f β) : ∀ᶠ v in cofinite, α v = β v :=
  (a.and b).mono fun _ e => GaussianFoundations.Motives.Arithmetic.eq_of_power_sums fun j => (e.1 j).symm.trans (e.2 j)

theorem Carries.split {ι : Type} {γ : ι → Place k → Multiset ℂ} (c : Carries W α)
    (irr : ∀ {d} (ρ : G →* Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ), Continuous ρ → (∀ g, ρ g⁻¹ = star (ρ g)) → Schur ρ →
      ∃ i, Matches W (fun g => (ρ g).trace) (γ i)) : ∃ l : Multiset ι, (∀ i ∈ l, Carries W (γ i)) ∧ ∀ᶠ v in cofinite, α v = l.bind (γ · v) := by
  obtain ⟨d, f, c, e⟩ := c
  refine (char_induction (P := fun _ f => ∃ l : Multiset ι, (∀ i ∈ l, Carries W (γ i)) ∧ Matches W f fun v => l.bind (γ · v)) c ⟨0, by simp [Matches]⟩
    (fun _ _ ⟨l, a, b⟩ ⟨l', a', b'⟩ => ⟨l + l', by grind, (b.and b').mono fun _ e => by simp [e]⟩) fun ρ c u s => ?_).imp fun _ h => h.imp_right e.unique
  obtain ⟨i, h⟩ := irr ρ c u s
  exact ⟨{i}, by simpa using ⟨_, _, isChar_of_inv ρ c u, h⟩, by simpa⟩

theorem residue_sum (P : F.ImaginaryQuadraticCuspFormHypotheses) {l : Multiset F.Form} (h : ∀ σ ∈ l, Tempered (F.α σ)) :
    ∃ m ≥ l.card, Residue (fun v => (l.bind (F.α · v)).sum * conj (l.bind (F.α · v)).sum) 0 m := by
  have zero : Residue (fun _ : Place k => 0) 0 0 := ⟨0, 0, tendsto_const_nhds, by simp⟩
  have row {σ} (t : Tempered (F.α σ)) : ∃ m : ℕ, (σ ∈ l → 1 ≤ m) ∧ Residue (fun v => (F.α σ v).sum * conj (l.bind (F.α · v)).sum) 0 m := by
    induction l using Multiset.induction with
    | empty => exact ⟨0, by simpa⟩
    | cons τ l ih =>
      obtain ⟨u, h⟩ := Multiset.forall_mem_cons.1 h
      obtain ⟨m, -, a, -, one⟩ := exists_residue P t u 0
      obtain ⟨n, le, b⟩ := ih h
      exact ⟨m + n, by grind, by simpa [mul_add] using a.add b⟩
  refine Multiset.induction_on' (p := fun s => ∃ m ≥ s.card, Residue (fun v => (s.bind (F.α · v)).sum * conj (l.bind (F.α · v)).sum) 0 m) l ⟨0, by simpa⟩
    fun i _ ⟨n, le, b⟩ => ?_
  obtain ⟨m, one, a⟩ := row (h _ i)
  exact ⟨m + n, by grind [Multiset.card_cons, Multiset.insert_eq_cons], by simpa [add_mul] using a.add b⟩

variable [OpensMeasurableSpace G]

open SteinbergRankThree.Analysis.Image in
theorem hasMean_of_schur {ρ : G →* Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (c : Continuous ρ) (u : ∀ g, ρ g⁻¹ = star (ρ g)) (s : Schur ρ) :
    HasMean (fun v => (ρ (W.Fr v)).trace * conj (ρ (W.Fr v)).trace) 1 := by
  obtain ⟨V, mem, _, t, a, g, one, h⟩ := SteinbergRankThree.Full.Input.mean_mul u u
  obtain rfl : ℂ ∙ 1 = V := le_antisymm (by simp [mem, ← map_mul]) fun M m => Submodule.mem_span_singleton.2 <|
    (s M fun g => by simpa [mul_assoc, ← map_mul] using! congr($((mem M).1 m g) * ρ g).symm).imp fun _ => .symm
  rw [finrank_span_singleton one_ne_zero, Nat.cast_one] at h
  have i := isChar_of_inv ρ c u
  obtain ⟨e, char, same⟩ := char_extend (i.mul i.star)
  refine (hasMean_char W char).of_eq (fun v => same _) ?_
  have cont := char.continuous
  have all : (fun y => ∑ i ∈ t, a i * e (bohr (g i) * y)) = fun _ => 1 :=
    dense_bohr.equalizer (by fun_prop) continuous_const (funext fun y => by simpa only [Function.comp, ← map_mul, same, one_mul] using! h 1 y)
  have := congr(∫ y, $all y ∂haar G)
  rw [integral_finsetSum _ fun i _ => Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)] at this
  simpa [integral_const_mul, integral_mul_left_eq_self, ← Finset.sum_mul, one] using this

theorem Carries.exists_forms [IsImaginaryQuadratic k] (c : Carries W α) (K : F.SatisfiesClassicalTheorems) (pure : ∀ {d α}, SteinbergRankThree.Full.IsPure d α → Carries W α) {τ : F.Form}
    (separates : Separates τ) (carries : Carries W (F.α τ)) :
    ∃ l : Multiset F.Form, (∀ σ ∈ l, Carries W (F.α σ)) ∧ ∀ᶠ v in cofinite, α v = l.bind (F.α · v) := c.split fun ρ c u s => by
  have i := isChar_of_inv ρ c u
  obtain ⟨P⟩ := K.1
  obtain ⟨S, nice⟩ := isNice pure P separates carries i
  obtain ⟨l, e⟩ := (AutomorphicGLn.converseTheorems.1 k F K).2 _ S ⟨_, fun _ => i.norm_le _⟩ nice
  have roots : ∀ᶠ v in cofinite, (∀ z ∈ l.bind (F.α · v), ‖z‖ = 1) ∧ ∀ j : ℕ, (ρ (W.Fr v ^ j)).trace = ((l.bind (F.α · v)).map (· ^ j)).sum := by
    filter_upwards [tendsto_below.eventually ((AutomorphicGLn.Converse.Rational.eventually_notMem S).and (AutomorphicGLn.Converse.Rational.eventually_unramified k)),
      (eventually_all_finite l.finite_toSet).2 fun σ _ => (Ideal.finite_factors (P.cond_ne σ)).eventually_cofinite_notMem] with v out un
    obtain ⟨t, -, unit, sums⟩ := SteinbergRankThree.Full.Input.exists_roots i (W.Fr v)
    obtain rfl : t = l.bind (F.α · v) := LanglandsGroupTheory.Forms.eq_of_euler (fun m => by simpa using unit 0 m) (by simpa [P.ramified] using un) <| congrFun <|
      AutomorphicGLn.Converse.Rational.eulerPoly_of_powerSum fun j => ((sums j).symm.trans (e (v, j) out.1 (mt Int.natCast_dvd.1 out.2))).trans <| by
        simp [AutomorphicGLn.Converse.Rational.powerSum, Multiset.map_bind, Forms.seq, powerSums]
    exact ⟨unit, sums⟩
  obtain ⟨m, le, r⟩ := residue_sum P fun σ m => roots.mono fun v h z n => h.1 z (Multiset.mem_bind.2 ⟨σ, m, n⟩)
  obtain rfl : m = 1 := Nat.cast_eq_one.1 <| (SteinbergRankThree.Analysis.Image.hasMean_of_residue (fun v => (i.mul i.star).norm_le (W.Fr v))
    (Automorphic.Primes.residue_congr r ((roots.filter_mono inf_le_left).mono fun v h =>
      congrArg (fun z => z * conj z) (by simpa using (h.2 1).symm)) rfl)).unique (hasMean_of_schur c u s)
  obtain ⟨σ, rfl⟩ := Multiset.card_eq_one.1 <| le_antisymm le <| Multiset.card_pos.2 fun e =>
    by simpa [e, Nat.cast_add_one_ne_zero] using roots.exists.choose_spec.2 0
  exact ⟨σ, roots.mono fun v h => by simpa only [Multiset.singleton_bind] using h.2⟩

theorem Carries.exists_rational [IsTopologicalGroup G] {W : SteinbergRankThree.Full.Motivic G} {α} (c : Carries W.toWeil α) {Q : RationalCuspForms} {F : AllForms} (K : AllSatisfyClassicalTheorems Q F) :
    ∃ l : Multiset Q.Form, (∀ π ∈ l, Carries W.toWeil fun p => Q.α π (ResidueFieldSize p)) ∧ ∀ᶠ p in cofinite, α p = Q.params l (ResidueFieldSize p) := c.split fun ρ c u s => by
  have i := isChar_of_inv ρ c u
  obtain ⟨l, rank, roots⟩ := W.exists_sum K i
  replace roots := large_iff.2 roots
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 <| le_antisymm (LanglandsGroupTheory.RankThree.card_le_one W K.1 i (LanglandsGroupTheory.RankThree.hasMean_of_schur W c u s)
    (roots.mono fun p e => ⟨fun z m => (e.1 z m).le, by simpa using (e.2 1).symm⟩)) (Multiset.card_pos.2 (by rintro rfl; simp at rank))
  exact ⟨π, (large_place.1 roots).mono fun v h => by simpa only [RationalCuspForms.params, Multiset.singleton_bind, W.Fr_eq] using! h.2⟩

end FormsAsCovers.Close.Converse
