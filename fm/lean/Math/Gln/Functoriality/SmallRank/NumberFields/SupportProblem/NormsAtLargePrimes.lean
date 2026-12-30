import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.KummerDescent
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.GroupTheoryStatements
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.SupportProblemLemmas
open ModularityOverCMFields.Z
lemma frobenius_mem_decomposition {P : Ideal Zb} {φ : G} (hm : P.IsMaximal) (h : IsFrob ⊥ P φ) : φ ∈ Dec P := by
  have : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have := hm
  exact CharactersWithLocalConditions.frob_Dec h
lemma normφ {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {φ : G} {e : Qb →+* Ql p} (h : At p P φ e) (u : Qb) :
    ‖e (φ u)‖ = ‖e u‖ := by
  obtain ⟨γ, rfl⟩ := LarsenPink.res_surj h.max h.emb (frobenius_mem_decomposition h.max h.frob)
  rw [PadicHodge.res_spec, PadicHodge.norm_gal]
lemma intNorm {p : ℕ} [Fact p.Prime] (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) : ‖(c : Ql p)‖ = 1 := by
  have h : (c : Ql p) = algebraMap ℚ_[p] (Ql p) (c : ℚ_[p]) := by simp
  rw [h, PadicAlgCl.norm_extends]
  have h2 : ((c : ℤ_[p]) : ℚ_[p]) = (c : ℚ_[p]) := by simp
  rw [← h2, PadicInt.padic_norm_e_of_padicInt]
  exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun a => hc ((PadicInt.norm_int_lt_one_iff_dvd c).1 a))
lemma le1 (x : Qb) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime] (e : Qb →+* Ql p), B < p → ‖e x‖ ≤ 1 := by
  obtain ⟨y, hy, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  refine ⟨y.natAbs, fun p _ e hp => ?_⟩
  have h1 := LarsenPink.norm_int (map_isIntegral_int e hi)
  have h2 : ¬ (p : ℤ) ∣ y := fun d =>
    absurd (Nat.le_of_dvd (Int.natAbs_pos.2 hy) (Int.natCast_dvd.1 d)) (not_le.2 hp)
  have h3 : e (y • x) = (y : Ql p) * e x := by simp [zsmul_eq_mul]
  rwa [h3, norm_mul, intNorm y h2, one_mul] at h1
lemma exists_bound_norm_eq_one_large_primes (x : Qb) (hx : x ≠ 0) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime] (e : Qb →+* Ql p), B < p → ‖e x‖ = 1 := by
  obtain ⟨B, hB⟩ := le1 x
  obtain ⟨C, hC⟩ := le1 x⁻¹
  refine ⟨B + C, fun p _ e hp => le_antisymm (hB p e (by omega)) ?_⟩
  have h1 := hC p e (by omega)
  have h2 : ‖e x‖ * ‖e x⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul, mul_inv_cancel₀ hx, map_one, norm_one]
  nlinarith [norm_nonneg (e x), norm_nonneg (e x⁻¹)]
lemma act {σ φ : G} {N' : Fld} (h : σ⁻¹ * φ ∈ Gal N') {u : Qb} (hu : u ∈ N') : φ u = σ u := by
  have := congrArg σ (mem_Gal.1 h u hu)
  simpa using this
lemma condφ {Q r : ℕ} {σ φ : G} {N₀ N' : Fld} (c : Cond Q r σ N₀) (le : N₀ ≤ N') (h : σ⁻¹ * φ ∈ Gal N') :
    Cond Q r φ N' := by
  obtain ⟨b, z, y, h1, h2, h3, h4, h5, h6, h7⟩ := c
  exact ⟨b, z, y, h1, h2, by rw [act h (pow_mem (le h6) r), h3], by rw [act h (le h7), h4],
    by rw [act h (le h6)]; exact h5, le h6, le h7⟩
lemma fixCyc {σ : G} {M : ℕ} (h : ∀ z : Qb, z ^ M = 1 → σ z = z) : σ ∈ Gal (cyc M) := by
  refine mem_Gal.2 fun z hz => ?_
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => simp
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
lemma torFin {p : ℕ} [Fact p.Prime] (h3 : ∀ (x : Ql p) (m : ℕ), ¬ p ∣ m → x ^ m = 1 → ‖x - 1‖ < 1 → x = 1)
    (e : Qb →+* Ql p) {x : Qb} (hp : ¬ p ∣ orderOf x) {f : ℕ} (hf : ‖e x ^ f - 1‖ < 1) :
    orderOf x ∣ f := by
  have a : (e x ^ f) ^ orderOf x = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, ← map_pow, pow_orderOf_eq_one, map_one, one_pow]
  have b := h3 _ _ hp a hf
  rw [← map_pow, ← map_one e] at b
  exact orderOf_dvd_of_pow_eq_one (e.injective b)
lemma isOfFinOrder_or_independent {Q : ℕ} {x : Qb} (h0 : x ≠ 0) (h : ∀ m k : ℤ, m ≠ 0 → x ^ m = (Q : Qb) ^ k → k = 0) :
    IsOfFinOrder x ∨ Ind Q x := by
  by_cases hI : Ind Q x
  · exact Or.inr hI
  left
  have : ∃ m k : ℤ, x ^ m = (Q : Qb) ^ k ∧ m ≠ 0 := by
    by_contra c
    exact hI ⟨h0, fun m k a => by_contra fun b => c ⟨m, k, a, b⟩⟩
  obtain ⟨m, k, h1, h2⟩ := this
  have h3 := h m k h2 h1
  rw [h3, zpow_zero] at h1
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m.natAbs, Int.natAbs_pos.2 h2, ?_⟩
  rcases Int.natAbs_eq m with e | e
  · rw [e, zpow_natCast] at h1; simpa using h1
  · rw [e, zpow_neg, zpow_natCast, inv_eq_one] at h1; simpa using h1
lemma primeOf {x : Qb} (h1 : x ≠ 1) : ∃ r : ℕ, r.Prime ∧ (IsOfFinOrder x → r ∣ orderOf x) := by
  by_cases h : IsOfFinOrder x
  · obtain ⟨r, a, b⟩ := Nat.exists_prime_and_dvd (n := orderOf x) (fun c => h1 (orderOf_eq_one_iff.1 c))
    exact ⟨r, a, fun _ => b⟩
  · exact ⟨2, Nat.prime_two, fun c => absurd c h⟩
end ModularityOverCMFields.SupportProblemLemmas
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
noncomputable section
namespace ModularityOverCMFields.SupportProblemLemmas
open ModularityOverCMFields.Z
def Out (Q b₀ : ℕ) (N : Fld) (x : Fin 2 → Qb) : Prop :=
  ∃ (n : ℕ) (N' : Fld) (σ : G) (b₁ : ℕ), n.Prime ∧ b₀ < n ∧ N ≤ N' ∧ FiniteDimensional ℚ N' ∧ GalOver ⊥ N' ∧ σ ∈ Gal N ∧
    ∀ (p : ℕ) [Fact p.Prime] 𝔓 φ (e : Qb →+* Ql p), b₁ < p → At p 𝔓 φ e → σ⁻¹ * φ ∈ Gal N' →
      ∀ i, ¬ ‖e (x i) ^ orderOf (Q : ZMod (p ^ 2 * n)) - 1‖ < 1
lemma nd {p a : ℕ} (h0 : 0 < a) (h : a < p) : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt h0 h
lemma fdAdj (w : Qb) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {w} : Fld) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral w)
theorem case2 (hKD : KummerTwoPowerRootMoved) (hRC : RC) {Q b₀ k : ℕ} {N : Fld} {x : Fin 2 → Qb} (hQ : 1 < Q) (fN : FiniteDimensional ℚ N)
    (hk : 0 < k) (hx : ∀ i, x i ^ (2 * k) * (Q : Qb) ^ k = 1) : Out Q b₀ N x := by
  obtain ⟨s, w, σ, hσ, hw, hm, hf⟩ := hKD Q N hQ fN
  obtain ⟨n, hn, hnp⟩ := Nat.exists_infinite_primes (b₀ + Q + 1)
  have fc : FiniteDimensional ℚ (cyc (2 ^ (s + k + n))) := fd_cyc (by positivity)
  obtain ⟨N', f', g', l1, l2⟩ := DworkFamily.M.MonodromyResidueSums.gal_closure (N ⊔ cyc (2 ^ (s + k + n))) (IntermediateField.adjoin ℚ {w})
    (IntermediateField.finiteDimensional_sup _ _) (fdAdj w)
  have hc : σ ∈ Gal (cyc (2 ^ (s + k + n))) := fixCyc fun z hz => hf _ z hz
  refine ⟨n, N', σ, 2 * k + Q + n, hnp, by omega, le_sup_left.trans l1, f', g', hσ, ?_⟩
  intro p _ 𝔓 φ e hp hA hφ i
  refine hRC Q k s n p 𝔓 φ e (x i) w hA hnp (by omega) (by omega) (nd (by omega) (by omega)) (nd (by omega) (by omega)) hk
    (hx i) (mem_Gal.2 fun z hz => ?_) hw ?_
  · rw [act hφ (l1 (le_sup_right (a := N) hz))]; exact mem_Gal.1 hc z hz
  · rw [act hφ (l2 (IntermediateField.mem_adjoin_simple_self ℚ w))]; exact hm
theorem stage2 (hKH : KummerTwoPrimesTwoElements) {Q b : ℕ} {r : Fin 2 → ℕ} {N N₁ : Fld} {x : Fin 2 → Qb} {σ₀ : G} (hQ : 1 < Q)
    (hr : ∀ i, (r i).Prime) (fN : FiniteDimensional ℚ N) (hx : ∀ i, x i ∈ N) (f₁ : FiniteDimensional ℚ N₁)
    (g₁ : GalOver ⊥ N₁) (l₁ : N ≤ N₁) (hσ₀ : σ₀ ∈ Gal N) (c₀ : ∀ i, Cond Q (r i) σ₀ N₁) :
    ∃ (σ : G) (N₂ : Fld) (R : ℕ), σ ∈ Gal N ∧ N ≤ N₂ ∧ FiniteDimensional ℚ N₂ ∧ GalOver ⊥ N₂ ∧
      (∀ i, Cond Q (r i) σ N₂) ∧ ∀ i, Ind Q (x i) → ∃ (t : ℕ) (y w : Qb), t.Prime ∧ b < t ∧ t ≤ R ∧ σ ∈ Gal (cyc t) ∧
        cyc t ≤ N₂ ∧ y ^ t = Q ∧ σ y = y ∧ y ∈ N₂ ∧ w ^ t = x i ∧ σ w ≠ w ∧ w ∈ N₂ := by
  by_cases h : ∃ j, Ind Q (x j)
  · obtain ⟨j, hj⟩ := h
    obtain ⟨t, σ, N', y, w, ht, hb, hσ, f', c1, c2, hy, hσy, hyN, hw⟩ := hKH Q (r 0) (r 1) b N
      (fun i => if Ind Q (x i) then x i else x j) hQ (hr 0) (hr 1) fN (fun i => by
        by_cases c : Ind Q (x i)
        · beta_reduce; rw [if_pos c]; exact ⟨hx i, c⟩
        · beta_reduce; rw [if_neg c]; exact ⟨hx j, hj⟩)
    have fc : FiniteDimensional ℚ (cyc t) := fd_cyc ht.pos
    obtain ⟨N₂, f₂, g₂, l1, l2⟩ := DworkFamily.M.MonodromyResidueSums.gal_closure (N ⊔ cyc t) N' (IntermediateField.finiteDimensional_sup _ _) f'
    have one : σ⁻¹ * σ ∈ Gal N₂ := by simp [one_mem]
    refine ⟨σ, N₂, t, mem_Gal.2 fun z hz => mem_Gal.1 hσ z (le_sup_left (a := N) hz), le_sup_left.trans l1, f₂, g₂,
      Fin.forall_fin_two.2 ⟨condφ c1 l2 one, condφ c2 l2 one⟩, fun i hi => ?_⟩
    obtain ⟨a1, a2, a3⟩ := hw i
    simp only [hi, if_true] at a1
    exact ⟨t, y, w i, ht, hb, le_rfl, mem_Gal.2 fun z hz => mem_Gal.1 hσ z (le_sup_right (a := N) hz),
      le_sup_right.trans l1, hy, hσy, l2 hyN, a1, a2, l2 a3⟩
  · exact ⟨σ₀, N₁, 0, hσ₀, l₁, f₁, g₁, c₀, fun i hi => absurd ⟨i, hi⟩ h⟩
theorem case1 (hKG : KummerTwoPrimes) (hKH : KummerTwoPrimesTwoElements) (hRA : ReductionTorsionCase) (hRB : ReductionIndependentCase) (hCHB : ChebotarevBoundedPrimePart) {Q b₀ : ℕ} {N : Fld} {x : Fin 2 → Qb}
    (hQ : 1 < Q) (fN : FiniteDimensional ℚ N) (gN : GalOver ⊥ N) (hx : ∀ i, x i ∈ N ∧ x i ≠ 0)
    (h : ∀ i, x i ≠ 1 ∧ ∀ m k : ℤ, m ≠ 0 → x i ^ m = (Q : Qb) ^ k → k = 0) : Out Q b₀ N x := by
  choose r hr hd using fun i => primeOf (h i).1
  obtain ⟨σ₀, N₀, hσ₀, f₀, c0, c1⟩ := hKG Q (r 0) (r 1) N hQ (hr 0) (hr 1) fN
  obtain ⟨N₁, f₁, g₁, l1, l2⟩ := DworkFamily.M.MonodromyResidueSums.gal_closure N N₀ fN f₀
  obtain ⟨c, hc⟩ := hCHB N N₁ σ₀ ∅ gN l1 g₁ f₁ hσ₀
  obtain ⟨n, hnp, hnb, -, -, 𝔔, φ₀, hm, hmem, hfr, hφ₀⟩ := hc (b₀ + Q + r 0 + r 1)
  have one : σ₀⁻¹ * σ₀ ∈ Gal N₁ := by simp [one_mem]
  have c₀ : ∀ i, Cond Q (r i) σ₀ N₀ := Fin.forall_fin_two.2 ⟨c0, c1⟩
  have rb : ∀ i, r i ≤ r 0 + r 1 := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have hn : ∀ i, ¬ r i ∣ orderOf (Q : ZMod n) := fun i => (hRA.1 Q (r i) n 𝔔 φ₀ N₁ (hr i) hnp
    (fun d => ((hnp.dvd_mul.1 d).elim (nd (hr i).pos (by have := rb i; omega)) (nd (by omega) (by omega))))
    hm hmem hfr (condφ (c₀ i) l2 hφ₀)).1
  obtain ⟨σ, N₂, R, hσ, le₂, f₂, g₂, c₂, hI⟩ := stage2 (b := n) hKH hQ hr fN (fun i => (hx i).1) f₁ g₁ l1
    (by exact hσ₀) (fun i => condφ (c₀ i) l2 one)
  choose B hB using fun i => exists_bound_norm_eq_one_large_primes (x i) (hx i).2
  have bb : ∀ i, B i + orderOf (x i) ≤ B 0 + orderOf (x 0) + (B 1 + orderOf (x 1)) :=
    Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  refine ⟨n, N₂, σ, n + Q + R + r 0 + r 1 + (B 0 + orderOf (x 0) + (B 1 + orderOf (x 1))), hnp, by omega, le₂, f₂, g₂,
    hσ, ?_⟩
  intro p _ 𝔓 φ e hp hA hφ i
  have b1 := bb i
  have b2 := rb i
  have pp : p.Prime := Fact.out
  by_cases hi : Ind Q (x i)
  · obtain ⟨t, y, w, ht, hb, hR, hc, hcle, hy, hσy, hyN, hw, hσw, hwN⟩ := hI i hi
    exact hRB Q t n p 𝔓 φ e (x i) y w hA ht hnp hb (by omega) (nd (by omega) (by omega)) (nd (by omega) (by omega))
      (hB i p e (by omega)) (normφ hA)
      (mem_Gal.2 fun z hz => by rw [act hφ (hcle hz)]; exact mem_Gal.1 hc z hz)
      (by rw [act hφ (le₂ (hx i).1)]; exact mem_Gal.1 hσ _ (hx i).1) hy (by rw [act hφ hyN, hσy]) hw
      (by rw [act hφ hwN]; exact hσw)
  · intro hlt
    have hT := (isOfFinOrder_or_independent (hx i).2 (h i).2).resolve_right hi
    have d := (hd i hT).trans (torFin (fun u m => hRA.2.2 p u m) e
      (nd (orderOf_pos_iff.2 hT) (by omega)) hlt)
    rw [hRA.2.1 Q (p ^ 2) n (Nat.Coprime.pow_left 2 ((Nat.coprime_primes pp hnp).2 (by omega)))] at d
    rcases (hr i).dvd_mul.1 (d.trans (Nat.lcm_dvd_mul _ _)) with d | d
    · exact (hRA.1 Q (r i) p 𝔓 φ N₂ (hr i) pp
        (fun d => ((pp.dvd_mul.1 d).elim (nd (hr i).pos (by omega)) (nd (by omega) (by omega))))
        hA.max hA.mem hA.frob (condφ (c₂ i) le_rfl hφ)).2 d
    · exact hn i d
end ModularityOverCMFields.SupportProblemLemmas
namespace ModularityOverCMFields.Z
theorem kummer_reduction : KummerReduction := fun hKG hKH hKD hRA hRB hRC hCHB Q b₀ N x hQ fN gN hx h => by
  rcases h with h | ⟨k, hk, h⟩
  · exact SupportProblemLemmas.case1 hKG hKH hRA hRB hCHB hQ fN gN hx h
  · exact SupportProblemLemmas.case2 hKD hRC hQ fN hk h
end ModularityOverCMFields.Z
end
end
