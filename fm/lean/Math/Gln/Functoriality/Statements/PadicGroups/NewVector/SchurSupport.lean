import Gln.Functoriality.Statements.PadicGroups.NewVector.Defs
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.SchurSupport
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis AutomorphicRepresentationsGL
open BaseChangeAndInduction.S1 (mon mon_inj)
variable {m : ℕ}
theorem coef_zero (P : ℂ[X]) (h : P.eval 0 = 1) (t : Fin m → ℂ) : (WeilDeligneDictionary.GenericNewVector.scaledProduct P t).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, WeilDeligneDictionary.GenericNewVector.scaledProduct, eval_prod]
  simp [eval_comp, h]
theorem coef_poly (P : ℂ[X]) : ∃ c : ℕ → MvPolynomial (Fin m) ℂ, ∀ t i, MvPolynomial.eval t (c i) = (WeilDeligneDictionary.GenericNewVector.scaledProduct P t).coeff i := by
  let Q : (MvPolynomial (Fin m) ℂ)[X] := ∏ j, (P.map MvPolynomial.C).comp (Polynomial.C (MvPolynomial.X j) * Polynomial.X)
  refine ⟨fun i => Q.coeff i, fun t i => ?_⟩
  have : Q.map (MvPolynomial.eval t) = WeilDeligneDictionary.GenericNewVector.scaledProduct P t := by
    simp only [Q, WeilDeligneDictionary.GenericNewVector.scaledProduct, Polynomial.map_prod, Polynomial.map_comp, Polynomial.map_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      MvPolynomial.eval_X]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    ext n
    simp
  rw [← this, coeff_map]
def WW (e0 : Fin m → ℤ) : Submodule ℂ ((Fin m → Circle) → ℂ) :=
  Submodule.span ℂ ((fun e : Fin m → ℤ => ((mon e : (Fin m → Circle) →* ℂ) : (Fin m → Circle) → ℂ)) '' {e | e ≠ e0})
theorem mon_mem {e0 e : Fin m → ℤ} (h : e ≠ e0) : ((mon e : (Fin m → Circle) →* ℂ) : (Fin m → Circle) → ℂ) ∈ WW e0 :=
  Submodule.subset_span ⟨e, h, rfl⟩
theorem mon_not (e0 : Fin m → ℤ) : ((mon e0 : (Fin m → Circle) →* ℂ) : (Fin m → Circle) → ℂ) ∉ WW e0 := by
  have I : LinearIndependent ℂ (fun e : Fin m → ℤ => ((mon e : (Fin m → Circle) →* ℂ) : (Fin m → Circle) → ℂ)) :=
    (linearIndependent_monoidHom (Fin m → Circle) ℂ).comp _ mon_inj
  exact I.notMem_span_image (s := {e | e ≠ e0}) (x := e0) (by simp)
theorem prod_pow_mul_monomial_mem_otherCharactersSpan (p : MvPolynomial (Fin m) ℂ) (e0 e : Fin m → ℤ) (l : ℤ) (b : Fin m) (hb : e0 b < l) (he : 0 ≤ e b) :
    (fun y : Fin m → Circle => (∏ i, (y i : ℂ)) ^ l * MvPolynomial.eval (fun i => (y i : ℂ)) p * mon e y) ∈ WW e0 := by
  have : (fun y : Fin m → Circle => (∏ i, (y i : ℂ)) ^ l * MvPolynomial.eval (fun i => (y i : ℂ)) p * mon e y) =
      ∑ d ∈ p.support, p.coeff d • ((mon (fun i => l + (d i : ℤ) + e i) : (Fin m → Circle) →* ℂ) : (Fin m → Circle) → ℂ) := by
    funext y
    rw [Finset.sum_apply, MvPolynomial.eval_eq', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    have n : ∀ i, (y i : ℂ) ≠ 0 := fun i => Circle.coe_ne_zero _
    show _ = p.coeff d * ∏ k, (y k : ℂ) ^ (l + (d k : ℤ) + e k)
    show _ * (∏ k, (y k : ℂ) ^ e k) = _
    simp only [zpow_add₀ (n _), Finset.prod_mul_distrib, Finset.prod_zpow, zpow_natCast]
    ring
  rw [this]
  refine Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (mon_mem fun c => ?_)
  have : l + (d b : ℤ) + e b = e0 b := congrFun c b
  omega
def rr (μ : Fin m → ℤ) : Fin m → ℤ := fun i => μ i + (m - 1 - i)
theorem strictAnti_rhoShift {μ : Fin m → ℤ} (h : Antitone μ) : StrictAnti (rr μ) := fun i j l => by
  have := h l.le
  have : i.val < j.val := l
  simp only [rr]; omega
theorem alt_fun (e : Fin m → ℤ) : (fun y : Fin m → Circle => WhittakerFunctionals.alt e (fun i => (y i : ℂ))) =
    ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) • ((mon (e ∘ σ) : (Fin m → Circle) →* ℂ) : (Fin m → Circle) → ℂ) := by
  funext y
  rw [Finset.sum_apply, WhittakerFunctionals.alt, det_apply']
  exact Finset.sum_congr rfl fun σ _ => rfl
theorem alt_mem {μ μ0 : Fin m → ℤ} (s : StrictAnti (rr μ)) (s0 : StrictAnti (rr μ0)) (h : μ ≠ μ0) :
    (fun y : Fin m → Circle => WhittakerFunctionals.alt (rr μ) (fun i => (y i : ℂ))) ∈ WW (rr μ0) := by
  rw [alt_fun]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (mon_mem fun c => h ?_)
  have : rr μ = rr μ0 := (s.range_inj s0).1 (by rw [← σ.surjective.range_comp (rr μ), c])
  exact funext fun i => add_right_cancel (congrFun this i)
theorem alternant_sub_monomial_mem_otherCharactersSpan {μ0 : Fin m → ℤ} (s0 : StrictAnti (rr μ0)) :
    (fun y : Fin m → Circle => WhittakerFunctionals.alt (rr μ0) (fun i => (y i : ℂ))) - ((mon (rr μ0) : (Fin m → Circle) →* ℂ) : (Fin m → Circle) → ℂ) ∈ WW (rr μ0) := by
  have : (fun y : Fin m → Circle => WhittakerFunctionals.alt (rr μ0) (fun i => (y i : ℂ))) - ((mon (rr μ0) : (Fin m → Circle) →* ℂ) : (Fin m → Circle) → ℂ) =
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin m)), ((Equiv.Perm.sign σ : ℤ) : ℂ) • ((mon (rr μ0 ∘ σ) : (Fin m → Circle) →* ℂ) : (Fin m → Circle) → ℂ) := by
    rw [alt_fun, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin m)))]
    simp
  rw [this]
  refine Submodule.sum_mem _ fun σ b => Submodule.smul_mem _ _ (mon_mem fun c => (Finset.mem_erase.1 b).1 ?_)
  exact Equiv.ext fun i => s0.injective (congrFun c i)
theorem prod_pow_mul_alternant_mem_otherCharactersSpan (p : MvPolynomial (Fin m) ℂ) (e0 : Fin m → ℤ) (l : ℤ) (b : Fin m) (hb : e0 b < l) :
    (fun y : Fin m → Circle => (∏ i, (y i : ℂ)) ^ l * MvPolynomial.eval (fun i => (y i : ℂ)) p *
      WhittakerFunctionals.alt (rr fun _ => 0) (fun i => (y i : ℂ))) ∈ WW e0 := by
  have : (fun y : Fin m → Circle => (∏ i, (y i : ℂ)) ^ l * MvPolynomial.eval (fun i => (y i : ℂ)) p *
      WhittakerFunctionals.alt (rr fun _ => 0) (fun i => (y i : ℂ))) = ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        (fun y : Fin m → Circle => (∏ i, (y i : ℂ)) ^ l * MvPolynomial.eval (fun i => (y i : ℂ)) p * mon ((rr fun _ => 0) ∘ σ) y) := by
    funext y
    have := congrFun (alt_fun (m := m) (rr fun _ => 0)) y
    beta_reduce at this
    rw [this, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [this]
  refine Submodule.sum_mem _ fun σ _ => Submodule.smul_mem _ _ (prod_pow_mul_monomial_mem_otherCharactersSpan p e0 _ l b hb ?_)
  have := (σ b).2
  simp only [rr, Function.comp]
  omega
theorem alt_id {S : Finset (Fin m → ℤ)} (a : (Fin m → ℤ) → ℂ) (hS : ∀ μ ∈ S, Antitone μ) (p : MvPolynomial (Fin m) ℂ) (l : ℤ)
    (h : ∀ y : Fin m → Circle, ∑ μ ∈ S, a μ * schur μ (fun i => (y i : ℂ)) =
      (∏ i, (y i : ℂ)) ^ l * MvPolynomial.eval (fun i => (y i : ℂ)) p) (y : Fin m → Circle) :
    ∑ μ ∈ S, a μ * WhittakerFunctionals.alt (rr μ) (fun i => (y i : ℂ)) =
      (∏ i, (y i : ℂ)) ^ l * MvPolynomial.eval (fun i => (y i : ℂ)) p * WhittakerFunctionals.alt (rr fun _ => 0) (fun i => (y i : ℂ)) := by
  by_cases i : Function.Injective fun i => (y i : ℂ)
  · obtain ⟨c, e⟩ := WhittakerFunctionals.schur_alt0 i fun i => Circle.coe_ne_zero _
    have e1 : WhittakerFunctionals.alt (rr fun _ => 0) (fun i => (y i : ℂ)) * c = 1 := by
      have := e (fun _ => 0) antitone_const
      rw [WhittakerFunctionals.schur_zero] at this
      exact this.symm
    have c0 : c ≠ 0 := fun z => by simp [z] at e1
    refine mul_right_cancel₀ c0 ?_
    rw [mul_assoc _ _ c, e1, mul_one, ← h y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ b => by rw [e μ (hS μ b), mul_assoc]; rfl
  · obtain ⟨i, j, e, n⟩ := Function.not_injective_iff.1 i
    have z : ∀ r : Fin m → ℤ, WhittakerFunctionals.alt r (fun i => (y i : ℂ)) = 0 := fun r =>
      det_zero_of_column_eq n fun k => by simp only [of_apply, e]
    simp [z]
theorem key {S : Finset (Fin m → ℤ)} (a : (Fin m → ℤ) → ℂ) (hS : ∀ μ ∈ S, Antitone μ) (p : MvPolynomial (Fin m) ℂ) (l : ℤ)
    (h : ∀ y : Fin m → Circle, ∑ μ ∈ S, a μ * schur μ (fun i => (y i : ℂ)) =
      (∏ i, (y i : ℂ)) ^ l * MvPolynomial.eval (fun i => (y i : ℂ)) p)
    {μ0} (h0 : μ0 ∈ S) (b : Fin m) (hb : b.val + 1 = m) (lt : μ0 b < l) : a μ0 = 0 := by
  classical
  by_contra n
  have s0 := strictAnti_rhoShift (hS μ0 h0)
  have l0 : rr μ0 b < l := by simp only [rr]; omega
  have R := prod_pow_mul_alternant_mem_otherCharactersSpan p (rr μ0) l b l0
  have E : (fun y : Fin m → Circle => (∏ i, (y i : ℂ)) ^ l * MvPolynomial.eval (fun i => (y i : ℂ)) p *
      WhittakerFunctionals.alt (rr fun _ => 0) (fun i => (y i : ℂ))) =
      a μ0 • (fun y : Fin m → Circle => WhittakerFunctionals.alt (rr μ0) (fun i => (y i : ℂ))) +
        ∑ μ ∈ S.erase μ0, a μ • (fun y : Fin m → Circle => WhittakerFunctionals.alt (rr μ) (fun i => (y i : ℂ))) := by
    funext y
    rw [← alt_id a hS p l h y, ← Finset.add_sum_erase S _ h0, Pi.add_apply, Finset.sum_apply]
    rfl
  rw [E] at R
  have R2 := (Submodule.add_mem_iff_left _ (Submodule.sum_mem _ fun μ b => Submodule.smul_mem _ _
    (alt_mem (strictAnti_rhoShift (hS μ (Finset.mem_of_mem_erase b))) s0 (Finset.mem_erase.1 b).1))).1 R
  have R3 := (Submodule.smul_mem_iff _ n).1 R2
  exact mon_not _ ((Submodule.sub_mem_iff_right _ R3).1 (alternant_sub_monomial_mem_otherCharactersSpan s0))
end WeilDeligneDictionary.SchurSupport
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.SchurSupport
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG Wf Xs emb)
open WeilDeligneDictionary.GenericNewVector
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GG (m + 1) v) V} {Λ : V →ₗ[ℂ] ℂ} {y : V} {L : ℕ}
def BoundedAntitoneWeights (L : ℕ) (N : ℤ) : Finset (Fin m → ℤ) := by
  classical exact (Finset.Icc (fun _ => -(L : ℤ)) (fun _ => N + m * L)).filter fun μ => Antitone μ ∧ ∑ i, μ i = N
theorem sum_le {μ : Fin m → ℤ} (h : ∀ i, -(L : ℤ) ≤ μ i) (j : Fin m) : μ j ≤ ∑ i, μ i + m * L := by
  classical
  have e : ∑ i, (μ i + L) = ∑ i, μ i + m * L := by simp [Finset.sum_add_distrib]
  have : μ j + (L : ℤ) ≤ ∑ i, (μ i + (L : ℤ)) := Finset.single_le_sum (f := fun i => μ i + (L : ℤ)) (s := Finset.univ)
    (fun i _ => by have := h i; show 0 ≤ μ i + (L : ℤ); omega) (Finset.mem_univ j)
  omega
theorem mem_boundedAntitoneWeights {μ : Fin m → ℤ} {N} : μ ∈ BoundedAntitoneWeights (m := m) L N ↔ (∀ i, -(L : ℤ) ≤ μ i) ∧ (∀ i, μ i ≤ N + m * L) ∧ Antitone μ ∧ ∑ i, μ i = N := by
  classical
  simp only [BoundedAntitoneWeights, Finset.mem_filter, Finset.mem_Icc, Pi.le_def, and_assoc]
theorem zetaSeriesCoeff_eq_sum (hL : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) (N t) :
    zetaSeriesCoeff π Λ y N t = ∑ μ ∈ BoundedAntitoneWeights (m := m) L N, Xs v (-(1 / 2)) ^ N * torusWhittakerCoeff π Λ y μ * schur μ t := by
  classical
  rw [zetaSeriesCoeff, finsum_mem_eq_sum_of_inter_support_eq (t := BoundedAntitoneWeights (m := m) L N), Finset.mul_sum]
  · exact Finset.sum_congr rfl fun μ _ => by ring
  ext μ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, Function.mem_support, mem_boundedAntitoneWeights]
  refine and_congr_left fun z => ?_
  have c : torusWhittakerCoeff π Λ y μ ≠ 0 := left_ne_zero_of_mul z
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨hL μ c, sum_le (hL μ c), a, rfl⟩
  · rintro ⟨_, _, a, b⟩
    exact ⟨a, b⟩
theorem zetaSeriesCoeff_eq_zero_of_lt_neg (hL : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) {N : ℤ} (h : N < -(m * L)) (t) : zetaSeriesCoeff π Λ y N t = 0 := by
  rw [zetaSeriesCoeff_eq_sum hL]
  refine Finset.sum_eq_zero fun μ b => ?_
  obtain ⟨a, _, _, e⟩ := mem_boundedAntitoneWeights.1 b
  have : ∑ i : Fin m, (-(L : ℤ)) ≤ ∑ i, μ i := Finset.sum_le_sum fun i _ => a i
  simp at this
  omega
theorem zetaSeriesCoeff_eq_prod_pow_mul_eval (hL : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) {P : ℂ[X]} (hP : P.eval 0 = 1) {C : ℂ} {l A : ℤ}
    (h : ∀ N t, Uni t → normalizedZetaCoeff π Λ P y N t = if N = A then C * (∏ i, t i) ^ l else 0) (N : ℤ) :
    ∃ p : MvPolynomial (Fin m) ℂ, (C = 0 → p = 0) ∧ ∀ t, Uni t → zetaSeriesCoeff π Λ y N t = (∏ i, t i) ^ l * MvPolynomial.eval t p := by
  classical
  obtain ⟨c, hc⟩ := coef_poly (m := m) P
  suffices H : ∀ n : ℕ, ∀ N : ℤ, N < -(m * L) + n → ∃ p : MvPolynomial (Fin m) ℂ, (C = 0 → p = 0) ∧
      ∀ t, Uni t → zetaSeriesCoeff π Λ y N t = (∏ i, t i) ^ l * MvPolynomial.eval t p from
    H (N + m * L + 1).toNat N (by omega)
  intro n
  induction n with
  | zero => exact fun N b => ⟨0, fun _ => rfl, fun t _ => by rw [zetaSeriesCoeff_eq_zero_of_lt_neg hL (by simpa using b)]; simp⟩
  | succ n ih =>
    intro N b
    by_cases b' : N < -(m * L) + n
    · exact ih N b'
    have : ∀ i : ℕ, ∃ q : MvPolynomial (Fin m) ℂ, 1 ≤ i → (C = 0 → q = 0) ∧ ∀ t, Uni t → zetaSeriesCoeff π Λ y (N - i) t = (∏ i, t i) ^ l * MvPolynomial.eval t q := by
      intro i
      by_cases z : 1 ≤ i
      · obtain ⟨q, a, e⟩ := ih (N - i) (by push_cast at b; omega)
        exact ⟨q, fun _ => ⟨a, e⟩⟩
      · exact ⟨0, fun w => absurd w z⟩
    choose q hq using this
    let M := m * P.natDegree + 1
    refine ⟨(if N = A then MvPolynomial.C C else 0) - ∑ i ∈ (Finset.range M).erase 0, c i * q i, fun z => ?_, fun t u => ?_⟩
    · rw [Finset.sum_eq_zero fun i b => by rw [(hq i (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase b))).1 z, mul_zero]]
      simp [z]
    have e := h N t u
    rw [normalizedZetaCoeff, ← Finset.add_sum_erase _ _ (show 0 ∈ Finset.range (m * P.natDegree + 1) by simp), coef_zero P hP, one_mul] at e
    have e2 : ∑ i ∈ (Finset.range (m * P.natDegree + 1)).erase 0, (scaledProduct P t).coeff i * zetaSeriesCoeff π Λ y (N - i) t =
        (∏ i, t i) ^ l * ∑ i ∈ (Finset.range M).erase 0, MvPolynomial.eval t (c i) * MvPolynomial.eval t (q i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i b => ?_
      rw [(hq i (Nat.pos_of_ne_zero (Finset.ne_of_mem_erase b))).2 t u, hc]
      ring
    have e3 : zetaSeriesCoeff π Λ y N t = (if N = A then C * (∏ i, t i) ^ l else 0) - (∏ i, t i) ^ l * ∑ i ∈ (Finset.range M).erase 0, MvPolynomial.eval t (c i) * MvPolynomial.eval t (q i) := by
      rw [← e, ← e2]; simp
    rw [e3]
    simp only [map_sub, map_sum, map_mul]
    split_ifs
    · simp; ring
    · simp
end
end WeilDeligneDictionary.SchurSupport
namespace WeilDeligneDictionary.GenericNewVector
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG Wf Xs emb)
open WeilDeligneDictionary.SchurSupport
theorem supp : Ser → Supp := by
  intro hS x k V _ _ π ψ Λ y P C l W U K hP h
  obtain ⟨s1, ⟨L, hL⟩, -, -, -⟩ := hS x (k + 1) V π ψ Λ y W U K
  have B := fun N => zetaSeriesCoeff_eq_prod_pow_mul_eval (v := x.v) (π := π) (Λ := Λ) (y := y) hL hP h N
  have X0 : ∀ N : ℤ, Xs x.v (-(1 / 2)) ^ N ≠ 0 := fun N => zpow_ne_zero _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.residueCardNegPow_ne_zero _)
  have A : ∀ N (y' : Fin (k + 1) → Circle) (p : MvPolynomial (Fin (k + 1)) ℂ), (∀ t, Uni t → zetaSeriesCoeff π Λ y N t = (∏ i, t i) ^ l * MvPolynomial.eval t p) →
      ∑ μ ∈ BoundedAntitoneWeights (m := k + 1) L N, Xs x.v (-(1 / 2)) ^ N * torusWhittakerCoeff π Λ y μ * schur μ (fun i => (y' i : ℂ)) =
      (∏ i, (y' i : ℂ)) ^ l * MvPolynomial.eval (fun i => (y' i : ℂ)) p := fun N y' p e => by
    rw [← zetaSeriesCoeff_eq_sum hL, e _ fun i => Circle.norm_coe _]
  have anti : ∀ N, ∀ μ ∈ BoundedAntitoneWeights (m := k + 1) L N, Antitone μ := fun N μ b => (mem_boundedAntitoneWeights.1 b).2.2.1
  have memS : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → Antitone μ → μ ∈ BoundedAntitoneWeights (m := k + 1) L (∑ i, μ i) := fun μ c a =>
    mem_boundedAntitoneWeights.2 ⟨hL μ c, sum_le (hL μ c), a, rfl⟩
  refine ⟨fun μ c => ?_, fun z => ?_⟩
  · by_contra lt
    obtain ⟨p, -, e⟩ := B (∑ i, μ i)
    have := key (fun μ' => Xs x.v (-(1 / 2)) ^ (∑ i, μ i) * torusWhittakerCoeff π Λ y μ') (anti _) p l (fun y' => A _ y' p e) (memS μ c (s1 μ c))
      (Fin.last k) (by simp) (by omega)
    exact (mul_ne_zero (X0 _) c) this
  · have Z : ∀ μ, torusWhittakerCoeff π Λ y μ = 0 := fun μ => by
      by_contra c
      obtain ⟨p, p0, e⟩ := B (∑ i, μ i)
      have := BaseChangeAndInduction.S1.schur_ind (fun μ' => Xs x.v (-(1 / 2)) ^ (∑ i, μ i) * torusWhittakerCoeff π Λ y μ') (anti _) (fun y' => by
        rw [← mul_zero ((∏ i, (y' i : ℂ)) ^ l)]
        simpa [p0 z] using A _ y' p e) μ (memS μ c (s1 μ c))
      exact (mul_ne_zero (X0 _) c) this
    refine BaseChangeAndInduction.S1.fix_of W (y' := 0) fun μ κ a => ?_
    have d : ((SymplecticTransfer.δnh x.v μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (LocalHarmonicAnalysis.Sph.δnh_pos μ).ne'
    have w : Wf π Λ y (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (k + 1).le_succ (SymplecticTransfer.tμ _ x.v μ)) = 0 := by
      have := Z μ
      rw [torusWhittakerCoeff] at this
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero d)
    have : Wf π Λ y (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (k + 1).le_succ (SymplecticTransfer.tμ _ x.v μ * κ)) = Wf π Λ y (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (k + 1).le_succ (SymplecticTransfer.tμ _ x.v μ)) := by
      rw [Wf, map_mul, map_mul, Module.End.mul_apply, K κ a]; rfl
    rw [this, w]
    simp [Wf]
end WeilDeligneDictionary.GenericNewVector
end
end
