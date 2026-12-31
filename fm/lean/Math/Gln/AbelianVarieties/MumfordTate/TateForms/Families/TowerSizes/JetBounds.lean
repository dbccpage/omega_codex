import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.ValueBounds

noncomputable section
namespace MumfordTateTateForms.LG

section LGBJet
variable {F : Type} [Field F] {g : ℕ}

def multiIndexFactorial (α : Fin g →₀ ℕ) : F := ∏ k, ((α k).factorial : F)

theorem multiIndexFactorial_ne_zero [CharZero F] (α : Fin g →₀ ℕ) : (multiIndexFactorial α : F) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ => by exact_mod_cast Nat.factorial_ne_zero _

theorem multiIndexFactorial_zero : (multiIndexFactorial (0 : Fin g →₀ ℕ) : F) = 1 := by simp [multiIndexFactorial]

theorem multiIndexFactorial_add_single (α : Fin g →₀ ℕ) (k : Fin g) :
    (multiIndexFactorial (α + Finsupp.single k 1) : F) = multiIndexFactorial α * ((α k : F) + 1) := by
  unfold multiIndexFactorial
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ k) (fun k => ((α k).factorial : F))]
  have : ∏ x ∈ Finset.univ \ {k}, (((α + Finsupp.single k 1 : Fin g →₀ ℕ) x).factorial : F) =
      ∏ x ∈ Finset.univ \ {k}, ((α x).factorial : F) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    have hx' : x ≠ k := by simpa using hx
    simp [Finsupp.single_apply, Ne.symm hx']
  rw [this]
  simp [Nat.factorial_succ]
  ring

def expGeneratingSeries (f : (Fin g →₀ ℕ) → F) : MvPowerSeries (Fin g) F := fun α => f α * (multiIndexFactorial α)⁻¹

theorem coeff_expGeneratingSeries (f : (Fin g →₀ ℕ) → F) (α : Fin g →₀ ℕ) :
    MvPowerSeries.coeff α (expGeneratingSeries f) = f α * (multiIndexFactorial α)⁻¹ := rfl

theorem constantCoeff_expGeneratingSeries (f : (Fin g →₀ ℕ) → F) : MvPowerSeries.constantCoeff (expGeneratingSeries f) = f 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expGeneratingSeries, multiIndexFactorial_zero, inv_one, mul_one]

theorem expGeneratingSeries_shift [CharZero F] (k : Fin g) (f : (Fin g →₀ ℕ) → F) :
    expGeneratingSeries (sh k f) = MvPowerSeries.pderiv k (expGeneratingSeries f) := by
  ext α
  rw [MvPowerSeries.coeff_pderiv, coeff_expGeneratingSeries, coeff_expGeneratingSeries, multiIndexFactorial_add_single]
  have h1 := multiIndexFactorial_ne_zero (F := F) α
  have h2 : ((α k : F) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  unfold sh
  field_simp

theorem expGeneratingSeries_hurwitzMul [CharZero F] (f h : (Fin g →₀ ℕ) → F) : expGeneratingSeries (hm f h) = expGeneratingSeries f * expGeneratingSeries h := by
  ext α
  rw [MvPowerSeries.coeff_mul, coeff_expGeneratingSeries, hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [coeff_expGeneratingSeries, coeff_expGeneratingSeries]
  have hx' : x.1 + x.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have key : ((∏ k, (α k).choose (x.1 k) : ℕ) : F) * multiIndexFactorial x.1 * multiIndexFactorial x.2 = multiIndexFactorial α := by
    subst hx'
    unfold multiIndexFactorial
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (x.1 k) (x.2 k))
    rw [Nat.add_sub_cancel_left] at this
    try simp only [Finsupp.add_apply]
    exact_mod_cast this
  have h1 := multiIndexFactorial_ne_zero (F := F) x.1
  have h2 := multiIndexFactorial_ne_zero (F := F) x.2
  have h3 : ((∏ k, (α k).choose (x.1 k) : ℕ) : F) ≠ 0 := by
    have : ∀ k, 0 < (α k).choose (x.1 k) := fun k => Nat.choose_pos (by rw [← hx']; simp)
    exact_mod_cast (Finset.prod_pos fun k _ => this k).ne'
  rw [← key]
  field_simp

theorem expGeneratingSeries_sub_eq_sum {J : Type} [Fintype J] {A B : (Fin g →₀ ℕ) → F} (c : J → F) (D : J → (Fin g →₀ ℕ) → F)
    (h : ∀ α, A α - B α = ∑ p, c p * D p α) :
    expGeneratingSeries A - expGeneratingSeries B = ∑ p, MvPowerSeries.C (c p) * expGeneratingSeries (D p) := by
  ext α
  simp only [map_sub, map_sum, MvPowerSeries.coeff_C_mul, coeff_expGeneratingSeries]
  rw [← sub_mul, h, Finset.sum_mul]
  simp only [mul_assoc]

theorem foldr_shift_apply (f : (Fin g →₀ ℕ) → F) (L : List (Fin g)) (β : Fin g →₀ ℕ) :
    L.foldr sh f β = f (β + (L.map fun k => Finsupp.single k 1).sum) := by
  induction L generalizing β with
  | nil => simp
  | cons k L ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    show (L.foldr sh f) (β + Finsupp.single k 1) = _
    rw [ih, add_assoc]

theorem foldr_pderiv_expGeneratingSeries [CharZero F] (f : (Fin g →₀ ℕ) → F) (L : List (Fin g)) :
    L.foldr (fun k x => MvPowerSeries.pderiv k x) (expGeneratingSeries f) = expGeneratingSeries (L.foldr sh f) := by
  induction L with
  | nil => rfl
  | cons k L ih => simp only [List.foldr_cons, ih, expGeneratingSeries_shift]

theorem exists_list_sum_single_eq_length_degree (α : Fin g →₀ ℕ) :
    ∃ L : List (Fin g), (L.map fun k => Finsupp.single k 1).sum = α ∧ L.length = α.degree := by
  induction α using Finsupp.induction with
  | zero => exact ⟨[], by simp, by simp⟩
  | single_add a b f _ _ ih =>
    obtain ⟨L, h1, h2⟩ := ih
    refine ⟨List.replicate b a ++ L, ?_, ?_⟩
    · simp [List.sum_replicate, h1]
    · simp [h2, map_add]
end LGBJet

abbrev JetSystemVariable (ι : Type) (g : ℕ) : Type :=
  (Fin g × ι × (ι × ι)) ⊕ (Fin g × Fin g × (ι × ι)) ⊕ ι ⊕ Fin g ⊕ Unit

open MvPolynomial in
def jetPolynomialSystem (ι : Type) [Fintype ι] (g : ℕ) : Fin g → JetSystemVariable ι g → MvPolynomial (JetSystemVariable ι g) ℤ
  | _, .inl _ => 0
  | _, .inr (.inl _) => 0
  | k, .inr (.inr (.inl p)) => X (.inr (.inr (.inr (.inr ())))) * (X (.inr (.inr (.inr (.inl k)))) * X (.inr (.inr (.inl p))) -
      ∑ q : ι × ι, X (.inl (k, p, q)) * X (.inr (.inr (.inl q.1))) * X (.inr (.inr (.inl q.2))))
  | k', .inr (.inr (.inr (.inl k))) => X (.inr (.inr (.inr (.inr ())))) *
      (X (.inr (.inr (.inr (.inl k')))) * X (.inr (.inr (.inr (.inl k)))) +
      ∑ q : ι × ι, X (.inr (.inl (k', k, q))) * X (.inr (.inr (.inl q.1))) * X (.inr (.inr (.inl q.2))))
  | k, .inr (.inr (.inr (.inr _))) => -X (.inr (.inr (.inr (.inr ())))) ^ 2 * X (.inr (.inr (.inr (.inl k))))

def jetVariableValues {ι : Type} {g n : ℕ} {F : Type} [Field F] (cf : TowerCoefficients ι g F) (Z : Tab n ι g F) (m : Fin n → ℤ) (o : ι) :
    JetSystemVariable ι g → MvPowerSeries (Fin g) F
  | .inl (k, p, q) => MvPowerSeries.C (cf.wr k o p q)
  | .inr (.inl (k, k', q)) => MvPowerSeries.C (cf.hs k k' o q)
  | .inr (.inr (.inl p)) => expGeneratingSeries (Z m p)
  | .inr (.inr (.inr (.inl k))) => MvPowerSeries.pderiv k (expGeneratingSeries (Z m o))
  | .inr (.inr (.inr (.inr _))) => (expGeneratingSeries (Z m o))⁻¹

theorem jetVariableValues_jetPolynomialSystem_relation {ι : Type} [Fintype ι] {g n N : ℕ} {F : Type} [Field F] [CharZero F] {cf : TowerCoefficients ι g F}
    {Z : Tab n ι g F} (hR : Rel cf N Z) (m : Fin n → ℤ) {o : ι} (ho : Z m o 0 ≠ 0) (k : Fin g) (a : JetSystemVariable ι g) :
    MvPowerSeries.pderiv k (jetVariableValues cf Z m o a) = @MvPolynomial.aeval ℤ (MvPowerSeries (Fin g) F) _ _ CommRing.toCommSemiring
      (@Ring.toIntAlgebra _ CommRing.toRing) (jetVariableValues cf Z m o) (jetPolynomialSystem ι g k a) := by
  have hinv : (expGeneratingSeries (Z m o))⁻¹ * expGeneratingSeries (Z m o) = 1 :=
    MvPowerSeries.inv_mul_cancel _ (by rwa [constantCoeff_expGeneratingSeries])
  rcases a with ⟨k', p, q⟩ | ⟨k1, k2, q⟩ | p | k' | u
  · simp [jetVariableValues, jetPolynomialSystem]
  · simp [jetVariableValues, jetPolynomialSystem]
  · have h := expGeneratingSeries_sub_eq_sum (cf.wr k o p) (fun q => hm (Z m q.1) (Z m q.2)) (hR.wr m k o p)
    simp only [expGeneratingSeries_hurwitzMul, expGeneratingSeries_shift] at h
    simp only [jetVariableValues, jetPolynomialSystem, map_mul, map_sub, map_sum, MvPolynomial.aeval_X]
    simp only [mul_assoc] at h ⊢
    linear_combination (-(expGeneratingSeries (Z m o))⁻¹) * h - MvPowerSeries.pderiv k (expGeneratingSeries (Z m p)) * hinv
  · have h := expGeneratingSeries_sub_eq_sum (cf.hs k k' o) (fun q => hm (Z m q.1) (Z m q.2)) (hR.hs m k k' o)
    simp only [expGeneratingSeries_hurwitzMul, expGeneratingSeries_shift] at h
    simp only [jetVariableValues, jetPolynomialSystem, map_mul, map_add, map_sum, MvPolynomial.aeval_X]
    simp only [mul_assoc] at h ⊢
    linear_combination (expGeneratingSeries (Z m o))⁻¹ * h -
      MvPowerSeries.pderiv k (MvPowerSeries.pderiv k' (expGeneratingSeries (Z m o))) * hinv
  · simp [jetVariableValues, jetPolynomialSystem]

theorem map_aeval_int_mvPolynomial {V S T : Type} [CommRing S] [CommRing T] {hS : Algebra ℤ S} (f : S →+* T) (w : V → S)
    (Q : MvPolynomial V ℤ) : f (@MvPolynomial.aeval ℤ S V _ _ hS w Q) = MvPolynomial.aeval (fun a => f (w a)) Q := by
  letI := hS
  induction Q using MvPolynomial.induction_on <;> simp_all

theorem jet_exponent_le_mul_log (C t d : ℕ) (ht : 1 ≤ t) :
    t * (1 + C * d) + C * d * Nat.log 2 (d + 2) ≤ (2 * C + 1) * t * (d + 1) * Nat.log 2 (d + 2) := by
  have hl : 1 ≤ Nat.log 2 (d + 2) := Nat.log_pos (by norm_num) (by omega)
  generalize Nat.log 2 (d + 2) = l at hl ⊢
  have h1 : t ≤ t * l := Nat.le_mul_of_pos_right t hl
  have h2 : C * t * d ≤ C * t * d * l := Nat.le_mul_of_pos_right _ hl
  have h3 : C * d * l ≤ C * t * d * l := by
    have := Nat.mul_le_mul_right (d * l) (Nat.mul_le_mul_left C ht)
    calc C * d * l = C * 1 * (d * l) := by ring
      _ ≤ C * t * (d * l) := this
      _ = C * t * d * l := by ring
  nlinarith [h1, h2, h3]

theorem bounded_constantCoeff_jetVariableValues {ι : Type} {g n : ℕ} {F : Type} [Field F] [CharZero F] (γ : ScaledAbsoluteValue F) (t : ℕ) (cf : TowerCoefficients ι g F)
    (Z : Tab n ι g F) (hcf : cf.All (γ.Bd t)) (hV : γ.Val t Z) (hD : ∀ m i k, γ.Bd t (Z m i (Finsupp.single k 1)))
    (m : Fin n → ℤ) (o : ι) (hoinv : γ.Bd t (Z m o 0)⁻¹) (a : JetSystemVariable ι g) :
    γ.Bd t (MvPowerSeries.constantCoeff (jetVariableValues cf Z m o a)) := by
  rcases a with ⟨k, p, q⟩ | ⟨k, k', q⟩ | p | k | u
  · simpa [jetVariableValues] using hcf.2.2.2.2.1 k o p q
  · simpa [jetVariableValues] using hcf.2.2.2.2.2 k k' o q
  · simp only [jetVariableValues, constantCoeff_expGeneratingSeries]
    exact (hV m).1 p
  · simp only [jetVariableValues]
    rw [← expGeneratingSeries_shift, constantCoeff_expGeneratingSeries]
    simpa [sh] using hD m o k
  · simp only [jetVariableValues]
    rw [MvPowerSeries.constantCoeff_inv, constantCoeff_expGeneratingSeries]
    exact hoinv

theorem mvPowerSeries_pderiv_add_and_mul {F : Type} [Field F] {g : ℕ} (k : Fin g) (f f' : MvPowerSeries (Fin g) F) :
    MvPowerSeries.pderiv k (f + f') = MvPowerSeries.pderiv k f + MvPowerSeries.pderiv k f' ∧
      MvPowerSeries.pderiv k (f * f') = MvPowerSeries.pderiv k f * f' + f * MvPowerSeries.pderiv k f' := by
  refine ⟨map_add _ _ _, ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem jet_eq_aeval_constantCoeff_jetVariableValues {ι : Type} {g n : ℕ} {F : Type} [Field F] [CharZero F] (cf : TowerCoefficients ι g F) (Z : Tab n ι g F)
    (m : Fin n → ℤ) (o i : ι) (α : Fin g →₀ ℕ) (L : List (Fin g)) (hLs : (L.map fun k => Finsupp.single k 1).sum = α)
    (Q : MvPolynomial (JetSystemVariable ι g) ℤ)
    (key : L.foldr (fun k x => MvPowerSeries.pderiv k x) (jetVariableValues cf Z m o (.inr (.inr (.inl i)))) =
      @MvPolynomial.aeval ℤ (MvPowerSeries (Fin g) F) _ _ CommRing.toCommSemiring (@Ring.toIntAlgebra _ CommRing.toRing)
        (jetVariableValues cf Z m o) Q) :
    Z m i α = MvPolynomial.aeval (fun a => MvPowerSeries.constantCoeff (jetVariableValues cf Z m o a)) Q := by
  have h2 := congrArg MvPowerSeries.constantCoeff key
  rw [map_aeval_int_mvPolynomial] at h2
  rw [← h2]
  change _ = MvPowerSeries.constantCoeff (L.foldr (fun k x => MvPowerSeries.pderiv k x) (expGeneratingSeries (Z m i)))
  rw [foldr_pderiv_expGeneratingSeries, constantCoeff_expGeneratingSeries, foldr_shift_apply, zero_add, hLs]

theorem exists_valuation_jet_bound (ι : Type) [Fintype ι] (g : ℕ) : ∃ C : ℕ, ∀ (F : Type) [Field F] [CharZero F] (γ : ScaledAbsoluteValue F) (n N t : ℕ) (cf : TowerCoefficients ι g F)
    (Z : Tab n ι g F), 1 ≤ t → cf.All (γ.Bd t) → Rel cf N Z → γ.Val t Z → (∀ m i k, γ.Bd t (Z m i (Finsupp.single k 1))) →
    ∀ m i α, γ.Bd (C * t * (α.degree + 1) * Nat.log 2 (α.degree + 2)) (Z m i α) := by
  obtain ⟨C, hC⟩ := poly_rec (jetPolynomialSystem ι g)
  refine ⟨2 * C + 1, ?_⟩
  intro F _ _ γ n N t cf Z ht hcf hR hV hD m i α
  obtain ⟨o, ho, hoinv⟩ := (hV m).2
  obtain ⟨L, hLs, hLl⟩ := exists_list_sum_single_eq_length_degree α
  obtain ⟨Q, hQd, hQl, hQ⟩ := hC L (.inr (.inr (.inl i)))
  have key : L.foldr (fun k x => MvPowerSeries.pderiv k x) (jetVariableValues cf Z m o (.inr (.inr (.inl i)))) =
      @MvPolynomial.aeval ℤ (MvPowerSeries (Fin g) F) _ _ CommRing.toCommSemiring (@Ring.toIntAlgebra _ CommRing.toRing) (jetVariableValues cf Z m o) Q := by
    refine hQ (MvPowerSeries (Fin g) F) ⊤ (fun k x => MvPowerSeries.pderiv k x) (jetVariableValues cf Z m o) ?_ ?_ ?_
    · exact fun _ => Subring.mem_top _
    · intro k f _ f' _
      exact mvPowerSeries_pderiv_add_and_mul k f f'
    · intro k a
      exact jetVariableValues_jetPolynomialSystem_relation hR m ho k a
  have hb := (ScaledAbsoluteValue.isSz γ).aeval _ (bounded_constantCoeff_jetVariableValues γ t cf Z hcf hV hD m o hoinv) Q hQd hQl
  rw [← jet_eq_aeval_constantCoeff_jetVariableValues cf Z m o i α L hLs Q key, hLl] at hb
  exact (ScaledAbsoluteValue.isSz γ).mono hb (jet_exponent_le_mul_log C t α.degree ht)

end MumfordTateTateForms.LG
