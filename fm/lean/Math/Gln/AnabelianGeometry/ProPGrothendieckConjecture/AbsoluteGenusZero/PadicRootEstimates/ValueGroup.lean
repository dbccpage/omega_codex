import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.ValueGroupTrace

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical IntermediateField
open Polynomial
variable {p : ℕ} [Fact p.Prime]

private def Good (f : ℕ) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) : Prop :=
  ∀ x ∈ E, x ≠ 0 → ∃ (m : ℕ) (n : ℤ), ‖x‖ ^ (p ^ m * f) = (p : ℝ) ^ n

private theorem good_base (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    Good (Module.finrank ℚ_[p] L) L := by
  intro x hx h0
  have h := padic_norm_algebraNorm_eq_pow_finrank (F := ℚ_[p]) L.val ⟨x, hx⟩
  have h1 : Algebra.norm ℚ_[p] (⟨x, hx⟩ : L) ≠ 0 := by
    rw [Algebra.norm_ne_zero_iff]
    exact fun h => h0 (congrArg Subtype.val h)
  rw [norm_algebraMap', Padic.norm_eq_zpow_neg_valuation h1] at h
  exact ⟨0, _, by rw [pow_zero, one_mul]; exact h.symm⟩

private theorem le_adj (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : PadicAlgCl p) :
    E ≤ (E⟮r⟯).restrictScalars ℚ_[p] := fun x hx => (E⟮r⟯).algebraMap_mem ⟨x, hx⟩

private theorem int_adj (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : PadicAlgCl p) : IsIntegral E r :=
  (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) r).tower_top

private theorem good_tame {f : ℕ} {E : IntermediateField ℚ_[p] (PadicAlgCl p)} (hE : Good f E) {r : PadicAlgCl p}
    {n : ℕ} (hn : ¬ p ∣ n) (hr : r ^ n = 1) : ∃ E', E ≤ E' ∧ r ∈ E' ∧ Good f E' := by
  refine ⟨_, le_adj E r, IntermediateField.mem_adjoin_simple_self E r, fun x hx h0 => ?_⟩
  have := IntermediateField.adjoin.finiteDimensional (int_adj E r)
  obtain ⟨y, hy⟩ := exists_norm_algebraMap_eq_of_rootOfUnity (F := E) (E⟮r⟯).val ⟨r, IntermediateField.mem_adjoin_simple_self E r⟩ n hn
    (Subtype.ext hr) (fun σ h => IntermediateField.adjoin_algHom_ext E (by rintro x rfl; exact h)) ⟨x, hx⟩
  have hy' : ‖(y : PadicAlgCl p)‖ = ‖x‖ := hy
  rw [← hy']
  exact hE y y.2 (fun h => h0 (by rw [h, norm_zero] at hy'; exact norm_eq_zero.mp hy'.symm))

private theorem good_wild {f : ℕ} {E : IntermediateField ℚ_[p] (PadicAlgCl p)} (hE : Good f E) {ζ r : PadicAlgCl p}
    (hζ : ζ ∈ E) (hz : IsPrimitiveRoot ζ p) (hr : r ^ p ∈ E) : ∃ E', E ≤ E' ∧ r ∈ E' ∧ Good f E' := by
  have hp : p.Prime := Fact.out
  by_cases hs : ∃ s : E, s ^ p = ⟨r ^ p, hr⟩
  · obtain ⟨s, hs⟩ := hs
    have hs' : (s : PadicAlgCl p) ^ p = r ^ p := congrArg Subtype.val hs
    refine ⟨E, le_rfl, ?_, hE⟩
    by_cases h0 : (s : PadicAlgCl p) = 0
    · rw [h0, zero_pow hp.ne_zero] at hs'
      rw [pow_eq_zero_iff hp.ne_zero |>.mp hs'.symm]; exact E.zero_mem
    · obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := r / s) (by
        rw [div_pow, ← hs', div_self (pow_ne_zero _ h0)])
      have : r = ζ ^ i * s := by rw [hi, div_mul_cancel₀ _ h0]
      rw [this]; exact E.mul_mem (pow_mem hζ i) s.2
  · have hirr := X_pow_sub_C_irreducible_of_prime hp (a := (⟨r ^ p, hr⟩ : E)) (fun b hb => hs ⟨b, hb⟩)
    have hmin : X ^ p - C (⟨r ^ p, hr⟩ : E) = minpoly E r :=
      minpoly.eq_of_irreducible_of_monic hirr (by simp) (monic_X_pow_sub_C _ hp.ne_zero)
    have hdeg : Module.finrank E E⟮r⟯ = p := by
      rw [IntermediateField.adjoin.finrank (int_adj E r), ← hmin, natDegree_X_pow_sub_C]
    refine ⟨_, le_adj E r, IntermediateField.mem_adjoin_simple_self E r, fun x hx h0 => ?_⟩
    have := IntermediateField.adjoin.finiteDimensional (int_adj E r)
    have h := padic_norm_algebraNorm_eq_pow_finrank (F := E) (E⟮r⟯).val ⟨x, hx⟩
    rw [hdeg] at h
    generalize Algebra.norm E (⟨x, hx⟩ : E⟮r⟯) = y at h
    have hy : ‖(y : PadicAlgCl p)‖ = ‖x‖ ^ p := h
    obtain ⟨m, n, hmn⟩ := hE y y.2 (fun h => h0 (by
      rw [h, norm_zero] at hy; exact norm_eq_zero.mp (pow_eq_zero_iff hp.ne_zero |>.mp hy.symm)))
    exact ⟨m + 1, n, by rw [← hmn, hy, ← pow_mul]; congr 1; ring⟩

private theorem good_wilds {f : ℕ} {ζ : PadicAlgCl p} (hz : IsPrimitiveRoot ζ p) (r : PadicAlgCl p) (m : ℕ) :
    ∀ E : IntermediateField ℚ_[p] (PadicAlgCl p), Good f E → ζ ∈ E → r ^ p ^ m ∈ E →
      ∃ E', E ≤ E' ∧ r ∈ E' ∧ Good f E' := by
  induction m with
  | zero => intro E hE _ hr; exact ⟨E, le_rfl, by simpa using hr, hE⟩
  | succ m ih =>
    intro E hE hζ hr
    rw [pow_succ, pow_mul] at hr
    obtain ⟨E₁, h1, h2, h3⟩ := good_wild hE hζ hz hr
    obtain ⟨E₂, h4, h5, h6⟩ := ih E₁ h3 (h1 hζ) h2
    exact ⟨E₂, h1.trans h4, h5, h6⟩

private theorem good_fin {f : ℕ} {ζ : PadicAlgCl p} (hz : IsPrimitiveRoot ζ p) {r : PadicAlgCl p}
    (hr : IsOfFinOrder r) (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (hE : Good f E) (hζ : ζ ∈ E) :
    ∃ E', E ≤ E' ∧ r ∈ E' ∧ Good f E' := by
  obtain ⟨N, hN, hrN⟩ := isOfFinOrder_iff_pow_eq_one.mp hr
  obtain ⟨m, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' p (Fact.out : p.Prime).ne_one
  rw [pow_mul] at hrN
  obtain ⟨E₁, h1, h2, h3⟩ := good_tame hE hn hrN
  obtain ⟨E₂, h4, h5, h6⟩ := good_wilds hz r m E₁ h3 (h1 hζ) h2
  exact ⟨E₂, h1.trans h4, h5, h6⟩

theorem radicalFieldValueGroup_holds : ProPGrothendieck.AbsoluteGenusZero.RadicalFieldValueGroup := by
  intro p _ L _ A ⟨ζ, hζ, hz⟩ hA x hx h0
  obtain ⟨T, hT, hxT⟩ := IntermediateField.exists_finset_of_mem_adjoin hx
  have main : ∀ T : Finset (PadicAlgCl p), (T : Set (PadicAlgCl p)) ⊆ A ∪ {y | IsOfFinOrder y} →
      ∃ E, L ≤ E ∧ (∀ t ∈ T, t ∈ E) ∧ Good (Module.finrank ℚ_[p] L) E := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨L, le_rfl, by simp, good_base L⟩
    | insert a T _ ih =>
      intro h
      rw [Finset.coe_insert, Set.insert_subset_iff] at h
      obtain ⟨E, h1, h2, h3⟩ := ih h.2
      have : ∃ E', E ≤ E' ∧ a ∈ E' ∧ Good (Module.finrank ℚ_[p] L) E' := by
        rcases h.1 with ha | ha
        · obtain ⟨m, hm⟩ := hA a ha
          exact good_wilds hz a m E h3 (h1 hζ) (h1 hm)
        · exact good_fin hz ha E h3 (h1 hζ)
      obtain ⟨E', h4, h5, h6⟩ := this
      refine ⟨E', h1.trans h4, fun t ht => ?_, h6⟩
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact h5
      · exact h4 (h2 t ht)
  obtain ⟨E, h1, h2, h3⟩ := main T hT
  have hle : IntermediateField.adjoin L (T : Set (PadicAlgCl p)) ≤ IntermediateField.extendScalars h1 :=
    IntermediateField.adjoin_le_iff.mpr fun t ht => h2 t ht
  exact h3 x (hle hxT) h0
end ProPGrothendieck.AbsoluteGenusZero
