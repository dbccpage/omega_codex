import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.PowerSumIndependence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical ComplexConjugate NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerMeanCauchySchwarz
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.PrimePowerMeans GeneralLinearForms.EisensteinSums

lemma cs {ι : Type} (s : Finset ι) (a t : ι → ℂ) (w : ι → ℝ) (h0 : ∀ x ∈ s, 0 ≤ w x) (h1 : ∀ x ∈ s, w x ≤ 1) :
    ‖∑ x ∈ s, a x * ((w x : ℂ) * t x)‖ ^ 2 ≤ (∑ x ∈ s, ‖a x‖ ^ 2) * ∑ x ∈ s, ‖t x‖ ^ 2 := by
  have A : ‖∑ x ∈ s, a x * ((w x : ℂ) * t x)‖ ≤ ∑ x ∈ s, ‖a x‖ * ‖t x‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 x hx)]
    have := mul_le_of_le_one_left (norm_nonneg (t x)) (h1 x hx)
    exact mul_le_mul_of_nonneg_left this (norm_nonneg _)
  calc _ ≤ (∑ x ∈ s, ‖a x‖ * ‖t x‖) ^ 2 := by gcongr
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma fn_eq {k : Type} [Field k] [NumberField k] (hq : ∀ v : Pl k, 0 ≤ q v) (x : ℝ × Sys k) (p : PlaceExponentPair k) :
    ProductsFromTransfers.fn x p = ((Qp p ^ x.1 : ℝ) : ℂ) * ps 1 x.2 p := by
  unfold ProductsFromTransfers.fn ps ev Qp
  rw [Multiset.singleton_bind, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1; apply Multiset.map_congr rfl; intro z _
  simp only [Function.comp, one_mul, mul_pow]
  rw [mul_comm, ← Real.rpow_pow_comm (hq _)]; push_cast; rfl

lemma firstMean_sum_eq_zero (h6 : PrimePowerMeans.PrimePowerMeanLinearCombination) (F : Type) [Field F] [NumberField F] (S : Finset (Pl F)) {ι : Type} (s : Finset ι) (K : ℝ≥0)
    (h : ι → PlaceExponentPair F → ℝ≥0) (h0 : M1 S (fun _ => 0) = 0) (hh : ∀ x ∈ s, M1 S (h x) = 0) :
    M1 S (fun p => ∑ x ∈ s, K * h x p) = 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert x s hx ih =>
    have := (h6 F S).1 K (h x) (fun p => ∑ y ∈ s, K * h y p)
    simp only [Finset.sum_insert hx]
    rw [this, hh x (Finset.mem_insert_self _ _), ih fun y hy => hh y (Finset.mem_insert_of_mem hy)]; simp

theorem main : SatakeSystems.SatakeSystemAnalyticProperties → SatakeSystems.ProductsAndWeakLiftsTransfer → NumberFieldPlaces.St_chrT → NumberFieldPlaces.St_q1 → ClosedFamilies.ExistsClosedCountableFamily → PrimePowerMeans.PrimePowerMeanLinearCombination → St_j2 → St_nr → ShiftedCuspTraceIndependence := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 F _ _ S hP
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  have hq := (h4 F).1
  have hq0 : ∀ v : Pl F, 0 ≤ q v := fun v => by linarith [hq v]
  have hQ1 : ∀ p : PlaceExponentPair F, 1 ≤ Qp p := fun p => one_le_pow₀ (by linarith [hq p.1])
  obtain ⟨C, hC⟩ := h5 satakeSystemTheory F S ((fun x : ShiftedCuspidalTerm S => x.1.2) '' (l.support : Set (ShiftedCuspidalTerm S)))
    ((l.support.finite_toSet.image _).countable) (h1.1.api F) ((h2 F).1 S hP)
    (by rintro _ ⟨x, _, rfl⟩; exact (x.2 x.1 (Multiset.mem_singleton_self _)).1)
  have hX : ∀ x : ShiftedCuspidalTerm S, ∃ X : C.B, x ∈ l.support → EqOff S (C.sys X) x.1.2 := fun x => by
    by_cases hx : x ∈ l.support
    · obtain ⟨X, h⟩ := hC _ ⟨x, hx, rfl⟩; exact ⟨X, fun _ => h⟩
    · exact ⟨C.o, fun h => absurd h hx⟩
  choose X hX using hX
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image l.support (fun x => x.1.1) hsupp
  let φ : ShiftedCuspidalTerm S → ℝ × C.B := fun x => (x.1.1 - x₀.1.1, X x)
  have hinj : Set.InjOn φ (l.support : Set (ShiftedCuspidalTerm S)) := by
    intro x hx x' hx' he
    have e1 : x.1.1 = x'.1.1 := by have := congrArg Prod.fst he; simpa [φ] using this
    have e2 : X x = X x' := congrArg Prod.snd he
    apply Subtype.ext; apply Prod.ext e1; funext v
    by_cases hv : v ∈ S
    · rw [(x.2 x.1 (Multiset.mem_singleton_self _)).2 v hv, (x'.2 x'.1 (Multiset.mem_singleton_self _)).2 v hv]
    · rw [← hX x hx v hv, e2, hX x' hx' v hv]
  let μ : (ℝ × C.B) →₀ ℂ := Finsupp.mapDomain φ l
  have hμs : ∀ x ∈ μ.support, x.1 ≤ 0 := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    simpa [φ] using hmax z hz
  let G : PlaceExponentPair F → ℂ := fun p => μ.sum fun x a => a * (((Qp p ^ x.1 : ℝ) : ℂ) * ps 1 (C.sys x.2) p)
  have hG : ∀ p, G p = ∑ x ∈ l.support, l x * (((Qp p ^ (x.1.1 - x₀.1.1) : ℝ) : ℂ) * ps 1 (C.sys (X x)) p) := by
    intro p
    show (Finsupp.mapDomain φ l).sum _ = _
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]; rfl
  have hPo := h8 satakeSystemTheory F S C μ h1.1 hμs
  obtain ⟨r', hr', hM⟩ := (h6 F S).2.2 (fun p => ‖G p‖₊ ^ 2) _ (by simpa using hPo)
  have hR : 0 < μ.sum (fun x a => if x.1 = 0 then ‖a‖ ^ 2 else 0 : ℝ × C.B → ℂ → ℝ) := by
    have e : μ (φ x₀) = l x₀ := Finsupp.mapDomain_apply' _ l subset_rfl hinj hx₀
    have hl0 : l x₀ ≠ 0 := Finsupp.mem_support_iff.1 hx₀
    refine Finset.sum_pos' (fun x _ => by dsimp only; split_ifs <;> positivity) ⟨φ x₀, Finsupp.mem_support_iff.2 (e ▸ hl0), ?_⟩
    rw [e]; simp [φ, hl0]
  have hr0 : r' ≠ 0 := by
    rintro rfl
    have := Complex.ofReal_injective hr'
    simp at this; linarith
  let K : ℝ≥0 := ∑ x ∈ l.support, ‖l x‖₊ ^ 2
  let h : ShiftedCuspidalTerm S → PlaceExponentPair F → ℝ≥0 := fun x p => if 2 ≤ (p.2 : ℕ) then ‖ps 1 (C.sys (X x)) p‖₊ ^ 2 else 0
  have hh : ∀ x, M1 S (h x) = 0 := fun x => h7 satakeSystemTheory F S C (X x) h1.1 (h3 F)
  have h00 : M1 S (fun _ => 0) = 0 := le_antisymm ((hh x₀) ▸ (h6 F S).2.1 _ _ fun p _ => zero_le) zero_le
  have hle : M1 S (fun p => ‖G p‖₊ ^ 2) ≤ M1 S (fun p => ∑ x ∈ l.support, K * h x p) := by
    refine (h6 F S).2.1 _ _ fun p hp => ?_
    by_cases hj : 2 ≤ (p.2 : ℕ)
    · simp only [h, if_pos hj]
      rw [← Finset.mul_sum, ← NNReal.coe_le_coe]
      have hK : (K : ℝ) = ∑ x ∈ l.support, ‖l x‖ ^ 2 := by simp [K]
      push_cast
      rw [hG, hK]
      exact cs _ (fun x => l x) (fun x => ps 1 (C.sys (X x)) p) _ (fun x _ => Real.rpow_nonneg (by linarith [hQ1 p]) _)
        (fun x hx => Real.rpow_le_one_of_one_le_of_nonpos (hQ1 p) (sub_nonpos.2 (hmax x hx)))
    · have hp1 : p.2 = 1 := by
        apply PNat.eq; have := p.2.pos; rw [PNat.one_coe]; omega
      have hz : G p = 0 := by
        have rel := congrFun hl ⟨p.1, hp⟩
        rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at rel
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at rel
        have hpe : (p.1, (1 : ℕ+)) = p := by rw [← hp1]
        rw [hpe] at rel
        rw [hG]
        have : ∀ x ∈ l.support, l x * (((Qp p ^ (x.1.1 - x₀.1.1) : ℝ) : ℂ) * ps 1 (C.sys (X x)) p)
            = ((Qp p ^ (-x₀.1.1) : ℝ) : ℂ) * (l x * ProductsFromTransfers.fn x.1 p) := by
          intro x hx
          have e : ps 1 (C.sys (X x)) p = ps 1 x.1.2 p := by unfold ps; rw [hX x hx p.1 hp]
          rw [fn_eq hq0, e, sub_eq_add_neg, Real.rpow_add (by linarith [hQ1 p])]; push_cast; ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum, rel, mul_zero]
      simp [hz]
  rw [firstMean_sum_eq_zero h6 F S _ K h h00 (fun x _ => hh x), hM] at hle
  simp at hle
  exact hr0 hle

end GeneralLinearForms.Proofs₂.PrimePowerMeanCauchySchwarz
