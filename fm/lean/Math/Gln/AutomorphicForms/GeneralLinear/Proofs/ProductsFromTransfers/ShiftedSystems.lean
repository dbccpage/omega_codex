import Gln.AutomorphicForms.GeneralLinear.ProductsFromTransfers.FiniteFibres
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.ShiftedSystems
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers

lemma big (a : Multiset ℂ) : (∀ z ∈ a, 1 < ‖z‖) → a = 0 ∨ 1 < ‖a.prod‖ := by
  induction a using Multiset.induction_on with
  | empty => intro _; exact Or.inl rfl
  | cons z s ih =>
    intro h
    right
    have hz := h z (Multiset.mem_cons_self z s)
    rw [Multiset.prod_cons, norm_mul]
    rcases ih (fun w hw => h w (Multiset.mem_cons_of_mem hw)) with h0 | h0
    · simpa [h0] using hz
    · nlinarith

lemma small (a : Multiset ℂ) : (∀ z ∈ a, ‖z‖ < 1) → a = 0 ∨ ‖a.prod‖ < 1 := by
  induction a using Multiset.induction_on with
  | empty => intro _; exact Or.inl rfl
  | cons z s ih =>
    intro h
    right
    have hz := h z (Multiset.mem_cons_self z s)
    rw [Multiset.prod_cons, norm_mul]
    rcases ih (fun w hw => h w (Multiset.mem_cons_of_mem hw)) with h0 | h0
    · simpa [h0] using hz
    · nlinarith [norm_nonneg z, norm_nonneg s.prod]

lemma core (Q y r : ℝ) (hQ : 2 ≤ Q) (hr : 1 ≤ r) (h : (r * Q ^ y) ^ 2 < Q) : y < 1 / 2 := by
  have hQ0 : 0 < Q := by linarith
  have hp : 0 < Q ^ y := Real.rpow_pos_of_pos hQ0 y
  have h1 : (Q ^ y) ^ 2 ≤ (r * Q ^ y) ^ 2 := by
    apply pow_le_pow_left₀ hp.le
    nlinarith
  have h2 : (Q ^ y) ^ 2 = Q ^ (y * 2) := by
    rw [Real.rpow_mul hQ0.le]; norm_cast
  have h3 : Q ^ (y * 2) < Q ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  have := (Real.rpow_lt_rpow_left_iff (by linarith : 1 < Q)).1 h3
  linarith

lemma root (t : ℂ) (f : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (h : ‖t ^ f‖ ^ 2 < Q ^ f) : ‖t‖ ^ 2 < Q := by
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul] at h
  exact lt_of_pow_lt_pow_left₀ f hQ h

lemma exists_mem_of_mem_finsum_multiset {ι : Type} (s : Set ι) (g : ι → Multiset ℂ) : ∀ t ∈ ∑ᶠ w ∈ s, g w, ∃ w ∈ s, t ∈ g w := by
  apply finsum_mem_induction (fun M : Multiset ℂ => ∀ t ∈ M, ∃ w ∈ s, t ∈ g w)
  · intro t ht; simp at ht
  · intro x y hx hy t ht
    rcases Multiset.mem_add.1 ht with h | h
    · exact hx t h
    · exact hy t h
  · intro w hw t ht; exact ⟨w, hw, ht⟩

theorem main : NumberFieldPlaces.St_q1 → RankinSelbergIntegrals.St_ok0 → RecurrencesAndSeparation.St_pt → St_sh := by
  intro hq1 hok hpt k K _ _ _ _ _ T T' b m hov hb hm hev x hx
  obtain ⟨hq2, hinf, -⟩ := hq1 k
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset T
  have hQ := hq2 v
  have hQ0 : 0 < q v := by linarith
  have hc := (hm x hx).1
  obtain ⟨n, hn, hcard⟩ := (hok.api k).card T x.2 hc
  obtain ⟨hpr, hnz⟩ := (hok.api k).nrm T x.2 hc v hv
  have hne : x.2 v ≠ 0 := by
    intro h0; have := hcard v hv; rw [h0] at this; simp at this; omega
  have key : ∀ z ∈ x.2 v, (‖z‖ * q v ^ x.1) ^ 2 < q v ∧ (‖z‖⁻¹ * q v ^ (-x.1)) ^ 2 < q v := by
    intro z hz
    have hmem : z * ((q v ^ x.1 : ℝ) : ℂ) ∈ ind K b v := by
      rw [← hev v hv]
      exact Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map.2 ⟨z, hz, rfl⟩⟩
    obtain ⟨w, hw, ht⟩ := exists_mem_of_mem_finsum_multiset _ _ _ hmem
    obtain ⟨β, hβ, hr⟩ := Multiset.mem_bind.1 ht
    obtain ⟨hN, hf⟩ := (hpt k K).2.1 w
    have hw' : w.under (𝓞 k) = v := hw
    rw [Polynomial.mem_nthRoots hf] at hr
    have hwT : w ∉ T' := by rw [hov w, hw']; exact hv
    obtain ⟨hinv, hlt⟩ := (hok.api K).uni T' b hb w hwT
    have hqw : q w = q v ^ w.asIdeal.inertiaDeg (𝓞 k) := by
      unfold q; rw [hN, hw']; push_cast; rfl
    have hnt : ‖z * ((q v ^ x.1 : ℝ) : ℂ)‖ = ‖z‖ * q v ^ x.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hQ0 _).le]
    constructor
    · rw [← hnt]
      apply root _ _ _ hQ0.le
      rw [hr, ← hqw]; exact hlt β hβ
    · have h1 : β⁻¹ ∈ (b w).map (starRingEnd ℂ) := by
        rw [← hinv]; exact Multiset.mem_map.2 ⟨β, hβ, rfl⟩
      obtain ⟨β', hβ', he⟩ := Multiset.mem_map.1 h1
      have h2 := hlt β' hβ'
      have h3 : ‖β'‖ = ‖β⁻¹‖ := by rw [← he]; simp
      have h4 : ‖(z * ((q v ^ x.1 : ℝ) : ℂ))⁻¹‖ = ‖z‖⁻¹ * q v ^ (-x.1) := by
        rw [norm_inv, hnt, mul_inv, Real.rpow_neg hQ0.le]
      rw [← h4]
      apply root _ _ _ hQ0.le
      rw [inv_pow, hr, ← hqw, ← h3]; exact h2
  rw [abs_lt]
  constructor
  · have : ∃ z ∈ x.2 v, ‖z‖ ≤ 1 := by
      by_contra hcon
      push Not at hcon
      rcases big _ hcon with h | h
      · exact hne h
      · linarith
    obtain ⟨z, hz, hz1⟩ := this
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (hnz z hz)
    have := core (q v) (-x.1) ‖z‖⁻¹ hQ ((one_le_inv₀ hz0).2 hz1) (key z hz).2
    linarith
  · have : ∃ z ∈ x.2 v, 1 ≤ ‖z‖ := by
      by_contra hcon
      push Not at hcon
      rcases small _ hcon with h | h
      · exact hne h
      · linarith
    obtain ⟨z, hz, hz1⟩ := this
    exact core (q v) x.1 ‖z‖ hQ hz1 (key z hz).1

end GeneralLinearForms.Proofs₂.ShiftedSystems
