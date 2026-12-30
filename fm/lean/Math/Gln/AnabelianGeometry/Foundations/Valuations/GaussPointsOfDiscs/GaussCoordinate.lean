import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.NormalForm
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

def ExistsGaussCoordinateScaledDiscs : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (t : F) (S : Set (ValuationSubring F)), IsFunField Ω F → Transcendental Ω t → S.Finite →
  (∀ V ∈ S, ∃ u, LiesOverGaussPoint₂ b u V) → ∃ t' ∈ Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1})), ∃ n : ℕ, 0 < n ∧
    Transcendental Ω t' ∧ (∀ V ∈ S, LiesOverGaussPoint₂ b t' V) ∧ (∀ V, LiesOverGaussPoint₂ b (t / algebraMap Ω F ((l : Ω) ^ n)) V → LiesOverGaussPoint₂ b t' V) ∧
    ∀ V, LiesOverGaussPoint₂ b t' V → ¬ V.valuation (t / algebraMap Ω F ((l : Ω) ^ n)) < 1

theorem existsGaussCoordinateScaledDiscs_holds (hM0 : M0) : ExistsGaussCoordinateScaledDiscs := by
  intro l _ Ω κ F _ _ _ _ b k t S hF ht hS hG
  have : IsAlgClosed Ω := LtL_algClosed b
  have hch : CharZero Ω := ModelPlaceValues.charZero b
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  set C := Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1})) with hC
  obtain ⟨t1, ht1C, ht1T, ht1S⟩ := gaussPointsOfDiscs_holds l Ω κ F b k t S hF ht hS hG
  have ht10 : t1 ≠ 0 := fun h => ht1T (h ▸ isAlgebraic_zero)
  obtain ⟨p, q, hpk, hqk, hq1, hp0O, hrep⟩ := PrimePowerNormScaling.exists_rational_normal_form_self_or_inv k ht ht10 ht1C
  set t2 := p.eval₂ (algebraMap Ω F) t / q.eval₂ (algebraMap Ω F) t with ht2
  have ht2S : ∀ V ∈ S, LiesOverGaussPoint₂ b t2 V := fun V hV => by
    rcases hrep with h | h
    · rw [← h]; exact ht1S V hV
    · rw [← h]; exact GaussValuationMembership.liesOverGaussPoint_inv₃ (ht1S V hV)
  have ht2C : t2 ∈ C := by
    rcases hrep with h | h
    · rw [← h]; exact ht1C
    · rw [← h]; exact inv_mem ht1C
  set r0 := p.coeff 0 with hr0
  have hval : ∀ V ∈ S, ∃ c : Ω, c ≠ 0 ∧ V.valuation (algebraMap Ω F c * t) = 1 := by
    intro V hV
    obtain ⟨u, hu⟩ := hG V hV
    obtain ⟨Mu, hMu, -⟩ := ((hM0 l Ω F).2 κ b).2.2 u hF (GaussValuationTranscendence.transcendental_of_Gs₂ hF hu)
    obtain ⟨i, hi⟩ := (Mu.ff.2.2.2 V).1 (by rw [hMu]; exact hu)
    obtain ⟨c, hc⟩ := LtL_holds Mu i t ht0
    rw [hi] at hc
    refine ⟨c, fun h => ?_, hc⟩
    rw [h, map_zero, zero_mul, map_zero] at hc; exact zero_ne_one hc
  choose! cS hcS0 hcS using hval
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hq0' : (0 : ℝ) < (l : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hq1' : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
  have hNV : ∀ V ∈ S, ∃ N : ℕ, ((l : ℝ)⁻¹) ^ N < ‖b.j (cS V)⁻¹‖ := fun V hV =>
    exists_pow_lt_of_lt_one (norm_pos_iff.2 ((_root_.map_ne_zero _).2 (inv_ne_zero (hcS0 V hV)))) hq1'
  choose! NV hNV using hNV
  obtain ⟨Np, hNp⟩ := PrimePowerNormScaling.tail (b := b) (F := F) p one_ne_zero
  obtain ⟨Nq, hNq⟩ := PrimePowerNormScaling.tail (b := b) (F := F) q one_ne_zero
  set n := hS.toFinset.sup NV + Np + Nq + 1 with hn
  have hn0 : 0 < n := by omega
  set ρ : Ω := (l : Ω) ^ n with hρ
  have hl0 : (l : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hρ0 : ρ ≠ 0 := pow_ne_zero _ hl0
  have hρF : algebraMap Ω F ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ0
  have hρk : b.j ρ ∈ k.1 := by rw [hρ, map_pow, map_natCast]; exact pow_mem (natCast_mem k.1 l) _
  set T := t / algebraMap Ω F ρ with hT
  have hcont : ∀ V : ValuationSubring F, (∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) → V.valuation T ≤ 1 →
      V.valuation (t2 - algebraMap Ω F r0) < 1 := by
    intro V h1 hTV
    have hpV := hNp n (by omega) t V h1 hTV
    have hqV := hNq n (by omega) t V h1 hTV
    rw [map_one, map_one] at hpV hqV
    rw [hq1, map_one] at hqV
    have hqt : V.valuation (q.eval₂ (algebraMap Ω F) t) = 1 := by
      have e : q.eval₂ (algebraMap Ω F) t = 1 + (q.eval₂ (algebraMap Ω F) t - 1) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hqV), map_one]
    have hq0 : q.eval₂ (algebraMap Ω F) t ≠ 0 := fun h => by rw [h, map_zero] at hqt; exact zero_ne_one hqt
    have e : t2 - algebraMap Ω F r0 = ((p.eval₂ (algebraMap Ω F) t - algebraMap Ω F r0) -
        algebraMap Ω F r0 * (q.eval₂ (algebraMap Ω F) t - 1)) / q.eval₂ (algebraMap Ω F) t := by
      rw [ht2]; field_simp; ring
    rw [e, map_div₀, hqt, div_one]
    have hr0V : V.valuation (algebraMap Ω F r0) ≤ 1 := (V.valuation_le_one_iff _).2 ((h1 r0).2 hp0O)
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hpV ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr0V) hqV
  have htρ : t - algebraMap Ω F ρ ≠ 0 := by
    intro h
    apply ht
    have : t = algebraMap Ω F ρ := sub_eq_zero.1 h
    rw [this]; exact isAlgebraic_algebraMap _
  set t' := t2 + algebraMap Ω F ρ / (t - algebraMap Ω F ρ) with ht'
  have hT1 : algebraMap Ω F ρ / (t - algebraMap Ω F ρ) = (T + algebraMap Ω F (-1))⁻¹ := by
    have e : T + algebraMap Ω F (-1) = (t - algebraMap Ω F ρ) / algebraMap Ω F ρ := by
      rw [hT, map_neg, map_one]; field_simp; ring
    rw [e, inv_div]
  have hA : ∀ V ∈ S, LiesOverGaussPoint₂ b t' V := by
    intro V hV
    have h1 := (ht2S V hV).1
    have hvt : V.valuation t = V.valuation (algebraMap Ω F (cS V)⁻¹) := by
      have h := hcS V hV
      have hc0 : algebraMap Ω F (cS V) ≠ 0 := (_root_.map_ne_zero _).2 (hcS0 V hV)
      have e : t = algebraMap Ω F (cS V)⁻¹ * (algebraMap Ω F (cS V) * t) := by
        rw [map_inv₀]; field_simp
      rw [e, map_mul, h, mul_one]
    have hle : NV V ≤ n := by
      have := Finset.le_sup (f := NV) ((Set.Finite.mem_toFinset hS).2 hV); omega
    have hnorm : ‖b.j ρ‖ < ‖b.j (cS V)⁻¹‖ := by
      rw [hρ, PrimePowerNormScaling.norm_embedding_prime_pow₂]
      exact lt_of_le_of_lt (pow_le_pow_of_le_one hq0'.le hq1'.le hle) (hNV V hV)
    have hlt : V.valuation (algebraMap Ω F ρ) < V.valuation t := by
      rw [hvt]; exact GaussValuationMembership.vlt h1 (inv_ne_zero (hcS0 V hV)) hnorm
    have hsub : V.valuation (t - algebraMap Ω F ρ) = V.valuation t := Valuation.map_sub_eq_of_lt_left _ hlt
    refine GaussValuationMembership.pert (ht2S V hV) ?_
    rw [ht', add_sub_cancel_left, map_div₀, hsub]
    have hvt0 : V.valuation t ≠ 0 := by rw [_root_.Ne, map_eq_zero]; exact ht0
    exact (div_lt_one₀ (zero_lt_iff.2 hvt0)).2 hlt
  have hB : ∀ V, LiesOverGaussPoint₂ b T V → LiesOverGaussPoint₂ b t' V := by
    intro V hV
    have h1 := hV.1
    have hTv := GaussValuationMembership.val1 hV
    have hc := hcont V h1 hTv.le
    have hm1 : (-1 : Ω) ∈ b.O := neg_mem (one_mem _)
    have g1 : LiesOverGaussPoint₂ b ((T + algebraMap Ω F (-1))⁻¹ + algebraMap Ω F r0) V :=
      GaussValuationMembership.shift (GaussValuationMembership.liesOverGaussPoint_inv₃ (GaussValuationMembership.shift hV hm1)) hp0O
    refine GaussValuationMembership.pert g1 ?_
    have e : t' - ((T + algebraMap Ω F (-1))⁻¹ + algebraMap Ω F r0) = t2 - algebraMap Ω F r0 := by
      rw [ht', hT1]; ring
    rw [e]; exact hc
  have hCc : ∀ V, LiesOverGaussPoint₂ b t' V → ¬ V.valuation T < 1 := by
    intro V hV hTl
    have h1 := hV.1
    have hc := hcont V h1 hTl.le
    have hT1v : V.valuation (T + algebraMap Ω F (-1)) = 1 := by
      rw [map_neg, map_one, ← sub_eq_add_neg, Valuation.map_sub_eq_of_lt_right _ (by rw [map_one]; exact hTl), map_one]
    have hTm : T + algebraMap Ω F (-1) ≠ 0 := fun h => by rw [h, map_zero] at hT1v; exact zero_ne_one hT1v
    have hs : V.valuation ((T + algebraMap Ω F (-1))⁻¹ + 1) < 1 := by
      have e : (T + algebraMap Ω F (-1))⁻¹ + 1 = T / (T + algebraMap Ω F (-1)) := by
        field_simp; rw [map_neg, map_one]; ring
      rw [e, map_div₀, hT1v, div_one]; exact hTl
    have hm : r0 - 1 ∈ b.O := sub_mem hp0O (one_mem _)
    have h2 := hV.2 (r0 - 1) hm
    have e : t' - algebraMap Ω F (r0 - 1) = (t2 - algebraMap Ω F r0) + ((T + algebraMap Ω F (-1))⁻¹ + 1) := by
      rw [ht', hT1, map_sub, map_one]; ring
    rw [e] at h2
    exact absurd h2 (ne_of_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hc hs)))
  have hTtr : Transcendental Ω T := by
    rw [hT, div_eq_mul_inv, ← map_inv₀]
    intro h; apply ht
    have h2 := (h.mul (isAlgebraic_algebraMap (R := Ω) (A := F) ρ))
    rwa [mul_assoc, ← map_mul, inv_mul_cancel₀ hρ0, map_one, mul_one] at h2
  obtain ⟨MT, hMT, hMTn⟩ := ((hM0 l Ω F).2 κ b).2.2 T hF hTtr
  have hg0 : LiesOverGaussPoint₂ b T (MT.V ⟨0, hMTn⟩) := by rw [← hMT]; exact (MT.ff.2.2.2 _).2 ⟨_, rfl⟩
  have htr' : Transcendental Ω t' := GaussValuationTranscendence.transcendental_of_Gs₂ hF (hB _ hg0)
  have hC' : t' ∈ C := by
    have hρC : algebraMap Ω F ρ ∈ C := Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨ρ, hρk, rfl⟩)
    have htC : t ∈ C := Subfield.subset_closure (Set.mem_insert _ _)
    exact add_mem ht2C (div_mem hρC (sub_mem htC hρC))
  exact ⟨t', hC', n, hn0, htr', hA, hB, hCc⟩

end PadicSections.G.LocalCurveModels
