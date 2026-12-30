import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.ComplexNulls
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family
open Matrix MvPolynomial MumfordTateTateForms.LG

namespace Series

variable {g p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])

theorem localizedIntegers_le_integers (K : IntermediateField ℚ ℂ) {b : ℕ} (hb : ¬p ∣ b) : IntegersAwayFrom₂ K b ≤ integers ι := by
  refine Subring.closure_le.2 (Set.insert_subset ((mem_integers ι).2 ?_) fun x hx => ?_)
  · rw [map_inv₀, norm_inv, norm_natCast ι hb, inv_one]
  · exact (Valuation.integer.integers (NormedField.valuation (K := ℂ_[p]))).mem_of_integral
      (hx.2.map_of_comp_eq (Int.castRingHom _) ι (RingHom.ext_int _ _))

def SameResidue (x y : ℂ) : Prop := ‖ι x‖ ≤ 1 ∧ ‖ι (y - x)‖ < 1

variable {ι}

namespace SameResidue
variable {x y x' y' : ℂ}

theorem refl (h : x ∈ integers ι) : SameResidue ι x x := ⟨h, by simp⟩

theorem add (h : SameResidue ι x y) (h' : SameResidue ι x' y') : SameResidue ι (x + x') (y + y') := by
  refine ⟨(integers ι).add_mem h.1 h'.1, ?_⟩
  rw [add_sub_add_comm, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h.2 h'.2)

theorem norm_le (h : SameResidue ι x y) : ‖ι y‖ ≤ 1 := by
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h.1 h.2.le)

theorem mul (h : SameResidue ι x y) (h' : SameResidue ι x' y') : SameResidue ι (x * x') (y * y') := by
  refine ⟨(integers ι).mul_mem h.1 h'.1, ?_⟩
  rw [show y * y' - x * x' = y * (y' - x') + x' * (y - x) by ring, map_add, map_mul, map_mul]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · grw [norm_mul, h.norm_le, one_mul]
    exact h'.2
  · grw [norm_mul, h'.1, one_mul]
    exact h.2

theorem norm_eq (h : SameResidue ι x y) (hx : ‖ι x‖ = 1) : ‖ι y‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hx ▸ h.2.ne' : ‖ι x‖ ≠ ‖ι (y - x)‖)
  rwa [← map_add, add_sub_cancel, hx, max_eq_left h.2.le] at this

end SameResidue

theorem ne_zero_of_norm_eq_one {x : ℂ} (h : ‖ι x‖ = 1) : x ≠ 0 := by
  rintro rfl
  simp at h

theorem SameResidue.inv {x y : ℂ} (h : SameResidue ι x y) (hx : ‖ι x‖ = 1) : SameResidue ι x⁻¹ y⁻¹ := by
  refine ⟨by simp [hx], ?_⟩
  rw [inv_sub_inv (ne_zero_of_norm_eq_one (h.norm_eq hx)) (ne_zero_of_norm_eq_one hx)]
  simpa [hx, h.norm_eq hx, norm_sub_rev] using h.2

variable {R : Subring ℂ} (hR : R ≤ integers ι) {C : Chart g R} {θ θ' : Level g 16 → ℂ}

theorem scale_smul (c : ℂ) : C.scale (c • θ) = c * C.scale θ := dotProduct_smul ..

theorem normalise_smul {c : ℂ} (hc : c ≠ 0) : C.normalise (c • θ) = C.normalise θ := by
  simp [Chart.normalise, scale_smul, smul_smul, hc]

theorem y_smul {c : ℂ} (hc : c ≠ 0) : C.y (c • θ) = C.y θ := by
  ext j
  simp only [Chart.y, normalise_smul hc]

theorem normalise_eq {Ω} (h : Ω ∈ C.domain) (i) : letI θ := thetaSeries 16 Ω 0
    C.normalise θ i = (aeval (C.y θ) C.d)⁻¹ *
      (C.P i).eval₂ (aeval (C.y θ)).toRingHom (aeval (C.normalise θ) C.a) :=
  (eq_inv_mul_iff_mul_eq₀ h.2.2).2 ((C.spec ℂ R.subtype (C.normalise _)
    ((isNull_thetaSeries h.1).smul _) ((scale_smul _).trans (inv_mul_cancel₀ h.2.1)) h.2.2).2.2 i)

theorem sameReduction_iff_sameResidue {c : ℂ} (hc : ‖ι ∘ (c • θ)‖ = 1) :
    SameReduction ι θ θ' ↔ ∃ c' : ℂ, ∀ a, SameResidue ι ((c • θ) a) ((c' • θ') a) := by
  have hnorm (v : Level g 16 → ℂ) : ‖ι ∘ (c • v)‖ = ‖ι c‖ * ‖ι ∘ v‖ := by
    rw [← norm_smul]
    exact congrArg _ (_root_.funext fun a => map_mul ι _ _)
  have h0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  refine (Equiv.mulLeft₀ c h0).exists_congr fun c' => ?_
  rw [← mul_lt_mul_iff_right₀ (show 0 < ‖ι c‖ by simpa), ← hnorm, ← hnorm, hc, pi_norm_lt_iff one_pos]
  refine forall_congr' fun a => ?_
  rw [SameResidue, and_iff_right (show ‖ι ((c • θ) a)‖ ≤ 1 from hc ▸ norm_le_pi_norm (ι ∘ (c • θ)) a),
    ← norm_neg, Function.comp_apply, ← map_neg]
  simp only [smul_sub, smul_smul, Pi.sub_apply, neg_sub, Equiv.mulLeft₀_apply]

include hR

theorem sameResidue_aeval {σ : Type} {u v : σ → ℂ} (h : ∀ i, SameResidue ι (u i) (v i))
    (P : MvPolynomial σ R) : SameResidue ι (aeval u P) (aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [aeval_C, aeval_C]; exact .refl (hR r.2)
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P i hP => simpa only [map_mul, aeval_X] using hP.mul (h i)

theorem sameResidue_eval₂ {σ : Type} {u v : σ → ℂ} (h : ∀ i, SameResidue ι (u i) (v i)) {x y : ℂ}
    (hx : SameResidue ι x y) (P : Polynomial (MvPolynomial σ R)) :
    SameResidue ι (P.eval₂ (aeval u).toRingHom x) (P.eval₂ (aeval v).toRingHom y) := by
  induction P using Polynomial.induction_on with
  | C r => simpa using sameResidue_aeval hR h r
  | add P Q hP hQ => simpa only [Polynomial.eval₂_add] using hP.add hQ
  | monomial n r hP => simpa only [pow_succ, ← mul_assoc, Polynomial.eval₂_mul_X] using hP.mul hx

theorem sameReduction_iff_normalise (hθ : ‖ι ∘ C.normalise θ‖ = 1) (he : C.scale θ ≠ 0) :
    SameReduction ι θ θ' ↔
      C.scale θ' ≠ 0 ∧ ∀ a, SameResidue ι (C.normalise θ a) (C.normalise θ' a) := by
  refine (sameReduction_iff_sameResidue hθ).trans ⟨fun ⟨c, h⟩ => ?_, fun h => ⟨_, h.2⟩⟩
  have hs (v) : aeval v (∑ a, C.e a • X a : MvPolynomial _ R) = C.scale v := by
    simp only [map_sum, map_smul, aeval_X]
    rfl
  have h1 := sameResidue_aeval hR h (∑ a, C.e a • X a)
  rw [hs, hs, scale_smul, inv_mul_cancel₀ he] at h1
  have h0 := ne_zero_of_norm_eq_one (h1.norm_eq (by simp))
  rw [scale_smul, mul_ne_zero_iff] at h0
  refine ⟨h0.2, fun a => ?_⟩
  rw [← normalise_smul (θ := θ') h0.1]
  simpa [Chart.normalise] using (h1.inv (by simp)).mul (h a)

omit hR

theorem inDisc_iff {K₀ : IntermediateField ℚ ℂ} {n : ℕ} {Φ : Raw K₀ n g} {z w}
    (hz : IsIntegralPoint Φ ι z) (ha : ‖ι (Φ.a z)‖ ≤ 1) : InDisc Φ ι z w ↔
      w ∈ Φ.T ∧ SameResidue ι (Φ.a z) (Φ.a w) ∧ ∀ i, SameResidue ι (Φ.y z i) (Φ.y w i) := by
  have hR := localizedIntegers_le_integers ι K₀ hz.not_dvd
  refine and_congr_right fun _ => ⟨fun h => ⟨⟨ha, h _ (Algebra.subset_adjoin (.inl rfl))⟩, fun i =>
    ⟨hz.norm_y i, h _ (Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩)))⟩⟩, fun h f hf => ?_⟩
  suffices SameResidue ι (f z) (f w) from this.2
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | rfl | ⟨i, rfl⟩
    exacts [h.1, (sameResidue_aeval hR h.2 _).inv hz.norm_d, h.2 i]
  | algebraMap r => exact .refl (hR r.2)
  | add _ _ _ _ h h' => exact h.add h'
  | mul _ _ _ _ h h' => exact h.mul h'

theorem exists_chart (H : ChartExists) (ι : ℂ ≃+* ℂ_[p]) (hp : p ≠ 2) {b m : ℕ}
    (hb : ¬p ∣ b) (hm : 0 < m) {Ω} (hΩ : IsPeriodMatrix Ω) (hG : HasGoodReduction ι.toRingHom Ω) :
    ∃ (K₀ : IntermediateField ℚ ℂ) (C : Chart g (IntegersAwayFrom₂ K₀ b)), FiniteDimensional ℚ K₀ ∧
      (∀ ζ : ℂ, ζ ^ m = 1 → ζ ∈ K₀) ∧ Ω ∈ C.domain ∧
      ‖ι.toRingHom ∘ C.normalise (thetaSeries 16 Ω 0)‖ = 1 ∧
      ‖ι.toRingHom (aeval (C.y (thetaSeries 16 Ω 0)) C.d)‖ = 1 := by
  rw [hasGoodReduction_iff_classPart _ hp hΩ] at hG
  have hnorm (c : ℂ) (v : Level g 16 → ℂ) :
      ‖ι.toRingHom ∘ (c • v)‖ = ‖ι.toRingHom c‖ * ‖ι.toRingHom ∘ v‖ := by
    rw [← norm_smul]
    exact congrArg _ (_root_.funext fun a => map_mul ι _ _)
  set θ := thetaSeries 16 Ω 0
  obtain ⟨c, hc⟩ : ∃ c : ℂ, ‖ι.toRingHom ∘ (c • θ)‖ = 1 := by
    obtain ⟨a, ha⟩ := exists_norm_eq ι.toRingHom θ
    obtain ⟨i, hi⟩ := isNondegenerate_iff.1 (isNondegenerate_thetaSeries hΩ) 0 0
    refine ⟨(θ a)⁻¹, ?_⟩
    rw [hnorm, map_inv₀, norm_inv, ha, ← hG 0 0]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 fun h => hi (by simpa using congrFun h i))
  obtain ⟨K₀, hK, hfin, C, he, hd⟩ := H g p b ι (.adjoin ℚ (Polynomial.nthRootsFinset m (1 : ℂ))) (c • θ)
    hp hb (IntermediateField.finiteDimensional_adjoin fun ζ h =>
      .of_pow hm ((Polynomial.mem_nthRootsFinset hm _).1 h ▸ isIntegral_one))
    ((isNull_thetaSeries hΩ).smul c) ((pi_norm_le_iff_of_nonempty _).1 hc.le) fun κ χ =>
      (exists_norm_eq ι.toRingHom (classPart (c • θ) κ χ)).imp fun a ha =>
        ha.trans (by rw [classPart_smul, hnorm, hG, ← hnorm, hc])
  have h0 := ne_zero_of_norm_eq_one (ι := ι.toRingHom) he
  rw [scale_smul, mul_ne_zero_iff] at h0
  rw [y_smul h0.1] at hd
  refine ⟨K₀, C, hfin, fun ζ h => hK (IntermediateField.subset_adjoin _ _
    ((Polynomial.mem_nthRootsFinset hm _).2 h)),
    ⟨hΩ, h0.2, ne_zero_of_norm_eq_one (ι := ι.toRingHom) hd⟩, ?_, hd⟩
  rw [← normalise_smul h0.1, Chart.normalise, hnorm, hc]
  simp [he]

end Series

open Series in
theorem discExists (hC : ChartExists) (hF : FamilyOfChart) : DiscExists := by
  intro g p l hprime ι Ω hg hp hl hl2 hlp hΩ hG
  have hl0 := hl.pos
  have hb : ¬p ∣ 2 * l := by
    simp [hprime.out.dvd_mul, Nat.prime_dvd_prime_iff_eq hprime.out, hl, Nat.prime_two, hp, hlp.symm]
  obtain ⟨K₀, C, hfin, hζ, hdom, hθ, hd⟩ := Series.exists_chart hC ι hp hb (m := 32 * l) (by omega) hΩ hG
  obtain ⟨Φ, Z, hstd, hfam, hr, eb, eT, ed, ey⟩ :=
    hF g l _ K₀ C hg hl hl2 (by omega) dvd_rfl hfin hζ ⟨Ω, hdom⟩
  obtain ⟨z, rfl⟩ := (hstd.rng.2 Ω).2 ⟨hΩ.1, by simp⟩
  have hR := localizedIntegers_le_integers ι.toRingHom K₀ hb
  have hT (w) : w ∈ Φ.T ↔ Z w ∈ C.domain := Set.ext_iff.1 eT w
  obtain ⟨eyz, eaz⟩ := ey z ((hT z).2 hdom)
  have hint (P) := (sameResidue_aeval hR (u := C.normalise (thetaSeries 16 (Z z) 0))
    (fun a => .refl ((pi_norm_le_iff_of_nonempty _).1 hθ.le a)) P).1
  have hz : IsIntegralPoint Φ ι.toRingHom z :=
    ⟨(hT z).2 hdom, eb ▸ hb, eyz ▸ fun i => hint _, by rwa [ed, eyz]⟩
  refine ⟨K₀, _, Φ, Z, z, hstd, hfam, fun ζ h => hζ ζ (by simp [pow_mul, h]), hr, rfl, hz, fun w => ?_⟩
  rw [Series.inDisc_iff hz (eaz ▸ hint _), eyz, eaz, and_congr_right (sameReduction_null _ hp hΩ),
    sameReduction_iff_normalise hR hθ hdom.2.1]
  constructor
  · rintro ⟨hw, h⟩
    rw [(ey w hw).1, (ey w hw).2] at h
    rw [hT] at hw
    refine ⟨hw.1, hw.2.1, fun a => ?_⟩
    rw [Series.normalise_eq hdom, Series.normalise_eq hw]
    exact ((sameResidue_aeval hR h.2 _).inv hd).mul (sameResidue_eval₂ hR h.2 h.1 _)
  · rintro ⟨hw, he, h⟩
    have hy (i) := sameResidue_aeval hR h (C.t i)
    replace hw := (hT w).2 ⟨hw, he, ne_zero_of_norm_eq_one ((sameResidue_aeval hR hy C.d).norm_eq hd)⟩
    rw [(ey w hw).1, (ey w hw).2]
    exact ⟨hw, sameResidue_aeval hR h _, hy⟩

end MainClauses.AnabelianReciprocity.ProP.Family
