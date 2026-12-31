import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.MaximumPrinciple
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Part02
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section ExpansionAlgebraicity
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem norm_le_of_hasSum_of_norm_le {ι : Type} {f : ι → ℂ_[l]} {L : ℂ_[l]} (hf : HasSum f L) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ i, ‖f i‖ ≤ C) : ‖L‖ ≤ C := by
  have ht := hf
  rw [HasSum, SummationFilter.unconditional_filter] at ht
  exact le_of_tendsto ht.norm (Filter.Eventually.of_forall fun s =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC0 (fun i _ => hC i))

theorem algebraicityOfEchelonSum_tail {ι : Type} {f : ι → ℂ_[l]} {L : ℂ_[l]} (hf : HasSum f L) (S : Finset ι) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hS : ∀ i ∉ S, ‖f i‖ ≤ δ) : ‖L - ∑ i ∈ S, f i‖ ≤ δ := by
  have h1 : HasSum (fun i => if i ∈ S then f i else 0) (∑ i ∈ S, f i) := by
    have : HasSum (fun i => if i ∈ S then f i else 0) (∑ i ∈ S, (if i ∈ S then f i else 0)) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by simp [hi])
    have heq : ∑ i ∈ S, (if i ∈ S then f i else 0) = ∑ i ∈ S, f i :=
      Finset.sum_congr rfl (fun i hi => by rw [if_pos hi])
    rw [heq] at this
    exact this
  refine norm_le_of_hasSum_of_norm_le (hf.sub h1) hδ0 (fun i => ?_)
  by_cases hi : i ∈ S
  · simp [hi, hδ0]
  · simp only [hi, if_false, sub_zero]; exact hS i hi

theorem norm_expansion_mul_le (h0 : L0) (X : DiscExpansionDatum M k τ r) (g y : F) {B δ : ℝ} (hB0 : 0 ≤ B) (hδ0 : 0 ≤ δ)
    (hg : ∀ j n, ‖X.e g j n‖ ≤ B) (hy : ∀ j n, ‖X.e y j n‖ ≤ δ) : ∀ j n, ‖X.e (g * y) j n‖ ≤ B * δ :=
  fun j n => norm_le_of_hasSum_of_norm_le (hasSum_expansion_mul h0 (ul_padicComplex l) X g y j n) (mul_nonneg hB0 hδ0)
    (fun i => by rw [norm_mul]; exact mul_le_mul (hg j i) (hy j (n - i)) (norm_nonneg _) hB0)

theorem algebraicityOfEchelonSum_ev (h2 : M2) (X : DiscExpansionDatum M k τ r) (Q : HPlace Ω F) (hQ : ∀ j, ¬ M.PlaceReducesTo₂ Q (X.w j)) (h : F)
    (hA : IsRegularOffDiscs X h) (hle : ∀ j n, ‖X.e h j n‖ ≤ 1) : ∃ c : b.O, Val Q h c.1 := by
  have hV : ∀ i, h ∈ M.V i := fun i => by
    obtain ⟨j, hj⟩ := maximumPrincipleOffDiscs_comp X i
    rw [← hj]; exact ((X.xp.2 h).2.2 j).1.mpr (hle j)
  obtain ⟨w, hw⟩ := (h2 l Ω κ F b M).2.1 Q
  have hwj : ∀ j, X.w j ≠ w := fun j hj => hQ j (hj ▸ hw)
  have hreg : ∀ Q', M.PlaceReducesTo₂ Q' w → h ∈ Q'.1 := fun Q' hQ' => by
    by_contra hq
    obtain ⟨j, hj⟩ := hA Q' hq
    exact maximumPrincipleOffDiscs_off h2 X w hwj Q' hQ' j hj
  obtain ⟨c, -, hc⟩ := ((h2 l Ω κ F b M).2.2 w).2.2 h hreg (fun w' _ => hV w'.1)
  obtain ⟨c', hc', -⟩ := hc Q hw
  exact ⟨c', hc'⟩

theorem place_valuation_algebraMap_eq_one₁₅ (Q : HPlace Ω F) (z : Ω) (hz : z ≠ 0) : Q.1.valuation (algebraMap Ω F z) = 1 := by
  have h1 : algebraMap Ω F z ∈ Q.1 := Q.2.1 z
  have h2 : (algebraMap Ω F z)⁻¹ ∈ Q.1 := by rw [← map_inv₀]; exact Q.2.1 _
  have hne : algebraMap Ω F z ≠ 0 := fun h0 => hz ((map_eq_zero_iff _ (algebraMap Ω F).injective).mp h0)
  have hunit : IsUnit (⟨_, h1⟩ : Q.1) :=
    ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (mul_inv_cancel₀ hne), Subtype.ext (inv_mul_cancel₀ hne)⟩, rfl⟩
  exact (Q.1.valuation_eq_one_iff _).mp hunit

theorem place_value_unique₂ (Q : HPlace Ω F) (h : F) (c c' : Ω) (h1 : Val Q h c) (h2 : Val Q h c') : c = c' := by
  by_contra hne
  have hv : Q.1.valuation (algebraMap Ω F (c' - c)) < 1 := by
    have : algebraMap Ω F (c' - c) = (h - algebraMap Ω F c) - (h - algebraMap Ω F c') := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  rw [place_valuation_algebraMap_eq_one₁₅ Q _ (sub_ne_zero.mpr (Ne.symm hne))] at hv
  exact lt_irrefl _ hv

theorem padicComplex_norm_prime₉ : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have h : ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) := by simp
  rw [← h, PadicComplex.norm_extends', Padic.norm_p]

theorem algebraicityOfEchelonSum_val_le (h0 : L0) (h2 : M2) (X : DiscExpansionDatum M k τ r) (Q : HPlace Ω F) (hQ : ∀ j, ¬ M.PlaceReducesTo₂ Q (X.w j))
    (h : F) (hA : IsRegularOffDiscs X h) (c : Ω) (hc : Val Q h c) (π : Ω) (hπ : π ≠ 0)
    (hle : ∀ j n, ‖X.e h j n‖ ≤ ‖b.j π‖) : ‖b.j c‖ ≤ ‖b.j π‖ := by
  have hpn : 0 < ‖b.j π‖ := norm_pos_iff.mpr ((map_ne_zero b.j).mpr hπ)
  have hle' : ∀ j n, ‖X.e (algebraMap Ω F π⁻¹ * h) j n‖ ≤ 1 := by
    intro j n
    rw [echelonSpanning_smul h0, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ hpn, mul_one]
    exact hle j n
  obtain ⟨c1, hc1⟩ := algebraicityOfEchelonSum_ev h2 X Q hQ _ (isRegularOffDiscs_smul X _ hA) hle'
  have hv : Val Q (algebraMap Ω F π⁻¹ * h) (π⁻¹ * c) := by
    show Q.1.valuation (algebraMap Ω F π⁻¹ * h - algebraMap Ω F (π⁻¹ * c)) < 1
    rw [map_mul, ← mul_sub, map_mul, place_valuation_algebraMap_eq_one₁₅ Q _ (inv_ne_zero hπ), one_mul]
    exact hc
  have he := place_value_unique₂ Q _ _ _ hv hc1
  have hc1O : ‖b.j c1.1‖ ≤ 1 := (b.ok.2.2.1 c1.1).mp c1.2
  rw [← he, map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ hpn, mul_one] at hc1O
  exact hc1O

theorem algebraicityOfEchelonSum_val_tiltedEllipticCover (h0 : L0) (h2 : M2) (X : DiscExpansionDatum M k τ r) (Q : HPlace Ω F) (hQ : ∀ j, ¬ M.PlaceReducesTo₂ Q (X.w j))
    (h : F) (hA : IsRegularOffDiscs X h) : ∃ c : Ω, Val Q h c := by
  obtain ⟨⟨B, hB⟩, -⟩ := echelonSpanning_dec h0 X h
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B hl
  have hl0 : (l : Ω) ≠ 0 := by
    intro h0'
    have := congrArg b.j h0'
    rw [map_natCast, map_zero] at this
    exact (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero) this
  set π : Ω := ((l : Ω) ^ m)⁻¹ with hπdef
  have hπ : π ≠ 0 := inv_ne_zero (pow_ne_zero _ hl0)
  have hnπ : ‖b.j π‖ = (l : ℝ) ^ m := by
    rw [hπdef, map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, padicComplex_norm_prime₉, inv_pow, inv_inv]
  have hpn : 0 < ‖b.j π‖ := norm_pos_iff.mpr ((map_ne_zero b.j).mpr hπ)
  have hle' : ∀ j n, ‖X.e (algebraMap Ω F π⁻¹ * h) j n‖ ≤ 1 := by
    intro j n
    rw [echelonSpanning_smul h0, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ hpn, mul_one, hnπ]
    exact (hB j n).trans hm.le
  obtain ⟨c1, hc1⟩ := algebraicityOfEchelonSum_ev h2 X Q hQ _ (isRegularOffDiscs_smul X _ hA) hle'
  refine ⟨π * c1.1, ?_⟩
  show Q.1.valuation (h - algebraMap Ω F (π * c1.1)) < 1
  have : h - algebraMap Ω F (π * c1.1) = algebraMap Ω F π * (algebraMap Ω F π⁻¹ * h - algebraMap Ω F c1.1) := by
    rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hπ, map_one, one_mul, map_mul]
  rw [this, map_mul, place_valuation_algebraMap_eq_one₁₅ Q _ hπ, one_mul]
  exact hc1

theorem exists_isRegularOffDiscs_valuation_mul_eq_one (h2 : M2) (X : DiscExpansionDatum M k τ r) (a : F) (Q : HPlace Ω F) (hQ : ∀ j, ¬ M.PlaceReducesTo₂ Q (X.w j))
    (haQ : a ∉ Q.1) :
    ∃ g : F, IsRegularOffDiscs X g ∧ IsRegularOffDiscs X (g * a) ∧ Q.1.valuation (g * a) = 1 ∧ Q.1.valuation g < 1 := by
  haveI : IsAlgClosed Ω := b.ok.1.1
  have hF : IsFunField Ω F := M.ff.1
  obtain ⟨-, hu, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨gen, -, hRR⟩ := riemannRoch_exists_section_basePointFree hF
  have ha0 : a ≠ 0 := fun h => haQ (h ▸ zero_mem _)
  obtain ⟨Ea, hEa⟩ := hdiv a ha0
  obtain ⟨Qs, hQs⟩ := ((h2 l Ω κ F b M).2.2 (X.w 0)).1
  let off : HPlace Ω F → Prop := fun V => (∀ j, ¬ M.PlaceReducesTo₂ V (X.w j)) ∧ Ea V < 0
  let Z : HDiv Ω F := -(Finsupp.filter off Ea)
  have hZ : ∀ V, Z V = if off V then -Ea V else 0 := by
    intro V
    simp only [Z, Finsupp.neg_apply, Finsupp.filter_apply]
    split_ifs <;> simp
  let N : ℕ := (2 * (gen : ℤ) + Z.deg).toNat
  let D : HDiv Ω F := Finsupp.single Qs (N : ℤ) - Z
  have hdeg : 2 * (gen : ℤ) ≤ D.deg := by
    simp only [D]
    rw [divisor_deg_sub₄, divisor_deg_single₃, hdeg1 Qs]
    have := Int.self_le_toNat (2 * (gen : ℤ) + Z.deg)
    push_cast
    omega
  obtain ⟨g, E, ⟨hg0, hE⟩, hED, hEQ⟩ := hRR D hdeg Q
  have hval : ∀ (x : F) (Ex : HDiv Ω F), IsDivOf Ω F x Ex → ∀ V, (0 ≤ Ex V ↔ x ∈ V.1) := by
    intro x Ex hx V
    obtain ⟨t, ht⟩ := hu V
    rw [← V.1.valuation_le_one_iff, hx V t ht]
    have := valuation_zpow_le_zpow_iff_of_isUnif₂ ht (Ex V) 0
    rw [zpow_zero] at this
    exact this.symm
  have hoffP : ∀ V, (∀ j, ¬ M.PlaceReducesTo₂ V (X.w j)) → Qs ≠ V := fun V hV h => hV 0 (h ▸ hQs)
  have hDoff : ∀ V, (∀ j, ¬ M.PlaceReducesTo₂ V (X.w j)) → D V = -Z V := by
    intro V hV
    simp only [D, Finsupp.sub_apply, Finsupp.single_apply, if_neg (hoffP V hV), zero_sub]
  have hEge : ∀ V, (∀ j, ¬ M.PlaceReducesTo₂ V (X.w j)) → Z V ≤ E V := by
    intro V hV
    have := Finsupp.le_def.mp hED V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at this
    rw [hDoff V hV] at this
    linarith
  have hZ0 : ∀ V, 0 ≤ Z V := by
    intro V
    rw [hZ]
    split_ifs with h
    · linarith [h.2]
    · exact le_refl _
  have hEaQ : Ea Q < 0 := by
    by_contra hge
    push_neg at hge
    exact haQ ((hval a Ea hEa Q).mp hge)
  have hDQ : D Q = Ea Q := by rw [hDoff Q hQ, hZ, if_pos ⟨hQ, hEaQ⟩, neg_neg]
  have hEQ' : E Q = -Ea Q := by
    have := hEQ
    rw [Finsupp.add_apply, hDQ] at this
    linarith
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro P hP
    by_contra hno
    push_neg at hno
    exact hP ((hval g E hE P).mp (le_trans (hZ0 P) (hEge P hno)))
  · have hEga : IsDivOf Ω F (g * a) (E + Ea) := fun V t ht => by
      rw [map_mul, hE V t ht, hEa V t ht, ← zpow_add₀ (valuation_ne_zero_of_isUnif₄ ht), Finsupp.add_apply]
    intro P hP
    by_contra hno
    push_neg at hno
    apply hP
    apply (hval _ _ hEga P).mp
    rw [Finsupp.add_apply]
    have h1 := hEge P hno
    rw [hZ] at h1
    by_cases hoff : off P
    · rw [if_pos hoff] at h1; linarith
    · rw [if_neg hoff] at h1
      have : 0 ≤ Ea P := by
        by_contra hlt
        push_neg at hlt
        exact hoff ⟨hno, hlt⟩
      linarith
  · obtain ⟨t, ht⟩ := hu Q
    rw [map_mul, hE Q t ht, hEa Q t ht, ← zpow_add₀ (valuation_ne_zero_of_isUnif₄ ht), hEQ', neg_add_cancel, zpow_zero]
  · obtain ⟨t, ht⟩ := hu Q
    have := valuation_zpow_le_zpow_iff_of_isUnif₂ ht 0 (E Q)
    rw [zpow_zero] at this
    rw [hE Q t ht]
    exact lt_of_not_ge (fun hge => by have := this.mp hge; linarith)

end ExpansionAlgebraicity

theorem echelonSumRegularOffDiscs_isAwayFromConstantTerms (h0 : L0) (h2 : M2) : EchelonSumRegularOffDiscs := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X Γ fn hEc a hS
  have h := hEc.1
  by_contra hnA
  obtain ⟨Q, haQ, hQ⟩ : ∃ Q : HPlace Ω F, a ∉ Q.1 ∧ ∀ j, ¬ M.PlaceReducesTo₂ Q (X.w j) := by
    unfold IsRegularOffDiscs at hnA
    push_neg at hnA
    exact hnA
  obtain ⟨g, hgA, hgaA, hga1, hg1⟩ := exists_isRegularOffDiscs_valuation_mul_eq_one h2 X a Q hQ haQ
  obtain ⟨cs, hcs⟩ := algebraicityOfEchelonSum_val_tiltedEllipticCover h0 h2 X Q hQ (g * a) hgaA
  have hcs0 : cs ≠ 0 := by
    intro h0'
    have hv : Q.1.valuation (g * a - algebraMap Ω F cs) < 1 := hcs
    rw [h0', map_zero, sub_zero, hga1] at hv
    exact lt_irrefl _ hv
  obtain ⟨k', hk'⟩ := echelonSpanning_alg X a
  obtain ⟨c0, hc0⟩ : ∃ c0 : Ω, b.j c0 = X.e a 0 0 := ⟨_, (hk' 0 0).choose_spec.1⟩
  have hcp' : ∀ p : PolarIndex r, ∃ c : Ω, b.j c = po (X.e a) p := fun p => ⟨_, (hk' p.1 _).choose_spec.1⟩
  choose cp hcp using hcp'
  obtain ⟨⟨Bg, hBg⟩, -⟩ := echelonSpanning_dec h0 X g
  have hB : 0 < max Bg 0 + 1 := by have := le_max_right Bg 0; linarith
  have hBg' : ∀ j n, ‖X.e g j n‖ ≤ max Bg 0 + 1 := fun j n => by
    have := le_max_left Bg 0; linarith [hBg j n]
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hρ0 : 0 < ‖b.j cs‖ := norm_pos_iff.mpr ((map_ne_zero b.j).mpr hcs0)
  have hδ0 : 0 < ‖b.j cs‖ / (l * (max Bg 0 + 1)) := by positivity
  have hdec : ∀ ε > 0, ∃ N : ℕ, ∀ p : PolarIndex r, N ≤ p.2 → ‖po (X.e a) p‖ < ε := by
    intro ε hε
    have ht := (echelonSpanning_dec h0 X a).2
    have hj : ∀ j, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ‖X.e a j (-((m : ℤ) + 1))‖ < ε := by
      intro j
      have hev := (ht j).eventually (Metric.ball_mem_nhds 0 hε)
      rw [Filter.eventually_atBot] at hev
      obtain ⟨i0, hi0⟩ := hev
      refine ⟨(-i0).toNat, fun m hm => ?_⟩
      have hb := hi0 (-((m : ℤ) + 1)) (by omega)
      simpa [Metric.mem_ball, dist_zero_right] using hb
    choose Nj hNj using hj
    exact ⟨Finset.univ.sup Nj, fun p hp => hNj p.1 p.2 (le_trans (Finset.le_sup (Finset.mem_univ _)) hp)⟩
  obtain ⟨N, hN⟩ := hdec _ hδ0
  have hxA : IsRegularOffDiscs X (algebraMap Ω F c0 + ∑ p ∈ Finset.univ ×ˢ Finset.range N, algebraMap Ω F (cp p) * fn p) :=
    (isRegularOffDiscs_iff X _).mpr fun P hP => add_mem ((isRegularOffDiscs_iff X _).mp (isRegularOffDiscs_const X c0) P hP)
      ((isRegularOffDiscs_iff X _).mp (isRegularOffDiscs_sum X _ _ (fun p _ => isRegularOffDiscs_smul X _ (h.1 p))) P hP)
  set xS := algebraMap Ω F c0 + ∑ p ∈ Finset.univ ×ˢ Finset.range N, algebraMap Ω F (cp p) * fn p with hxS
  have hexS : ∀ j n, X.e (a - xS) j n = (X.e a j n - if n = 0 then X.e a 0 0 else 0) -
      ∑ p ∈ Finset.univ ×ˢ Finset.range N, po (X.e a) p * X.e (fn p) j n := by
    intro j n
    simp only [hxS, echelonSpanning_sub h0, echelonSpanning_add h0, echelonSpanning_sum h0, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
      echelonSpanning_smul h0, hcp, X.xp.1, hc0]
    ring
  have hsm : ∀ j n, ‖X.e (a - xS) j n‖ ≤ ‖b.j cs‖ / (l * (max Bg 0 + 1)) := by
    intro j n
    rw [hexS]
    refine algebraicityOfEchelonSum_tail (hS j n) _ hδ0.le (fun p hp => ?_)
    rw [norm_mul]
    have hp2 : N ≤ p.2 := by
      by_contra hlt
      push_neg at hlt
      exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hlt⟩)
    calc ‖po (X.e a) p‖ * ‖X.e (fn p) j n‖ ≤ (‖b.j cs‖ / (l * (max Bg 0 + 1))) * 1 :=
          mul_le_mul (hN p hp2).le (h.2.2.2.2.2.1 p j n) (norm_nonneg _) hδ0.le
      _ = _ := mul_one _
  have hhA : IsRegularOffDiscs X (g * (a - xS)) := by
    rw [mul_sub]; exact isRegularOffDiscs_sub X hgaA (isRegularOffDiscs_mul X hgA hxA)
  have hhb := norm_expansion_mul_le h0 X g (a - xS) hB.le hδ0.le hBg' hsm
  have hxQ : xS ∈ Q.1 := by
    by_contra hq
    obtain ⟨j, hj⟩ := hxA Q hq
    exact hQ j hj
  have hgxQ : Q.1.valuation (g * xS) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((Q.1.valuation_le_one_iff _).mpr hxQ)) hg1
  have hvh : Val Q (g * (a - xS)) cs := by
    show Q.1.valuation (g * (a - xS) - algebraMap Ω F cs) < 1
    have : g * (a - xS) - algebraMap Ω F cs = (g * a - algebraMap Ω F cs) - g * xS := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hcs hgxQ)
  have hl0 : (l : Ω) ≠ 0 := by
    intro h0'
    have := congrArg b.j h0'
    rw [map_natCast, map_zero] at this
    exact (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero) this
  have hlr : (l : ℝ) ≠ 0 := by positivity
  have hnπ : ‖b.j (cs * (l : Ω))‖ = ‖b.j cs‖ / l := by
    rw [map_mul, map_natCast, norm_mul, padicComplex_norm_prime₉, div_eq_mul_inv]
  have hle := algebraicityOfEchelonSum_val_le h0 h2 X Q hQ _ hhA cs hvh (cs * (l : Ω)) (mul_ne_zero hcs0 hl0) (fun j n => by
    rw [hnπ]
    calc ‖X.e (g * (a - xS)) j n‖ ≤ (max Bg 0 + 1) * (‖b.j cs‖ / (l * (max Bg 0 + 1))) := hhb j n
      _ = ‖b.j cs‖ / l := by field_simp)
  rw [hnπ] at hle
  have : ‖b.j cs‖ / l < ‖b.j cs‖ := div_lt_self hρ0 hl
  linarith
end PadicSections.G.LocalCurveModels
