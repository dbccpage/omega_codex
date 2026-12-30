import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part14

noncomputable section
open Classical
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N.Pf
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem gauss_add_of_valuation_lt_one {s y : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b s V) (hy : V.valuation y < 1) : LiesOverGaussPoint₂ b (s + y) V := by
  refine ⟨h.1, fun a ha => ?_⟩
  have := h.2 a ha
  rw [add_sub_right_comm, Valuation.map_add_eq_of_lt_left _ (by rw [this]; exact hy), this]
theorem valuation_eq_one_of_gauss₂ {s : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b s V) : V.valuation s = 1 := by
  simpa using h.2 0 b.O.zero_mem
theorem valuation_algebraMap_mul_inv_lt_one {s : F} {c : Ω} (hc : ‖b.j c‖ < 1) {V : ValuationSubring F} (h : ∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O)
    (hs : V.valuation s = 1) : V.valuation (algebraMap Ω F c * s⁻¹) < 1 := by
  rw [map_mul, map_inv₀, hs, inv_one, mul_one]; exact (valuation_algebraMap_lt_one_iff_norm_lt_one h c).2 hc
theorem valuation_lt_one_of_gauss_add_inv {s : F} (s0 : s ≠ 0) {c : Ω} (hc : ‖b.j c‖ < 1) {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b (s + algebraMap Ω F c * s⁻¹) V)
    (hA : ¬ LiesOverGaussPoint₂ b s V) : V.valuation s < 1 ∧ V.valuation (algebraMap Ω F c * s⁻¹) = 1 := by
  have h1 := valuation_eq_one_of_gauss₂ h
  have hs : s ∈ V := mem_valuationSubring_of_mul_mem_of_add_mem V (by rw [mul_left_comm, mul_inv_cancel₀ s0, mul_one]; exact (h.1 c).2 ((b.ok.2.2.1 c).2 hc.le))
    ((V.valuation_le_one_iff _).1 h1.le)
  have h2 : V.valuation s < 1 := by
    refine lt_of_le_of_ne ((V.valuation_le_one_iff _).2 hs) fun e => hA ?_
    have := gauss_add_of_valuation_lt_one h (y := -(algebraMap Ω F c * s⁻¹)) (by rw [Valuation.map_neg]; exact valuation_algebraMap_mul_inv_lt_one hc h.1 e)
    rwa [add_neg_cancel_right] at this
  refine ⟨h2, ?_⟩
  have := valuation_eq_one_of_gauss₂ (gauss_add_of_valuation_lt_one h (y := -s) (by rw [Valuation.map_neg]; exact h2))
  rwa [add_neg_cancel_comm] at this
theorem mem_place_of_val {K L : Type} [Field K] [Field L] [Algebra K L] {W : HPlace K L} {f : L} {c : K} (h : Val W f c) : f ∈ W.1 := by
  have := add_mem ((W.1.valuation_le_one_iff _).1 (le_of_lt h)) (W.2.1 c)
  rwa [sub_add_cancel] at this
theorem zpow_valuation_injective_of_isUnif {K L : Type} [Field K] [Field L] [Algebra K L] {W : HPlace K L} {p : L} (hp : IsUnif W p) {m n : ℤ}
    (h : W.1.valuation p ^ m = W.1.valuation p ^ n) : m = n :=
  le_antisymm ((valuation_zpow_le_zpow_iff_of_isUnif₂ hp _ _).1 h.ge) ((valuation_zpow_le_zpow_iff_of_isUnif₂ hp _ _).1 h.le)
theorem exists_model_node_isUnif_pair (M : GaussModel b F) (w : M.SpecialFibrePlace) (hw : IsUnif w.2 (M.red w.1 M.t)) : ∃ (M' : GaussModel b F) (w₀ w₁ : M'.SpecialFibrePlace) (s : F) (c : Ω),
    c ≠ 0 ∧ ‖b.j c‖ < 1 ∧ M'.V w₀.1 = M.V w.1 ∧ (∀ x, M'.red w₀.1 x ∈ w₀.2.1 ↔ M.red w.1 x ∈ w.2.1) ∧ w₀.1 ≠ w₁.1 ∧
    (∀ w', M'.SameChartValues w₀ w' ↔ w' = w₀ ∨ w' = w₁) ∧ IsUnif w₀.2 (M'.red _ s) ∧ IsUnif w₁.2 (M'.red _ (c • s⁻¹)) ∧
    ∀ Q, M'.PlaceReducesTo₂ Q w₀ → s ∈ Q.1 ∧ s⁻¹ ∈ Q.1 := by
  have : IsAlgClosed Ω := b.ok.1.1
  have : IsAlgClosed κ := b.ok.1.2.1
  have hF := M.ff.1
  obtain ⟨u, d, N, d0, d1, uV, u1, u0, uP, uB⟩ := exists_mem_valuationSubrings_of_annulus M w hw.1
  obtain ⟨c, hcd⟩ := IsAlgClosed.exists_pow_nat_eq d (Nat.succ_pos N)
  have c0 : c ≠ 0 := by rintro rfl; exact d0 (by rw [← hcd]; simp)
  have c1 : ‖b.j c‖ < 1 := by
    rw [← hcd, map_pow, norm_pow] at d1
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero N)).1 d1
  have cO : c ∈ b.O := (b.ok.2.2.1 c).2 c1.le
  have cF : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).2 c0
  have s0 := IntegralClosureSubalgebra.t_ne M
  have gM := M.ff.2.2.2
  have g0 := IntegralClosureSubalgebra.gs M w.1
  generalize M.t = s at *
  set y := algebraMap Ω F c * s⁻¹ with hy
  have g1 : LiesOverGaussPoint₂ b (s + y) (M.V w.1) := gauss_add_of_valuation_lt_one g0 (valuation_algebraMap_mul_inv_lt_one c1 g0.1 (valuation_eq_one_of_gauss₂ g0))
  obtain ⟨M', ht, -⟩ := ((hM0 l Ω F).2 κ b).2.2 (s + y) hF (GaussValuationTranscendence.transcendental_of_Gs₂ hF g1)
  obtain ⟨i₀, hi₀⟩ := (M'.ff.2.2.2 (M.V w.1)).1 (by rw [ht]; exact g1)
  obtain ⟨W₀, hW⟩ := red_mem_val_isUnif_transfer M M' w i₀ hi₀
  have gs' : ∀ j, LiesOverGaussPoint₂ b (s + y) (M'.V j) := fun j => ht ▸ IntegralClosureSubalgebra.gs M' j
  have hB := fun j => valuation_lt_one_of_gauss_add_inv s0 c1 (gs' j)
  have le1 : ∀ {j} {x : F}, (M'.V j).valuation x ≤ 1 → x ∈ M'.V j := fun h => (ValuationSubring.valuation_le_one_iff _ _).1 h
  have rA : ∀ j, LiesOverGaussPoint₂ b s (M'.V j) → M'.red j M'.t = M'.red j s := fun j h => by
    have k := valuation_algebraMap_mul_inv_lt_one c1 h.1 (valuation_eq_one_of_gauss₂ h)
    rw [ht, ZeroSetFiniteness.red_add M' (le1 (valuation_eq_one_of_gauss₂ h).le) (le1 k.le), gaussModel_red_eq_zero_of_valuation_lt_one M' j (le1 k.le) k, add_zero]
  have rB : ∀ j, ¬ LiesOverGaussPoint₂ b s (M'.V j) → M'.red j M'.t = M'.red j y := fun j h => by
    obtain ⟨k, k'⟩ := hB j h
    rw [ht, ZeroSetFiniteness.red_add M' (le1 k.le) (le1 k'.le), gaussModel_red_eq_zero_of_valuation_lt_one M' j (le1 k.le) k, zero_add]
  have A0 : LiesOverGaussPoint₂ b s (M'.V i₀) := hi₀ ▸ g0
  have U0 : IsUnif W₀ (M'.red i₀ s) := (hW s).2.2.2 hw
  have V0 : Val W₀ (M'.red i₀ M'.t) 0 := by rw [rA _ A0]; exact DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.2 U0.1
  set w₀ : M'.SpecialFibrePlace := ⟨i₀, W₀⟩ with hw₀
  have tI : M'.t ∈ IntegralOverChart b (M'.ch w₀) := by
    have : M'.ch w₀ = M'.t := if_pos (mem_place_of_val V0)
    rw [this]; exact IntegralClosureSubalgebra.mem_u _
  have cls : ∀ w', M'.SameChartValues w₀ w' → Val w'.2 (M'.red w'.1 M'.t) 0 := fun w' h => by
    obtain ⟨e, h1, h2⟩ := h _ tI
    rwa [ReductionValueUniqueness.val_uniq h1 V0] at h2
  have hQ : ∀ Q, M'.PlaceReducesTo₂ Q w₀ → s ∈ Q.1 ∧ s⁻¹ ∈ Q.1 := fun Q h => by
    obtain ⟨e, h1, -⟩ := h _ tI
    have k := mem_place_of_val h1
    rw [ht] at k
    have k1 : s ∈ Q.1 := mem_valuationSubring_of_mul_mem_of_add_mem Q.1 (by rw [hy, mul_left_comm, mul_inv_cancel₀ s0, mul_one]; exact Q.2.1 c) k
    have k2 := mul_mem (Q.2.1 c⁻¹) (sub_mem k k1)
    rw [add_sub_cancel_left, hy, map_inv₀, inv_mul_cancel_left₀ cF] at k2
    exact ⟨k1, k2⟩
  have uV' : ∀ j, u ∈ M'.V j := fun j => by
    by_cases h : LiesOverGaussPoint₂ b s (M'.V j)
    · obtain ⟨k, hk⟩ := (gM _).1 h
      exact hk ▸ uV k
    · obtain ⟨k, k'⟩ := hB j h
      refine uB _ (fun a ha => ((gs' j).1 a).2 ha) (le1 k.le) ?_
      have := mul_mem (((gs' j).1 c).2 cO) (pow_mem (le1 k'.le) N)
      rwa [mul_pow, ← mul_assoc, ← pow_succ', ← map_pow, hcd] at this
  obtain ⟨heq, -, h2⟩ := hM2 l Ω κ F b M'
  obtain ⟨e, he, -⟩ := (h2 w₀).2.2 u (fun Q h => uP Q (hQ Q h).1 (hQ Q h).2) fun w' _ => uV' _
  obtain rfl : e = 1 := ReductionValueUniqueness.val_uniq (he w₀ (heq.refl _)) (((hW u).2.1 1).2 u1)
  have oA : ∀ w', M'.SameChartValues w₀ w' → LiesOverGaussPoint₂ b s (M'.V w'.1) → w' = w₀ := fun w' hs h => by
    obtain ⟨k, hk⟩ := (gM _).1 h
    obtain ⟨Z, hZ⟩ := red_mem_val_isUnif_transfer M' M w' k hk
    have e : (⟨k, Z⟩ : M.SpecialFibrePlace) = w := by
      by_contra hne
      have k1 := u0 ⟨k, Z⟩ hne (((hZ s).2.1 0).2 (rA _ h ▸ cls w' hs))
      exact one_ne_zero (ReductionValueUniqueness.val_uniq (he w' hs) (((hZ u).2.1 0).1 k1))
    subst e
    exact place_eq_of_V_eq_of_red_mem_iff M' w' w₀ (hk.symm.trans hi₀.symm) fun x => (hZ x).1.symm.trans (hW x).1.symm
  set c' : Fin M'.n → Ω := fun j => if LiesOverGaussPoint₂ b s (M'.V j) then 1 else c with hc'
  have ne : ∀ j, M'.red j (algebraMap Ω F (c' j) * s⁻¹) ≠ 0 := fun j => by
    refine red_ne_zero_of_valuation_eq_one M' j ?_
    by_cases h : LiesOverGaussPoint₂ b s (M'.V j)
    · simp [hc', h, valuation_eq_one_of_gauss₂ h]
    · simp only [hc', if_neg h]; exact (hB j h).2
  choose D' hD' using fun j => (PadicSections.V.CBaseT_base κ (M'.Fb j) (M'.rd j).1).2.2.1 _ (ne j)
  obtain ⟨E, hE⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.2.1 _ (inv_ne_zero s0)
  have h := hCn l Ω κ F b M' s⁻¹ E c' D' w₀ ⟨inv_ne_zero s0, hE⟩ fun j => ⟨ne j, hD' j⟩
  have hL : (E.sum fun Q m => if M'.PlaceReducesTo₂ Q w₀ then m else 0) = 0 := by
    refine Finset.sum_eq_zero fun Q _ => ?_
    beta_reduce
    split_ifs with hO
    · obtain ⟨p, hp⟩ := ZeroSetFiniteness.unif_ex hF Q
      refine zpow_valuation_injective_of_isUnif hp ?_
      rw [← hE Q p hp, zpow_zero]
      exact ReductionAddSub.v1_of_mul Q (hQ Q hO).2 (hQ Q hO).1 (inv_mul_cancel₀ s0)
    · rfl
  have hR : (∑ i, (D' i).sum fun W m => if M'.SameChartValues w₀ ⟨i, W⟩ then m else 0) =
      ∑ x ∈ Finset.univ.sigma fun i => (D' i).support, if M'.SameChartValues w₀ x then D' x.1 x.2 else 0 := by
    rw [Finset.sum_sigma]; rfl
  rw [hL, hR] at h
  have dB : ∀ j, ¬ LiesOverGaussPoint₂ b s (M'.V j) → IsDivOf κ (M'.Fb j) (M'.red j y) (D' j) := fun j hj => by
    have := hD' j
    simp only [hc', if_neg hj] at this
    exact this
  obtain ⟨w₁, n1, f1, hS⟩ := exists_second_point_of_sum_ite_eq_zero _ (M'.SameChartValues w₀) (fun x => D' x.1 x.2) w₀ (heq.refl _) (by
      have := hD' i₀ W₀ _ U0
      simp only [hc', if_pos A0, map_one, one_mul] at this
      rw [ReductionValueUniqueness.red_inv M' (le1 (valuation_eq_one_of_gauss₂ A0).le) (le1 (by rw [map_inv₀, valuation_eq_one_of_gauss₂ A0, inv_one])) s0, map_inv₀, ← zpow_neg_one] at this
      exact (zpow_valuation_injective_of_isUnif U0 this).symm)
    (fun x hs hn => by
      have hj : ¬ LiesOverGaussPoint₂ b s (M'.V x.1) := fun k => hn (oA x hs k)
      obtain ⟨p, hp⟩ := ZeroSetFiniteness.unif_ex (M'.rd x.1).1 x.2
      exact (DivisorOfZerosDegree.lt_iff (dB _ hj) hp).1 (DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.1 (rB _ hj ▸ cls x hs)))
    (fun x hx => Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finsupp.mem_support_iff.2 hx⟩) h.symm
  have hj : ¬ LiesOverGaussPoint₂ b s (M'.V w₁.1) := fun k => n1 (oA w₁ ((hS _).2 (Or.inr rfl)) k)
  refine ⟨M', w₀, w₁, s, c, c0, c1, hi₀, fun x => (hW x).1, fun e => hj (e ▸ A0), hS, U0, ?_, hQ⟩
  obtain ⟨p, hp⟩ := ZeroSetFiniteness.unif_ex (M'.rd w₁.1).1 w₁.2
  have k := dB _ hj w₁.2 p hp
  rw [show D' w₁.1 w₁.2 = 1 from f1, zpow_one] at k
  rw [Algebra.smul_def]
  exact ⟨by rw [k]; exact hp.1, fun z hz => by rw [k]; exact hp.2 z hz⟩
theorem rim_holds : RimStatement := by
  intro l _ Ω κ F _ _ _ _ b M w
  have : IsAlgClosed κ := b.ok.1.2.1
  have hF := (M.rd w.1).1
  obtain ⟨p, hp⟩ := ZeroSetFiniteness.unif_ex hF w.2
  obtain ⟨s, -, rfl⟩ := exists_mem_red_eq M w.1 p
  have tr : Transcendental κ (M.red w.1 s) := by
    intro halg
    obtain ⟨z, hz⟩ := hF.2.2 _ halg
    rw [← hz] at hp
    have h0 := ValuationChartEvaluation.val_const_eq (DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.2 hp.1)
    exact valuation_ne_zero_of_isUnif₄ hp (by rw [h0, map_zero, map_zero])
  have g := GaussResidueIndex.gs_of_transcendental_red M w.1 tr
  obtain ⟨N, rfl, -⟩ := ((hM0 l Ω F).2 κ b).2.2 s M.ff.1 (GaussValuationTranscendence.transcendental_of_Gs₂ M.ff.1 g)
  obtain ⟨i, hi⟩ := (N.ff.2.2.2 _).1 g
  obtain ⟨W, hW⟩ := red_mem_val_isUnif_transfer M N w i hi
  obtain ⟨M', w₀, w₁, s, c, h1, h2, h3, h4, h5⟩ := exists_model_node_isUnif_pair N ⟨i, W⟩ ((hW _).2.2.2 hp)
  exact ⟨M', w₀, w₁, s, c, h1, h2, h3.trans hi, fun x => (h4 x).trans (hW x).1, h5⟩
end ProPGrothendieck.PlaceModelReduction.L
