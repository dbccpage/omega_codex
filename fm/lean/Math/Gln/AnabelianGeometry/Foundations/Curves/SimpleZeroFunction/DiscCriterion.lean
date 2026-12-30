import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SimpleZeroFunction.Interpolation
import Gln.AnabelianGeometry.Foundations.Curves.SimpleZeroFunction.Statement
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac)

namespace SimpleZeroInterpolation
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem good_of_order_one_function (hM1 : M1) (hM2 : M2) (hCn : ModelConstantsStatement) (M : GaussModel b F) (w : M.SpecialFibrePlace) {a : F} (E : HDiv Ω F) (hE : IsPrincipalDivisorOf a E)
    (ha1 : ∀ Q, M.PlaceReducesTo₂ Q w → a ∈ Q.1) (ha2 : ∀ w', M.SameChartValues w w' → a ∈ M.V w'.1)
    (hunit : ∀ w', M.SameChartValues w w' → (M.V w'.1).valuation a = 1)
    (hval0 : ∀ w', M.SameChartValues w w' → Val w'.2 (M.red w'.1 a) 0)
    (hL : (E.sum fun Q m => if M.PlaceReducesTo₂ Q w then m else 0) = 1) : M.Gd w := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have ha0 : a ≠ 0 := hE.1
  obtain ⟨heq, _, hw2⟩ := hM2 l Ω κ F b M
  have hsc : ∀ i, ∃ c : Ω, M.red i (algebraMap Ω F c * a) ≠ 0 ∧ ((M.V i).valuation a = 1 → c = 1) := by
    intro i
    have key : ∀ x : F, (M.V i).valuation x = 1 → M.red i x ≠ 0 := by
      intro x hv h0
      have hmem : x ∈ M.V i := ((M.V i).valuation_le_one_iff _).1 (le_of_eq hv)
      have hu : IsUnit (⟨_, hmem⟩ : M.V i) := ((M.V i).valuation_eq_one_iff _).2 hv
      have := hu.map (M.R i); rw [IntegralClosureSubalgebra.red_of hmem] at h0; rw [h0] at this; exact not_isUnit_zero this
    by_cases hv : (M.V i).valuation a = 1
    · refine ⟨1, ?_, fun _ => rfl⟩
      rw [map_one, one_mul]; exact key a hv
    · obtain ⟨c, hc⟩ := (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i a ha0
      exact ⟨c, key _ hc, fun h => absurd h hv⟩
  choose c' hc'0 hc'1 using hsc
  choose D' hD' using fun i => (PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1).2.2.1 _ (hc'0 i)
  have hD1 : ∀ w', M.SameChartValues w w' → IsDivOf κ (M.Fb w'.1) (M.red w'.1 a) (D' w'.1) := fun w' hs => by
    have := hD' w'.1; rwa [hc'1 _ (hunit w' hs), map_one, one_mul] at this
  have hpos : ∀ w', M.SameChartValues w w' → 0 < D' w'.1 w'.2 := fun w' hs => by
    obtain ⟨s, hs'⟩ := (PadicSections.V.CBaseT_base κ (M.Fb w'.1) (M.rd w'.1).1).2.1 w'.2
    exact (DivisorOfZerosDegree.lt_iff (hD1 w' hs) hs').1 (DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.1 (hval0 w' hs))
  have h := hCn l Ω κ F b M a E c' D' w hE (fun i => ⟨hc'0 i, hD' i⟩)
  rw [hL] at h
  set Zs := Finset.univ.sigma fun i => (D' i).support with hZs
  have hR : (∑ i, (D' i).sum fun W m => if M.SameChartValues w ⟨i, W⟩ then m else 0) =
      ∑ x ∈ Zs, if M.SameChartValues w x then D' x.1 x.2 else 0 := by
    rw [hZs, Finset.sum_sigma]; rfl
  rw [hR] at h
  have hmem : ∀ w', M.SameChartValues w w' → w' ∈ Zs := fun w' hs =>
    Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finsupp.mem_support_iff.2 (ne_of_gt (hpos w' hs))⟩
  have hnn : ∀ x ∈ Zs, 0 ≤ (if M.SameChartValues w x then D' x.1 x.2 else 0) := by
    intro x _; split_ifs with hs
    · exact le_of_lt (hpos x hs)
    · exact le_rfl
  have hww := heq.refl w
  refine ⟨fun w' hs => ?_, ?_⟩
  · by_contra hne
    have h2 := Finset.add_le_sum hnn (hmem w hww) (hmem w' hs) (Ne.symm hne)
    rw [if_pos hww, if_pos hs] at h2
    have := hpos w hww; have := hpos w' hs; omega
  · have hle := Finset.single_le_sum hnn (hmem w hww)
    rw [if_pos hww] at hle
    have hw1 : D' w.1 w.2 = 1 := by have := hpos w hww; omega
    obtain ⟨s, hsI, hsa, hs1⟩ := exists_chart_fraction_of_regular hM1 M w a ha1 ha2
    refine ⟨s * a, hsa, ?_⟩
    have hsV : s ∈ M.V w.1 := ZeroSetFiniteness.itV M hM1 (ValuationChartEvaluation.chart_eq_parameter_or_inv M w) hsI w.1
    have haV := ha2 w hww
    rw [IntegralClosureSubalgebra.red_mul hsV haV]
    obtain ⟨π, hπ⟩ := (PadicSections.V.CBaseT_base κ (M.Fb w.1) (M.rd w.1).1).2.1 w.2
    have hv1 : w.2.1.valuation (M.red w.1 s) = 1 := ReductionValueUniqueness.mem_of_val_ne hs1 one_ne_zero
    have hva : w.2.1.valuation (M.red w.1 a) = w.2.1.valuation π := by
      rw [hD1 w hww w.2 π hπ, hw1, zpow_one]
    have hprod : w.2.1.valuation (M.red w.1 s * M.red w.1 a) = w.2.1.valuation π := by
      rw [map_mul, hv1, one_mul, hva]
    exact ⟨by rw [hprod]; exact hπ.1, fun z hz => by rw [hprod]; exact hπ.2 z hz⟩

end SimpleZeroInterpolation


theorem Sq_of (hM0 : M0) (hM1 : M1) (hM2 : M2) (hCn : ModelConstantsStatement) (hDm : GaussModelUnitStatement) (hT : GaloisFixedSimpleZeroExists) : GaussModelSubfieldStatementA := by
  intro l _ Ω κ F _ _ _ _ b M k τ Q hA
  have : IsAlgClosed Ω := LtL_algClosed b
  have hch : CharZero Ω := ModelPlaceValues.charZero b
  have hF := M.ff.1
  obtain ⟨T, hTfix, π, hπ, hTπ⟩ := hT l Ω κ F b k τ Q hA
  have hπ0 := valuation_ne_zero_of_isUnif₄ hπ
  have hT0 : T ≠ 0 := fun h => by rw [h, map_zero] at hTπ; exact hπ0 hTπ.symm
  have hTQ : Val Q T 0 := DivisorOfZerosDegree.val_zero_iff_valuation_lt_one.2 (by rw [hTπ]; exact hπ.1)
  have hTtr : Transcendental Ω T := by
    intro halg
    obtain ⟨z, rfl⟩ := hF.2.2 T halg
    have h0 := ValuationChartEvaluation.val_const_eq hTQ
    exact hT0 (by rw [h0, map_zero])
  obtain ⟨DT, hDT⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.2.1 T hT0
  set Zs := DT.support.filter (fun Z => Z ≠ Q) with hZs
  have hQZ : Q ∉ Zs := by simp [hZs]
  obtain ⟨y, hyQ, hyZ⟩ := SimpleZeroInterpolation.sq_y hF Q Zs hQZ
  set S : Set (ValuationSubring F) := Set.range M.V ∪ {V | LiesOverGaussPoint₂ b y V} with hS
  have hSfin : S.Finite := by
    refine (Set.finite_range _).union ?_
    by_cases hy : Transcendental Ω y
    · obtain ⟨My, hMy, -⟩ := ((hM0 l Ω F).2 κ b).2.2 y hF hy
      refine (Set.finite_range My.V).subset fun V hV => ?_
      obtain ⟨i, hi⟩ := (My.ff.2.2.2 V).1 (by rw [hMy]; exact hV)
      exact ⟨i, hi⟩
    · convert Set.finite_empty
      ext V
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hV; exact hy (GaussValuationTranscendence.transcendental_of_Gs₂ hF hV)
  have hSG : ∀ V ∈ S, ∃ u, LiesOverGaussPoint₂ b u V := by
    rintro V (⟨i, rfl⟩ | hV)
    · exact ⟨M.t, (M.ff.2.2.2 _).2 ⟨i, rfl⟩⟩
    · exact ⟨y, hV⟩
  obtain ⟨t'', ht''C, n, hn, ht''tr, hA', hB', hC'⟩ := existsGaussCoordinateScaledDiscs_holds hM0 l Ω κ F b k T S hF hTtr hSfin hSG
  obtain ⟨M', hM't, -⟩ := ((hM0 l Ω F).2 κ b).2.2 t'' hF ht''tr
  have hrange : ∀ V, LiesOverGaussPoint₂ b t'' V → V ∈ Set.range M'.V := fun V hV => by
    obtain ⟨i, hi⟩ := (M'.ff.2.2.2 V).1 (by rw [hM't]; exact hV); exact ⟨i, hi⟩
  have hpart : ∀ i, LiesOverGaussPoint₂ b t'' (M'.V i) := fun i => by rw [← hM't]; exact (M'.ff.2.2.2 _).2 ⟨i, rfl⟩
  have hfix : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ M'.t = M'.t := by
    intro σ hσ
    rw [hM't]
    have hle : Subfield.closure (insert T (algebraMap Ω F '' {c | b.j c ∈ k.1})) ≤
        RingHom.eqLocusField (τ σ).σ.toRingHom (RingHom.id F) := by
      rw [Subfield.closure_le]
      rintro z (rfl | ⟨c, hc, rfl⟩)
      · exact hTfix σ hσ
      · obtain ⟨c', h1, h2⟩ := hA.cst σ hσ c
        have hcc : c' = c := b.j.injective (by rw [h2]; exact hσ.2 _ hc)
        show (τ σ).σ (algebraMap Ω F c) = algebraMap Ω F c
        rw [h1, hcc]
    exact hle ht''C
  obtain ⟨-, hcl2, hw2'⟩ := hM2 l Ω κ F b M'
  obtain ⟨w, hQw⟩ := hcl2 Q
  refine ⟨M', w, fun V hV => hrange V (hA' V (Or.inl hV)), hfix, ?_, hQw⟩
  have hl0 : (l : Ω) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  set ρ : Ω := (l : Ω) ^ n with hρ
  have hρ0 : ρ ≠ 0 := pow_ne_zero _ hl0
  have hρF : algebraMap Ω F ρ ≠ 0 := (_root_.map_ne_zero _).2 hρ0
  have hconst : ∀ P : HPlace Ω F, P.1.valuation (algebraMap Ω F ρ) = 1 := by
    intro P
    have h1 : P.1.valuation (algebraMap Ω F ρ) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 ρ)
    have h2 : P.1.valuation (algebraMap Ω F ρ⁻¹) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 ρ⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have hv0 : P.1.valuation (algebraMap Ω F ρ) ≠ 0 := (Valuation.ne_zero_iff _).2 hρF
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hv0)).1 h2)
  set a := T / algebraMap Ω F ρ with ha
  have ha0 : a ≠ 0 := div_ne_zero hT0 hρF
  have hDa : IsDivOf Ω F a DT := fun P t ht => by rw [ha, map_div₀, hconst P, div_one]; exact hDT P t ht
  have haQ : Val Q a (0 : b.O).1 := by
    have e : a = T * algebraMap Ω F ρ⁻¹ := by rw [ha, map_inv₀, div_eq_mul_inv]
    rw [e]; exact ZeroSetFiniteness.val_mul_zero hTQ (Q.2.1 _)
  obtain ⟨ha1, ha2⟩ := hDm l Ω κ F b M' a w Q 0 (fun V hV => hrange V (hB' V hV)) hQw haQ
  obtain ⟨cb, hcb1, hcb2⟩ := (hw2' w).2.2 a ha1 ha2
  have hcb : cb = 0 := by
    obtain ⟨c1, hc1, hc1r⟩ := hcb2 Q hQw
    have h1 : c1 = 0 := Subtype.ext (ZeroSetFiniteness.val_uniq hc1 haQ)
    rw [← hc1r, h1, map_zero]
  have hunit : ∀ w', M'.SameChartValues w w' → (M'.V w'.1).valuation a = 1 := by
    intro w' hs
    have hle : (M'.V w'.1).valuation a ≤ 1 := ((M'.V w'.1).valuation_le_one_iff _).2 (ha2 w' hs)
    exact le_antisymm hle (not_lt.1 (hC' _ (hpart w'.1)))
  have hval0 : ∀ w', M'.SameChartValues w w' → Val w'.2 (M'.red w'.1 a) 0 := fun w' hs => hcb ▸ hcb1 w' hs
  obtain ⟨hy1, hy2⟩ := hDm l Ω κ F b M' y w Q 1 (fun V hV => hrange V (hA' V (Or.inr hV))) hQw hyQ
  obtain ⟨cy, -, hcy2⟩ := (hw2' w).2.2 y hy1 hy2
  have hcy : cy = 1 := by
    obtain ⟨c1, hc1, hc1r⟩ := hcy2 Q hQw
    have h1 : c1 = 1 := Subtype.ext (ZeroSetFiniteness.val_uniq hc1 hyQ)
    rw [← hc1r, h1, map_one]
  have hnoz : ∀ Q', M'.PlaceReducesTo₂ Q' w → Q' ≠ Q → DT Q' = 0 := by
    intro Q' hQ' hne
    by_contra hD0
    have hZ : Q' ∈ Zs := by
      rw [hZs, Finset.mem_filter, Finsupp.mem_support_iff]; exact ⟨hD0, hne⟩
    have hy0 := hyZ Q' hZ
    obtain ⟨c1, hc1, hc1r⟩ := hcy2 Q' hQ'
    have h1 : c1 = 0 := Subtype.ext (ZeroSetFiniteness.val_uniq hc1 hy0)
    rw [h1, map_zero, hcy] at hc1r; exact zero_ne_one hc1r
  have hDTQ : DT Q = 1 := by
    have h := hDT Q π hπ
    rw [hTπ] at h
    have h1 : Q.1.valuation π ^ (1 : ℤ) ≤ Q.1.valuation π ^ DT Q := by rw [zpow_one]; exact le_of_eq h
    have h2 : Q.1.valuation π ^ DT Q ≤ Q.1.valuation π ^ (1 : ℤ) := by rw [zpow_one]; exact le_of_eq h.symm
    have := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπ _ _).1 h1
    have := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπ _ _).1 h2
    omega
  have hL : (DT.sum fun Q' m => if M'.PlaceReducesTo₂ Q' w then m else 0) = 1 := by
    rw [Finsupp.sum, Finset.sum_eq_single Q]
    · rw [if_pos hQw, hDTQ]
    · intro Q' _ hne
      split_ifs with h
      · exact hnoz Q' h hne
      · rfl
    · intro hQ
      exact absurd (Finsupp.notMem_support_iff.1 hQ) (by rw [hDTQ]; exact one_ne_zero)
  exact SimpleZeroInterpolation.good_of_order_one_function hM1 hM2 hCn M' w DT ⟨ha0, hDa⟩ ha1 ha2 hunit hval0 hL

end PadicSections.G.LocalCurveModels
