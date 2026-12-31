import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Theorem
import Gln.AutomorphicForms.GeneralLinear.AllFields.DegreeOneFieldStatement
import Gln.AutomorphicForms.GeneralLinear.AllFields.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.AllFields
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.IsobaricUniqueness GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.Main.Top

theorem exactOff_of_C2 {F : Type} [Field F] [NumberField F] (h : C2 F) (S : Finset (Pl F)) : ProductsExactOff S := by
  intro f g a b ha hb
  obtain ⟨Y, -, hY, -⟩ := h f g
  exact ⟨Y, fun v hv => hY v _ _ (ha v hv) (hb v hv)⟩

theorem closureProperty_true : IsClosedUnderSolubleSteps fun _ _ _ => True := ⟨fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩

theorem res_of_deg_one {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (a : Sys k) (w : Pl K)
    (h : w.asIdeal.inertiaDeg (𝓞 k) = 1) : res K a w = a (w.under (𝓞 k)) := by
  simp [res, h]

theorem eq_off (hR : St_real) (hE : TransfersInClass fun _ _ _ => True)
    (hP : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ProductsExactOffLevelPlaces F)
    {K : Type} [Field K] [NumberField K] (N : ℕ) (S : Finset (Pl K)) (v : Pl K) (c d : Sys K)
    (B : Multiset (ℝ × Sys K)) (hS : OvN N S) (hv : v ∉ S) (hc : Aut S c) (hd : Aut S d)
    (hB : IsSum satakeSystemTheory S B) (hBu : ∀ u ∉ S, HasResidueDegreeOne ℚ u → ev B u = tn c d u) : ev B v = tn c d v := by
  obtain ⟨ov1, ov2, ov3, ov4, -⟩ := places_over_level_properties
  have hpt := s_RecurrencesAndSeparation_St_pt
  have hr := s_ProductsFromTransfers_St_a0r
  obtain ⟨F', _, _, K', _, _, _, _, hT, hG, N', hNN, hN0, h6, v', hv'v, hv'N, hv'f, hv'P⟩ := hR K N S v hS hv
  obtain ⟨S1, hS1⟩ := ov1 K N' hN0 (ov2 K K' N' h6)
  obtain ⟨S', hS'⟩ := ov1 K' N' hN0 h6
  obtain ⟨S0, hS0⟩ := ov1 ℚ N' hN0 (ov2 ℚ K' N' h6)
  have hsub : S ⊆ S1 := ov4 K N N' S S1 hS hS1 hNN
  have hO1 : Over S1 S' := ov3 K K' N' S1 S' hS1 hS'
  have hSt1 : StAt S1 S' := hE K K' trivial trivial N' S1 S' hS1 hS'
  have up : ∀ γ, Aut S γ → Aut S' (res K' γ) := fun γ h =>
    lifts_of_sums_are_sums K K' S1 S' γ hSt1 hO1 ((hr K S).1 S1 γ hsub h)
  have hTri : Tri F' K' := s_ProductsFromTransfers_St_evT _ closureProperty_true hE F' K' (hP F') trivial
  obtain ⟨B', hB', hB'u⟩ := s_ProductsFromTransfers_St_7b F' K' N' S' (res K' c) (res K' d) hTri hS' (up c hc) (up d hd)
  obtain ⟨B'', hB'', hB''u⟩ := up (ev B) ((hr K S).2.2.2.2 B hB)
  have hli := s_EisensteinSums_St_i1 ℚ K' S0 S' (hP ℚ N' S0 hS0) (ov3 ℚ K' N' S0 S' hS0 hS')
    (hE ℚ K' trivial trivial N' S0 S' hS0 hS')
  have heq : B' = B'' := by
    refine s_ProductsFromTransfers_St_aE K' S' (fun u => u ∉ S' ∧ HasResidueDegreeOne ℚ u) B' B'' hli hB' hB'' ?_
    rintro u ⟨huS, huP⟩
    have e1 := ((hpt ℚ F').2.2.2 K' u).2
    have e2 := ((hpt ℚ K).2.2.2 K' u).2
    unfold HasResidueDegreeOne at huP
    rw [huP] at e1 e2
    have f1 : u.asIdeal.inertiaDeg (𝓞 F') = 1 := (_root_.mul_eq_one.mp e1.symm).2
    have f2 := _root_.mul_eq_one.mp e2.symm
    have huK : u.under (𝓞 K) ∉ S := fun h => huS ((hO1 u).2 (hsub h))
    rw [hB'u u huS f1, hB''u u huS, res_of_deg_one _ _ f2.2, hBu _ huK f2.1]
    simp only [tn, res_of_deg_one _ _ f2.2]
  have hv'S : v' ∉ S' := fun h => hv'N ((hS'.2.2 v').1 h)
  have a1 := hB'u v' hv'S hv'P
  have a2 := hB''u v' hv'S
  rw [heq, a2, res_of_deg_one _ _ hv'f, hv'v] at a1
  rw [a1]
  simp only [tn, res_of_deg_one _ _ hv'f, hv'v]

theorem products (hR : St_real) (hE : TransfersInClass fun _ _ _ => True)
    (hP : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ProductsExactOffLevelPlaces F)
    (K : Type) [Field K] [NumberField K] : ProductsExactOffLevelPlaces K := by
  intro N S hO f g a b ha hb
  have hr := s_ProductsFromTransfers_St_a0r
  have hA : Aut S a := (hr K S).2.2.1 a ⟨f, ha⟩
  have hB : Aut S b := (hr K S).2.2.1 b ⟨g, hb⟩
  obtain ⟨B, hBs, hBe⟩ := s_ProductsFromTransfers_St_7b ℚ K N S a b
    (s_ProductsFromTransfers_St_evT _ closureProperty_true hE ℚ K (hP ℚ) trivial) hO hA hB
  exact (s_ProductsFromTransfers_St_a0 K S (tn a b)).1 ⟨B, hBs, fun v hv => eq_off hR hE hP N S v a b B hO hv hA hB hBs hBe⟩

theorem tempered_of_totallyReal (hC : RamanujanSelberg.TotallyRealFunctorialityTheorem) (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (f : Form k)
    (h : Eigen f) : f.Tempered := by
  have U : GeneralLinearForms.Main.Unramified k := (GeneralLinearForms.main.1.2 k).1
  have := (numberFieldPlaces_residueCard_holds k).2.1
  exact (hC k).2.1 f (Or.inl (h.mono fun v ⟨a, ha⟩ => ⟨a, ha, U f v a ha⟩).exists)

theorem exponentBound_of_isTotallyReal (hC : RamanujanSelberg.TotallyRealFunctorialityTheorem) (k : Type) [Field k] [NumberField k] [IsTotallyReal k] :
    WhittakerExponentBound.T1F k := by
  intro _
  have U : GeneralLinearForms.Main.Unramified k := (GeneralLinearForms.main.1.2 k).1
  have q1 := numberFieldPlaces_residueCard_holds
  exact s_TemperedEverywhere_St_t1u k fun v f δ c hn hb _ hc => by
    have := (q1 k).2.1
    obtain ⟨u, a, ha, h⟩ := hb.exists
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (ha.1 ▸ f.pos : 0 < a.card)
    have h1 : (1 : ℝ) ≤ q u ^ δ := U f u a ha z hz ▸ h z hz
    have h2 : 0 ≤ δ := not_lt.1 fun e => (Real.rpow_lt_one_of_one_lt_of_neg (by linarith [(q1 k).1 u]) e).not_ge h1
    have h3 := (tempered_of_totallyReal hC k f (hb.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩)).2.2.2.2.1 v 1 c one_pos hn hc
    rw [one_mul] at h3
    exact h3.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith [(q1 k).1 v]) h2))

theorem tInf_of_totallyReal (hC : RamanujanSelberg.TotallyRealFunctorialityTheorem) (k : Type) [Field k] [NumberField k] [IsTotallyReal k] : HalfIntegralAtInfinity k := by
  intro f hf τ
  obtain ⟨g, -, hE, h2, h3⟩ := s_ExactTransfers_St_rep k f
  obtain ⟨l, hl⟩ := (h3 τ).1
  exact ⟨g, l, hf.mono fun v ⟨a, ha, _⟩ => ⟨a, ha, h2 v a ha⟩, hl, (tempered_of_totallyReal hC k g hE).2.2.2.2.2 τ l hl⟩

theorem lifts_and_products : St_real → RamanujanSelberg.TotallyRealFunctorialityTheorem → AllWeakTransfers → LiftsAndProducts := by
  intro hR hC hW
  have hE : TransfersInClass fun _ _ _ => True := fun k K _ _ _ _ _ _ _ =>
    (weak_lift_induction_consequences_hold k K (hW k K).1 (hW k K).2).2
  have hP : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], ProductsExactOffLevelPlaces F := fun F _ _ _ _ S _ => exactOff_of_C2 (hC F).1 S
  have cS := s_WhittakerExponentBound_St_cS
  have hw : ∀ (K : Type) [Field K] [NumberField K], WPr K := fun K _ _ => Proofs₂.TemperedEverywhere_ends.wpr fun S => by
    obtain ⟨N, S₁, _, h1, -, -, h2, -⟩ := Proofs₂.TemperedEverywhere_ends.sets cS K K S ∅
    exact ⟨S₁, h1, products hR hE hP K N S₁ h2⟩
  have t1 : ∀ (K : Type) [Field K] [NumberField K], WhittakerExponentBound.T1F K := fun K _ _ =>
    s_TemperedEverywhere_St_t1I ℚ K (hW ℚ K).1 (exponentBound_of_isTotallyReal hC ℚ)
  have ti : ∀ (K : Type) [Field K] [NumberField K], HalfIntegralAtInfinity K := fun K _ _ =>
    s_GlobalArchimedeanVectors_temperedAtInfinityOfWeakInduction ℚ K (hW ℚ K).1 (tInf_of_totallyReal hC ℚ)
  have ev : ∀ (K : Type) [Field K] [NumberField K], TemperedOfAlmostEverywhereTempered K := fun K _ _ => s_TemperedEverywhere_St_ev K (hw K) (t1 K) (ti K)
  have aQ : InfinitesimalCharactersAdd ℚ := s_ExactTransfers_St_addS ℚ (exponents_additive_half_integral.1 ℚ)
  have ad : ∀ (K : Type) [Field K] [NumberField K], InfinitesimalCharactersAdd K := fun K _ _ => by
    obtain ⟨M, _, _, a, hG, ⟨g⟩, -⟩ := s_RecurrencesAndSeparation_St_M ℚ K
    exact @s_ExactTransfers_St_addD K M _ _ _ _ g.toRingHom.toAlgebra
      (s_ExactTransfers_St_hlG ℚ K M (hw ℚ) aQ (hW ℚ K).1 (hW ℚ M).1 (hW ℚ M).2
        (fun g => (@hW K M _ _ _ _ g.toRingHom.toAlgebra).2) g)
      (hw M) (s_ExactTransfers_St_addG ℚ M (hw ℚ) aQ (hW ℚ M).1 (hw M))
  have c2 : ∀ (K : Type) [Field K] [NumberField K], C2 K := fun K _ _ =>
    (s_ExactTransfers_St_c2 K (hw K) (ad K) (ev K)).2 (GeneralLinearForms.main.1.2 K).2.1
  exact fun K _ _ => ⟨fun L _ _ _ _ _ => ⟨(hW K L).2, fun M _ _ _ _ _ => ⟨(hW L M).2, fun P _ _ _ _ _ => (hW M P).2⟩⟩,
    fun _ S _ => exactOff_of_C2 (c2 K) S⟩

theorem main' : St_real → GeneralLinearForms.Main.EveryPlaceOfFunctorialityAndTransfers := fun hR hC hW =>
  GeneralLinearForms.main.2.2.2.1 (lifts_and_products hR hC hW) hW

end GeneralLinearForms.AllFields
