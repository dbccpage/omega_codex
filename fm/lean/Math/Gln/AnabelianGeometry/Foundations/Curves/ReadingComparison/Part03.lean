import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.NearReading
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsV9b
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {N : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {r : ℕ} {S : Sv P r}
theorem traces_read_on_discClass (hM2 : M2) (X : ModelInDiscsAtInfinity N τ S.C) {rn : ℕ} {Ec : Fin rn → Type} [∀ ι, Field (Ec ι)] [∀ ι, Algebra Ω (Ec ι)]
    (p q : ∀ ι, F →ₐ[Ω] Ec ι) (cc : Fin rn → ℤ) (a' : Pic Ω F →+ Pic Ω F)
    (ha' : ∀ (D : HDiv Ω F) (D' : ∀ ι, HDiv Ω (Ec ι)) (D'' : Fin rn → HDiv Ω F), (∀ ι, ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) D (D' ι) ∧ ZarhinThetaJacobians.IsDivisorPushforward (q ι) (D' ι) (D'' ι)) →
      a' (QuotientAddGroup.mk D) = QuotientAddGroup.mk (∑ ι, cc ι • D'' ι))
    {Mn : ℕ} (e : Fin Mn → Fin N.n) (heinj : Function.Injective e) (Dsc : Set (Fin (r + 1)))
    (hDscE : ∀ j ∈ Dsc, (X.w j).1 ∈ Set.range e) (s : Fin (r + 1) × Ω →₀ ℤ) (hs : ∀ qq ∈ s.support, ‖b.j qq.2‖ < 1 ∧ qq.1 ∈ Dsc)
    (pS : Fin rn → Fin Mn → Fin (r + 1) → ℂ_[l] → Pt E.la.1) (hoff : ∀ ι i₀ j, (X.w j).1 ≠ e i₀ → pS ι i₀ j = 0)
    (PB : ∀ ι, HPlace Ω F → HDiv Ω (Ec ι)) (hPB : ∀ ι Q, ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single Q 1) (PB ι Q))
    (gI : ∀ ι, HPlace Ω (Ec ι) → HPlace Ω F)
    (hgI : ∀ ι j w, j ∈ Dsc → ‖b.j w‖ < 1 → ∀ W ∈ (PB ι (X.Q j w)).support,
      (gI ι W).1 = W.1.comap (q ι).toRingHom ∧ ∃ j'' w'', ‖b.j w''‖ < 1 ∧ gI ι W = X.Q j'' w'')
    (hDeg : ∀ ι, ∀ j ∈ Dsc, ∀ w, ‖b.j w‖ < 1 → ∀ D' D₀, ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single (X.Q j w) 1) D' →
      ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) (Finsupp.single (X.Q j 0) 1) D₀ → ∀ j'',
      (D'.sum fun Q' n => if ∃ w'', ‖b.j w''‖ < 1 ∧ Q'.1.comap (q ι).toRingHom = (X.Q j'' w'').1 then n else 0) =
      (D₀.sum fun Q' n => if ∃ w'', ‖b.j w''‖ < 1 ∧ Q'.1.comap (q ι).toRingHom = (X.Q j'' w'').1 then n else 0))
    (hPhE : ∀ ι (D' : HDiv Ω (Ec ι)), ∃ D'', ZarhinThetaJacobians.IsDivisorPushforward (q ι) D' D'')
    (pJ : Fin (r + 1) → ℂ_[l] → Pt E.la.1) (Rf : HPlace Ω F → Pt E.la.1)
    (hRf : ∀ D, supportedOnDiscs X D → (∀ j, discDegree X j D = 0) → divisorEval Rf D = divisorEval (discPlacePoint X pJ) D)
    (P0 : Fin rn → Fin Mn → Pt E.la.1) (m : ℕ) (Δ : ℝ)
    (hD1 : ∀ ι i₀ j w, j ∈ Dsc → (X.w j).1 = e i₀ → ‖b.j w‖ < 1 →
      pS ι i₀ j (b.j w) - ((l ^ m : ℕ) • divisorEval (fun W => Rf (gI ι W)) (PB ι (X.Q j w)) + P0 ι i₀) ∈ NearOriginSubgroup E.la.1 Δ)
    (G : Fin rn → Fin Mn → Pt E.la.1) (GJ : Pt E.la.1) (Y : Pic Ω F) (hY : Y = discClassSum X s)
    (hR2 : ∀ ι i₀ D, supportedOnDiscs X D → (∀ j, discDegree X j D = 0) → Y = QuotientAddGroup.mk D →
      G ι i₀ - divisorEval (discPlacePoint X (pS ι i₀)) D ∈ NearOriginSubgroup E.la.1 Δ)
    [Nonempty (Fin Mn)] (hR1 : ∀ D, supportedOnDiscs X D → (∀ j, discDegree X j D = 0) → a' Y = QuotientAddGroup.mk D →
      GJ - divisorEval (discPlacePoint X pJ) D ∈ NearOriginSubgroup E.la.1 Δ) :
    (∑ ι, cc ι • ∑ i₀, G ι i₀) - (l ^ m : ℕ) • GJ ∈ NearOriginSubgroup E.la.1 Δ := by
  have hs1 : ∀ qq ∈ s.support, ‖b.j qq.2‖ < 1 := fun qq hq => (hs qq hq).1
  set Dn := discPairDivisor X s with hDn
  have hyD : Y = QuotientAddGroup.mk Dn := hY.trans (discPairDivisor_mk X s).symm
  have hDnD := discPairDivisor_onD X s hs1
  have hDndeg := discPairDivisor_deg X hM2 s hs1
  have hi0 : ∀ qq ∈ s.support, ∃ i₀, (X.w qq.1).1 = e i₀ := fun qq hq => by
    obtain ⟨i₀, h⟩ := hDscE qq.1 (hs qq hq).2; exact ⟨i₀, h.symm⟩
  choose! i0 hi0 using hi0
  have hpsi : ∀ ι i₀, divisorEval (discPlacePoint X (pS ι i₀)) Dn =
      s.sum fun qq mm => mm • (pS ι i₀ qq.1 (b.j qq.2) - pS ι i₀ qq.1 0) := by
    intro ι i₀
    rw [hDn, divisorEval_discPairDivisor]
    refine Finsupp.sum_congr fun qq hq => ?_
    unfold discPlacePoint
    rw [discCoordinate_spec X hM2 (hs1 qq hq), discCoordinate_spec X hM2 (by simp : ‖b.j (0 : Ω)‖ < 1)]
    simp
  have hsum0 : ∀ ι, ∑ i₀, divisorEval (discPlacePoint X (pS ι i₀)) Dn =
      s.sum fun qq mm => mm • (pS ι (i0 qq) qq.1 (b.j qq.2) - pS ι (i0 qq) qq.1 0) := by
    intro ι
    simp only [hpsi]
    unfold Finsupp.sum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun qq hq => ?_
    rw [Finset.sum_eq_single (i0 qq)]
    · intro i₀ _ hne
      have hoff' : (X.w qq.1).1 ≠ e i₀ := by rw [hi0 qq hq]; exact fun h => hne (heinj h).symm
      dsimp only
      rw [hoff ι i₀ qq.1 hoff']; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  set D' : ∀ ι, HDiv Ω (Ec ι) := fun ι => s.sum fun qq mm => mm • (PB ι (X.Q qq.1 qq.2) - PB ι (X.Q qq.1 0)) with hD'
  have hPuD : ∀ ι, ZarhinThetaJacobians.IsDivisorPullback₂ (p ι) Dn (D' ι) := by
    intro ι
    rw [hDn, hD']
    unfold discPairDivisor Finsupp.sum
    apply pu_sum_sum
    intro qq _
    apply pu_zsmul_zsmul
    rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_zsmul (Finsupp.single (X.Q qq.1 0) (1 : ℤ)), ← neg_one_zsmul (PB ι (X.Q qq.1 0))]
    exact pu_add_add _ (hPB ι _) (pu_zsmul_zsmul _ _ (hPB ι _))
  choose D'' hD'' using fun ι => hPhE ι (D' ι)
  have hsuppD' : ∀ ι, ∀ W ∈ (D' ι).support, ∃ qq ∈ s.support,
      W ∈ (PB ι (X.Q qq.1 qq.2)).support ∨ W ∈ (PB ι (X.Q qq.1 0)).support := by
    intro ι W hW
    simp only [hD', Finsupp.sum] at hW
    obtain ⟨qq, hq, hWq⟩ : ∃ qq ∈ s.support, W ∈ (s qq • (PB ι (X.Q qq.1 qq.2) - PB ι (X.Q qq.1 0))).support := by
      simpa using Finsupp.support_finsetSum hW
    refine ⟨qq, hq, ?_⟩
    rcases Finset.mem_union.mp (Finsupp.support_sub (Finsupp.support_smul hWq)) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hgD' : ∀ ι, ∀ W ∈ (D' ι).support, (gI ι W).1 = W.1.comap (q ι).toRingHom ∧
      ∃ j'' w'', ‖b.j w''‖ < 1 ∧ gI ι W = X.Q j'' w'' := by
    intro ι W hW
    obtain ⟨qq, hq, h | h⟩ := hsuppD' ι W hW
    · exact hgI ι qq.1 qq.2 (hs qq hq).2 (hs1 qq hq) W h
    · exact hgI ι qq.1 0 (hs qq hq).2 (by simp) W h
  have hRfD : ∀ ι, divisorEval Rf (D'' ι) = divisorEval (fun W => Rf (gI ι W)) (D' ι) := fun ι =>
    divisorEval_pushforward (q ι) (hD'' ι) (gI ι) (fun W hW => (hgD' ι W hW).1) Rf
  have hLS : ∀ ι, (s.sum fun qq mm => mm • (pS ι (i0 qq) qq.1 (b.j qq.2) - pS ι (i0 qq) qq.1 0)) -
      (l ^ m : ℕ) • divisorEval (fun W => Rf (gI ι W)) (D' ι) ∈ NearOriginSubgroup E.la.1 Δ := by
    intro ι
    have e : divisorEval (fun W => Rf (gI ι W)) (D' ι) = s.sum fun qq mm =>
        mm • (divisorEval (fun W => Rf (gI ι W)) (PB ι (X.Q qq.1 qq.2)) - divisorEval (fun W => Rf (gI ι W)) (PB ι (X.Q qq.1 0))) := by
      simp only [hD', Finsupp.sum]
      rw [divisorEval_sum]
      refine Finset.sum_congr rfl fun qq _ => ?_
      rw [divisorEval_zsmul, divisorEval_sub]
    rw [e]
    unfold Finsupp.sum
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine AddSubgroup.sum_mem _ fun qq hq => ?_
    have h1 := hD1 ι (i0 qq) qq.1 qq.2 (hs qq hq).2 (hi0 qq hq) (hs1 qq hq)
    have h2 := hD1 ι (i0 qq) qq.1 0 (hs qq hq).2 (hi0 qq hq) (by simp)
    rw [map_zero] at h2
    have := AddSubgroup.zsmul_mem _ (sub_mem h1 h2) (s qq)
    convert this using 1
    simp only [smul_sub, smul_add]
    rw [smul_comm (l ^ m) (s qq), smul_comm (l ^ m) (s qq)]
    abel
  set Dt := ∑ ι, cc ι • D'' ι with hDt
  have ha'n : a' Y = QuotientAddGroup.mk Dt := by
    rw [hyD]; exact ha' Dn D' D'' fun ι => ⟨hPuD ι, hD'' ι⟩
  have hDtD : supportedOnDiscs X Dt := by
    intro V hV
    obtain ⟨ι, -, hVι⟩ : ∃ ι ∈ Finset.univ, V ∈ (cc ι • D'' ι).support := by
      simpa using Finsupp.support_finsetSum hV
    obtain ⟨W, hW, rfl⟩ := exists_mem_support_eq_of_ph (q ι) (hD'' ι) (gI ι) (fun W hW => (hgD' ι W hW).1) V (Finsupp.support_smul hVι)
    obtain ⟨-, j'', w'', hw'', h⟩ := hgD' ι W hW
    exact ⟨j'', w'', hw'', h⟩
  have hdegD'' : ∀ ι j, discDegree X j (D'' ι) = 0 := by
    intro ι j
    rw [discDegree_eq, divisorEval_pushforward (q ι) (hD'' ι) (gI ι) (fun W hW => (hgD' ι W hW).1)]
    simp only [hD', Finsupp.sum]
    rw [divisorEval_sum]
    refine Finset.sum_eq_zero fun qq hq => ?_
    rw [divisorEval_zsmul, divisorEval_sub]
    have key : ∀ w, ‖b.j w‖ < 1 → divisorEval (fun W => if IsPlaceOfDisc X j (gI ι W) then (1 : ℤ) else 0) (PB ι (X.Q qq.1 w)) =
        (PB ι (X.Q qq.1 w)).sum fun Q' n => if ∃ w'', ‖b.j w''‖ < 1 ∧ Q'.1.comap (q ι).toRingHom = (X.Q j w'').1 then n else 0 := by
      intro w hw
      unfold divisorEval
      refine Finsupp.sum_congr fun Q' hQ' => ?_
      obtain ⟨hg1, -⟩ := hgI ι qq.1 w (hs qq hq).2 hw Q' hQ'
      have hiff : IsPlaceOfDisc X j (gI ι Q') ↔ ∃ w'', ‖b.j w''‖ < 1 ∧ Q'.1.comap (q ι).toRingHom = (X.Q j w'').1 := by
        unfold IsPlaceOfDisc
        rw [← hg1]
        exact exists_congr fun w'' => and_congr_right fun _ => ⟨fun h => by rw [h], fun h => Subtype.ext h⟩
      dsimp only
      by_cases h : IsPlaceOfDisc X j (gI ι Q')
      · rw [if_pos h, if_pos (hiff.1 h), smul_eq_mul, mul_one]
      · rw [if_neg h, if_neg (fun h' => h (hiff.2 h')), smul_zero]
    rw [key _ (hs1 qq hq), key 0 (by simp), hDeg ι qq.1 (hs qq hq).2 qq.2 (hs1 qq hq) _ _ (hPB ι _) (hPB ι _) j,
      sub_self, smul_zero]
  have hDtdeg : ∀ j, discDegree X j Dt = 0 := by
    intro j
    rw [discDegree_eq, hDt, divisorEval_sum]
    refine Finset.sum_eq_zero fun ι _ => ?_
    rw [divisorEval_zsmul, ← discDegree_eq, hdegD'' ι j, smul_zero]
  have hRHS := hR1 Dt hDtD hDtdeg ha'n
  have hRfpsi : divisorEval Rf Dt = divisorEval (discPlacePoint X pJ) Dt := hRf Dt hDtD hDtdeg
  have eR : ∑ ι, cc ι • divisorEval (fun W => Rf (gI ι W)) (D' ι) = divisorEval (discPlacePoint X pJ) Dt := by
    rw [← hRfpsi, hDt, divisorEval_sum]
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [divisorEval_zsmul, hRfD]
  have hLHS : ∀ ι i₀, G ι i₀ - divisorEval (discPlacePoint X (pS ι i₀)) Dn ∈ NearOriginSubgroup E.la.1 Δ := fun ι i₀ => hR2 ι i₀ Dn hDnD hDndeg hyD
  have hid : (∑ ι, cc ι • ∑ i₀, G ι i₀) - (l ^ m : ℕ) • GJ =
      (∑ ι, cc ι • ∑ i₀, (G ι i₀ - divisorEval (discPlacePoint X (pS ι i₀)) Dn)) +
      (∑ ι, cc ι • ((s.sum fun qq mm => mm • (pS ι (i0 qq) qq.1 (b.j qq.2) - pS ι (i0 qq) qq.1 0)) -
        (l ^ m : ℕ) • divisorEval (fun W => Rf (gI ι W)) (D' ι))) -
      (l ^ m : ℕ) • (GJ - divisorEval (discPlacePoint X pJ) Dt) := by
    have h1 : ∀ ι, ∑ i₀, (G ι i₀ - divisorEval (discPlacePoint X (pS ι i₀)) Dn) =
        ∑ i₀, G ι i₀ - (s.sum fun qq mm => mm • (pS ι (i0 qq) qq.1 (b.j qq.2) - pS ι (i0 qq) qq.1 0)) := by
      intro ι; rw [Finset.sum_sub_distrib, hsum0 ι]
    simp only [h1, smul_sub, Finset.sum_sub_distrib]
    rw [← eR, Finset.smul_sum]
    simp only [smul_comm (l ^ m) (cc _)]
    abel
  rw [hid]
  refine sub_mem (add_mem (AddSubgroup.sum_mem _ fun ι _ => AddSubgroup.zsmul_mem _
    (AddSubgroup.sum_mem _ fun i₀ _ => hLHS ι i₀) _) (AddSubgroup.sum_mem _ fun ι _ => AddSubgroup.zsmul_mem _ (hLS ι) _))
    (AddSubgroup.nsmul_mem _ hRHS _)
end PXsV9b
end PadicSections.G.LocalCurveModels
