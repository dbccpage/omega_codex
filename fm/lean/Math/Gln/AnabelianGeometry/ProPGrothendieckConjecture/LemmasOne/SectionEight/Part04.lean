import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionEight.Part02
noncomputable section
open Classical Filter
namespace ProPGrothendieck.ChordMapOverTilt
open PadicSections.G PadicSections.G.LocalCurveModels PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
open ValuationOrderLemmas (ord)

section
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : PadicSections.G.LocalCurveModels.ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : PadicSections.G.LocalCurveModels.El P b a ε}
  {M : PadicSections.G.LocalCurveModels.GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : PadicSections.G.LocalCurveModels.Sv P r} {X : PadicSections.G.LocalCurveModels.ModelInDiscsAtInfinity M τ S.C}

theorem pole_disc_component_eq {i : Fin M.n} {x : F} {x' y' : S.K} {e : Fin (r + 1) → ℕ} (hx : x ∈ PadicSections.G.LocalCurveModels.IntegralOverChart b M.t)
    (jumpPattern_of_ne : ∀ i' ≠ i, M.red i' x ∈ Set.range (algebraMap κ (M.Fb i'))) (hx' : ‖x' - X.ex x‖ ≤ ρ) (hSh : PadicSections.G.LocalCurveModels.IsModelMapWithOrders E S x' y' e) (j : Fin (r + 1))
    (hj : 0 < e j) : (X.w j).1 = i := by
  by_contra h
  obtain ⟨c, h0⟩ := jumpPattern_of_ne _ h
  obtain ⟨d, rfl⟩ := b.ok.2.1 c
  have hV := mem_part_ring_of_integralOverChart M (X.w j).1 x hx
  have hρ : ρ < 1 := P.ul.2.2.2.1
  have hρ0 : 0 ≤ ρ := le_trans (norm_nonneg _) hx'
  obtain ⟨-, hval⟩ := (((X.xp.2.2 x).2.2.2 j).2)
  have hv0 : Val (X.w j).2 (M.red (X.w j).1 x) (b.r d) := by
    rw [← h0]; show PadicSections.V.IsValueAtPlace _ _ _; unfold PadicSections.V.IsValueAtPlace; simp
  have hneg := ((hval hV d).1 hv0).2 (-(2 * e j : ℤ)) (by omega)
  have h1 := (hSh.2.2.2.2.2 j).2 hj
  have hd : ‖S.C.co x' j (-(2 * e j : ℤ)) - S.C.co (X.ex x) j (-(2 * e j : ℤ))‖ ≤ ρ := by
    have := (S.C.nr (x' - X.ex x) ρ hρ0).1 hx' j (-(2 * e j : ℤ))
    rwa [map_sub, Pi.sub_apply, Pi.sub_apply] at this
  have : S.C.co x' j (-(2 * e j : ℤ)) = (S.C.co x' j (-(2 * e j : ℤ)) - S.C.co (X.ex x) j (-(2 * e j : ℤ))) +
      S.C.co (X.ex x) j (-(2 * e j : ℤ)) := by ring
  have h2 := IsUltrametricDist.norm_add_le_max (S.C.co x' j (-(2 * e j : ℤ)) - S.C.co (X.ex x) j (-(2 * e j : ℤ)))
    (S.C.co (X.ex x) j (-(2 * e j : ℤ)))
  rw [← this, h1] at h2
  have := max_lt (hd.trans_lt hρ) hneg
  linarith
end

theorem zeroPointsClassIsPullback_of (hE1 : PadicSections.G.LocalCurveModels.E1) (hE3 : PadicSections.G.LocalCurveModels.E3) (hX1 : PadicSections.G.LocalCurveModels.X1) (hY : PadicSections.G.LocalCurveModels.LocalSeriesLemmaMu) : ZeroPointsClassIsPullback := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp
    p₀ p₁ x₀ y₀ x₁ y₁ h₀ h₁ hbp hx1 hy1 hne s hRt
  have hXt := U.xt.1 i
  have hF : IsFunField B (U.L i) := hXt.2.2.2.2.2.2.1
  have : IsAlgClosed B := hXt.2.2.2.2.1
  have hum : IsUltrametricDist B := Y.tt.1.ul.1.1
  have hok : PadicSections.G.LocalCurveModels.IsLegendreParameter (algebraMap κ B a) := ok_algebraMap_of_ok E.ok.2.1.1
  have hco := coords_lifted_point U i u hCo
  have hN := isNonconstantPoint_lifted_point U i u hCo hNc
  obtain ⟨hx0n, -, hy0n⟩ := hbp
  have hx1n : ‖x₁‖ ≤ 1 := by
    have e1 : x₁ = x₀ + (x₁ - x₀) := by ring
    rw [e1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx0n hx1.le)
  obtain ⟨hx01, hy01⟩ := x_ne_and_y_add_ne_zero_of_near U h₀ h₁ hy0n hy1 hne
  obtain ⟨hsupp, hsum, hfacs⟩ := hRt
  have hpart : ∀ q ∈ s.support, (X.w q.1).1 = i := fun q hq =>
    pole_disc_component_eq hx jumpPattern_of_ne hx' hSh q.1 (hsupp q hq).2
  have hz0 : ∀ q ∈ s.support, q.2 ≠ 0 := by
    intro q hq hq0
    have he := (hsupp q hq).2
    obtain ⟨g, -, hfac⟩ := hfacs q.1 he
    have hc := congrArg (PowerSeries.coeff 0) hfac
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_prod] at hc
    have hq' : q ∈ s.support.filter (fun q' => q'.1 = q.1) := Finset.mem_filter.2 ⟨hq, rfl⟩
    rw [Finset.prod_eq_zero hq' (by
      rw [map_pow, map_sub, PowerSeries.constantCoeff_X, hq0]
      simp only [map_zero, sub_zero]
      exact zero_pow (Finsupp.mem_support_iff.1 hq)), zero_mul] at hc
    have e0 : ((0 : ℕ) : ℤ) - 3 * (e q.1 : ℤ) = -(3 * (e q.1 : ℤ)) := by push_cast; ring
    rw [e0] at hc
    exact coeff_chordNumerator_pole_ne_zero U hY (hpart q hq) u hCo hx hy hx' hy' hSh he hx01 hy01 hc
  obtain ⟨Tq, hTq⟩ : ∃ Tq : s.support → HPlace B (U.L i), ∀ q, Tq q = (hpart q.1 q.2) ▸ U.Q q.1.1 q.1.2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨T0, hT0⟩ : ∃ T0 : s.support → HPlace B (U.L i), ∀ q, T0 q = (hpart q.1 q.2) ▸ U.Q q.1.1 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : HDiv B (U.L i), D = ∑ q ∈ s.support.attach, ((s q.1 : ℤ)) • Finsupp.single (Tq q) (1 : ℤ) :=
    ⟨_, rfl⟩
  obtain ⟨D₀, hD0d⟩ : ∃ D₀ : HDiv B (U.L i), D₀ = ∑ q ∈ s.support.attach, ((s q.1 : ℤ)) • Finsupp.single (T0 q) (1 : ℤ) :=
    ⟨_, rfl⟩
  have hE := hE3 B (U.L i) (algebraMap κ B a) hF hok (U.up i u) hN
  have hpl : PadicSections.G.LocalCurveModels.pl _ (U.up i u) (p₀ - p₁) = QuotientAddGroup.mk (LtL_E3_B.FibreDivisor₂ _ (U.up i u) (p₀ - p₁) -
      LtL_E3_B.FibreDivisor₂ _ (U.up i u) 0) :=
    hE.2.1 _ _ _ (LtL_E3_B.isPointPullback_fibreDivisor _ hF hok hN _) (LtL_E3_B.isPointPullback_fibreDivisor _ hF hok hN 0)
  have hLHS : (s.sum fun q m => (m : ℤ) • Pi.single (M := fun i' => Pic B (U.L i')) (X.w q.1).1
      (PadicSections.G.LocalCurveModels.df (U.Q q.1 q.2) (U.Q q.1 0))) = Pi.single i (QuotientAddGroup.mk (D - D₀)) := by
    unfold Finsupp.sum
    rw [← Finset.sum_attach]
    have hterm : ∀ q ∈ s.support.attach, ((s q.1 : ℤ) • Pi.single (M := fun i' => Pic B (U.L i')) (X.w q.1.1).1
        (PadicSections.G.LocalCurveModels.df (U.Q q.1.1 q.1.2) (U.Q q.1.1 0))) =
        AddMonoidHom.single (fun i' => Pic B (U.L i')) i ((s q.1 : ℤ) • PadicSections.G.LocalCurveModels.df (Tq q) (T0 q)) := by
      intro q _; rw [pi_single_place_cast U (hpart q.1 q.2), map_zsmul, hTq, hT0]; rfl
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    show Pi.single i _ = Pi.single i _
    congr 1
    simp only [hDd, hD0d, PadicSections.G.LocalCurveModels.df]
    rw [← Finset.sum_sub_distrib]
    simp only [← QuotientAddGroup.mk'_apply, ← map_zsmul, ← map_sum, smul_sub]
  have hD0 : D₀ = LtL_E3_B.FibreDivisor₂ _ (U.up i u) 0 := by
    ext Q
    simp only [hD0d, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hQ : algebraMap (M.Fb i) (U.L i) (M.red i x) ∈ Q.1
    · have hv : PadicSections.G.LocalCurveModels.vp _ (U.up i u) Q ≠ 0 := by
        obtain ⟨h, he⟩ := hco
        rw [he, _root_.Ne, LtL_E3_A.pointValue_eq_zero_iff_pole hF hok h]; exact not_not.2 hQ
      rw [LtL_E3_B.EP_eq_zero_of_vp_ne _ hF hok hN hv]
      refine Finset.sum_eq_zero fun q _ => if_neg fun hq => hv ?_
      rw [← hq, hT0]; exact (point_and_order_at_disc_centre U hY (hpart q.1 q.2) hx hx' hy' hSh (hsupp q.1 q.2).2 hco hN).1
    · obtain ⟨j, hp, he, rfl⟩ := pole_eq_disc_centre hX1 U hx hx' hy' hSh Q hQ
      rw [(point_and_order_at_disc_centre U hY hp hx hx' hy' hSh he hco hN).2, ← hsum j]
      have hiff : ∀ q : s.support, T0 q = hp ▸ U.Q j 0 ↔ q.1.1 = j := fun q =>
        ⟨fun h => (disc_place_injective U (z := 0) (z' := 0) (hpart q.1 q.2) hp (by simp) (by simp) (by rw [← hT0]; exact h)).1,
          fun h => by rw [hT0]; exact disc_place_cast_congr U h _ _ 0⟩
      simp only [hiff]
      rw [Finset.sum_attach s.support (fun q => if q.1 = j then (s q : ℤ) else 0), ← Finset.sum_filter]
      push_cast; rfl
  have hinj : ∀ q q' : s.support, Tq q = Tq q' → q = q' := fun q q' h => by
    rw [hTq, hTq] at h
    obtain ⟨h1, h2⟩ := disc_place_injective U (hpart q.1 q.2) (hpart q'.1 q'.2) (hsupp q.1 q.2).1 (hsupp q'.1 q'.2).1 h
    exact Subtype.ext (Prod.ext h1 h2)
  have key : ∀ q₀ : s.support, (s q₀.1 : ℤ) ≤ LtL_E3_B.FibreDivisor₂ _ (U.up i u) (p₀ - p₁) (Tq q₀) := by
    intro q₀
    obtain ⟨g, hg, hfac⟩ := hfacs q₀.1.1 (hsupp q₀.1 q₀.2).2
    rw [hTq]
    exact root_multiplicity_le_pullback_order hE3 U hY (hpart q₀.1 q₀.2) hx hy hx' hy' hSh (hsupp q₀.1 q₀.2).2 hco hN h₀ h₁ hx01 hy01
      hx0n hx1n (s.support.filter fun q => q.1 = q₀.1.1) (fun q => s q) (fun q => q.2)
      (fun q hq => (hsupp q (Finset.mem_filter.1 hq).1).1) hg hfac (Finset.mem_filter.2 ⟨q₀.2, rfl⟩) (hz0 q₀.1 q₀.2)
  have hle : ∀ Q, D Q ≤ LtL_E3_B.FibreDivisor₂ _ (U.up i u) (p₀ - p₁) Q := by
    intro Q
    simp only [hDd, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hex : ∃ q₀, Tq q₀ = Q
    · obtain ⟨q₀, rfl⟩ := hex
      rw [Finset.sum_eq_single q₀ (fun q _ hq => if_neg fun h => hq (hinj _ _ h))
        (fun h => absurd (Finset.mem_attach _ _) h), if_pos rfl]
      exact key q₀
    · push Not at hex
      rw [Finset.sum_eq_zero fun q _ => if_neg (hex q)]
      exact LtL_E3_B.EP_nonneg _ hF hE1 hok hN _ _
  have hdD : HDiv.deg D = ∑ q ∈ s.support.attach, (s q.1 : ℤ) := by rw [hDd]; exact deg_sum_smul_single hF _ _ _
  have hdD0 : HDiv.deg D₀ = ∑ q ∈ s.support.attach, (s q.1 : ℤ) := by rw [hD0d]; exact deg_sum_smul_single hF _ _ _
  have hsubd : ∀ A C : HDiv B (U.L i), HDiv.deg (A - C) = HDiv.deg A - HDiv.deg C := fun A C => by
    have := map_sub (degHom B (U.L i)) A C
    exact this
  have hdE : HDiv.deg (LtL_E3_B.FibreDivisor₂ _ (U.up i u) (p₀ - p₁)) = HDiv.deg (LtL_E3_B.FibreDivisor₂ _ (U.up i u) 0) := by
    obtain ⟨d, -, hd⟩ := hE.2.2.1
    have h1 := (hd (p₀ - p₁)).1
    rw [hpl] at h1
    have h2 := deg_eq_zero_of_class_mem_picZero hF _ h1
    rw [hsubd] at h2; linarith
  have hD : D = LtL_E3_B.FibreDivisor₂ _ (U.up i u) (p₀ - p₁) := by
    have h0 := divisor_eq_zero_of_nonneg_of_deg_zero₂ hF (LtL_E3_B.FibreDivisor₂ _ (U.up i u) (p₀ - p₁) - D)
      (fun Q => by rw [Finsupp.sub_apply]; linarith [hle Q]) (by rw [hsubd, hdE, ← hD0, hdD, hdD0, sub_self])
    exact (sub_eq_zero.1 h0).symm
  rw [hLHS, hpl, hD, hD0]


end ProPGrothendieck.ChordMapOverTilt
