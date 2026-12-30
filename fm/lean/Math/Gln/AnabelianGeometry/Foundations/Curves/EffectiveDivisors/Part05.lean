import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.GenericDegreeThree
import Gln.AnabelianGeometry.Foundations.Curves.EffectiveDivisors.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorSpan.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPair.PrincipalDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem GaloisActionAdditivity.galoisAction_divisor_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (σ : Ω ≃ₐ[K] Ω) (X Y : C.Dv) : C.gs σ (X + Y) = C.gs σ X + C.gs σ Y := by
  show B.HDiv.push (C.lift σ) _ = B.HDiv.push (C.lift σ) _ + B.HDiv.push (C.lift σ) _
  rw [map_add]

theorem GaloisActionAdditivity.galoisAction_divisor_sub {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (σ : Ω ≃ₐ[K] Ω) (X Y : C.Dv) : C.gs σ (X - Y) = C.gs σ X - C.gs σ Y := by
  show B.HDiv.push (C.lift σ) _ = B.HDiv.push (C.lift σ) _ - B.HDiv.push (C.lift σ) _
  rw [map_sub]

theorem GaloisActionAdditivity.y1O (hCo : SpecialDivisorStatements.GenericPointUniqueDifference) (hTk : SpecialDivisorStatements.DivisorFieldOfNonzeroMultiple) (hWd : SpecialDivisorStatements.NoUniversallySpecialPlace) :
    EffectiveDivisorStatements.Y1O := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C hC T₀ Φ d η i hJd hT₀ ι hι n₀ hn₀ π hπ hg hNH
  intro n hn P₁ V₁ P₂ V₂ hG hrel
  have : IsAlgClosed Ω := hU.2.2.1
  have hk : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hPv := placeDivisorSecondStatement_holds p K k Ω hp hU C hC
  have hac := JacobianConstruction.ac p K k Ω hp hU C hC
  have hmemV : ∀ V : C.CurvePlace₂, C.pnt V - C.pnt C.inf ∈ B.DegreeZeroDivisors Ω C.F := fun V =>
    RationalPointSpecialization.mem2 hp hU hC V C.inf
  let yV : C.CurvePlace₂ → T₀.M := fun V => i.symm ⟨_, hmemV V⟩
  have hiyV : ∀ V, (i (yV V) : C.Dv) = C.pnt V - C.pnt C.inf := fun V => by
    show ((i (i.symm ⟨_, hmemV V⟩)) : C.Dv) = _
    rw [AddEquiv.apply_symm_apply]
  have hπV : ∀ V, π V = ι (n₀ • ZarhinThetaJacobians.cl T₀ (yV V)) := fun V => hπ V (yV V) (hiyV V)
  have hiz : ∀ (m : ℤ) (y : T₀.M), (i (m • y) : C.Dv) = m • (i y : C.Dv) := by
    intro m y; rw [map_zsmul]; rfl
  have hflT : ∀ y, T₀.fl y = C.fl (i y : C.Dv) := hJd.2.2.2.2.2.2.1
  have hnn : n * n₀ ≠ 0 := mul_ne_zero hn hn₀
  set X : C.Dv := C.pnt V₁ - C.pnt V₂ - C.pnt P₁ + C.pnt P₂ with hXdef
  have hiX : (i (yV V₁ - yV V₂ - yV P₁ + yV P₂) : C.Dv) = X := by
    rw [map_add, map_sub, map_sub]
    show (i (yV V₁) : C.Dv) - (i (yV V₂) : C.Dv) - (i (yV P₁) : C.Dv) + (i (yV P₂) : C.Dv) = X
    rw [hiyV, hiyV, hiyV, hiyV, hXdef]; abel
  have hX0 : X ∈ B.DegreeZeroDivisors Ω C.F := by rw [← hiX]; exact (i _).2
  have e : ι ((n * n₀) • ZarhinThetaJacobians.cl T₀ (yV V₁ - yV V₂ - yV P₁ + yV P₂)) = 0 := by
    have hrel' : n • (π P₁ + -π P₂) = n • (π V₁ + -π V₂) := by simpa only [Pi.neg_apply] using hrel
    have h' : n • (π V₁ + -π V₂) - n • (π P₁ + -π P₂) = 0 := by rw [hrel', sub_self]
    rw [← h', hπV, hπV, hπV, hπV]
    simp only [ZarhinThetaJacobians.cl, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, mul_smul, smul_add,
      smul_sub, smul_neg, map_add, map_sub, map_neg, map_zsmul]
    abel
  have hm : (n * n₀) • (yV V₁ - yV V₂ - yV P₁ + yV P₂) ∈ T₀.Λ := by
    have h0 : (n * n₀) • ZarhinThetaJacobians.cl T₀ (yV V₁ - yV V₂ - yV P₁ + yV P₂) = 0 := hι (e.trans (map_zero ι).symm)
    have h1 : ZarhinThetaJacobians.cl T₀ ((n * n₀) • (yV V₁ - yV V₂ - yV P₁ + yV P₂)) = 0 := by
      show (QuotientAddGroup.mk _ : T₀.M ⧸ T₀.Λ) = 0
      rw [QuotientAddGroup.mk_zsmul]; exact h0
    exact (QuotientAddGroup.eq_zero_iff _).1 h1
  have hXk : C.fl X ≤ k0 K k Ω := by
    have hle : T₀.fl ((n * n₀) • (yV V₁ - yV V₂ - yV P₁ + yV P₂)) ≤ k0 K k Ω := by
      rw [hT₀.o5c _ hm]; exact bot_le
    rw [hflT, hiz, hiX] at hle
    exact hTk p K k Ω hp hU C hC T₀ Φ d η i hJd hT₀ _ hk X hX0 _ hnn hle
  have hflneg : ∀ Y ∈ B.DegreeZeroDivisors Ω C.F, C.fl (-Y) ≤ C.fl Y := by
    intro Y hY
    have h0 := JacobianConstruction.j5 p K k Ω hp hU C hC ⊥ 0 Y (AddSubgroup.zero_mem _) hY
    have hfl0 : C.fl 0 = ⊥ := (h0.2.1 0 (AddSubgroup.zero_mem _)).2
    have := h0.2.2.2.2.2.1
    rw [zero_sub, hfl0, bot_sup_eq] at this
    exact this
  have hdeg2 : ∀ x y : C.CurvePlace₂, (C.pnt x + C.pnt y).deg = 2 := by
    intro x y
    show B.HDiv.deg (C.pnt x + C.pnt y) = 2
    rw [PointDivisorDegreeEll.deg_add, PointDivisorDegreeEll.deg_pointDivisor hU hC, PointDivisorDegreeEll.deg_pointDivisor hU hC]; rfl
  have hpn : ∀ V : C.CurvePlace₂, (0 : C.Dv) ≤ C.pnt V := fun V => Finsupp.single_nonneg.2 zero_le_one
  have hnh : ∀ x y z w : C.CurvePlace₂, C.pnt z + C.pnt w - (C.pnt x + C.pnt y) ∈ B.Prin Ω C.F →
      C.pnt x + C.pnt y = C.pnt z + C.pnt w := by
    intro x y z w hP
    by_contra hne
    have h2 := RiemannRochConstantValue.two_le hp hU hC (add_nonneg (hpn x) (hpn y)) (add_nonneg (hpn z) (hpn w)) hne hP
    have h1 := hNH.2 _ (hdeg2 x y)
    omega
  by_cases h1 : V₁ = P₁
  · subst h1
    refine ⟨rfl, ?_⟩
    have e2 : C.pnt V₂ - C.pnt P₂ = -X := by rw [hXdef]; abel
    have hfl : C.fl (C.pnt V₂ - C.pnt P₂) ≤ k0 K k Ω := by
      rw [e2]; exact (hflneg X hX0).trans hXk
    exact hCo p K k Ω hp hU C hC hg (k0 K k Ω) hk le_rfl P₂ V₂ hG.1 hfl
  exfalso
  obtain ⟨y, hy, hsupp⟩ := JacobianConstruction.jc p K k Ω hp hU C hC (k0 K k Ω) X hk hX0 hXk
  set τ := X + y with hτ
  obtain ⟨L₂, hL₂, hP₂L₂, halg₂⟩ := GenericPointsIndependent.exists_closure_point_field hp hU hC P₂
  have hkL₂ : k0 K k Ω ≤ L₂ := ((c0_of p K k Ω hp hU).2.1 L₂ hL₂).1
  have hP₁L₂ : C.IsGenericPointOver L₂ P₁ := RationalPointLift.generic_over_closures_of_pair_swap hp hU hC hG L₂ hL₂ hP₂L₂ halg₂
  have hP₂pt : C.IsRationalPointOver L₂ P₂ := DegreeTwoEffectiveDivisor.rationalPoint_of_pointField_le hp hU hC hP₂L₂
  have hPtbot : C.IsRationalPointOver ⊥ C.inf := hC.2.2.2.2.2.2.2.1
  have hinfk : C.IsRationalPointOver (k0 K k Ω) C.inf := RationalSupport.pt_mono ⊥ _ bot_le hPv _ hPtbot
  have hinfL : C.IsRationalPointOver L₂ C.inf := RationalSupport.pt_mono ⊥ _ bot_le hPv _ hPtbot
  have hτL₂ : ∀ W ∈ τ.support, C.IsRationalPointOver L₂ W := fun W hW =>
    RationalSupport.pt_mono _ _ hkL₂ hPv _ (hsupp W hW)
  have hP12 : P₁ ≠ P₂ := by
    rintro rfl; exact ThetaTensorSpanPart01.not_rational_of_generic le_rfl hP₁L₂ hP₂pt
  obtain ⟨s, hag, hrp⟩ := ((placeDivisorEleventhStatement_of jR_holds) p K k Ω hp hU C hC L₂ P₁ hkL₂ hP₁L₂).1
    (BaseSpecialization.sp0 Ω) C.inf (fun c _ => BaseSpecialization.identitySpecialization_to_self c)
  have hsL : s.IsSpecializationOver L₂ := fun c hc => hag c hc c (BaseSpecialization.identitySpecialization_to_self c)
  have hsk : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hkL₂ hc)
  obtain ⟨u, rd, rp, hRj⟩ := jR_holds p K k Ω hp hU C hC s hsk
  have hj8 := JacobianConstruction.j8 p K k Ω hp hU C hC s u rd rp hsk hRj
  have hfix1 : ∀ W ∈ τ.support, rp W = id W := fun W hW => hj8.2.1 L₂ W hsL hL₂ (hτL₂ W hW)
  have hY1 := (JacobianConstruction.j8L p K k Ω hp hU C hC s u rd rp hsk hRj).1 _ ((B.Prin Ω C.F).neg_mem hy)
  have hmap1 : Finsupp.mapDomain rp (-y) =
      C.pnt (rp V₁) - C.pnt (rp V₂) - C.pnt C.inf + C.pnt P₂ - τ := by
    have e3 : -y = X - τ := by rw [hτ]; abel
    rw [e3, Finsupp.mapDomain_sub, Finsupp.mapDomain_congr hfix1, Finsupp.mapDomain_id, hXdef]
    unfold Cv.pnt
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_sub,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, hrp u rd rp hRj, hj8.2.1 L₂ P₂ hsL hL₂ hP₂pt]
  rw [hmap1] at hY1
  obtain ⟨s', hag', hrp'⟩ := ((placeDivisorEleventhStatement_of jR_holds) p K k Ω hp hU C hC (k0 K k Ω) P₂ le_rfl hG.1).1
    (BaseSpecialization.sp0 Ω) C.inf (fun c _ => BaseSpecialization.identitySpecialization_to_self c)
  have hsk' : s'.IsSpecializationOver (k0 K k Ω) := fun c hc => hag' c hc c (BaseSpecialization.identitySpecialization_to_self c)
  obtain ⟨u', rd', rp', hRj'⟩ := jR_holds p K k Ω hp hU C hC s' hsk'
  have hj8' := JacobianConstruction.j8 p K k Ω hp hU C hC s' u' rd' rp' hsk' hRj'
  have hfix2 : ∀ W ∈ τ.support, rp' W = id W := fun W hW =>
    hj8'.2.1 (k0 K k Ω) W hsk' hk (hsupp W hW)
  have hY2 := (JacobianConstruction.j8L p K k Ω hp hU C hC s' u' rd' rp' hsk' hRj').1 _ hY1
  set a := rp' (rp V₁) with ha_def
  set b := rp' (rp V₂) with hb_def
  have hab : C.pnt a - C.pnt b - τ ∈ B.Prin Ω C.F := by
    have hmap2 : Finsupp.mapDomain rp' (C.pnt (rp V₁) - C.pnt (rp V₂) - C.pnt C.inf + C.pnt P₂ - τ) =
        C.pnt a - C.pnt b - τ := by
      rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_congr hfix2, Finsupp.mapDomain_id]
      unfold Cv.pnt
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_sub, Finsupp.mapDomain_sub,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, hrp' u' rd' rp' hRj', hj8'.2.1 (k0 K k Ω) C.inf hsk' hk hinfk]
      abel
    rw [← hmap2]; exact hY2
  have hτ0 : τ ∈ B.DegreeZeroDivisors Ω C.F := add_mem hX0 (mem_degreeZero_of_mem_principal hU hC hy)
  have hflτ : C.fl τ ≤ k0 K k Ω := (JacobianConstruction.jp p K k Ω hp hU C hC (k0 K k Ω) τ hsupp).2.2 hτ0
  have hab0 := RationalPointSpecialization.mem2 hp hU hC a b
  have hflab : C.fl (C.pnt a - C.pnt b) ≤ k0 K k Ω := by
    have e4 : C.pnt a - C.pnt b = τ + (C.pnt a - C.pnt b - τ) := by abel
    rw [e4, ((JacobianConstruction.j5 p K k Ω hp hU C hC (k0 K k Ω) τ τ hτ0 hτ0).2.1 _ hab).1]
    exact hflτ
  have hswap : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) →
      (a = C.gp σ a ∧ C.gp σ b = b) ∨ (a = b ∧ C.gp σ b = C.gp σ a) := by
    intro σ hσ
    have hJ5 := JacobianConstruction.j5 p K k Ω hp hU C hC (k0 K k Ω) _ _ hab0 hab0
    have h4 := (hJ5.2.2.2.1 σ).2 (fun c hc => hσ c (hflab hc))
    have hgs : C.gs σ (C.pnt a - C.pnt b) = C.pnt (C.gp σ a) - C.pnt (C.gp σ b) := by
      rw [← DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp, ← DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp]
      show B.HDiv.push (C.lift σ) _ = B.HDiv.push (C.lift σ) _ - B.HDiv.push (C.lift σ) _
      rw [map_sub]
    rw [hgs] at h4
    have e5 : C.pnt (C.gp σ a) + C.pnt b - (C.pnt a + C.pnt (C.gp σ b)) =
        C.pnt (C.gp σ a) - C.pnt (C.gp σ b) - (C.pnt a - C.pnt b) := by abel
    rw [← e5] at h4
    exact DegreeTwoEffectiveDivisor.pair_eq (hnh _ _ _ _ h4)
  by_cases habe : a = b
  ·
    rw [habe, sub_self, zero_sub] at hab
    have hτP : τ ∈ B.Prin Ω C.F := by simpa using (B.Prin Ω C.F).neg_mem hab
    have hXP : C.pnt V₁ + C.pnt P₂ - (C.pnt V₂ + C.pnt P₁) ∈ B.Prin Ω C.F := by
      have e6 : C.pnt V₁ + C.pnt P₂ - (C.pnt V₂ + C.pnt P₁) = τ - y := by rw [hτ, hXdef]; abel
      rw [e6]; exact sub_mem hτP hy
    rcases DegreeTwoEffectiveDivisor.pair_eq (hnh _ _ _ _ hXP) with ⟨_, h6⟩ | ⟨_, h6⟩
    · exact hP12 h6
    · exact h1 h6.symm
  · have hak : C.IsRationalPointOver (k0 K k Ω) a := by
      refine ((JacobianConstruction.pc p K k Ω hp hU C hC (k0 K k Ω) a hk).1).1 fun σ hσ => ?_
      rcases hswap σ hσ with ⟨h7, _⟩ | ⟨h7, _⟩
      · exact h7.symm
      · exact absurd h7 habe
    have hbk : C.IsRationalPointOver (k0 K k Ω) b := by
      refine ((JacobianConstruction.pc p K k Ω hp hU C hC (k0 K k Ω) b hk).1).1 fun σ hσ => ?_
      rcases hswap σ hσ with ⟨_, h7⟩ | ⟨h7, _⟩
      · exact h7
      · exact absurd h7 habe
    have hD : C.pnt P₁ + C.pnt V₂ + C.pnt a - (C.pnt V₁ + C.pnt P₂ + C.pnt b) ∈ B.Prin Ω C.F := by
      have e7 : C.pnt P₁ + C.pnt V₂ + C.pnt a - (C.pnt V₁ + C.pnt P₂ + C.pnt b) =
          (C.pnt a - C.pnt b - τ) + y := by rw [hτ, hXdef]; abel
      rw [e7]; exact add_mem hab hy
    have hbP : b ≠ P₁ := by
      rintro rfl
      exact ThetaTensorSpanPart01.not_rational_of_generic hkL₂ hP₁L₂ hbk
    have hne : C.pnt V₁ + C.pnt P₂ + C.pnt b ≠ C.pnt P₁ + C.pnt V₂ + C.pnt a := by
      intro h8
      have h9 := congrArg (fun D : C.Dv => D P₁) h8
      simp only [Cv.pnt, Finsupp.add_apply, Finsupp.single_apply] at h9
      rw [if_neg h1, if_neg (Ne.symm hP12), if_neg hbP, if_pos trivial] at h9
      split_ifs at h9 <;> omega
    have h2 := RiemannRochConstantValue.two_le hp hU hC (add_nonneg (add_nonneg (hpn V₁) (hpn P₂)) (hpn b))
      (add_nonneg (add_nonneg (hpn P₁) (hpn V₂)) (hpn a)) hne hD
    have hV₁L : C.IsRationalPointOver L₂ V₁ := by
      by_cases hgV : C.IsGenericPointOver L₂ V₁
      · exact (GenericDegreeThreeDivisor.wd2 hWd hp hU hC hNH.1 hL₂ hkL₂ hG.1 hP₂pt hbk hgV h2).elim
      · exact DegreeTwoEffectiveDivisor.rationalPoint_of_pointField_le hp hU hC (RationalPointLift.pointField_le_of_not_generic hp hU hC hL₂ hkL₂ hgV)
    have haL : C.IsRationalPointOver L₂ a := RationalSupport.pt_mono _ _ hkL₂ hPv _ hak
    have hbL : C.IsRationalPointOver L₂ b := RationalSupport.pt_mono _ _ hkL₂ hPv _ hbk
    have horb : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L₂, σ c = c) → C.gp σ P₁ = P₁ ∨ C.gp σ P₁ = V₂ := by
      intro σ hσ
      have fx : ∀ W : C.CurvePlace₂, C.IsRationalPointOver L₂ W → C.gp σ W = W := fun W hW => (hac.2.2 σ).2.2 L₂ W hW hσ
      set E₂ := C.pnt V₁ + C.pnt P₂ + C.pnt b - C.pnt a with hE₂
      have hDE : C.pnt P₁ + C.pnt V₂ - E₂ ∈ B.Prin Ω C.F := by
        have e8 : C.pnt P₁ + C.pnt V₂ - E₂ =
            C.pnt P₁ + C.pnt V₂ + C.pnt a - (C.pnt V₁ + C.pnt P₂ + C.pnt b) := by rw [hE₂]; abel
        rw [e8]; exact hD
      have hgsE : C.gs σ E₂ = E₂ := by
        rw [hE₂, GaloisActionAdditivity.galoisAction_divisor_sub, GaloisActionAdditivity.galoisAction_divisor_add, GaloisActionAdditivity.galoisAction_divisor_add, DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp,
          DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp, DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp, DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp, fx V₁ hV₁L, fx P₂ hP₂pt, fx b hbL,
          fx a haL]
      have hgsDE := DegreeTwoEffectiveDivisor.gs_mem_principal hp hU hC σ hDE
      rw [GaloisActionAdditivity.galoisAction_divisor_sub, GaloisActionAdditivity.galoisAction_divisor_add, DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp, DegreeTwoEffectiveDivisor.gs_pnt_eq_pnt_gp, hgsE] at hgsDE
      have hPP : C.pnt (C.gp σ P₁) + C.pnt (C.gp σ V₂) - (C.pnt P₁ + C.pnt V₂) ∈ B.Prin Ω C.F := by
        have e9 : C.pnt (C.gp σ P₁) + C.pnt (C.gp σ V₂) - (C.pnt P₁ + C.pnt V₂) =
            (C.pnt (C.gp σ P₁) + C.pnt (C.gp σ V₂) - E₂) - (C.pnt P₁ + C.pnt V₂ - E₂) := by abel
        rw [e9]; exact sub_mem hgsDE hDE
      rcases DegreeTwoEffectiveDivisor.pair_eq (hnh _ _ _ _ hPP) with ⟨h10, _⟩ | ⟨_, h10⟩
      · exact Or.inl h10.symm
      · exact Or.inr h10.symm
    have hfin : {W | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L₂, σ c = c) ∧ C.gp σ P₁ = W}.Finite := by
      refine (Set.toFinite ({P₁, V₂} : Set C.CurvePlace₂)).subset ?_
      rintro W ⟨σ, hσ, rfl⟩
      rcases horb σ hσ with h11 | h11
      · rw [h11]; exact Set.mem_insert _ _
      · rw [h11]; exact Set.mem_insert_of_mem _ rfl
    have hPc := JacobianConstruction.pc p K k Ω hp hU C hC L₂ P₁ hL₂
    exact ThetaTensorSpanPart01.not_rational_of_generic le_rfl hP₁L₂ (hPc.1.1 (hPc.2 hfin))

end PadicSections.G.Mv
