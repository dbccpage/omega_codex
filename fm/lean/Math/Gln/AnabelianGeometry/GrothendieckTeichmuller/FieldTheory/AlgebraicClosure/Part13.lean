import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

private theorem loopGenerator_gen (hF : FreeFundamentalGroup) (hX : X1) (hV : ValuationStatement₂) (hC : ConjugacyStatement) (hI : GaloisAlgebraStatementB) (hK : KummerStatement₂)
    (j : Qb →+* ℂ) (π : GeometricGaloisGroup₂ →ₜ* F2) (b : PuncturedLine a01) (γ δ η : Path b b) (hL : IsContinuationInCircleBasis j π γ δ)
    (hs : Function.Surjective π) (g : F2) (hg : ev (cls γ) (cls δ) g = cls η) (p c : Qb)
    (hc : c ≠ 0) (hη : Circ (S := Set.range a01.1) (j p) η) (u : RatFuncClosure₂) (hu : u = c * (tt - p)) :
    Gen j π u g := by
  obtain ⟨hstd, J, x, π0, hJ, hpi, ε, hε, hrel⟩ := hL
  have hB := hF.2 b γ δ hstd
  have hinj : Function.Injective (ev (cls γ) (cls δ)) := fun u v h => hB.injOn trivial trivial h
  constructor
  · obtain ⟨V, hG, hv⟩ := hV.1 p
    obtain ⟨L, hLm, hLt, hVL⟩ := hV.2.2 j V p hG hv
    obtain ⟨ε', hε', hD⟩ := hI j J L _ x π0 p b η hJ hLm hpi hLt hη
    obtain ⟨k, -, hk⟩ := hB.surjOn (P.mul (P.inv hε) hε')
    have key : ∀ (a : GeometricGaloisGroup₂) (m : ProfiniteInt₃), π0 a = zp (ε' * cls η * ε'⁻¹) m →
        k⁻¹ * π a * k⁻¹⁻¹ = zp g m := by
      intro a m h
      apply hinj
      rw [(hX.2 _ _ (ev (cls γ) (cls δ)) g 1 m).1, hg, inv_inv, map_mul, map_mul, map_inv, hk]
      rw [(hX.2 _ _ (ContinuousMonoidHom.id _) (cls η) ε' m).2.1, hrel] at h
      calc _ = ε'⁻¹ * (ε * ev (cls γ) (cls δ) (π a) * ε⁻¹) * ε' := by group
        _ = _ := by rw [h]; group
    obtain ⟨a, ha⟩ := hs k⁻¹
    obtain ⟨V', hG', hv', hI'⟩ := hC.2 V a hG
    have hfix : ∀ d : Qb, a.1 d = d := a.2
    have ht : a.1 tt = tt := a.1.commutes _
    refine ⟨V', hG', hv' u ?_ ?_, ?_⟩
    · rw [hu, map_mul, map_sub, hfix, hfix, ht]
    · rw [hu, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (hG c))
        zero_le hv
    · rw [hI', hVL]
      ext w
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        obtain ⟨m, hm⟩ : π0 d ∈ Set.range (zp (ε' * cls η * ε'⁻¹)) := hD ▸ ⟨d, hd, rfl⟩
        refine ⟨m, ?_⟩
        rw [map_mul, map_mul, map_inv, ha, key d m hm.symm]
      · rintro ⟨m, rfl⟩
        obtain ⟨d, hd, hm⟩ : zp (ε' * cls η * ε'⁻¹) m ∈ π0 '' Dec L := hD ▸ ⟨m, rfl⟩
        refine ⟨_, ⟨d, hd, rfl⟩, ?_⟩
        rw [map_mul, map_mul, map_inv, ha, key d m hm]
  · intro a ha N r z hN hr hz
    have h := hK J _ x π0 p c b η a N r hpi (by rw [hJ.1 p]; exact hη) hc hN (hr.trans hu) ε hε
      (by rw [hrel, ha, hg])
    apply J.injective
    rw [h, map_mul, hJ.1 z, hz, ex]
    congr 2
    push_cast
    ring

theorem joinThirdImplication_holds : joinThirdImplication := by
  intro hF hX hV hC hI hK j π b γ δ hL hs
  have hstd := hL.1
  constructor
  · refine loopGenerator_gen hF hX hV hC hI hK j π b γ δ γ hL hs fx (by simp [ev, fx, Hat.lift_of]) 0 1
      one_ne_zero ?_ tt (by simp)
    rw [map_zero]
    refine ⟨⟨0, by simp [a01]⟩, ?_, fun s => ?_⟩
    · rintro _ ⟨i, rfl⟩ hi
      rw [hstd.1]
      fin_cases i
      · simp [a01] at hi
      · simp [a01]; norm_num
    · rw [(hstd.2 s).1, hstd.1, ex]; ring
  · refine loopGenerator_gen hF hX hV hC hI hK j π b γ δ δ hL hs fy (by simp [ev, fy, Hat.lift_of]) 1 (-1)
      (neg_ne_zero.2 one_ne_zero) ?_ (1 - tt) (by simp)
    rw [map_one]
    refine ⟨⟨1, by simp [a01]⟩, ?_, fun s => ?_⟩
    · rintro _ ⟨i, rfl⟩ hi
      rw [hstd.1]
      fin_cases i
      · simp [a01]; norm_num
      · simp [a01] at hi
    · rw [(hstd.2 s).2, hstd.1, ex]; ring

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
