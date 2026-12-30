import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.ImmediateCompletion

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open NumberField IsDedekindDomain
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Geo Eps Imm uu)

theorem co_gl (hTH : AbsoluteGrothendieck.DegreeOnePrimeRigidity.TH_Cut) (hImm : AbsoluteGrothendieck.LocalLinesDensityOne.CompletionIsImmediate) (hCan : Can_Cut) (hBC : ConstantExtensionAffine)
    (h : ∀ (l : ℕ) [Fact l.Prime], AuxiliaryStatement l ∧ DecompositionGroupsDensityOne l ∧ Quo_Cut l ∧ Ex_Cut l ∧ Loc_Cut l) : ProLLineOfDensityOne := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x P p hε hc hs hPre hMk hP hF l _ Ω _ _ _ _ _ ι ho
  obtain ⟨hNE, hDens, hQuo, hEx, hLoc⟩ := h l
  have hp : Function.Injective p := by
    obtain ⟨v, hv⟩ := (hTH k P hP).2.nonempty
    obtain ⟨y, hy, -, hu⟩ := hF v hv
    intro i j hij
    have h1 : uu y 0 i = uu y 0 j := by rw [hu, hu, hij]
    have h2 : y 1 - y 0 ≠ 0 := sub_ne_zero.2 fun e => absurd (hy e) (by simp)
    exact hy (sub_left_inj.1 ((div_left_inj' h2).1 h1))
  obtain ⟨hN, _, _, pr₁, z, hpr, hz, hMX, hFre⟩ := hQuo k E pr m x hc hs hPre hMk
  obtain ⟨E', _, _, _, _, _, _, pr', z', π', hMX', hFre', hMp', hs', hk'⟩ := hEx k Ω ι ε m p hε ho hp
  have loc : ∀ v ∈ P, ∃ D : Subgroup (AbsGaloisGroup₂ k), (∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (w : Valuation K (WithZero (Multiplicative ℤ))) (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (ι : Kb k →+* Ω),
      Imm v K w ∧ IsEmbeddingOverBase K ι ∧ D = EmbeddingDecompositionGroup K ι) ∧ ∃ θ : pr'.ker ≃* pr₁.ker, Iso D pr₁ pr' z z' θ := by
    intro v hv
    obtain ⟨y, hy, ⟨Ω', _, _, _, _, _, ι', π, f1, f2, f3, f4, f5⟩, hu⟩ := hF v hv
    refine ⟨EmbeddingDecompositionGroup (v.adicCompletion k) ι', ⟨_, _, _, _, Ω', _, _, ι', hImm k v, f1, rfl⟩, ?_⟩
    obtain ⟨π'', h''⟩ := hBC k Ω ι (v.adicCompletion k) Ω' ι' E' pr' ε m z' p y π' hε ho f1 hy hu hMp'
    refine hLoc k (v.adicCompletion k) Ω' ι' _ E' pr₁ pr' ε (m + 2) z z' y
      ((QuotientGroup.mk' (ProLResidual l pr.ker)).comp π) π'' hε f1 hMX.1 hMX'.1 hy hFre hFre'
      ⟨QuotientGroup.continuous_mk.comp f2, fun γ s => ?_, ?_, fun c => ?_⟩ h''
    · rw [← f3, ← hpr]; rfl
    · rintro γ ⟨O, a, h1, h2, h3⟩
      rw [MonoidHom.comp_apply, f4 O a h1 h2 γ h3, map_one]
    · obtain ⟨O, f, ν, h1, h2, h3, h4, h5⟩ := f5 c
      refine ⟨ν, ⟨(f : E ⧸ ProLResidual l pr.ker), by rw [MonoidHom.mem_ker, hpr]; exact h2⟩, ⟨O, h1, h3, h4⟩, ?_⟩
      rw [MonoidHom.comp_apply, h5, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hz]; rfl
  choose! D hD1 hD2 using loc
  obtain ⟨hχ, hcov⟩ := hDens k P D hP hD1
  obtain ⟨Φ, ⟨c1, c2, c3⟩, -⟩ := hNE (AbsGaloisGroup₂ k) (chi l k) _ E' pr₁ pr' (m + 2) m z z' id ⊤ _ hχ hFre hMX hMX' hcov
    (by rintro _ ⟨v, hv, -, rfl⟩; exact hD2 v hv)
  have hζ := fun c : Fin (m + 2) => hCan k Ω (fun M : ℕ+ => ι (ε M)) (p c)
    (fun M => (hε.1 M).map_of_injective ι.injective) (fun M N => by rw [← map_pow, hε.2])
  refine ⟨hN, Φ.toMonoidHom.comp π', c1.comp hMp'.1, Φ.surjective.comp hs', fun γ e he s => ?_, fun γ => ?_,
    fun c => ⟨(hζ c).1, fun ν hν => ?_⟩⟩
  · have he' : Φ (π' γ) = e := he
    rw [← hpr, ← he', c2, hMp'.2.1]
  · rw [← hk']
    exact map_eq_one_iff Φ Φ.injective
  · obtain ⟨ν₀, f, h1, h2⟩ := hMp'.2.2.2 c
    obtain ⟨g, hg, rfl⟩ := (hζ c).2 ν₀ ν h1 hν
    obtain ⟨t, ht, h3⟩ := c3 c
    obtain ⟨e, he⟩ := QuotientGroup.mk_surjective (Φ (π' g) * Φ f * t)
    have hg1 : pr' (π' g) = 1 := AlgEquiv.ext fun s => ι.injective (by
      rw [hMp'.2.1]
      have h4 : IsAlgebraic k s := Algebra.IsAlgebraic.isAlgebraic s
      exact hg _ (h4.ringHom_of_comp_eq (RingHom.id k) ι (fun _ _ e => e) (RingHom.ext fun c => (ho c).symm)))
    refine ⟨e, ?_, ?_⟩
    · rw [MonoidHom.mem_ker, ← hpr, he, map_mul, map_mul, c2, c2, hg1, f.2, ht, one_mul, one_mul]
    · show Φ (π' (g * ν₀ * g⁻¹)) = _
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, he, ← hz, map_mul π', map_mul π', map_inv, h2,
        Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
      simp only [map_mul, map_inv]
      rw [h3]; group

theorem co_dn (hD : AbsoluteGrothendieck.LocalLinesDensityOne.DensityOneLinesFirstHalf) (hG : ProLLineOfDensityOne) : GlobalLineOfDensityOne := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x e P d h1 h2 hε hc hs hPre hMk hd hV hP hF
  obtain ⟨p, p0, p1, pi, pe, pu⟩ := (hD k E pr ε m x e P h1 h2 hε hc hs hPre hMk).2 d hd hV hP hF
  exact ⟨p, p0, p1, pi, pe, hG k E pr ε m x P p hε hc hs hPre hMk hP fun v hv =>
    (hF v hv).imp fun y hy => ⟨hy.1, hy.2, pu v y hy.1 hy.2⟩⟩

end AbsoluteGrothendieck.GenusZeroProLGluing
