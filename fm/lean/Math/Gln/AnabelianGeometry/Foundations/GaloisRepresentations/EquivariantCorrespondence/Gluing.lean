import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Levels
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.RestrictedAction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.CommonExtension
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)

theorem Bl_mono₃ {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
    {M : GaussModel b F} {k k' : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {a : κ} {n : Fin M.n → ℕ} {u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)} {N : ℕ}
    (h : IsRationalDualBasisFamily M k τ a u u' N) (hk : k.1 ≤ k'.1) : IsRationalDualBasisFamily M k' τ a u u' N := by
  intro i
  obtain ⟨h1, h2⟩ := h i
  refine ⟨h1, fun s => ?_⟩
  obtain ⟨x, hx0, hx1, hxg, hr⟩ := h2 s
  exact ⟨x, hx0, hx1, fun σ hσ => hxg σ ⟨hσ.1, fun c hc => hσ.2 c (hk hc)⟩, hr⟩
theorem correspondence_zero {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] : ArtinSchreierPicard.Cor (0 : Pic Ω F →+ Pic Ω F) := by
  refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ?_⟩
  intro D _ _ _
  simp
theorem fixed_of_mem_subfield_closure {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ)
    (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (hac : Ac b.j k τ) (t x : F) (σ : Au l) (hσ : IsIsometryFixingField k σ) (ht : (τ σ).σ t = t)
    (hx : x ∈ Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1}))) : (τ σ).σ x = x := by
  have h := RingHom.eqOn_field_closure (f := (τ σ).σ.toRingHom) (g := RingHom.id F)
    (s := insert t (algebraMap Ω F '' {c | b.j c ∈ k.1})) ?_ hx
  · exact h
  rintro y (rfl | ⟨c, hc, rfl⟩)
  · exact ht
  · obtain ⟨c', hc', hjc⟩ := hac.cst σ hσ c
    have : c' = c := b.j.injective (by rw [hjc]; exact hσ.2 _ hc)
    show (τ σ).σ (algebraMap Ω F c) = algebraMap Ω F c
    rw [hc', this]

theorem Sr_mono₂ {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
    {M : GaussModel b F} {k k' : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (h : M.ActsWithinComponentClasses k τ) (hk : k.1 ≤ k'.1) : M.ActsWithinComponentClasses k' τ :=
  fun σ hσ => h σ ⟨hσ.1, fun c hc => hσ.2 c (hk hc)⟩
theorem correspondenceFromLevelSteps_holds : CorrespondenceFromLevelSteps := by
  intro hM0 hE4 hPX hH0 hH1 hH2 hH3 hH4 hH5 hND hSR l _ Ω F X _ _ _ _ _ j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc'
    hCor hN hSp hB hGal hA0 κ _ b hbj t ζ ζ' J k₁ ht hζt hτt hJ hSc
  have hac := hLo.ac
  have hacb : Ac b.j k τ := by rw [hbj]; exact hac
  have hacb' : Ac b.j k τ' := by rw [hbj]; exact hAc'
  have : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨hchar, -, hmod⟩ := (hM0 l Ω F).2 κ b
  obtain ⟨e, ε, hSs⟩ := hE4 l κ Fact.out hl hchar
  obtain ⟨M0, hM0t, -⟩ := hmod t hac.ff.2.1 ht
  obtain ⟨-, hOnK, -⟩ := hSc M0 k₁ (by rw [hM0t]; exact hζt) le_rfl
  obtain ⟨M, k₀, hMt, -, hMX⟩ := hPX l Ω κ F b k τ e ε t 0 hacb hSs ht correspondence_zero
  obtain ⟨k'', ρ'', f'', R'', _, P'', hk'', ⟨E''⟩⟩ := hH0 l Ω κ b e ε k₀ hl hSs
  obtain ⟨hSr'', hBl'', r'', S'', Xd, -⟩ := hMX k'' ρ'' f'' R'' P'' E'' hk''
  have hζM : ζ.σ M.t = M.t := by
    have h := RingHom.eqOn_field_closure (f := ζ.σ.toRingHom) (g := RingHom.id F)
      (s := insert t (algebraMap Ω F '' {c | b.j c ∈ k.1})) ?_ hMt
    · exact h
    rintro y (rfl | ⟨c, -, rfl⟩)
    · exact hζt
    · show ζ.σ (algebraMap Ω F c) = algebraMap Ω F c
      rw [hOnK c]; rfl
  have hgood : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w := by
    obtain ⟨-, -, -, hw, hg⟩ := Xd.pl
    intro w hwt
    obtain ⟨i, rfl⟩ := (hw w).1 hwt
    exact (hg i).1
  have hCh : IsAdaptedChart M k τ e ζ := by
    refine ⟨fun σ hσ => fixed_of_mem_subfield_closure b k τ hacb t M.t σ hσ (hτt σ hσ) hMt, hζM, hgood, k'', fun k' hk => ?_⟩
    obtain ⟨n, u, u', N0, hb⟩ := hBl''
    exact ⟨Sr_mono₂ hSr'' hk, n, u, u', N0, Bl_mono₃ hb hk⟩
  obtain ⟨-, t', ht', ht'f⟩ := (hM0 l Ω X).1 j k τ' hAc'
  obtain ⟨M', k₀', hM't, hk₀', hM'X⟩ := hPX l Ω κ X b k τ' e ε t' a' hacb' hSs ht' hCor
  have hPx : HasFixedTargetChart M' k τ' e ε a' :=
    ⟨fun σ hσ => fixed_of_mem_subfield_closure b k τ' hacb' t' M'.t σ hσ (ht'f σ hσ) hM't, k₀', hk₀', hM'X⟩
  obtain ⟨g, hRs⟩ := exists_isActionFamily T k τ a θ hLo.cm
  obtain ⟨g', hRs'⟩ := exists_isActionFamily T' k τ' a' (N * θ) (fun σ hσ => (hGal σ hσ).2.2.1)
  obtain ⟨L1, -, hFu, hVp, hrk, hdet, ps, hps0, hpsn, hpss, hSa⟩ :=
    hH1 l Ω F X j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hGal hA0 κ b hbj ζ ζ' k₁ hSc e ε hSs
      M M' hCh hPx g g' hRs hRs' k
  obtain ⟨-, -, -, -, n, u, u', N0, hBl1⟩ := L1.ok.2.1
  obtain ⟨v, w, Ns, Xs, hNs, hRel1, hHeckeCharacterInduction, hXs, hvaluesAtInfinity⟩ :=
    hH2 l Ω κ F X b e ε M M' k τ τ' T T' a a' θ N ζ ζ' L1 (minpoly ℚ_[l] θ).natDegree ps hl hSs hrk hSa n u u' N0 hBl1
  obtain ⟨t2, h2, hCh2, hdisc, hOv, Nv, cv, hNv, hMp⟩ :=
    hH3 l Ω κ F b e ε k τ ζ M hl hSs hacb hOnK hCh _ (Sum.elim v w) Xs hXs
  obtain ⟨k5, hk5⟩ := hH5 l Ω κ F X b e ε {M with t := t2, ff := h2} M' k τ τ' T T' a a' θ N ζ ζ' n u u' N0 ps g v Ns w Xs
    (Nv ∘ Sum.inl) (cv ∘ Sum.inl) (Nv ∘ Sum.inr) (cv ∘ Sum.inr) hl hSs hNs (fun s => hNv _) (fun q => hNv _)
    (fun s => hMp (Sum.inl s)) (fun q => hMp (Sum.inr q)) hXs hacb hvaluesAtInfinity hRs hFu hdet hVp
  obtain ⟨ks2, -, hks2⟩ := exists_common_extension_field k ![k5, L1.k1]
  obtain ⟨L2, hL2, -⟩ :=
    hH1 l Ω F X j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB hGal hA0 κ b hbj ζ ζ' k₁ hSc e ε hSs
      {M with t := t2, ff := h2} M' hCh2 hPx g g' hRs hRs' ks2
  have hk5L : k5.1 ≤ L2.k1.1 := le_trans (hks2 0) hL2
  have lieTransportOfStructure₃ : L1.k1.1 ≤ L2.k1.1 := le_trans (hks2 1) hL2
  have hBl2 := Bl_mono₃ hBl1 lieTransportOfStructure₃
  obtain ⟨hRel2, hInd2⟩ := hH4 l Ω κ F X b e ε M M' k τ τ' T T' a a' θ N ζ ζ' t2 h2 hdisc hOv L1 L2 n u u' N0 ps v Ns _ w
    hl hSs hBl1 hBl2 hRel1 hHeckeCharacterInduction
  obtain ⟨φc, N', hN', hCr, hrel⟩ := hk5 L2 hk5L hBl2 hRel2 hInd2
  exact ⟨φc, g, g', ps, N', hVp, hCr, hN', hRs, hRs', hFu, hps0, hpsn, hpss, hrel⟩
end PadicSections.G.LocalCurveModels
