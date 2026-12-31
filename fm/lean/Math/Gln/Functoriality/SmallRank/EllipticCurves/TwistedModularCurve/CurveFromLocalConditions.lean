import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.SupersingularDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.TorsionMatrices
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalConditions
open Matrix EllipticTateModule CharactersWithLocalConditions AutomorphyLiftingStatement WeierstrassCurve MoretBaillyTheory MoretBaillyTheory.WeierstrassNormalFormTorsion MoretBaillyTheory.TorsionBasisGaloisMatrices
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealModularity.P

theorem flatAuxiliaryCurveImplication_holds : FlatAuxiliaryCurveImplication := by
  intro glob yq
  refine ⟨4, fun l _ hl4 => ?_⟩
  have hlp : l.Prime := Fact.out
  have hl5 : 5 ≤ l := hl4
  have hl2 : l ≠ 2 := by omega
  have hl3 : l ≠ 3 := by omega
  obtain ⟨N, hN, hNu, hG⟩ := glob l hl5
  refine ⟨N, hN, hNu, fun F r S hTR hUn hrz hdet hAt hS => ?_⟩
  have hdet' : ∀ g ∈ Gal F, (r g).val.det = um l (ez l g) := hdet
  obtain ⟨S', s1, s2, s3, s4, s5⟩ := exists_prime_orbit_representatives hTR.1 S hlp
  obtain ⟨E, β, hE, ha₁, ha₃, hβ, hEl⟩ := hG F r S' hTR hUn hrz hdet s2 s5 (fun P hP => by
    rcases s1 P hP with h | ⟨hm, hlP⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hS P h
      exact ⟨h1, .inr ⟨h2, h3, h4, h5⟩⟩
    · obtain ⟨h1, h2⟩ := hAt P hm hlP
      exact ⟨hm, .inl ⟨hlP, h1, h2⟩⟩)
  obtain ⟨hadd, -, -, htf, htl⟩ := EllipticTateModule.L.existenceProperty F E hE
  obtain ⟨⟨e, ρ, hT⟩, hT2⟩ := htl l
  obtain ⟨hρhom, -, -, -⟩ := hT2 e ρ hT
  obtain ⟨R, hRh, hRd, hRE⟩ := basis_rep MoretBaillyTheory.torsionBasisReduction_holds hE hadd hT hρhom hβ
  have hRd' : ∀ g ∈ Gal F, (R g).val.det = um l (ez l g) := fun g hg => by
    rw [hRd, det_reduction_eq_toZMod_det, EllipticTateModule.L.tateDeterminantCyclotomic_holds l F E e ρ hE hT g hg]; rfl
  obtain ⟨⟨e', ρ', hT'⟩, hT'2⟩ := htl 3
  obtain ⟨hρ'hom, -, hρ'tf, -⟩ := hT'2 e' ρ' hT'
  obtain ⟨β', hβ', hβ'E⟩ := tate_basis hT' hadd
  have hmdz : IsOpenKernelHom (Gal F) (md ρ') := ⟨fun a ha b hb => by simp [md, hρ'hom a ha b hb], tf F E 3,
    (htf 3 (by norm_num)).1, fun g hg => md_eq_one_of_dvd_sub_one₂ ρ' g ((hρ'tf 1 g hg.1).1 (by rw [pow_one]; exact hg.2))⟩
  obtain ⟨F', A', hGal, hTR', hOv, hloc', hα, -⟩ := yq l 3 F E r (md ρ') β β' S' (fun _ => E)
    hlp Nat.prime_three hl2 (by norm_num) hl3 hTR hE ha₁ ha₃ hrz hmdz hβ hβ'
    (fun g hg M hM => by rw [eqv_unique hβ.1 hM (hRE g hg), hRd' g hg, hdet' g hg])
    (fun g hg M hM => by rw [eqv_unique hβ'.1 hM (hβ'E g hg)])
    (fun c hc hcc => ⟨conj_equiv_at_complexConjugation hl2 hRh hrz.1 hRd' hdet' hc hcc (hRE c hc),
      ⟨1, Matrix.det_one, fun σ hσ => by
        rw [Set.mem_singleton_iff] at hσ; subst hσ; exact hβ'E _ hc⟩⟩)
    s2
    (fun P hP => by
      obtain ⟨hgood, hseq⟩ := hEl P hP
      have hm : P.IsMaximal := by
        rcases s1 P hP with h | h
        · exact (hS P h).1
        · exact h.1
      have hH : AutomorphyLiftingStatement.loc F P ≤ Gal F := inf_le_right
      exact ⟨hm, hE, ha₁, ha₃, hgood, .inl ⟨rfl, hseq, 1, Matrix.det_one, fun σ hσ => hβ'E σ (hH hσ)⟩⟩)
  refine ⟨F', A', hGal, hTR', hOv, torIso_of MoretBaillyTheory.torsionBasisReduction_holds hOv (EllipticTateModule.L.existenceProperty F' A' hOv).1 hα, fun P hP g hg => ?_,
    fun P hP hlP => ?_⟩
  · obtain ⟨g₀, hg₀, P', hP', rfl⟩ := s3 P hP
    rw [smul_smul]
    exact hloc' P' hP' (g * g₀) ((Gal F).mul_mem hg hg₀)
  · obtain ⟨g₀, hg₀, P', hP', rfl⟩ := s4 P hP hlP
    exact hloc' P' hP' g₀ hg₀

end TotallyRealModularity.P
