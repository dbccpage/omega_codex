import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.SplitDegree
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.LocalConclusion
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.HeckeCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.WeilFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Uniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.PrimeStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.EmbeddingsOverPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InductionAtP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam

theorem archimedean_parameter_of_span_eq {G : Fld} [NumberField G] {n : ℕ} {φ φ' : RamanujanSelberg.G G n → ℂ} (h : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ')
    {e : G →+* ℂ} {P : Multiset (ℤ × ℂ)} (hP : HasEmbeddingParameter e φ' P) : HasEmbeddingParameter e φ P := by
  unfold HasEmbeddingParameter ArtinGalois.Aut.HasComplexLocalParameter at *
  rw [h]
  exact hP

theorem sat_val {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (hS : StrongMultiplicityOneHypothesis) {G : Fld} [NumberField G] (ρ : Rep p 1)
    {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hr : LocalCorrespondence.IsLocalLanglandsData ar ε r)
    (ψ : RamanujanSelberg.G G 1 → ℂ) (hψ : RamanujanSelberg.IsCuspForm ψ) (hB : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, ψ, hψ⟩ ρ)
    (w : RamanujanSelberg.Pl G) (hw : (p : 𝓞 G) ∉ w.asIdeal) (i : Qb →+* (lf w).Kb) (hi : RegularReciprocity.St.Over w i)
    (Φ : (lf w).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (g : AbsGaloisRat) (hg : RegularReciprocity.St.IsWeilGroupImage i Φ g) (a : Multiset ℂ) (ha : RamanujanSelberg.Sat w ψ a) :
    ∃ M : LocalCorrespondence.Mat 1, M 0 0 = ι ((ρ g).val 0 0) ∧ M.charpoly.roots = a := by
  have hCu : IsAlmostSphericalCuspForm ψ := ⟨hψ, hB.1⟩
  obtain ⟨⟨V, hV⟩, -, hsat⟩ := (hS G 1 ψ one_pos hCu).1 ar ε r hr w
  obtain ⟨σ, hLoc, hIso⟩ := hV
  have hW := (hB.2.2.2 ar ε r hr w σ i hLoc hi).1 hw
  have h1 := ArtinGaloisProofs.RankOneHeckeRestriction.entry_eq_of_isWeilDeligneAwayFromP hW Φ g hg
  have h2 := ArtinGaloisProofs.RankOneHeckeRestriction.iso1 hIso Φ
  have h3 := ((hsat V a ⟨σ, hLoc, hIso⟩).1 (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat hCu ha)).2 Φ hΦ
  exact ⟨V.ρ Φ, by rw [h2, h1], h3⟩

theorem sp_eq_of_belongs_rank_one {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (hL : LocalCorrespondence.LLC) (hS : StrongMultiplicityOneHypothesis) {G : Fld} [NumberField G]
    (ρ : Rep p 1) (χ χ0 : RamanujanSelberg.G G 1 → ℂ) (hc : RamanujanSelberg.IsCuspForm χ) (hc0 : RamanujanSelberg.IsCuspForm χ0)
    (hB : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ, hc⟩ ρ) (hB0 : ArtinGalois.Aut.Belongs ι ⟨1, one_pos, χ0, hc0⟩ ρ) :
    ArtinGalois.Aut.SatakeSpan χ = ArtinGalois.Aut.SatakeSpan χ0 := by
  obtain ⟨ar, ε, r, hr⟩ := hL.2.2.1
  refine ArtinGaloisProofs.DescentsExistUnique.sp_eq ⟨hc, hB.1⟩ ⟨hc0, hB0.1⟩ ?_
  filter_upwards [ArtinGaloisProofs.DescentsExistUnique.ev_off (K := G) p (Fact.out : p.Prime).ne_zero] with w hw a a' ha ha'
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 (lf w)).2.2
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.ArtinInductionFamilies.exists_over G w
  obtain ⟨g, hg, -⟩ := ArtinGaloisProofs.e_loc3.img_ex hi Φ
  obtain ⟨M, hM, hMa⟩ := sat_val ι hS ρ hr χ hc hB w hw i hi Φ hΦ g hg a ha
  obtain ⟨M', hM', hMa'⟩ := sat_val ι hS ρ hr χ0 hc0 hB0 w hw i hi Φ hΦ g hg a' ha'
  have : M = M' := ArtinGaloisProofs.RankOneHeckeRestriction.matrix_fin_one_ext (hM.trans hM'.symm)
  rw [← hMa, ← hMa', this]

end ArtinGaloisProofs.InductionAtP
