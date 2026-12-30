import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistsAndDuals.FamilyDual
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.DualConjugateTwist
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.RepresentationClass
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompatibilityUnderTwist

theorem ps_star (a : Multiset ℂ) (m : ℕ) : star (ArtinGalois.Pair.ps a m) = ArtinGalois.Pair.ps (a.map (starRingEnd ℂ)) m := by
  simp only [ArtinGalois.Pair.ps, Multiset.map_map, Function.comp_def]
  change (starRingEnd ℂ) _ = _
  rw [map_multiset_sum, Multiset.map_map]
  simp [Function.comp_def]

theorem sat_of {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (cu : RamanujanSelberg.IsCuspForm φ) {v : RamanujanSelberg.Pl F}
    {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a) : ArtinGalois.Pair.sat φ v = a :=
  ArtinGaloisProofs.WeakTransferDataEquality.sat_unique cu.ne (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec ⟨a, h⟩) h

theorem dual_core (L2 : ArtinGalois.LocalGlobalInputs.Lent2) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] {n : ℕ} (hn : 0 < n) {φf φg : RamanujanSelberg.G F n → ℂ} (cf : RamanujanSelberg.IsCuspForm φf)
    (cg : RamanujanSelberg.IsCuspForm φg) (π : AutomorphicRepresentation.Rep F n) (ψ ψd : AutomorphicRepresentation.Fam F n)
    (hRep : ∀ᶠ v in cofinite, ∃ a, RamanujanSelberg.Sat v φf a ∧ π.HasSatakeParameters v a) (hcu : π.Cuspidal) (hun : π.Unitary)
    (hrec : π.Rec r ψ) (hd : CompletedLFunctionResults.IsDualParameterFamily ψ ψd) (hg : ∀ᶠ v in cofinite, ∃ b, RamanujanSelberg.Sat v φg b)
    (hAE : ∀ᶠ v in cofinite, ∀ m, 0 < m → ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φg v) m = star (ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φf v) m)) :
    ∃ ρ : AutomorphicRepresentation.Rep F n, ρ.Cuspidal ∧ ρ.Unitary ∧ (∀ᶠ v in cofinite, ∃ b, RamanujanSelberg.Sat v φg b ∧ ρ.HasSatakeParameters v b) ∧ ρ.Rec r ψd := by
  obtain ⟨k, hk, ⟨σ⟩⟩ := L2.models.1 F
  obtain ⟨π', hLk⟩ := (L2.liftC a ε r hL k F σ n).1 π hcu
  obtain ⟨ρ, hLd⟩ := (L2.liftC a ε r hL k F σ n).2 hn π'.dual
  have hu' : π'.Unitary := hLk.uni.1 hun
  have hud : π'.dual.Unitary := (AutomorphicRepresentationsGL.cusps k n π').2.2.2.2.2.1 hu'
  refine ⟨ρ, hLd.cusp, hLd.uni.2 hud, ?_,
    (hLd.rc ψd).2 (famPar_dual ArchimedeanWeilGroup.w4a L2.auxiliaryHypotheses₃.sch σ π' ψ ψd ((hLk.rc ψ).1 hrec) hd)⟩
  filter_upwards [hRep, hg, hAE] with v ha hb hps
  obtain ⟨a0, hfa, hπa⟩ := ha
  obtain ⟨b, hgb⟩ := hb
  obtain ⟨hsph, hsat⟩ := (hLk.sat v a0).1 hπa
  have hd1 := BaseChangeAndInduction.UnitarityOfLifts.sat_dual L2.inn.glob L2.inn.exp π' hn hu' _ hsph
  have hcj := BaseChangeAndInduction.UnitarityOfLifts.sat_conj L2.inn.exp π' hn hu' _ hsph
  refine ⟨b, hgb, (hLd.sat v b).2 ⟨hd1.1, ?_⟩⟩
  show AutomorphicTensorProduct.sat (π'.dual.loc _) = b
  rw [hd1.2, ← hcj, show AutomorphicTensorProduct.sat (π'.loc _) = a0 from hsat]
  have h0a : (0 : ℂ) ∉ a0.map (starRingEnd ℂ) := fun h => by
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h
    have hz0 : z = 0 := by rwa [map_eq_zero] at e
    exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero cf.ne hfa (hz0 ▸ hz)
  refine (ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero cg.ne hgb) h0a fun m hm => ?_).symm
  have := hps m hm
  rw [sat_of cg hgb, sat_of cf hfa] at this
  rw [this, ps_star]
theorem conj_sat {F : Type} [Field F] [NumberField F] {n n' : ℕ} {φf : RamanujanSelberg.G F n → ℂ} {φg : RamanujanSelberg.G F n' → ℂ}
    (cf : RamanujanSelberg.IsCuspForm φf) (cg : RamanujanSelberg.IsCuspForm φg) {v : RamanujanSelberg.Pl F} {a0 b : Multiset ℂ} (hfa : RamanujanSelberg.Sat v φf a0)
    (hgb : RamanujanSelberg.Sat v φg b) (hps : ∀ m, 0 < m → ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φg v) m = star (ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φf v) m)) :
    b = a0.map (starRingEnd ℂ) := by
  have h0a : (0 : ℂ) ∉ a0.map (starRingEnd ℂ) := fun h => by
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h
    have hz0 : z = 0 := by rwa [map_eq_zero] at e
    exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero cf.ne hfa (hz0 ▸ hz)
  refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero cg.ne hgb) h0a fun m hm => ?_
  have := hps m hm
  rw [sat_of cg hgb, sat_of cf hfa] at this
  rw [this, ps_star]

theorem tw_dual (L2 : ArtinGalois.LocalGlobalInputs.Lent2) (hB : ArtinGalois.AutomorphicParameterComparison.FamilyExistenceComparison) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {F : Type} [Field F] [NumberField F] (f g : RamanujanSelberg.Form F) (φ η : ArtinGalois.Par.Fam F) (hf : ArtinGalois.Par.OfForm r f φ)
    (hg : ArtinGalois.Aut.Sph g.φ) (hD : ArtinGalois.Par.Dual φ η)
    (hAE : ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum g) (star (ArtinGalois.Pair.cuspFormDatum f))) : ArtinGalois.Par.OfForm r g η := by
  haveI : Infinite (RamanujanSelberg.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨nf, pf, φf, cf⟩ := f
  obtain ⟨ng, pg, φg, cg⟩ := g
  obtain ⟨m, finφ, reφ, coφ, dRφ, dCφ, unrφ⟩ := φ
  obtain ⟨m', finη, reη, coη, dRη, dCη, unrη⟩ := η
  obtain ⟨h1, π, ψ, ⟨hcu, hun, hsat⟩, hrec, hX⟩ := hf
  change nf = m at h1
  subst h1
  obtain ⟨hφη, -⟩ := id hD
  change nf = m' at hφη
  subst hφη
  have hAE' : ∀ᶠ v in cofinite, ∀ m, 0 < m →
      ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φg v) m = star (ArtinGalois.Pair.ps (ArtinGalois.Pair.sat φf v) m) := hAE
  have hng : ng = nf := by
    obtain ⟨v, ⟨a0, hfa, -⟩, ⟨b, hgb⟩, hps⟩ := (hsat.and (hg.and hAE')).exists
    have e := conj_sat cf cg hfa hgb hps
    have := congrArg Multiset.card e
    rw [Multiset.card_map, hgb.1, hfa.1] at this
    exact this
  subst hng
  obtain ⟨ψη, hXη⟩ := (hB F).1 ⟨ng, finη, reη, coη, dRη, dCη, unrη⟩
  have hXf : ArtinGalois.Par.IsSameParameterFamily ⟨ng, finφ, reφ, coφ, dRφ, dCφ, unrφ⟩ ψ := hX
  have hdual : CompletedLFunctionResults.IsDualParameterFamily ψ ψη := (((hB F).2.2.1 ⟨ng, finφ, reφ, coφ, dRφ, dCφ, unrφ⟩ ⟨ng, finη, reη, coη, dRη, dCη, unrη⟩ rfl ψ ψη hXf hXη).2).1 hD
  obtain ⟨ρ, hρc, hρu, hρs, hρr⟩ := dual_core L2 hL pg cf cg π ψ ψη hsat hcu hun hrec hdual hg hAE'
  exact ⟨rfl, ρ, ψη, ⟨hρc, hρu, hρs⟩, hρr, hXη⟩

end ArtinGaloisProofs.CompatibilityUnderTwist
