import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.PlaceConventions
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.IrreducibleWeilDeligne.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def WeilDeligneIrreducibleAtPlace : Prop := EmbeddingInducesPrime (p := p) → ∀ (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k),
  IsGround C k → Good C k w ι Tw g₁ e t f → ∀ (h : f.n = C.N) (r : DworkFamily.St.Rep p C.N), ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension h r) →
    ∃ rW, PadicHodge.IsWeilDeligneRepOf (localGaloisGroupAt C k g₁) (at' C r g₁) rW 0 ∧ IsWeilDeligneIrreducible (localGaloisGroupAt C k g₁) rW

theorem v1_wd : WeilDeligneIrreducibleAtPlace (p := p) := by
  intro hB C k _ _ w ι Tw g₁ e t f hG gd h r bel
  obtain ⟨P, hP, hpP, hInd, hPl, hloc, hpull⟩ := hB C k g₁
  have : P.IsMaximal := hP
  let pt := WeilDeligneTheory.ptP k inferInstance P hP
  have hv : pt.v ∈ Tw.Sd := (gd.tw.sd _).2 (Or.inl ((hPl _).2 rfl))
  obtain ⟨σ, hσ, hsc⟩ := gd.sc _ hv
  obtain ⟨a, ε, R, hL⟩ := ArtinSoluble.X.Fr.exists_isL
  obtain ⟨n, pos, φ, cusp⟩ := f
  obtain rfl : n = C.N := h
  have irr := (hL.2.2.sc _ _ σ pos).1 hsc
  obtain ⟨rW, wd, span⟩ := ArtinAllFieldsProofs.IrreducibleWeilDeligneParameter.wd_irr k ι r _ P hpP hInd pt.v rfl _ irr fun i hi =>
    (bel.2.2.2 a ε R hL pt.v σ i hσ hi).2 (by
      show ((p : ℕ) : 𝓞 k) ∈ P.under (𝓞 k)
      rw [Ideal.mem_comap, map_natCast]; exact hpP)
  rw [hloc] at wd span
  exact ⟨rW, (funext (hpull _ r) : DworkFamily.St.pullbackToLocalGalois _ r = at' C r g₁) ▸ wd, span⟩

end ArtinAllFieldsProofs.EligibleFormCount.Count
