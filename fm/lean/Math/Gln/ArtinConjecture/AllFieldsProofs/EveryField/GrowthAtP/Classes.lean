import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AnticyclotomicBase.InitialPoints
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.GrowthAtP.ClassesDense
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem exists_cls (s : Seeds D) : ∃ A : D.Cls, D.IsLevel A.set s.S ∧
    ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0 := by
  refine ⟨⟨{w | w ∈ D.all.set ∧ ∀ v : D.K.Prime, (∃ h ∈ D.F, v.place = h • w) →
      s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0},
    fun g hg w hw => ⟨D.all.stable g hg w hw.1, fun v ⟨h, hh, e⟩ =>
      hw.2 v ⟨h * g, mul_mem hh hg, by rw [e, mul_smul]⟩⟩,
    fun w h => D.all.moving w h.1, fun w h => D.all.split w h.1,
    fun g hg M X fin => ClsDense.dense s hg M X fin⟩,
    ⟨s.level.stable, fun w hw => (s.level.mem w hw).imp_right fun ha => ⟨ha, fun v ⟨h, hh, e⟩ => ?_⟩⟩,
    fun v hv => hv.2 v ⟨1, D.F.one_mem, (one_smul _ _).symm⟩⟩
  have hvS : v.place ∈ s.S := e ▸ s.level.stable h hh w hw
  have hv : v ∈ s.S.primes := (Fld.Lev.mem_primes s.S).2 hvS
  have nw : ¬ Wild v := fun k => D.all.moving w ha ⟨p, (Place.Aux.char_smul h w).symm.trans (e ▸ k)⟩
  obtain ⟨d1, d2, -⟩ := s.deep v hv nw
  exact ⟨d1, d2, s.ne₁.2 v hv nw⟩

end ArtinAllFieldsProofs.GrowthAtP
