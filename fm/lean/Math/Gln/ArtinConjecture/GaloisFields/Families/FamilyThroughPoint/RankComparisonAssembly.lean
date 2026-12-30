import Gln.ArtinConjecture.GaloisFields.Families.RankConstancy.Statement
set_option autoImplicit false
open Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RankStepAssembly
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem glue (hK : FormPointUnique) (hL : RkLim) (hR : RkCon) : FamilyRankConstancy := by
  intro B D c H C h0 _ _ χ0 φ0 hAnc hSph _ Z hA _ χ x Fs hCls hApx h k hhk
  obtain ⟨_, _, _, _, x0, hx0, J, _, ⟨a, haJ, ha0⟩, hJ, _⟩ := id hA
  have hG0 : C.Good (x0.comp Z.π) := (hJ (Ql B.p) x0).2 ⟨a, haJ, ha0⟩
  obtain ⟨⟨fs, hfs, hlim⟩, hsph⟩ := hApx
  obtain ⟨⟨_, f0s, hf0s, hlim0⟩, _⟩ := hx0
  have hocc : ∀ᶠ n in NatHyperfilter₂, C.OccursInDegree D.β ((fs n).comp (prT D c n)) := by
    filter_upwards [hfs, hsph] with n hn hs
    exact (h0.form n χ (Fs n) (fs n) _ hCls.2.1 hn.1 hs.1 hn.2 rfl).2.1
  have hocc0 : ∀ᶠ n in NatHyperfilter₂, C.OccursInDegree D.β ((f0s n).comp (prT D c n)) := by
    filter_upwards [hf0s] with n hn
    exact (h0.form n χ0 φ0 (f0s n) _ hAnc.2.2.1 hn.1 hSph hn.2 rfl).2.1
  have e1 := hL B D c H C h0 (x.comp Z.π) fs hCls.1 hlim hocc h k hhk
  have e0 := hL B D c H C h0 (x0.comp Z.π) f0s hG0 hlim0 hocc0 h k hhk
  have ec := hR B D c H C h0 χ0 φ0 Z hA x x0 hCls.1 hG0 h k hhk
  filter_upwards [e1, e0, hfs, hsph, hf0s] with n h1 h2 h3 h4 h5
  intro f f0 hf hf0
  obtain rfl : f = fs n := hK B D c n χ (Fs n) f (fs n) h3.1 h4.1 hf h3.2
  obtain rfl : f0 = f0s n := hK B D c n χ0 φ0 f0 (f0s n) h5.1 hSph hf0 h5.2
  exact ⟨h1.1.trans (ec.1.trans h2.1.symm), h1.2.trans (ec.2.trans h2.2.symm)⟩

end ArtinGaloisProofs.RankStepAssembly

namespace ArtinGalois.Fam

theorem rankConstancyOfLimit_holds : ArtinGalois.Fam.RankConstancyOfLimit := fun hK hL hR => ArtinGaloisProofs.RankStepAssembly.glue hK hL hR

end ArtinGalois.Fam
