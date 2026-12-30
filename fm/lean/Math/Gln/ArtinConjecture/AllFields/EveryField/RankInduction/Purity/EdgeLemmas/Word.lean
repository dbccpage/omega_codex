import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Words.FlatOverTorus
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.Words.Letter
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Word
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
open CategoryTheory IsLocalRing Gal Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W W₀ R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀} {𝔶 𝔰 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)}

theorem Site.atSeed [Module.Finite W₀ W] (σ : Site 𝒪 𝔰 ν) : MC.MainConjecturePropagation.AtSeed σ.B (Sh.lim ν.Λ) ν.y.st σ.δ := EdgeWords.atSeed σ

theorem Site.flat_w [Module.Finite W₀ W] (σ : Site 𝒪 𝔰 ν) : (((Ideal.Quotient.mk (.span {σ.f (wOf ν)})).comp σ.f).comp (Ideal.Quotient.lift _ σ.δ σ.atSeed.tf)).Flat := by
  have : FFinite p σ.B := ArtinAllFields.Stalk.isFFinite p σ.stalkB.surj
  have := Fr.completeNoetherianLocal_powerSeries W (Fin (𝔱.fr n S).r)
  obtain ⟨_, fl⟩ := EdgeWords.flat_w ν σ.chain.deep σ.δ (EdgeWords.δ_of σ)
  rw [show wOf ν = ν.oo (Fr.const _ (.X (𝔱.fr n S).w)) from rfl]
  exact fl σ.stalkB.etale (EdgeWords.p_mem σ) (EdgeWords.disc σ)

theorem Site.exists_letter (σ : Site 𝒪 𝔰 ν) {𝔞 : LevelAlphabet 𝔱 S} (h : 𝔞.HasKatz 𝒪 S) {l : S.LevelClassGroup → OO ν.Λ} (hl : CyclicPatchedModules.IsLetter l) {la} (ap : 𝔱.𝔫.Approx (Sh.lim ν.Λ) l la) :
    ∃ w : FreeAlgebra (OO ν.Λ) 𝔞.L, ∀ (R : Type) [CommRing R] (φ : OO ν.Λ →+* R) i, IsUnit (p * φ (Sh.lim _ ν.y.st.disc)) →
      Sh.OperatorProjectors.act φ (fun l => Sh.OperatorProjectors.hm φ i (𝔱.𝔫.patchedOperatorEnd (Sh.lim ν.Λ) ⊥ (lift ν (𝔞.op n l)) ν.y.st)) w =
        Sh.OperatorProjectors.hm φ i (𝔱.𝔫.patchedOperatorEnd (Sh.lim ν.Λ) ⊥ (𝔱.𝔫.katz (n + 1) S (𝔱.𝔫.kr 𝒪) S la) ν.y.st) :=
  EdgeWords.exists_word 𝔱.𝔫 (x := Sh.lim ν.Λ) (𝔱.𝔫.kr 𝒪) (by exact Sh.isLim_lim ν.Λ) (ν.isOk σ.chain.deep) ν.numbered (fun l => lift ν (𝔞.op n l)) (EdgeWords.cells σ.chain.deep h) hl ap

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
