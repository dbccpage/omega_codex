import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.Main
namespace ArtinSoluble.X.A12
open ArtinGaloisProofs.a12_ht

theorem CEulBd_holds : ArtinGalois.BaseChangeLemmaOfInputs.CEulBd := by
  intro T a ε r L F _ _ _ R
  obtain ⟨M, -, h⟩ := euler (F := F) (θ := 1 - 2 / ((R : ℝ) ^ 2 + 1)) (sub_lt_self _ (by positivity)) (R * R)
  refine ⟨M, fun f g η η' Φ hf hg fR gR rs ⟨e, d, _⟩ hΦ s hs => ?_⟩
  obtain ⟨gd, le⟩ := rankinSelberg_gd_and_rank_le T L hf.1 hg.1 fR gR rs
  obtain ⟨P, m⟩ := Ideal.exists_maximal (NumberField.RingOfIntegers F)
  replace le := le ⟨P, m.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField m (NumberField.RingOfIntegers.not_isField F)⟩
  have cast {x n m Φ θ} {V : LocalCorrespondence.WD x n} (e : n = m) (h : Gd Φ θ V) : Gd Φ θ (e ▸ V : LocalCorrespondence.WD x m) := by subst e; exact h
  exact ⟨fun x k => (h η Φ le (fun v => gd v _ (hΦ v)) s x hs k).1,
    fun x k => (h η' Φ (e ▸ le) (fun v => weightBound_dual (d v) (cast e (gd v _ (hΦ v)))) s x hs k).1⟩

end ArtinSoluble.X.A12
