import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ResidueAutomorphism
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.PowerFixingSubfield
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem exists_tilt_frobenius_lift_of (hX1 : X1) : ExistsTiltFrobeniusLift := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U σ hσ hσq
  have hl : l.Prime := Fact.out
  obtain ⟨-, hsurj, hO, -⟩ := b.ok
  have hlk : ((l : ℕ) : κ) = 0 := by
    have h := residue_eq_zero_of_norm_lt_one₄ b (l : b.O) (by
      have : b.j ((l : b.O) : Ω) = (l : ℂ_[l]) := by push_cast; exact map_natCast b.j l
      rw [this, ← map_natCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap']; exact Padic.norm_p_lt_one)
    rwa [map_natCast] at h
  have hch : CharP κ l := (CharP.charP_iff_prime_eq_zero hl).2 hlk
  have hBch : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  have hB : IsAlgClosed B := Y.tt.1.ul.2.1
  let g : B ≃+* B := iterateFrobeniusEquiv B l (2 * f)
  have hg : ∀ c, g c = c ^ l ^ (2 * f) := fun c => iterateFrobeniusEquiv_def B l (2 * f) c
  have hRa := X.pl.1
  have hAc := hRa.1
  obtain ⟨-, hφV, -, -⟩ := hRa.2 σ hσ
  have hQ : ∀ q : ℚ_[l], σ (algebraMap ℚ_[l] ℂ_[l] q) = algebraMap ℚ_[l] ℂ_[l] q :=
    fun q => hσ.2 _ (k.1.algebraMap_mem q)
  have hpart : ∀ i, ∃ s' : ConstantPreservingAut₃ B (U.L i), (∀ c, s'.σ (algebraMap B (U.L i) c) = algebraMap B (U.L i) (c ^ l ^ (2 * f))) ∧
      ∀ x, s'.σ (algebraMap _ (U.L i) (M.red i x)) = algebraMap _ _ (M.red i ((τ σ).σ x)) := by
    intro i
    obtain ⟨e, he⟩ := exists_residueField_ringEquiv (M.V i) (M.R i) (M.rd i).2.1 (M.rd i).2.2.1 (τ σ).σ (hφV i)
    have hred : ∀ x, e (M.red i x) = M.red i ((τ σ).σ x) := by
      intro x
      unfold GaussModel.red
      by_cases hx : x ∈ M.V i
      · rw [dif_pos hx, dif_pos ((hφV i x).2 hx)]; exact he x hx
      · rw [dif_neg hx, dif_neg (fun h => hx ((hφV i x).1 h)), map_zero]
    have hGs : ∀ c : Ω, algebraMap Ω F c ∈ M.V i ↔ c ∈ b.O := ((M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩).1
    have hcomp : ∀ c : κ, ∃ c', e (algebraMap κ (M.Fb i) c) = algebraMap κ (M.Fb i) c' ∧
        g (algebraMap κ B c) = algebraMap κ B c' := by
      intro c
      obtain ⟨c0, rfl⟩ := hsurj c
      refine ⟨b.r c0 ^ l ^ (2 * f), ?_, by rw [hg, map_pow]⟩
      have hc0V : algebraMap Ω F c0 ∈ M.V i := (hGs c0).2 c0.2
      have h1 : algebraMap κ (M.Fb i) (b.r c0) = M.red i (algebraMap Ω F c0) := by
        unfold GaussModel.red; rw [dif_pos hc0V]; exact ((M.rd i).2.2.2 c0 hc0V).symm
      obtain ⟨c', hc'φ, hc'j⟩ := hAc.cst σ hσ c0
      have hc'O : c' ∈ b.O := (hO c').2 (by rw [hc'j, hσ.1]; exact (hO c0).1 c0.2)
      have hc'V : algebraMap Ω F c' ∈ M.V i := (hGs c').2 hc'O
      have h2 : b.r ⟨c', hc'O⟩ = b.r c0 ^ l ^ (2 * f) := by
        have hz := residue_eq_zero_of_norm_lt_one₄ b (⟨c', hc'O⟩ - c0 ^ l ^ (2 * f)) (by
          have : b.j ((⟨c', hc'O⟩ - c0 ^ l ^ (2 * f) : b.O) : Ω) = σ (b.j c0) - b.j c0 ^ l ^ (2 * f) := by
            push_cast; rw [map_sub, map_pow, hc'j]
          rw [this]; exact hσq _ ((hO c0).1 c0.2))
        rwa [map_sub, map_pow, sub_eq_zero] at hz
      rw [h1, hred, hc'φ]
      unfold GaussModel.red
      rw [dif_pos hc'V, (M.rd i).2.2.2 ⟨c', hc'O⟩ hc'V, h2, map_pow]
    obtain ⟨s', hs'g, hs'e⟩ := (hX1 l κ (M.Fb i) B (U.L i) (U.xt.1 i)).2.2 e g hcomp
    refine ⟨s', fun c => ?_, fun x => by rw [hs'e, hred]⟩
    rw [show s'.σ (algebraMap B (U.L i) c) = algebraMap B (U.L i) (g c) from hs'g c, hg]
  choose s hs1 hs2 using hpart
  have hz : ∀ i (z : M.Fb i), ∃ x, M.red i x = z := fun i z => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := (M.rd i).2.2.1 z
    exact ⟨x, by unfold GaussModel.red; rw [dif_pos hx]⟩
  refine ⟨s, fun i => ⟨⟨hs1 i, fun z => ?_⟩, hs2 i⟩⟩
  obtain ⟨x, rfl⟩ := hz i z
  refine ⟨⟨M.red i ((τ σ).σ x), hs2 i x⟩, ?_⟩
  obtain ⟨k'', hk''⟩ := hAc.smooth₅ x
  obtain ⟨N, hN, hGN⟩ := exists_pow_mem_fixingGroup k'' σ hσ.1 hQ
  have hfx : ((τ σ).σ ^ N) x = x := by rw [← action_map_pow hAc hσ N]; exact hk'' _ hGN
  have hit : ∀ n : ℕ, ∀ x, ((s i).σ ^ n) (algebraMap _ (U.L i) (M.red i x)) = algebraMap _ _ (M.red i (((τ σ).σ ^ n) x)) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', RingAut.mul_apply, ih, hs2 i, pow_succ', RingAut.mul_apply]
  exact ⟨N, hN, by rw [hit, hfx]⟩
end PadicSections.G.LocalCurveModels
