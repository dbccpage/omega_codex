import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilDeligneConductors.UnramifiedTwists
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConductorBounds.ConductorAdditivity
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.inertFin
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF}

def HasLevelZeroAddChar (D : Ms x) : Prop := ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0

theorem isGreatest_zero_of_levelZero {D : Ms x} (h : HasLevelZeroAddChar D) :
    IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} 0 :=
  ⟨(h 0).2 le_rfl, fun d hd => (h d).1 hd⟩

theorem levelZero_of_unramified {D : Ms x} (h : ArtinGalois.EllipticWhittakerLocal.PsiUnr D.ψ) : HasLevelZeroAddChar D := by
  have hq : (1 : ℝ) ≤ (x.q : ℝ) := by exact_mod_cast (ArtinGaloisProofs.e_st.q_one_lt x).le
  intro m
  constructor
  · intro hm
    by_contra hlt
    obtain ⟨b, hb, hb1⟩ := h.2
    refine hb1 (hm b (hb.trans ?_))
    calc (x.q : ℝ) = (x.q : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
      _ ≤ (x.q : ℝ) ^ m := zpow_le_zpow_right₀ hq (by omega)
  · intro hm y hy
    exact h.1 y (hy.trans (zpow_le_one_of_nonpos₀ hq hm))

theorem condLe_of_conductor_exponent_le {ε : EpsilonFactorFunction} (hC : WeilDeligneDictionary.Conductor ε) {D : Ms x} (hD : HasLevelZeroAddChar D)
    {n c : ℕ} (V : WD x n) (hV : ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V ≤ c) : ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D V c := by
  intro Φ hΦ
  obtain ⟨f, b, hf, hb, he⟩ := hC x D n V Φ 0 hΦ (isGreatest_zero_of_levelZero hD)
  have he0 : ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-((f : ℂ) * s)) := fun s => by rw [he s]; simp
  have hmem : f ∈ {c : ℕ | ∃ (D : LocalCorrespondence.Ms x) (Φ : x.W) (b : ℂ), LocalCorrespondence.LF.deg Φ = -1 ∧
      (∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) ∧
      ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(c * s))} := ⟨D, Φ, b, hΦ, hD, he0⟩
  have hin := Nat.sInf_mem ⟨f, hmem⟩
  obtain ⟨D', Φ', b', hΦ', hD', he'⟩ := hin
  obtain ⟨f', b'', hf', hb'', he''⟩ := hC x D' n V Φ' 0 hΦ' (isGreatest_zero_of_levelZero hD')
  have e1 : f' = ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε V := by
    refine ArtinGaloisProofs.condSumGe.exponent_eq_of_monomial_eq (x := x) (c' := b') hb'' fun s => ?_
    have h1 := he'' s
    simp only [Int.cast_zero, mul_zero, add_zero] at h1
    exact h1.symm.trans (he' s)
  have e2 : f = f' := WeilDeligneDictionary.NewVectorWeilDeligne.cond_uniq hf hf'
  refine ⟨b, f, ?_, fun s => by rw [he0 s]; simp⟩
  have : f ≤ c := e2 ▸ e1 ▸ hV
  simpa using this

end ArtinGaloisProofs.inertFin
