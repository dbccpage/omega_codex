import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.ContinuousCocycles
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.DualNumberReduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.GaloisDeformationChart
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields

theorem isCont_entries {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ}
    {K : Type} [CommRing K] [IsCNL K] (hp : (p : K) ∈ maximalIdeal K)
    (ρ : F.G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K))
    (res : ∀ g i k, ((ρ g - 1) i k).fst ∈ maximalIdeal K)
    (ker : ∀ g : F.G, (g : 𝔾 p) ∈ EisensteinLadder.pKer S → ρ g = 1) :
    ∀ i k, IsCont K fun g : F.G => ρ g i k := by
  classical
  have hjac : Ring.jacobson K = maximalIdeal K := by
    rw [← Ideal.jacobson_bot]; exact IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top
  have step : ∀ N : ℕ, (hN : N ≠ 0) → ∀ t : F.G, ∀ᶠ t' in nhds t, ∀ i k,
      (ρ t' i k - ρ t i k).fst ∈ maximalIdeal K ^ N ∧ (ρ t' i k - ρ t i k).snd ∈ maximalIdeal K ^ N := by
    intro N hN t
    let x := ArtinAllFieldsProofs.DualLiftContinuity.lift (maximalIdeal K) N hN ρ res
    have hker : ∀ g : F.G, (g : 𝔾 p) ∈ EisensteinLadder.pKer S → x g = 1 := by
      intro g hg
      apply Subtype.ext
      rw [ArtinAllFieldsProofs.DualLiftContinuity.lift_coe, ker g hg, map_one]
      rfl
    have hres : ∀ (i : Unit) (g : F.G), ∃ a ∈ maximalIdeal K,
        ArtinAllFieldsProofs.DualLiftContinuity.π (Fin (n + 1)) (maximalIdeal K) N hN 0 (x g) = 1 + algebraMap K (K ⧸ maximalIdeal K) a :=
      fun _ g => ⟨0, zero_mem _, by rw [ArtinAllFieldsProofs.DualLiftContinuity.π_lift, map_zero, add_zero]⟩
    have hc : IsCont K x := EisensteinLadder.isCont_of_fg (S := S) hp x hker
      (ArtinAllFieldsProofs.DualLiftContinuity.fg_span (Fin (n + 1)) (maximalIdeal K) N hN _)
      (fun _ : Unit => ArtinAllFieldsProofs.DualLiftContinuity.π (Fin (n + 1)) (maximalIdeal K) N hN 0)
      (fun b hb => ArtinAllFieldsProofs.DualLiftContinuity.nil (Fin (n + 1)) (maximalIdeal K) N hN 0 b (hb ())) hres
    obtain ⟨N', -, -, hN'⟩ := hc
    filter_upwards [hN' N t] with t' ht'
    have hle : Ring.jacobson K ^ N • N' ≤ ⊥ := by
      rw [Submodule.smul_le]
      intro r hr b _
      rw [Submodule.mem_bot]
      rw [hjac] at hr
      exact ArtinAllFieldsProofs.DualLiftContinuity.smul_eq_zero (Fin (n + 1)) (maximalIdeal K) N hN r hr b
    have hx : x t' = x t := sub_eq_zero.1 ((Submodule.mem_bot K).1 (hle ht'))
    exact ArtinAllFieldsProofs.DualLiftContinuity.lift_eq (maximalIdeal K) N hN ρ res hx
  intro i k
  have hfin : Module.Finite K (DualNumber K) := inferInstanceAs (Module.Finite K (K × K))
  refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, ?_⟩
  intro e t
  filter_upwards [step (e + 1) (Nat.succ_ne_zero e) t] with t' ht'
  obtain ⟨h1, h2⟩ := ht' i k
  have hle : maximalIdeal K ^ (e + 1) ≤ Ring.jacobson K ^ e := by
    rw [hjac]; exact Ideal.pow_le_pow_right (Nat.le_succ e)
  have hd : ρ t' i k - ρ t i k = (ρ t' i k - ρ t i k).fst • (1 : DualNumber K) +
      (ρ t' i k - ρ t i k).snd • (DualNumber.eps : DualNumber K) := by
    ext <;> simp
  rw [hd]
  exact Submodule.add_mem _ (Submodule.smul_mem_smul (hle h1) Submodule.mem_top)
    (Submodule.smul_mem_smul (hle h2) Submodule.mem_top)

end ArtinAllFieldsProofs.GaloisDeformationChart
