import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.VanishingOnImage
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.AdditiveCocycles
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualCocycleStabilization.SpanOverLocalRing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {D : Setting p} {j : ℕ} {y : Arc p n}

theorem iota_nil {R : Type} [CommRing R] [IsLocalRing R] [Finite R] (ι : PowerSeries (ZMod p) →+* R)
    (hι : IsLocalHom ι) : ∃ N : ℕ, ι PowerSeries.X ^ N = 0 := by
  have hX : ι PowerSeries.X ∈ (⊥ : Ideal R).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro h
    have := hι.map_nonunit _ h
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_X] at this
    exact not_isUnit_zero this
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  refine ⟨N, ?_⟩
  have := Ideal.pow_mem_pow hX N
  rw [hN, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  exact this

theorem good_of {A : D.Cls} (hN : ¬ p ∣ n + 1) (S₀ S₁ S : A.Level) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (h01 : S₀ ≤ S₁)
    (hst : ∀ T : A.Level, S₁ ≤ T → DualCocyclesKillingNewPrimes (D := D) y S₀.1 T.1 = DualCocyclesKillingNewPrimes y S₀.1 S₁.1) (hS : S₁ ≤ S) :
    Good S₀.1 S.1 y := by
  classical
  refine ⟨3, fun R _ _ _ ι hι z hco hlc hsc hun hnew => ?_⟩
  obtain ⟨N, hNX⟩ := iota_nil ι hι
  let ρR : D.K.G →* Mat n R :=
    { toFun := fun g => (y ↑g).map ι
      map_one' := by simp [y_one hy]
      map_mul' := fun g h => by
        simp only [Subgroup.coe_mul]; rw [y_mul hy (K_le_k g.2) (K_le_k h.2), Matrix.map_mul] }
  have hρR : ∀ g, ρR g = (y ↑g).map ι := fun _ => rfl
  have mapm : ∀ (M M' : Mat n (PowerSeries (ZMod p))), (M * M').map ι = M.map ι * M'.map ι := fun M M' =>
    Matrix.map_mul
  let zr : R → DualPowerSeriesCochain D n := fun r g =>
    (z g).comp ((DistribSMul.toAddMonoidHom _ r).comp (ι.toAddMonoidHom.mapMatrix))
  have zr_apply_eq_intCast : ∀ r g M, zr r g M = z g (r • M.map ι) := fun _ _ _ => rfl
  have zrZ : ∀ r, IsTorsionDualCocycle y S₀.1 (zr r) := fun r =>
    { co := fun g h M => by
        rw [zr_apply_eq_intCast, zr_apply_eq_intCast, zr_apply_eq_intCast, hco, mapm, mapm, mul_smul_comm, smul_mul_assoc]
      lc := fun M => hlc _
      sc := fun g a => by
        rw [zr_apply_eq_intCast, map_smul_mat, Matrix.map_one _ (map_zero ι) (map_one ι), smul_smul]
        exact hsc g _
      un := fun g hg => by
        ext M; rw [zr_apply_eq_intCast, hun g hg]; rfl
      tor := ⟨N, fun g M => by rw [zr_apply_eq_intCast, map_smul_mat, map_pow, hNX, zero_smul, smul_zero, map_zero]⟩ }
  have zrNK : ∀ r, KillsFrobeniusAtNewPrimes y S₀.1 S.1 (zr r) := fun r v h1 h2 a => by
    rw [zr_apply_eq_intCast, map_smul_mat, smul_smul]
    exact hnew v h1 h2 _
  have zrall : ∀ r, ∀ T : A.Level, S₁ ≤ T → KillsFrobeniusAtNewPrimes y S₀.1 T.1 (zr r) := fun r T hT => by
    have hm : zr r ∈ DualCocyclesKillingNewPrimes (D := D) y S₀.1 S.1 := ⟨zrZ r, zrNK r⟩
    rw [hst S hS, ← hst T hT] at hm
    exact hm.2
  have h0 : ∀ γ ∈ GammaSubgroupOf D, ∀ l : R, z γ (l • ρR γ) = 0 := fun γ hγ l => by
    have := kills_Γ hy h01 (zrZ l) (zrall l) γ hγ 1
    rwa [zr_apply_eq_intCast, map_smul_mat, map_one, one_smul] at this
  have hco' : ∀ g h M, z (g * h) M = z g M + z h (ρR g⁻¹ * M * ρR g) := fun g h M => hco g h M
  have hsc' : ∀ g (l : R), z g (l • 1) = 0 := hsc
  have hA : ∀ a : ZMod p, Fintype.card (Fin (n + 1)) • a = 0 → a = 0 := fun a ha => by
    rw [Fintype.card_fin, nsmul_eq_mul] at ha
    have h0' : ((n + 1 : ℕ) : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hN
    exact (mul_eq_zero.1 ha).resolve_left (by exact_mod_cast h0')
  obtain ⟨Zc, hZc⟩ := add_cob ρR (GammaSubgroupOf D) (fun g x hx => conj_mem_gammaSubgroupOf g x hx)
    (span_R hy hN ι hι ρR hρR) hA z hco' hsc' h0
  exact ⟨Zc, fun g M => hZc g M⟩

end ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
