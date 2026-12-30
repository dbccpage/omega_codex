import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Characters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Eigenvectors

namespace AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix Module
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W N : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ} {M : Subgroup F} {k : ℕ} {Ξ : Set (Fin h → ℂ_[p])}
open AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
set_option linter.unusedSectionVars false

theorem sh_chi_all (hC : Chr p W ab ψ) (hL : sh_L W ab M k Ξ) (θ : W →* ℂ_[p]ˣ)
    (hθ : ∀ m ∈ M.subgroupOf W, θ m = 1) : ∃ i : Ξ, sh_chi W ψ i = θ := by
  choose v hv hi using fun i : Fin h => hC.2.1 (Pi.single i 1)
  have hK : ∀ u : W, (∀ j, (p : ℤ_[p]) ^ k ∣ ab u j) → θ u = 1 := fun u hu =>
    hθ u (Subgroup.mem_subgroupOf.2 (hL.ker u u.2 hu))
  have hpow : ∀ (i : Fin h) (n : ℕ), ab ((⟨v i, hv i⟩ : W) ^ n : W) = (n : ℤ_[p]) • Pi.single i 1 := fun i n => by
    rw [sh_ab hC, map_pow, toAdd_pow, ← sh_ab hC, hi, Nat.cast_smul_eq_nsmul]
  let ζ : Fin h → ℂ_[p] := fun i => θ ⟨v i, hv i⟩
  have hζ : ∀ i, ζ i ^ p ^ k = 1 := fun i => by
    simp only [ζ]
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hK _ fun j => ?_, Units.val_one]
    rw [hpow, Nat.cast_pow]
    exact Dvd.intro _ rfl
  have hT : Tor p ζ := ⟨k, hζ⟩
  have key : ∀ u : W, (θ u : ℂ_[p]) = ev p ζ (th p (ab u)) := by
    intro u
    have hP : ∃ w : W, (θ w : ℂ_[p]) = ev p ζ (th p (ab w)) ∧
        ab w = ∑ i, (((ab u i).appr k : ℕ) : ℤ_[p]) • Pi.single i 1 := by
      refine Finset.sum_induction _ (fun a => ∃ w : W, (θ w : ℂ_[p]) = ev p ζ (th p (ab w)) ∧ ab w = a) ?_ ?_ ?_
      · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        have e : ab (a * b : W) = ab a + ab b := by rw [sh_ab hC, map_mul]; rfl
        exact ⟨a * b, by rw [e, sh_ev_add hT, map_mul, Units.val_mul, ha, hb], e⟩
      · have e : ab (1 : W) = 0 := by rw [sh_ab hC, map_one]; rfl
        exact ⟨1, by rw [e, sh_ev_zero hT, map_one, Units.val_one], e⟩
      · intro i _
        refine ⟨⟨v i, hv i⟩ ^ (ab u i).appr k, ?_, hpow _ _⟩
        rw [hpow, sh_ev_nsmul hT, sh_ev_single hT, map_pow, Units.val_pow_eq_pow_val]
    obtain ⟨w, hw, hw'⟩ := hP
    have e : ab u = ab (u * w⁻¹ : W) + ab w := by simp only [sh_ab hC]; simp
    have hd : ∀ j, (p : ℤ_[p]) ^ k ∣ ab (u * w⁻¹ : W) j := fun j => by
      have : ab (u * w⁻¹ : W) j = ab u j - (ab u j).appr k := by
        rw [eq_sub_iff_add_eq]
        conv_rhs => rw [e, hw']
        simp [Finset.sum_apply, Pi.single_apply]
      rw [this]
      exact Ideal.mem_span_singleton.1 (PadicInt.appr_spec k _)
    have h1 := hK _ hd
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    rw [e, sh_ev_add hT, sh_ev_dvd hζ hd, one_mul, h1, hw]
  refine ⟨⟨ζ, hL.XiEq₂ ▸ ⟨hζ, fun m hm => ?_⟩⟩, MonoidHom.ext fun u => Units.ext ?_⟩
  · rw [← key ⟨m, hL.MLeW hm⟩, hθ _ (Subgroup.mem_subgroupOf.2 hm), Units.val_one]
  · rw [sh_chi_th hC hT, key]

theorem finiteIndex_subgroupOf_of_level (hW : IsOpen (W : Set F)) (hC : Chr p W ab ψ) (hL : sh_L W ab M k Ξ) :
    (M.subgroupOf W).FiniteIndex := by
  have : Finite (F ⧸ M) := M.quotient_finite_of_isOpen (sh_open hW hC hL)
  have : M.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  infer_instance

theorem character_at_point_injective (hC : Chr p W ab ψ) (hL : sh_L W ab M k Ξ) :
    Function.Injective fun i : Ξ => sh_chi W ψ (i : Fin h → ℂ_[p]) := fun a b e =>
  Subtype.ext (sh_chi_inj hC (sh_tor hL a.2) (sh_tor hL b.2) e)

theorem sh_orth (hW : IsOpen (W : Set F)) (hC : Chr p W ab ψ) (hL : sh_L W ab M k Ξ) [Fintype Ξ] :
    Fintype.card Ξ = (M.subgroupOf W).index ∧
      ∀ v, v ∉ M.subgroupOf W → ∑ i : Ξ, (((sh_chi W ψ (i : Fin h → ℂ_[p]) v)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) = 0 := by
  have := sh_normal hC hL
  have := finiteIndex_subgroupOf_of_level hW hC hL
  exact sh_chars (M.subgroupOf W) (sh_comm hC hL) _ (character_at_point_injective hC hL)
    (fun i m hm => sh_chi_M hC hL i.2 m (Subgroup.mem_subgroupOf.1 hm)) (sh_chi_all hC hL)

end
end AbsoluteGrothendieck.WeightTowerSplitting.CharacterSplitting
