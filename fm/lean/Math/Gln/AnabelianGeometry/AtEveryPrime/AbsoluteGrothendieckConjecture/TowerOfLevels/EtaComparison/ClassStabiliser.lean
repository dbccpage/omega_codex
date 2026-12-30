import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.EtaComparison.ClassStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Lemmas

namespace AbsoluteGrothendieck.LevelTower.Pp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galois_apply_beta_atEveryPrime {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := by
  simp only [PtAtEveryPrime.β, map_sum, map_mul, σ.2.2 _ (Yy.gaussField_theta_mem₂ _ _), σ.2.2 _ (Yy.io_mem_gaussField _ _)]

theorem eqv_beta_galois_map_atEveryPrime {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (σ : z.G.De) {x x' : z.G.CC} (h : Eqv z.β x x') :
    Eqv z.β (σ.1 x) (σ.1 x') := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [map_add, galois_apply_beta_atEveryPrime]⟩

def ppSAtEveryPrime {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  one_mem' := ⟨0, by
    have h0 : z.β 0 = 0 := by simpa using top_beta_add_atEveryPrime z 0 0
    rw [h0, add_zero]; rfl⟩
  mul_mem' := fun {σ τ} h1 h2 => top_eqv_trans (top_beta_add_atEveryPrime z) h1 (eqv_beta_galois_map_atEveryPrime z σ h2)
  inv_mem' := fun {σ} h => by
    have h1 := eqv_beta_galois_map_atEveryPrime z σ⁻¹ h
    have e : (σ⁻¹).1 (σ.1 x) = x := σ.1.symm_apply_apply x
    rw [e] at h1
    exact top_eqv_symm (top_beta_add_atEveryPrime z) h1

theorem classStabiliser_index_le_and_additive_atEveryPrime (hI : InAtEveryPrime p) {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (hx : z.Cl x) :
    z.G.HoldsOnOpenGaussSubgroup (· ∈ ppSAtEveryPrime z x) ∧ (ppSAtEveryPrime z x).index ≤ M.R ∧ z.G.IsContinuousHomOnOpenSubgroup (z.P x) ∧
      ∀ σ ∈ ppSAtEveryPrime z x, ∀ τ ∈ ppSAtEveryPrime z x, z.P x (σ * τ) = z.P x σ + z.P x τ := by
  classical
  obtain ⟨-, ⟨c, hc, hc'⟩, -, ⟨XX, hXX⟩, hsum, -, hx1, -, hx2⟩ := hI.cl X M z
  obtain ⟨hg, -, -, -, L, x0, F, hL, -, hfix, -⟩ := hx2 x hx
  have hβ := top_beta_add_atEveryPrime z
  refine ⟨?_, ?_, hg, fun σ hσ τ hτ => ?_⟩
  · obtain ⟨S, h1, h2⟩ := PointsSpecialisationsForms.Dx.gaussField_ev_fixes_of_genOver z.G hL
    exact ⟨S, h1, fun σ hσ => (hfix σ).1 (h2 σ hσ)⟩
  · have hex : ∀ σ : z.G.De, ∃ u : XX, Eqv z.β u.1 (σ.1 x) := fun σ => by
      obtain ⟨u, hu, e⟩ := hXX.2.2 (σ.1 x) (by unfold PtAtEveryPrime.Cl; rw [(hx1 x).2.2.2.2 σ]; exact hx)
      exact ⟨⟨u, hu⟩, e⟩
    choose r hr using hex
    have hinj : Function.Injective fun c : z.G.De ⧸ ppSAtEveryPrime z x => r c.out := fun c c' e => by
      have e : r c.out = r c'.out := e
      have h1 := top_eqv_trans hβ (top_eqv_symm hβ (hr c.out)) (e ▸ hr c'.out)
      have h2 := eqv_beta_galois_map_atEveryPrime z c.out⁻¹ h1
      have e2 : (c.out⁻¹).1 (c.out.1 x) = x := c.out.1.symm_apply_apply x
      rw [e2] at h2
      rw [← c.out_eq, ← c'.out_eq]
      exact QuotientGroup.eq.2 h2
    have h3 := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_finsetCard] at h3
    have h4 : XX.card ≤ ∑ x ∈ XX, z.m x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun u hu => hXX.1 u hu
    have h5 := hsum XX hXX
    change Nat.card _ ≤ _
    omega
  · have hP : ∀ σ ∈ ppSAtEveryPrime z x, z.β (z.P x σ) = σ.1 x - x := fun σ ⟨a, ha⟩ =>
      Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩
    have h1 : z.β (z.P x (σ * τ) - (z.P x σ + z.P x τ)) = 0 := by
      have h2 := hβ (z.P x (σ * τ) - (z.P x σ + z.P x τ)) (z.P x σ + z.P x τ)
      have h3 := galois_apply_beta_atEveryPrime z σ (z.P x τ)
      rw [sub_add_cancel, hβ, hP _ (mul_mem hσ hτ), hP σ hσ] at h2
      rw [hP τ hτ, map_sub] at h3
      rw [hP τ hτ] at h2
      have e : (σ * τ).1 x = σ.1 (τ.1 x) := rfl
      rw [e] at h2
      linear_combination h3 - h2
    have h6 := hc' (z.P x (σ * τ) - (z.P x σ + z.P x τ))
    rw [h1, norm_zero] at h6
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (z.P x (σ * τ) - (z.P x σ + z.P x τ))]))

end

end AbsoluteGrothendieck.LevelTower.Pp
