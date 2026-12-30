import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.GammaFactor
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.infBC
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.InducedOftenGood ArtinGalois.Par ArtinGalois.FamilyConductorBounds

theorem loc (z : ℂ) (n m : ℕ) (h : z + (n : ℂ) / 2 = (m : ℂ)) (hr : |z.re| < 1 / 2) : z = 0 ∧ n = 2 * m := by
  have hz : z = (m : ℂ) - (n : ℂ) / 2 := by rw [← h]; ring
  have hre : z.re = (m : ℝ) - (n : ℝ) / 2 := by rw [hz]; simp
  rw [hre] at hr
  have h1 : ((2 * m : ℕ) : ℝ) - (n : ℝ) < 1 := by
    push_cast; have := (abs_lt.1 hr).2; linarith
  have h2 : (n : ℝ) - ((2 * m : ℕ) : ℝ) < 1 := by
    push_cast; have := (abs_lt.1 hr).1; linarith
  have hn : n = 2 * m := by
    have a1 : (2 * m : ℤ) - n < 1 := by exact_mod_cast h1
    have a2 : (n : ℤ) - 2 * m < 1 := by exact_mod_cast h2
    omega
  refine ⟨?_, hn⟩
  rw [hz, hn]; push_cast; ring

def maxAbsWeight {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) : ℕ :=
  Finset.univ.sup fun τ : k →+* ℂ => ((Tw.l τ).map Int.natAbs).sup

theorem natAbs_le_wmax {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower2 k) (τ : k →+* ℂ) (l : ℤ) (hl : l ∈ Tw.l τ) :
    l.natAbs ≤ maxAbsWeight Tw := by
  have h1 : l.natAbs ≤ ((Tw.l τ).map Int.natAbs).sup := Multiset.le_sup (Multiset.mem_map_of_mem _ hl)
  exact h1.trans (Finset.le_sup (f := fun τ : k →+* ℂ => ((Tw.l τ).map Int.natAbs).sup) (Finset.mem_univ τ))

theorem of_gam (hM : ArtinGalois.AutomorphicAnalyticInputs.MuellerSpehFixedFormBound) (hG : ArtinGalois.FamilyConductorBounds.InfGam) : ArtinGalois.FamilyConductorBounds.BaseChangeArchimedeanBounded := by
  unfold ArtinGalois.FamilyConductorBounds.BaseChangeArchimedeanBounded
  intro a ε r hL k k' L K _ _ _ _ hS Tw hB
  obtain ⟨e₁, he⟩ := hG a ε r hL k k' L K hS Tw hB
  refine ⟨2 * maxAbsWeight Tw, e₁, ?_⟩
  intro e he' t ht SK hSK j hj φ hφ w hw c hc
  obtain ⟨τ, l, hl, hμ⟩ := he e he' t ht SK hSK j hj φ hφ w hw c hc
  obtain ⟨θ, hθ, hE⟩ := hM a ε r hL K (SK.f j) φ hj hφ
  have hr : |c.2.re| < 1 / 2 := lt_of_le_of_lt (hE.2.2 w hw c hc) hθ
  obtain ⟨h0, hn⟩ := loc c.2 c.1.natAbs l.natAbs hμ hr
  refine ⟨h0, ?_⟩
  rw [hn]; exact Nat.mul_le_mul_left 2 (natAbs_le_wmax Tw τ l hl)

end ArtinGaloisProofs.infBC
