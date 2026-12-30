import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ConjugateSectionClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.ScaledPointExponents
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.Main


namespace AbsoluteGrothendieck.W82.R2
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p}

theorem r2_chain_atEveryPrime {V W : Subgroup X.F} (hc : IsKernelChainAtEveryPrime V W) {m : X.F} (hm : m ∈ V) (hn : m ∉ W) :
    ∃ (M : ModAtEveryPrime X) (k : ℕ) (W0 : Subgroup X.F), M.IsModPowerKernel k W0 ∧ W ≤ W0 ∧ m ∈ M.V ∧ m ∉ W0 := by
  induction hc with
  | refl => exact absurd hm hn
  | step M k W _ _ h3 ih =>
    by_cases h : m ∈ M.V
    · exact ⟨M, k, W, h3, le_rfl, h, hn⟩
    · obtain ⟨M0, k0, W0, a1, a2, a3, a4⟩ := ih h
      exact ⟨M0, k0, W0, a1, fun v hv => a2 ((h3 v).mp hv).1, a3, a4⟩

theorem r2_main_atEveryPrime (h : InAtEveryPrime p) {V : Subgroup X.F} {M : ModAtEveryPrime X} (hc : IsKernelChainAtEveryPrime V M.V) (hf : M.IsFull) (z : PtAtEveryPrime M)
    {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) (S : Subgroup (RingAut z.G.CC × padicInertiaSubgroup p))
    (hS : S.relIndex (Ls.automorphismPairs z.G U) ≠ 0) {m : X.F} (hm : m ∈ V) {x x' : z.G.CC} (he : Eqv z.β x x')
    (hcc : ∀ γ ∈ S, γ ∈ Ls.automorphismPairs z.G U → ∀ u : X.H0, (u : padicInertiaSubgroup p) = γ.2 → ∃ c ∈ M.V,
      m * c * (X.ρ u m)⁻¹ ∈ M.V ∧
      z.G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 x - x = - z.β (M.ab c) ∧
      z.G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 x' - x' = - z.β (M.ab (m * c * (X.ρ u m)⁻¹))) : m ∈ M.V := by
  by_contra hn
  obtain ⟨M0, k, W0, a1, a2, a3, a4⟩ := r2_chain_atEveryPrime hc hm hn
  have hle : M.V ≤ M0.V := fun v hv => ((a1 v).mp (a2 hv)).1
  obtain ⟨-, ⟨z0⟩, -, hπ, -⟩ := (h.h.ex.2.2.2 X).2.2 M0
  obtain ⟨π, hπ⟩ := hπ M hle hf
  obtain ⟨U0, hU0, -⟩ := (h.h.cl X M0 z0).2.2.2.2.2.2.2.1
  obtain ⟨b, rfl⟩ := he
  obtain ⟨v, hv, rfl⟩ : ∃ v ∈ M.V, M.ab v = b := by
    obtain ⟨-, -, act, c, up, U, hP, -⟩ := M.ex
    exact hP.2.2.2.1 b
  have hw : m * v⁻¹ ∈ M0.V := M0.V.mul_mem a3 (M0.V.inv_mem (hle hv))
  have := Subgroup.quotient_finite_of_isOpen U0 hU0.1
  have h1 : ∀ j, z.G.io (form (z0.c j) (M0.ab (m * v⁻¹))) = 0 := fun j => Ls.eq_zero_of_twisted_fixed_finite_index_atEveryPrime z.G h.tw (Ls.two_le_prime_atEveryPrime X) hU.1
    (S ⊓ U0.comap (MonoidHom.snd _ _)) (Subgroup.relIndex_inf_ne_zero hS
      (Ls.relIndex_comap_snd_ne_zero z.G Subgroup.finiteIndex_of_finite_quotient)) _ fun γ g1 g2 => by
    let u : X.H0 := ⟨γ.2, hU.2.1 g2.1⟩
    obtain ⟨c, b1, b2, b3, b4⟩ := hcc γ g1.1 g2 u rfl
    have b5 : X.ρ u v ∈ M.V := (hU.2.2.1 u g2.1 v).mpr hv
    have b6 : X.ρ u m ∈ M0.V := (hU0.2.2.1 u g1.2 m).mpr a3
    have b7 : z.G.io (chi p (γ.2 : padicAbsGaloisGroup p)) * γ.1 (z.β (M.ab v)) = z.β (M.ab (X.ρ u v)) := by
      simp only [PtAtEveryPrime.β, map_sum, map_mul, Finset.mul_sum, g2.2.2.1, g2.2.2.2, hU.2.2.2 u g2.1 v hv]
      exact Finset.sum_congr rfl fun j _ => by ring
    have b8 : M.ab (X.ρ u v) + -M.ab v + -M.ab c + M.ab (m * c * (X.ρ u m)⁻¹) = 0 :=
      Cm.cm_beta_inj_atEveryPrime h.h.cl z (by
        rw [beta_add₂_atEveryPrime, beta_add₂_atEveryPrime, beta_add₂_atEveryPrime, beta_neg₂_atEveryPrime, beta_neg₂_atEveryPrime, ← b7]
        rw [map_add] at b4
        linear_combination b4 - b3)
    have b9 := congrArg π b8
    rw [map_add, map_add, map_add, map_neg, map_neg, ← hπ _ b5, ← hπ _ hv, ← hπ _ b1, ← hπ _ b2, map_zero,
      (ab_mul_and_continuousOn_atEveryPrime M0).1 _ (M0.V.mul_mem a3 (hle b1)) _ (M0.V.inv_mem b6), (ab_mul_and_continuousOn_atEveryPrime M0).1 _ a3 _ (hle b1),
      ab_inv₂_atEveryPrime M0 b6] at b9
    have b10 : M0.ab (X.ρ u (m * v⁻¹)) = M0.ab (m * v⁻¹) := by
      rw [map_mul, map_inv, (ab_mul_and_continuousOn_atEveryPrime M0).1 _ b6 _ (M0.V.inv_mem (hle b5)), ab_inv₂_atEveryPrime M0 (hle b5),
        (ab_mul_and_continuousOn_atEveryPrime M0).1 _ a3 _ (M0.V.inv_mem (hle hv)), ab_inv₂_atEveryPrime M0 (hle hv)]
      linear_combination -b9
    rw [g2.2.2.1, ← map_mul, ← hU0.2.2.2 u g1.2 _ hw j, b10]
  have h2 : M0.ab (m * v⁻¹) = 0 := Cm.cm_beta_inj_atEveryPrime h.h.cl z0 (Finset.sum_eq_zero fun j _ => by
    rw [(map_eq_zero z.G.io).mp (h1 j), map_zero, mul_zero])
  exact a4 (by simpa using W0.mul_mem ((a1 _).mpr ⟨hw, fun i => by simp [h2]⟩) (a2 hv))

end

end AbsoluteGrothendieck.W82.R2
