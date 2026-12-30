import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReadingComparison.ValueBound
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXsV3
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {N : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {a : κ} {ε : ℤˣ} {E : El P b a ε} {r : ℕ} {S : Sv P r}
theorem red_eq_R_of_mem_V (i₀ : Fin N.n) {x : F} (h : x ∈ N.V i₀) : N.red i₀ x = N.R i₀ ⟨x, h⟩ := by
  unfold GaussModel.red; rw [dif_pos h]
theorem exists_points_near_values_of_lifts (hL1 : L1) (X : ModelInDiscsAtInfinity N τ S.C) {c₀ : b.O} (hla : E.la.1 = b.j c₀) (hc₀ : b.r c₀ = a) {i₀ : Fin N.n}
    {u : PtL a (N.Fb i₀)} {x₁ y₁ : F} (hL : N.LiftsAffineCoordinates a i₀ u x₁ y₁)
    (hpx : ∀ j, (X.w j).1 = i₀ → ∀ n < (0 : ℤ), S.C.co (X.ex x₁) j n = 0 ∧ S.C.co (X.ex y₁) j n = 0) :
    ∃ (p : Fin (r + 1) → ℂ_[l] → Pt E.la.1) (δ : ℝ), LiftsPointOnDiscs X E i₀ u p δ ∧ ∀ j, (X.w j).1 = i₀ → ∀ z, ‖z‖ < 1 →
      ∃ x' y', HasAffineCoordinates₂ (p j z) x' y' ∧ ‖x' - S.C.ev (X.ex x₁) j z‖ ≤ δ ∧ ‖y' - S.C.ev (X.ex y₁) j z‖ ≤ δ := by
  obtain ⟨hx1, hy1, hco⟩ := hL
  have hG : LiesOverGaussPoint₂ b N.t (N.V i₀) := (N.ff.2.2.2 (N.V i₀)).2 ⟨i₀, rfl⟩
  have hlm : algebraMap Ω F c₀ ∈ N.V i₀ := (hG.1 c₀).2 c₀.2
  set Fq : F := y₁ ^ 2 - (x₁ ^ 3 - (1 + algebraMap Ω F c₀) * x₁ ^ 2 + algebraMap Ω F c₀ * x₁) with hFqd
  have hFq : Fq ∈ N.V i₀ := by
    refine sub_mem (pow_mem hy1 2) (add_mem (sub_mem (pow_mem hx1 3) (mul_mem (add_mem (one_mem _) hlm) (pow_mem hx1 2)))
      (mul_mem hlm hx1))
  have hred : N.red i₀ Fq = 0 := by
    obtain ⟨hn, -⟩ := hco
    have heq := (APCl.eq_iff _ _ _).1 hn.1
    rw [red_eq_R_of_mem_V i₀ hFq]
    have e : (⟨Fq, hFq⟩ : N.V i₀) = ⟨y₁, hy1⟩ ^ 2 - (⟨x₁, hx1⟩ ^ 3 - (1 + ⟨_, hlm⟩) * ⟨x₁, hx1⟩ ^ 2 + ⟨_, hlm⟩ * ⟨x₁, hx1⟩) :=
      Subtype.ext (by simp [hFqd])
    rw [e]
    simp only [map_sub, map_add, map_mul, map_pow, map_one]
    rw [N.rd i₀ |>.2.2.2 c₀ hlm, hc₀, ← red_eq_R_of_mem_V i₀ hx1, ← red_eq_R_of_mem_V i₀ hy1, heq]
    ring
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := exists_uniform_coeff_bound_lt_one X i₀ Fq hFq hred
  have hok := E.ok.2.1.1
  have hla0 : E.la.1 ≠ 0 := by
    rw [hla]; intro h
    have : (c₀ : Ω) = 0 := b.j.injective (by rw [h, map_zero])
    have h0 : c₀ = 0 := Subtype.ext this
    rw [h0, map_zero] at hc₀; exact hok.2.1 hc₀.symm
  have hla1 : E.la.1 ≠ 1 := by
    rw [hla]; intro h
    have : (c₀ : Ω) = 1 := b.j.injective (by rw [h, map_one])
    have h0 : c₀ = 1 := Subtype.ext this
    rw [h0, map_one] at hc₀; exact hok.2.2 hc₀.symm
  have hbd : ∀ j, (X.w j).1 = i₀ → ∀ z : ℂ_[l], ‖z‖ < 1 →
      ‖S.C.ev (X.ex y₁) j z ^ 2 - APCl.f E.la.1 (S.C.ev (X.ex x₁) j z)‖ ≤ Real.sqrt γ ^ 2 := by
    intro j hj z hz
    rw [Real.sq_sqrt hγ0]
    have hA : ∀ w ∈ ({X.ex x₁, X.ex y₁} : Set S.K), w ∈ noPolarPartSubring S.C.toLr j := by
      rintro w (rfl | rfl)
      · exact fun n hn => (hpx j hj n hn).1
      · exact fun n hn => (hpx j hj n hn).2
    have hx : X.ex x₁ ∈ noPolarPartSubring S.C.toLr j := hA _ (Or.inl rfl)
    have hy : X.ex y₁ ∈ noPolarPartSubring S.C.toLr j := hA _ (Or.inr rfl)
    have hc := noPolarPartSubring_c S.C.toLr j (b.j c₀)
    have e1 : X.ex Fq = X.ex y₁ ^ 2 - (X.ex x₁ ^ 3 - (1 + S.C.c (b.j c₀)) * X.ex x₁ ^ 2 + S.C.c (b.j c₀) * X.ex x₁) := by
      rw [hFqd]; simp only [map_sub, map_add, map_mul, map_pow, map_one, X.xp.1]
    have hFA : X.ex Fq ∈ noPolarPartSubring S.C.toLr j := by
      rw [e1]
      exact sub_mem (pow_mem hy 2) (add_mem (sub_mem (pow_mem hx 3) (mul_mem (add_mem (one_mem _) hc) (pow_mem hx 2))) (mul_mem hc hx))
    have e2 : (⟨X.ex Fq, hFA⟩ : noPolarPartSubring S.C.toLr j) = ⟨_, hy⟩ ^ 2 - (⟨_, hx⟩ ^ 3 - (1 + ⟨_, hc⟩) * ⟨_, hx⟩ ^ 2 + ⟨_, hc⟩ * ⟨_, hx⟩) :=
      Subtype.ext (by show X.ex Fq = _; rw [e1]; rfl)
    have e3 := congrArg (discEvalRingHom S.C.toLr j hL1 hz) e2
    simp only [map_sub, map_add, map_mul, map_pow, map_one, discEvalRingHom_apply] at e3
    rw [laurentEval_const] at e3
    have e4 : S.C.ev (X.ex y₁) j z ^ 2 - APCl.f E.la.1 (S.C.ev (X.ex x₁) j z) = S.C.ev (X.ex Fq) j z := by
      rw [e3, hla]; unfold APCl.f; ring
    rw [e4]
    exact norm_discEval_le_of_coeff_le S.C.toLr j _ hz hγ0 (fun n => hγ j hj n)
  have hH : ∀ j z, (X.w j).1 = i₀ → ‖z‖ < 1 → ∃ (Pq : Pt E.la.1) (yq : ℂ_[l]),
      HasAffineCoordinates₂ Pq (S.C.ev (X.ex x₁) j z) yq ∧ ‖yq - S.C.ev (X.ex y₁) j z‖ ≤ Real.sqrt γ := fun j z hj hz =>
    APCl.hensel_pt (K := ℂ_[l]) two_ne_zero hla0 hla1 _ _ (Real.sqrt_nonneg γ) (hbd j hj z hz)
  choose! Pf Yf hPf using hH
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hs1 : Real.sqrt γ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt hγ0 hγ1
  refine ⟨fun j z => if (X.w j).1 = i₀ then Pf j z else 0, max ρ (Real.sqrt γ), ⟨le_max_left _ _, max_lt hρ1 hs1, x₁, hx1, y₁, hy1, hco, fun j => ⟨fun hne => funext fun z => by simp [hne], fun heq => ⟨fun n hn => hpx j heq n hn, fun z hz => ⟨_, Yf j z, by simp only [heq, if_true]; exact (hPf j z heq hz).1, by simp [le_max_of_le_right (Real.sqrt_nonneg γ)], (hPf j z heq hz).2.trans (le_max_right _ _)⟩⟩⟩⟩, fun j heq z hz => ⟨_, Yf j z, by simp only [heq, if_true]; exact (hPf j z heq hz).1, by simp [le_max_of_le_right (Real.sqrt_nonneg γ)], (hPf j z heq hz).2.trans (le_max_right _ _)⟩⟩
end PXsV3
end PadicSections.G.LocalCurveModels
