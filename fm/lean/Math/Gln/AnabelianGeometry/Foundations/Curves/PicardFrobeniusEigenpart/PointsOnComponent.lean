import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobeniusEigenpart.MapOfPoint
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section F
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {a : κ} {ε : ℤˣ}

def ComponentPointSum {T : Type} (Tf : Finset T) (p : T → Σ i, PtL a (M.Fb i)) (c : T → ℤ) (i : Fin M.n) : PtL a (M.Fb i) :=
  ∑ t ∈ Tf, if h : (p t).1 = i then c t • (h ▸ (p t).2) else 0

theorem isInducedByPoint_componentPointSum (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) {T : Type}
    (Tf : Finset T) (p : T → Σ i, PtL a (M.Fb i)) (c : T → ℤ) (Jt : T → CoverHom E S)
    (hJt : ∀ t, IsInducedByPoint X E (p t).1 (p t).2 (Jt t)) (i : Fin M.n) :
    IsInducedByPoint X E i (ComponentPointSum Tf p c i) (∑ t ∈ Tf, if (p t).1 = i then c t • Jt t else 0) := by
  unfold ComponentPointSum
  induction Tf using Finset.induction_on with
  | empty => simpa using Uc_zero_zero hG3 hY0 hU0 hE2 X E i
  | insert t Tf ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    refine Uc_add₂ hG3 hY0 hU0 hE2 X E i ?_ ih
    by_cases h : (p t).1 = i
    · rw [dif_pos h, if_pos h]
      subst h
      exact Uc_zsmul hG3 hY0 hU0 hE2 X E _ (hJt t) (c t)
    · rw [dif_neg h, if_neg h]
      exact Uc_zero_zero hG3 hY0 hU0 hE2 X E i

theorem sum_sum_ite_zsmul_eq_sum (E : El P b a ε) {T : Type} (Tf : Finset T) (p : T → Σ i, PtL a (M.Fb i)) (c : T → ℤ)
    (Jt : T → CoverHom E S) :
    ∑ i, (∑ t ∈ Tf, if (p t).1 = i then c t • Jt t else 0) = ∑ t ∈ Tf, c t • Jt t := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq Finset.univ (p t).1, if_pos (Finset.mem_univ _)]

def PointPushforwardAddHom (hE2 : E2) [IsAlgClosed κ] (ha : IsLegendreParameter a) (i : Fin M.n) : PtL a (M.Fb i) →+ (Pic κ (M.Fb i) →+ Pt a) where
  toFun := pu a
  map_zero' := by
    have h := (hE2 κ (M.Fb i) a (M.rd i).1 ha 0).2.1 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  map_add' := fun u v => (hE2 κ (M.Fb i) a (M.rd i).1 ha u).2.1 v

theorem sum_zsmul_pu_eq_sum_pu_vg (hE2 : E2) [IsAlgClosed κ] (ha : IsLegendreParameter a) {T : Type} (Tf : Finset T) (p : T → Σ i, PtL a (M.Fb i))
    (c : T → ℤ) (yv : ∀ i, Pic κ (M.Fb i)) :
    ∑ t ∈ Tf, c t • pu a (p t).2 (yv (p t).1) = ∑ i, pu a (ComponentPointSum Tf p c i) (yv i) := by
  have e : ∀ i, pu a (ComponentPointSum Tf p c i) (yv i) =
      ∑ t ∈ Tf, if h : (p t).1 = i then c t • pu a (h ▸ (p t).2) (yv i) else 0 := by
    intro i
    change PointPushforwardAddHom hE2 ha i (ComponentPointSum Tf p c i) (yv i) = _
    unfold ComponentPointSum
    rw [map_sum, AddMonoidHom.finset_sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : (p t).1 = i
    · rw [dif_pos h, dif_pos h, map_zsmul, AddMonoidHom.smul_apply]; rfl
    · rw [dif_neg h, dif_neg h, map_zero]; rfl
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_dite_eq Finset.univ (p t).1, if_pos (Finset.mem_univ _)]
end F

section Ct
variable {l : ℕ} {K K' : Type} [NormedCommRing K] [NormedCommRing K'] (C : Ce K) (C' : Ce K')

theorem G_mono₂ {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : C.G ρ₁ ≤ C.G ρ₂ :=
  AddSubgroup.closure_mono (Set.image_mono fun _ hu => ⟨hu.1, hu.2.trans h⟩)

theorem at_add₂ (x y : C.Z l) (n : ℕ) : C.at (x + y) n = C.at x n + C.at y n := rfl

theorem at_zsmul (c : ℤ) (x : C.Z l) (n : ℕ) : C.at (c • x) n = c • C.at x n := rfl

theorem pointsOnComponent_isRadiusContinuous : C.IsRadiusContinuous (l := l) C' 0 :=
  ⟨1, one_pos, 0, zero_lt_one, fun x n _ => by
    change C'.at (0 : C'.Z l) n ∈ C'.G 0
    exact zero_mem _⟩

theorem Ct_add₃ {φ ψ : C.Z l →+ C'.Z l} (h1 : C.IsRadiusContinuous C' φ) (h2 : C.IsRadiusContinuous C' ψ) : C.IsRadiusContinuous C' (φ + ψ) := by
  obtain ⟨ρ₁, hρ₁, ρ₁', hρ₁', h1⟩ := h1
  obtain ⟨ρ₂, hρ₂, ρ₂', hρ₂', h2⟩ := h2
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, max ρ₁' ρ₂', max_lt hρ₁' hρ₂', fun x n hx => ?_⟩
  change C'.at (φ x + ψ x) n ∈ _
  rw [at_add₂]
  exact add_mem (G_mono₂ C' (le_max_left _ _) (h1 x n (G_mono₂ C (min_le_left _ _) hx)))
    (G_mono₂ C' (le_max_right _ _) (h2 x n (G_mono₂ C (min_le_right _ _) hx)))

theorem Ct_zsmul {φ : C.Z l →+ C'.Z l} (h : C.IsRadiusContinuous C' φ) (c : ℤ) : C.IsRadiusContinuous C' (c • φ) := by
  obtain ⟨ρ₁, hρ₁, ρ₁', hρ₁', h1⟩ := h
  refine ⟨ρ₁, hρ₁, ρ₁', hρ₁', fun x n hx => ?_⟩
  change C'.at (c • φ x) n ∈ _
  rw [at_zsmul]
  exact zsmul_mem (h1 x n hx) c
end Ct
end PadicSections.G.LocalCurveModels
