import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.PointPushforward
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

section R
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem red_eq_R_of_mem₂ {i : Fin M.n} {a : F} (h : a ∈ M.V i) : M.red i a = M.R i ⟨a, h⟩ := dif_pos h

theorem mul_mem_and_red_mul₂ {i : Fin M.n} {a a' : F} (h : a ∈ M.V i) (h' : a' ∈ M.V i) :
    a * a' ∈ M.V i ∧ M.red i (a * a') = M.red i a * M.red i a' := by
  refine ⟨mul_mem h h', ?_⟩
  rw [red_eq_R_of_mem₂ M h, red_eq_R_of_mem₂ M h', red_eq_R_of_mem₂ M (mul_mem h h'), ← map_mul]; rfl

theorem pow_mem_and_red_pow₂ {i : Fin M.n} {a : F} (h : a ∈ M.V i) (n : ℕ) :
    a ^ n ∈ M.V i ∧ M.red i (a ^ n) = M.red i a ^ n := by
  refine ⟨pow_mem h n, ?_⟩
  rw [red_eq_R_of_mem₂ M h, red_eq_R_of_mem₂ M (pow_mem h n), ← map_pow]; rfl

theorem algebraMap_mem_and_red_algebraMap (i : Fin M.n) (c : b.O) :
    algebraMap Ω F c ∈ M.V i ∧ M.red i (algebraMap Ω F c) = algebraMap κ (M.Fb i) (b.r c) := by
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 _).2 ⟨i, rfl⟩
  have hm : algebraMap Ω F c ∈ M.V i := (hG.1 c).2 c.2
  exact ⟨hm, by rw [red_eq_R_of_mem₂ M hm]; exact (M.rd i).2.2.2 c hm⟩
end R

theorem point_eq_of_co_of_co {L : Type} [Field L] {a x y : L} {P P' : Pt a} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P' x y) : P = P' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := h'
  rfl

section T
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ}

theorem exists_lt_map_on_part (hM7 : M7) {F' F'' : Type} [Field F'] [Field F''] [Algebra Ω F'] [Algebra Ω F'']
    (M' : GaussModel b F') (M'' : GaussModel b F'') (f : F' →ₐ[Ω] F'') (h : M''.t = f M'.t) (a : κ) {P : ∀ i', PtL a (M'.Fb i')} {x y : F'}
    (hP : ∀ i', M'.LiftsAffineCoordinates a i' (P i') x y) (j : Fin M''.n) : ∃ Q, M''.LiftsAffineCoordinates a j Q (f x) (f y) := by
  obtain ⟨i', hi'⟩ := exists_V_eq_comap M' M'' f h j
  obtain ⟨q', hq', -⟩ := (hM7 l Ω κ F'' b M'' F' M' f j).2 i' hi'.symm
  obtain ⟨hx, hy, hc⟩ := hP i'
  have mx : f x ∈ M''.V j := by
    have : x ∈ (M''.V j).comap f.toRingHom := hi' ▸ hx
    exact this
  have my : f y ∈ M''.V j := by
    have : y ∈ (M''.V j).comap f.toRingHom := hi' ▸ hy
    exact this
  refine ⟨LegendrePointPushAlgHom a q' (P i'), mx, my, ?_⟩
  rw [hq', hq']
  exact legendrePointPushAlgHom_co a q' hc

theorem exists_lt_of_lt_map (hM7 : M7) {F F'' : Type} [Field F] [Field F''] [Algebra Ω F] [Algebra Ω F'']
    (M : GaussModel b F) (M'' : GaussModel b F'') (f : F →ₐ[Ω] F'') (i : Fin M.n) (j : Fin M''.n)
    (hj : (M''.V j).comap f.toRingHom = M.V i) (a : κ) {Q : PtL a (M''.Fb j)} {x y : F}
    (hQ : M''.LiftsAffineCoordinates a j Q (f x) (f y)) : ∃ u, M.LiftsAffineCoordinates a i u x y := by
  obtain ⟨q', hq', -⟩ := (hM7 l Ω κ F'' b M'' F M f j).2 i hj
  obtain ⟨hx, hy, hc⟩ := hQ
  have mx : x ∈ M.V i := by
    have : x ∈ (M''.V j).comap f.toRingHom := hx
    rwa [hj] at this
  have my : y ∈ M.V i := by
    have : y ∈ (M''.V j).comap f.toRingHom := hy
    rwa [hj] at this
  have hn := hc.1
  rw [hq', hq', legendre_nonsingular_algHom_iff] at hn
  exact ⟨_, mx, my, legendrePointOrZero_co hn⟩
end T
end PadicSections.G.LocalCurveModels
