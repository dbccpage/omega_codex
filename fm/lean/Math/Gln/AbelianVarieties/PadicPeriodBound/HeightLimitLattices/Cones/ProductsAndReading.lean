import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Basic
import Gln.AbcConjecture.Foundations.HadamardValuedLattices.GradedLimit.ConeRigidity

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v

section
variable {Y : Type v} [MetricSpace Y] [Hadamard Y] [HCone Y]
theorem cone_inner_add_swap {V x y : Y} (h : ip V (x ⊞₂ y) = ip V x + ip V y) : ip y (x ⊞₂ V) = ip y x + ip y V := by
  refine le_antisymm ?_ (coneInner_box_superadditive _ _ _)
  have a := dist_sq_eq (x ⊞₂ V) (y ⊞₂ V)
  rw [dist_box_of_inner_add h, dist_sq_eq, nrm_box_sq, nrm_box_sq] at a
  have b := coneInner_box_superadditive (x ⊞₂ V) y V
  have c := coneInner_box_superadditive V x V
  rw [coneInner_self, coneInner_comm V, coneInner_comm V] at c
  rw [coneInner_comm y, coneInner_comm y x]
  linarith
theorem inner_boxAdd_of_orthogonal {C C' : Set Y} (hC : IsClosedUnderAddSmul C) (h : ∀ x ∈ C, ∀ y ∈ C', ip x y = 0) {x x' y} (hx : x ∈ C) (hx' : x' ∈ C)
    (hy : y ∈ C') : ip x' (x ⊞₂ y) = ip x' x := by
  rw [cone_inner_add_swap, h x' hx' y hy, add_zero]
  rw [coneInner_comm, coneInner_comm y, coneInner_comm y, h _ (hC.box hx hx') y hy, h x hx y hy, h x' hx' y hy, add_zero]
theorem cone_inner_add_add_of_orthogonal {C C' : Set Y} (hC : IsClosedUnderAddSmul C) (hC' : IsClosedUnderAddSmul C') (h : ∀ x ∈ C, ∀ y ∈ C', ip x y = 0) {x x' y y'} (hx : x ∈ C)
    (hx' : x' ∈ C) (hy : y ∈ C') (hy' : y' ∈ C') : ip (x ⊞₂ y) (x' ⊞₂ y') = ip x x' + ip y y' := by
  have s : ∀ {x y y'}, x ∈ C → y ∈ C' → y' ∈ C' → ip y' (x ⊞₂ y) = ip y' y := fun a b c => by
    rw [box_comm]; exact inner_boxAdd_of_orthogonal hC' (fun y b x a => (coneInner_comm _ _).trans (h x a y b)) b c a
  have xx := hC.box hx hx'
  have n : nrm (x' ⊞₂ (x ⊞₂ y)) ^ 2 = nrm ((x ⊞₂ x') ⊞₂ y) ^ 2 := by
    rw [nrm_box_sq, nrm_box_sq, nrm_box_sq, nrm_box_sq, inner_boxAdd_of_orthogonal hC h hx hx' hy, h _ xx y hy, h x hx y hy, coneInner_comm x']
    ring
  have e : (x ⊞₂ x') ⊞₂ y = x' ⊞₂ (x ⊞₂ y) := eq_box ((sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 n).ge (by
    have a := coneInner_box_superadditive ((x ⊞₂ x') ⊞₂ y) x y
    have b := coneInner_box_superadditive x x x'
    have c := coneInner_box_superadditive x' x x'
    rw [coneInner_comm _ x, coneInner_comm _ y, inner_boxAdd_of_orthogonal hC h xx hx hy, s xx hy hy, coneInner_self] at a
    rw [coneInner_self] at b c
    rw [n, nrm_box_sq, nrm_box_sq, h _ xx y hy, coneInner_comm _ x', coneInner_comm _ x', inner_boxAdd_of_orthogonal hC h xx hx' hy]
    rw [coneInner_comm x x'] at b
    linarith)
  rw [cone_inner_add_swap (by rw [← e, s xx hy hy', s hx hy hy', coneInner_comm y' x', h x' hx' y' hy', zero_add]), coneInner_comm _ x', coneInner_comm _ y',
    inner_boxAdd_of_orthogonal hC h hx hx' hy, s hx hy hy', coneInner_comm x', coneInner_comm y']
end

theorem prodStmt : PartsDef24.{v} := by
  intro Y _ _ _ C C' hC hC' h x hx x' hx' y hy y' hy'
  have p := @cone_inner_add_add_of_orthogonal Y _ _ _ C C' hC hC' h
  have xx := hC.box hx hx'
  have yy := hC'.box hy hy'
  refine ⟨?_, p hx hx' hy hy', ?_⟩
  · rw [dist_sq_eq, dist_sq_eq, dist_sq_eq, p hx hx' hy hy', nrm_box_sq, nrm_box_sq, h x hx y hy, h x' hx' y' hy']
    ring
  · have n : nrm ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ^ 2 = nrm (x ⊞₂ x') ^ 2 + nrm (y ⊞₂ y') ^ 2 := by
      simp only [nrm_box_sq]
      rw [p hx hx' hy hy', h x hx y hy, h x' hx' y' hy']
      ring
    refine (eq_box ((sq_eq_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 ?_).ge ?_).symm
    · rw [n, nrm_box_sq (x ⊞₂ x'), h _ xx _ yy]; ring
    · have k : ∀ a b : Y, nrm (a ⊞₂ b) ^ 2 ≤ ip (a ⊞₂ b) a + ip (a ⊞₂ b) b := fun a b => by
        have h₁ := coneInner_box_superadditive a a b
        have h₂ := coneInner_box_superadditive b a b
        rw [coneInner_self] at h₁ h₂
        rw [nrm_box_sq, coneInner_comm (a ⊞₂ b), coneInner_comm (a ⊞₂ b)]
        rw [coneInner_comm b a] at h₂
        linarith
      rw [n, p xx hx yy hy, p xx hx' yy hy']
      linarith [k x x', k y y']

section
variable {Y : Type v} [MetricSpace Y] [Hadamard Y] [HCone Y]
theorem flat_four {C : Set Y} (h : FlatCone C) {a b c d} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) :
    (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.assoc ha hb (h.box _ hc _ hd), ← h.assoc hb hc hd, box_comm b c, h.assoc hc hb hd,
    ← h.assoc ha hc (h.box _ hb _ hd)]
theorem orth_three {C D : Set Y} (h : FlatCone C) {a b c} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C)
    (h₀ : ∀ x ∈ D, 0 ≤ ip x a ∧ 0 ≤ ip x b ∧ 0 ≤ ip x c ∧ ip x ((a ⊞₂ b) ⊞₂ c) ≤ 0) :
    ∃ E, IsClosedUnderAddSmul E ∧ a ∈ E ∧ b ∈ E ∧ c ∈ E ∧ ∀ x ∈ D, ∀ y ∈ E, ip x y = 0 := by
  have P := (isCone_of_flatCone h).inter (isCone_inner_nonneg₂ D)
  set N := C ∩ {x | ∀ y ∈ D, 0 ≤ ip y x}
  have a' : a ∈ N := ⟨ha, fun x hx => (h₀ x hx).1⟩
  have b' : b ∈ N := ⟨hb, fun x hx => (h₀ x hx).2.1⟩
  have c' : c ∈ N := ⟨hc, fun x hx => (h₀ x hx).2.2.1⟩
  refine ⟨{y | y ∈ N ∧ ∃ y' ∈ N, ∃ m : ℝ≥0, y ⊞₂ y' = m • ((a ⊞₂ b) ⊞₂ c)}, ⟨⟨P.zero, 0, P.zero, 0, by simp⟩, ?_, ?_⟩,
    ⟨a', _, P.box b' c', 1, by rw [one_smul, h.assoc ha hb hc]⟩,
    ⟨b', _, P.box a' c', 1, by rw [one_smul, box_comm a b, h.assoc hb ha hc]⟩,
    ⟨c', _, P.box a' b', 1, by rw [one_smul, box_comm]⟩, ?_⟩
  · rintro t y ⟨hy, y', hy', m, e⟩
    exact ⟨P.smul t hy, _, P.smul t hy', t * m, by rw [← smul_box, e, mul_smul]⟩
  · rintro y ⟨hy, y', hy', m, e⟩ z ⟨hz, z', hz', m', e'⟩
    exact ⟨P.box hy hz, _, P.box hy' hz', m + m', by rw [flat_four h hy.1 hz.1 hy'.1 hz'.1, e, e', smul_box_smul]⟩
  · rintro x hx y ⟨hy, y', hy', m, e⟩
    have := coneInner_box_superadditive x y y'
    rw [e, coneInner_smul_right] at this
    linarith [hy.2 x hx, hy'.2 x hx, mul_nonneg m.coe_nonneg (neg_nonneg.2 (h₀ x hx).2.2.2)]
end

theorem readCone : ReadCone.{v} := by
  intro Y _ _ _ κ F Q f a b c t t' ϑ D C₁ C₂ hϑ hD h₁ h₂ sD s₁ s₂ pos neg e ct bt nt fκ fF fQ ft tt
  have P := hD.inter (isCone_inner_nonneg₂ {a, b, c, t})
  set D' := D ∩ {x | ∀ y ∈ ({a, b, c, t} : Set Y), 0 ≤ ip y x}
  have mem : ∀ x ∈ ({κ, F, Q, f} : Set Y), x ∈ D' := fun x hx => ⟨sD hx, fun y hy => coneInner_comm x y ▸ pos x hx y hy⟩
  have ge : ∀ x ∈ D', ∀ y ∈ ({a, b, c, t} : Set Y), 0 ≤ ip x y := fun x hx y hy => coneInner_comm y x ▸ hx.2 y hy
  obtain ⟨E₁, c₁, a₁, b₁, d₁, o₁⟩ := orth_three (D := D') h₁ (s₁ (show a ∈ _ by simp)) (s₁ (show b ∈ _ by simp))
    (s₁ (show c ∈ _ by simp)) fun x hx => ⟨ge x hx _ (by simp), ge x hx _ (by simp), ge x hx _ (by simp), neg x hx.1⟩
  have c2 := s₂ (show c ∈ _ by simp)
  have b2 := s₂ (show b ∈ _ by simp)
  have t2 := s₂ (show t ∈ _ by simp)
  obtain ⟨E₂, c₂, a₂, b₂, d₂, o₂⟩ := orth_three (D := D') h₂ c2 b2 t2
    fun x hx => ⟨ge x hx _ (by simp), ge x hx _ (by simp), ge x hx _ (by simp), e ▸ neg x hx.1⟩
  have kκ := mem κ (by simp)
  have kF := mem F (by simp)
  have kQ := mem Q (by simp)
  have kf := mem f (by simp)
  have kw := P.box (P.box kκ kF) kQ
  have p₁ := prodStmt Y D' E₁ P c₁ o₁
  have fx : ϑ (((κ ⊞₂ F) ⊞₂ Q) ⊞₂ ((a ⊞₂ b) ⊞₂ c)) = ((κ ⊞₂ F) ⊞₂ Q) ⊞₂ ((a ⊞₂ b) ⊞₂ c) := by
    rw [← (p₁ _ (P.box kκ kF) _ kQ _ (c₁.box a₁ b₁) _ d₁).2.2, ← (p₁ _ kκ _ kF _ a₁ _ b₁).2.2, hϑ.box, hϑ.box, fκ, fF, fQ]
  rw [e] at fx
  have kg := c₂.box (c₂.box a₂ b₂) d₂
  have g1 : ip ((c ⊞₂ b) ⊞₂ t) t = 1 := by
    rw [coneInner_comm, h₂.add _ (h₂.box _ c2 _ b2) _ t2 _ t2, h₂.add _ c2 _ b2 _ t2, coneInner_comm t c, coneInner_comm t b, ct, bt, coneInner_self, nt]
    norm_num
  have i₁ := cone_inner_add_add_of_orthogonal P c₂ o₂ kw P.zero kg d₂
  have i₂ := cone_inner_add_add_of_orthogonal P c₂ o₂ kw kf kg d₂
  rw [zero_box, coneInner_zero_right, g1] at i₁
  have i₃ := hϑ.cone_inner_map_map (((κ ⊞₂ F) ⊞₂ Q) ⊞₂ ((c ⊞₂ b) ⊞₂ t)) t
  have i₄ := coneInner_box_superadditive (((κ ⊞₂ F) ⊞₂ Q) ⊞₂ ((c ⊞₂ b) ⊞₂ t)) t t'
  rw [fx, ft] at i₃
  rw [tt, box_comm t f] at i₄
  linarith

theorem endCone : EndCone := by
  intro X _ _ _ w T F ρ C η Δ hρ hΔ hC hT hF hn h₁ h₂
  have cn := isCone_of_flatCone hC
  have r0 : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have sq : √(ρ : ℝ) ^ 2 = ρ := Real.sq_sqrt r0.le
  have sum : ∀ (s : ℝ≥0) n, n ≤ ρ → boxSum (fun k => s • F k ⊞₂ s • T) n = s • boxSum F n ⊞₂ (n * s) • T := by
    intro s n
    induction n with
    | zero => simp [boxSum]
    | succ n ih =>
      intro l
      have a := cn.boxSum (x := F) (n := n) fun i hi => hF i (by omega)
      rw [boxSum, ih (by omega), flat_four hC (cn.smul _ a) (cn.smul _ hT) (cn.smul _ (hF n l)) (cn.smul _ hT),
        smul_box_smul, boxSum, smul_box]
      push_cast
      rw [add_mul, one_mul]
  have key : ∀ a : ℝ≥0, dist (w ⊞₂ (ρ * a) • T) (a • boxSum F ρ ⊞₂ (ρ * a) • T) ^ 2 ≤
      nrm w ^ 2 + a ^ 2 * ρ - 2 * (ρ * a) * (1 - η) := fun a => by
    set s : ℝ≥0 := ρ * a with hs
    have hs' : (s : ℝ) = ρ * a := by simp [hs]
    have b := sum_ip_le_ip_boxSum₂ (w ⊞₂ s • T) (fun k => s • F k ⊞₂ s • T) ρ
    have c := Finset.sum_le_sum (s := Finset.range ρ) fun k hk => show
        (nrm (w ⊞₂ s • T) ^ 2 + nrm (s • T) ^ 2 - nrm w ^ 2) / 2 + s * (1 - η) + s * ip (s • T) (F k) ≤
          ip (w ⊞₂ s • T) (s • F k ⊞₂ s • T) by
      have := h₁ k (Finset.mem_range.1 hk) s
      rw [dist_sq_eq, nrm_box_sq (s • F k), nrm_smul s (F k), coneInner_smul_left, coneInner_comm (F k)] at this
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← flatCone_inner_boxSum hC (cn.smul s hT) hF, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at c
    rw [sum s ρ le_rfl, show s • boxSum F ρ = (ρ : ℝ≥0) • a • boxSum F ρ from mul_smul _ _ _, mul_smul (ρ : ℝ≥0) s, ← smul_box,
      coneInner_smul_right, NNReal.coe_natCast] at b
    rw [dist_sq_eq, nrm_box_sq (a • _), nrm_smul a, mul_pow, hn, coneInner_smul_left, coneInner_comm (boxSum F ρ)]
    rw [hs'] at c
    refine le_of_mul_le_mul_left ?_ r0
    linarith
  have s0 := Real.sqrt_pos.2 r0
  by_contra l
  have l : 0 < (1 - η) * √ρ - Δ := by linarith [not_le.1 l]
  set δ := (1 - η) * √ρ - Δ with hδ
  have p : 0 ≤ (Δ + (nrm w ^ 2 + 1) / δ) / √ρ := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ≥0, (x : ℝ) = (Δ + (nrm w ^ 2 + 1) / δ) / √ρ := ⟨⟨_, p⟩, rfl⟩
  have a := key x
  have b := h₂ (ρ * x) x
  have e : x * √ρ = Δ + (nrm w ^ 2 + 1) / δ := by rw [hx]; exact div_mul_cancel₀ _ s0.ne'
  have e' : (nrm w ^ 2 + 1) / δ * δ = nrm w ^ 2 + 1 := div_mul_cancel₀ _ l.ne'
  have q : 0 ≤ (nrm w ^ 2 + 1) / δ := by positivity
  have c := (pow_le_pow_left₀ (by linarith) b 2).trans a
  have d : (x * √ρ - Δ) ^ 2 = x ^ 2 * ρ - 2 * (ρ * x) * (1 - η) + 2 * (x * √ρ * δ) + Δ ^ 2 := by
    rw [hδ]
    generalize √(ρ : ℝ) = z at sq
    rw [← sq]; ring
  rw [d, e, add_mul, e'] at c
  nlinarith [mul_nonneg hΔ l.le, sq_nonneg Δ, sq_nonneg (nrm w)]

end HeightLimitLattices
