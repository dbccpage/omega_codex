import Mathlib
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatRepresentations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FrobeniusDegreeKernel
section
open Matrix
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.v
variable {k : Type} [Field k]

theorem m4 {a b c d a' b' c' d' : k} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    !![a, b; c, d] = !![a', b'; c', d'] := by subst h1 h2 h3 h4; rfl

theorem m4' {a b c d a' b' c' d' : k} (h : !![a, b; c, d] = !![a', b'; c', d']) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' :=
  ⟨by simpa using congrFun (congrFun h 0) 0, by simpa using congrFun (congrFun h 0) 1,
    by simpa using congrFun (congrFun h 1) 0, by simpa using congrFun (congrFun h 1) 1⟩

theorem diag2' (a b c d x y : k) (t : a + d = x + y) (e : a * d - b * c = x * y) (n : x ≠ y) :
    ∃ B : Matrix (Fin 2) (Fin 2) k, B.det ≠ 0 ∧ !![a, b; c, d] * B = B * !![x, 0; 0, y] := by
  have n1 : x - y ≠ 0 := sub_ne_zero.2 n
  have n2 : y - x ≠ 0 := sub_ne_zero.2 n.symm
  by_cases c0 : c = 0
  · subst c0
    have h : (a - x) * (a - y) = 0 := by linear_combination a * t - e
    rcases mul_eq_zero.1 h with h | h
    · obtain rfl : a = x := sub_eq_zero.1 h
      obtain rfl : d = y := by linear_combination t
      obtain ⟨s, hs⟩ : ∃ s, s * (d - a) = b := ⟨b / (d - a), div_mul_cancel₀ _ n2⟩
      refine ⟨!![1, s; 0, 1], by simp [det_fin_two_of], ?_⟩
      rw [mul_fin_two, mul_fin_two]
      exact m4 (by ring) (by linear_combination -hs) (by ring) (by ring)
    · obtain rfl : a = y := sub_eq_zero.1 h
      obtain rfl : d = x := by linear_combination t
      obtain ⟨s, hs⟩ : ∃ s, s * (d - a) = b := ⟨b / (d - a), div_mul_cancel₀ _ n1⟩
      refine ⟨!![s, 1; 1, 0], by simp [det_fin_two_of], ?_⟩
      rw [mul_fin_two, mul_fin_two]
      exact m4 (by linear_combination -hs) (by ring) (by ring) (by ring)
  · refine ⟨!![x - d, y - d; c, c], ?_, ?_⟩
    · rw [det_fin_two_of]
      have : (x - d) * c - (y - d) * c = c * (x - y) := by ring
      rw [this]
      exact mul_ne_zero c0 n1
    · rw [mul_fin_two, mul_fin_two]
      exact m4 (by linear_combination x * t - e) (by linear_combination y * t - e) (by ring) (by ring)

theorem diag2 (M : GL (Fin 2) k) {x y : k} (t : M.val.trace = x + y) (d : M.val.det = x * y) (n : x ≠ y) :
    ∃ c : GL (Fin 2) k, (c * M * c⁻¹).val = !![x, 0; 0, y] := by
  have E := eta_fin_two M.val
  rw [trace_fin_two] at t
  rw [det_fin_two] at d
  obtain ⟨B, h, e⟩ := diag2' _ _ _ _ x y t d n
  rw [← E] at e
  let b := GeneralLinearGroup.mkOfDetNeZero B h
  have eb : b.val = B := rfl
  refine ⟨b⁻¹, ?_⟩
  have : (b⁻¹ * M * b⁻¹⁻¹).val = b⁻¹.val * (M.val * b.val) := by simp [mul_assoc]
  rw [this, eb, e, ← eb, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem ent (M : Matrix (Fin 2) (Fin 2) k) : ∃ x y z t, M = !![x, y; z, t] := ⟨_, _, _, _, eta_fin_two M⟩

section
variable {G : Type*} [Group G] (ρ : G →* GL (Fin 2) k) {I : Subgroup G} {v : G → k} {q : ℕ} {a : k} {g₁ f : G}

theorem core0 (hv : ∀ g ∈ I, ∀ h ∈ I, v (g * h) = v g * v h) (h1 : g₁ ∈ I) (ha : v g₁ = a)
    (hgen : ∀ g ∈ I, ∃ i : ℕ, v g = a ^ i)
    (hn : ∀ h : G, ∀ g ∈ I, v g = 1 → h * g * h⁻¹ ∈ I ∧ v (h * g * h⁻¹) = 1)
    (hf : f * g₁ * f⁻¹ ∈ I) (hfv : v (f * g₁ * f⁻¹) = a ^ q)
    (htr : ∀ g ∈ I, (ρ g).val.trace = v g + v g ^ q) (hdet : ∀ g ∈ I, (ρ g).val.det = v g ^ (q + 1))
    (aq : a ^ q ≠ a) (a0 : a ≠ 0) (aq2 : a ^ (q * q) = a) (hD : (ρ g₁).val = !![a, 0; 0, a ^ q]) :
    (∀ g ∈ I, (ρ g).val = !![v g, 0; 0, v g ^ q]) ∧ (ρ f).val 0 0 = 0 ∧ (ρ f).val 1 1 = 0 := by
  have n1 : a - a ^ q ≠ 0 := sub_ne_zero.2 aq.symm
  have v1 : v 1 = 1 := by
    obtain ⟨i, e⟩ := hgen 1 I.one_mem
    have := hv 1 I.one_mem 1 I.one_mem
    rw [mul_one] at this
    have z : v 1 ≠ 0 := by rw [e]; exact pow_ne_zero _ a0
    exact (mul_eq_left₀ z).1 this.symm
  have vi : ∀ g ∈ I, v g⁻¹ * v g = 1 := fun g hg => by
    rw [← hv _ (I.inv_mem hg) _ hg, inv_mul_cancel, v1]
  have vp : ∀ i : ℕ, v (g₁ ^ i) = a ^ i := fun i => by
    induction i with
    | zero => simpa using v1
    | succ i ih => rw [pow_succ, hv _ (I.pow_mem h1 i) _ h1, ih, ha, pow_succ]
  have dp : ∀ i : ℕ, (ρ (g₁ ^ i)).val = !![a ^ i, 0; 0, a ^ (q * i)] := fun i => by
    induction i with
    | zero => simp [one_fin_two]
    | succ i ih =>
      rw [pow_succ, map_mul, Units.val_mul, ih, hD, mul_fin_two]
      exact m4 (by ring) (by ring) (by ring) (by ring)
  have sh : ∀ g ∈ I, v g = 1 → (ρ g).val 0 0 = 1 ∧ (ρ g).val 1 1 = 1 ∧ (ρ g).val 0 1 * (ρ g).val 1 0 = 0 := by
    intro g hg e
    have t1 := htr g hg
    have d1 := hdet g hg
    have t2 := htr (g * g₁) (I.mul_mem hg h1)
    rw [hv g hg g₁ h1, e, one_mul, ha, map_mul, Units.val_mul, hD] at t2
    rw [e] at t1 d1
    obtain ⟨x, y, z, t, hM⟩ := ent (ρ g).val
    rw [hM, mul_fin_two, trace_fin_two_of] at t2
    rw [hM, trace_fin_two_of] at t1
    rw [hM, det_fin_two_of] at d1
    rw [hM]
    simp only [one_pow, mul_zero, add_zero, zero_add] at t1 d1 t2
    have x1 : x = 1 := by
      have : (x - 1) * (a - a ^ q) = 0 := by linear_combination t2 - a ^ q * t1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right n1)
    subst x1
    have t1' : t = 1 := by linear_combination t1
    subst t1'
    simp
    simp at d1
    exact d1
  have cr : ∀ g ∈ I, v g = 1 → ∀ h ∈ I, v h = 1 → (ρ g).val 0 1 * (ρ h).val 1 0 = 0 := by
    intro g hg e h hh e'
    have s := (sh (g * h) (I.mul_mem hg hh) (by rw [hv g hg h hh, e, e', one_mul])).1
    obtain ⟨a1, a2, a3⟩ := sh g hg e
    obtain ⟨b1, b2, b3⟩ := sh h hh e'
    rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, a1, b1] at s
    linear_combination s
  have pd : (ρ f).val.det ≠ 0 := (Matrix.isUnits_det_units (ρ f)).ne_zero
  obtain ⟨n', hn'⟩ : ∃ n', n' = (g₁ ^ q)⁻¹ * (f * g₁ * f⁻¹) := ⟨_, rfl⟩
  have nI : n' ∈ I := hn' ▸ I.mul_mem (I.inv_mem (I.pow_mem h1 q)) hf
  have nv : v n' = 1 := by
    rw [hn', hv _ (I.inv_mem (I.pow_mem h1 q)) _ hf, hfv, ← vp q]; exact vi _ (I.pow_mem h1 q)
  have rel : (ρ f).val * !![a, 0; 0, a ^ q] = !![a ^ q, 0; 0, a] * (ρ n').val * (ρ f).val := by
    have : ρ f * ρ g₁ = ρ (g₁ ^ q) * ρ n' * ρ f := by
      rw [← map_mul, ← map_mul, ← map_mul]; congr 1; rw [hn']; group
    have := congrArg Units.val this
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hD, dp, aq2] at this
    exact this
  obtain ⟨x1, x2, x3⟩ := sh n' nI nv
  have hM : (ρ n').val = !![1, (ρ n').val 0 1; (ρ n').val 1 0, 1] := by
    conv_lhs => rw [eta_fin_two (ρ n').val, x1, x2]
  obtain ⟨y', hy⟩ : ∃ y', (ρ n').val 0 1 = y' := ⟨_, rfl⟩
  obtain ⟨z', hz⟩ : ∃ z', (ρ n').val 1 0 = z' := ⟨_, rfl⟩
  obtain ⟨A, B, C, E, hP⟩ := ent (ρ f).val
  have p00 : (ρ f).val 0 0 = A := by rw [hP]; rfl
  have p01 : (ρ f).val 0 1 = B := by rw [hP]; rfl
  have p10 : (ρ f).val 1 0 = C := by rw [hP]; rfl
  have p11 : (ρ f).val 1 1 = E := by rw [hP]; rfl
  rw [hM, hP, hy, hz, mul_fin_two, mul_fin_two, mul_fin_two] at rel
  obtain ⟨r00, r01, r10, r11⟩ := m4' rel
  rw [hP, det_fin_two_of] at pd
  have key : ∀ n ∈ I, ∀ i j, ((ρ (f * n * f⁻¹)).val * (ρ f).val) i j = ((ρ f).val * (ρ n).val) i j := fun n _ i j => by
    rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have Y : ∀ n ∈ I, v n = 1 → (ρ n).val 0 1 = 0 := fun n hn0 e => by
    by_contra y0
    have zall : ∀ h ∈ I, v h = 1 → (ρ h).val 1 0 = 0 := fun h hh e' =>
      (mul_eq_zero.1 (cr n hn0 e h hh e')).resolve_left y0
    have z0 : z' = 0 := hz ▸ zall n' nI nv
    have E0 : E = 0 := by
      have : E * (a - a ^ q) = 0 := by rw [z0] at r11; linear_combination -r11
      exact (mul_eq_zero.1 this).resolve_right n1
    obtain ⟨i1, i2⟩ := hn f n hn0 e
    have k := key n hn0 1 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, zall _ i1 i2, (sh _ i1 i2).2.1,
      (sh n hn0 e).2.1, p01, p10, p11] at k
    have C0 : C = 0 := by
      have : C * (ρ n).val 0 1 = 0 := by linear_combination -k
      exact (mul_eq_zero.1 this).resolve_right y0
    exact pd (by rw [E0, C0]; ring)
  have Z : ∀ n ∈ I, v n = 1 → (ρ n).val 1 0 = 0 := fun n hn0 e => by
    by_contra z0
    have yall : ∀ h ∈ I, v h = 1 → (ρ h).val 0 1 = 0 := fun h hh e' =>
      (mul_eq_zero.1 (cr h hh e' n hn0 e)).resolve_right z0
    have y0 : y' = 0 := hy ▸ yall n' nI nv
    have A0 : A = 0 := by
      have : A * (a - a ^ q) = 0 := by rw [y0] at r00; linear_combination r00
      exact (mul_eq_zero.1 this).resolve_right n1
    obtain ⟨i1, i2⟩ := hn f n hn0 e
    have k := key n hn0 0 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, yall _ i1 i2, (sh _ i1 i2).1,
      (sh n hn0 e).1, p00, p01] at k
    have B0 : B = 0 := by
      have : B * (ρ n).val 1 0 = 0 := by linear_combination -k
      exact (mul_eq_zero.1 this).resolve_right z0
    exact pd (by rw [A0, B0]; ring)
  have y0 : y' = 0 := hy ▸ Y n' nI nv
  have z0 : z' = 0 := hz ▸ Z n' nI nv
  rw [y0] at r00
  rw [z0] at r11
  refine ⟨fun g hg => ?_, ?_, ?_⟩
  · obtain ⟨i, e⟩ := hgen g hg
    have mI : (g₁ ^ i)⁻¹ * g ∈ I := I.mul_mem (I.inv_mem (I.pow_mem h1 i)) hg
    have mv : v ((g₁ ^ i)⁻¹ * g) = 1 := by
      rw [hv _ (I.inv_mem (I.pow_mem h1 i)) _ hg, e, ← vp i]; exact vi _ (I.pow_mem h1 i)
    have m1 : (ρ ((g₁ ^ i)⁻¹ * g)).val = 1 := by
      rw [eta_fin_two (ρ ((g₁ ^ i)⁻¹ * g)).val, (sh _ mI mv).1, (sh _ mI mv).2.1, Y _ mI mv, Z _ mI mv, one_fin_two]
    have : ρ g = ρ (g₁ ^ i) * ρ ((g₁ ^ i)⁻¹ * g) := by rw [← map_mul, mul_inv_cancel_left]
    rw [this, Units.val_mul, m1, mul_one, dp, e, ← pow_mul, mul_comm q]
  · rw [p00]
    have : A * (a - a ^ q) = 0 := by linear_combination r00
    exact (mul_eq_zero.1 this).resolve_right n1
  · rw [p11]
    have : E * (a - a ^ q) = 0 := by linear_combination -r11
    exact (mul_eq_zero.1 this).resolve_right n1

theorem core (hv : ∀ g ∈ I, ∀ h ∈ I, v (g * h) = v g * v h) (h1 : g₁ ∈ I) (ha : v g₁ = a)
    (hgen : ∀ g ∈ I, ∃ i : ℕ, v g = a ^ i)
    (hn : ∀ h : G, ∀ g ∈ I, v g = 1 → h * g * h⁻¹ ∈ I ∧ v (h * g * h⁻¹) = 1)
    (hf : f * g₁ * f⁻¹ ∈ I) (hfv : v (f * g₁ * f⁻¹) = a ^ q)
    (htr : ∀ g ∈ I, (ρ g).val.trace = v g + v g ^ q) (hdet : ∀ g ∈ I, (ρ g).val.det = v g ^ (q + 1))
    (aq : a ^ q ≠ a) (a0 : a ≠ 0) (aq2 : a ^ (q * q) = a) :
    ∃ c : GL (Fin 2) k, (∀ g ∈ I, (c * ρ g * c⁻¹).val = !![v g, 0; 0, v g ^ q]) ∧
      (c * ρ f * c⁻¹).val 0 0 = 0 ∧ (c * ρ f * c⁻¹).val 1 1 = 0 := by
  obtain ⟨c, hc⟩ := diag2 (ρ g₁) (x := a) (y := a ^ q) (by rw [htr _ h1, ha]) (by rw [hdet _ h1, ha]; ring) aq.symm
  have ev : ∀ g, ((MulAut.conj c).toMonoidHom.comp ρ g).val = c.val * (ρ g).val * c⁻¹.val := fun g => rfl
  exact ⟨c, core0 ((MulAut.conj c).toMonoidHom.comp ρ) hv h1 ha hgen hn hf hfv
    (fun g hg => by rw [ev, trace_units_conj, htr g hg]) (fun g hg => by rw [ev, det_units_conj, hdet g hg])
    aq a0 aq2 hc⟩

theorem glue (ρ' : G →* GL (Fin 2) k) (hv : ∀ g ∈ I, ∀ h ∈ I, v (g * h) = v g * v h) (h1 : g₁ ∈ I) (ha : v g₁ = a)
    (hgen : ∀ g ∈ I, ∃ i : ℕ, v g = a ^ i)
    (hn : ∀ h : G, ∀ g ∈ I, v g = 1 → h * g * h⁻¹ ∈ I ∧ v (h * g * h⁻¹) = 1)
    (hf : f * g₁ * f⁻¹ ∈ I) (hfv : v (f * g₁ * f⁻¹) = a ^ q)
    (htr : ∀ g ∈ I, (ρ g).val.trace = v g + v g ^ q) (hdet : ∀ g ∈ I, (ρ g).val.det = v g ^ (q + 1))
    (htr' : ∀ g ∈ I, (ρ' g).val.trace = v g + v g ^ q) (hdet' : ∀ g ∈ I, (ρ' g).val.det = v g ^ (q + 1))
    (aq : a ^ q ≠ a) (a0 : a ≠ 0) (aq2 : a ^ (q * q) = a) (hd : (ρ f).val.det = (ρ' f).val.det) :
    ∃ C : GL (Fin 2) k, (∀ g ∈ I, ρ' g = C * ρ g * C⁻¹) ∧ ρ' f = C * ρ f * C⁻¹ := by
  obtain ⟨c, d1, d2, d3⟩ := core ρ hv h1 ha hgen hn hf hfv htr hdet aq a0 aq2
  obtain ⟨c', e1, e2, e3⟩ := core ρ' hv h1 ha hgen hn hf hfv htr' hdet' aq a0 aq2
  have D : (c.val * (ρ f).val * c⁻¹.val).det = (c'.val * (ρ' f).val * c'⁻¹.val).det := by
    rw [det_units_conj, det_units_conj, hd]
  have N : (c.val * (ρ f).val * c⁻¹.val).det ≠ 0 := by
    rw [det_units_conj]; exact (Matrix.isUnits_det_units (ρ f)).ne_zero
  have w1 : (c * ρ f * c⁻¹).val = c.val * (ρ f).val * c⁻¹.val := rfl
  have w2 : (c' * ρ' f * c'⁻¹).val = c'.val * (ρ' f).val * c'⁻¹.val := rfl
  rw [← w1, ← w2] at D
  rw [← w1] at N
  obtain ⟨x, B, C, y, hP⟩ := ent (c * ρ f * c⁻¹).val
  obtain ⟨x', B', C', y', hP'⟩ := ent (c' * ρ' f * c'⁻¹).val
  rw [hP] at d2 d3 D N
  rw [hP'] at e2 e3 D
  obtain rfl : x = 0 := d2
  obtain rfl : y = 0 := d3
  obtain rfl : x' = 0 := e2
  obtain rfl : y' = 0 := e3
  rw [det_fin_two_of, det_fin_two_of] at D
  rw [det_fin_two_of] at N
  have B0 : B ≠ 0 := fun h => N (by rw [h]; ring)
  obtain ⟨s, hs⟩ : ∃ s, s * B = B' := ⟨B' / B, div_mul_cancel₀ _ B0⟩
  have s0 : s ≠ 0 := fun h => N (by
    have : B' = 0 := by rw [← hs, h, zero_mul]
    rw [this] at D; linear_combination D)
  have hC : C' * s = C := mul_right_cancel₀ B0 (by linear_combination C' * hs + D)
  let e := GeneralLinearGroup.mkOfDetNeZero !![s, 0; 0, 1] (by rw [det_fin_two_of]; simpa using s0)
  have he : e.val = !![s, 0; 0, 1] := rfl
  have key : ∀ g, e * (c * ρ g * c⁻¹) = (c' * ρ' g * c'⁻¹) * e → ρ' g = (c'⁻¹ * e * c) * ρ g * (c'⁻¹ * e * c)⁻¹ := fun g h => by
    have : (c'⁻¹ * e * c) * ρ g * (c'⁻¹ * e * c)⁻¹ = c'⁻¹ * (e * (c * ρ g * c⁻¹)) * e⁻¹ * c' := by group
    rw [this, h]; group
  refine ⟨c'⁻¹ * e * c, fun g hg => key g (Units.ext ?_), key f (Units.ext ?_)⟩
  · rw [Units.val_mul e, Units.val_mul _ e, d1 g hg, e1 g hg, he, mul_fin_two, mul_fin_two]
    exact m4 (by ring) (by ring) (by ring) (by ring)
  · rw [Units.val_mul e, Units.val_mul _ e, hP, hP', he, mul_fin_two, mul_fin_two]
    exact m4 (by ring) (by linear_combination hs) (by linear_combination -hC) (by ring)
end
end TotallyRealModularity.FontaineLaffaille.v
end
end
section
open PadicHodge IsLocalRing AutomorphyLiftingStatement Polynomial TotallyRealModularity.FontaineLaffaille.h
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.v
variable {p : ℕ} [hp : Fact p.Prime]

def rs (x : Qp p) : kl p := if h : ‖x‖ ≤ 1 then residue (Ol p) ⟨x, mem_padicClosureIntegers_iff_norm_le_one₂.2 h⟩ else 0
theorem padicResidue_coe (y : Ol p) : rs (y : Qp p) = residue (Ol p) y := by
  rw [rs, dif_pos (mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2)]
theorem lift {x : Qp p} (h : ‖x‖ ≤ 1) : ∃ y : Ol p, (y : Qp p) = x := ⟨⟨x, mem_padicClosureIntegers_iff_norm_le_one₂.2 h⟩, rfl⟩
theorem padicResidue_mul {x y : Qp p} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : rs (x * y) = rs x * rs y := by
  obtain ⟨x, rfl⟩ := lift a
  obtain ⟨y, rfl⟩ := lift b
  rw [padicResidue_coe, padicResidue_coe, ← map_mul, ← padicResidue_coe]; rfl
theorem padicResidue_add {x y : Qp p} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) : rs (x + y) = rs x + rs y := by
  obtain ⟨x, rfl⟩ := lift a
  obtain ⟨y, rfl⟩ := lift b
  rw [padicResidue_coe, padicResidue_coe, ← map_add, ← padicResidue_coe]; rfl
theorem padicResidue_pow {x : Qp p} (a : ‖x‖ ≤ 1) (n : ℕ) : rs (x ^ n) = rs x ^ n := by
  obtain ⟨x, rfl⟩ := lift a
  rw [padicResidue_coe, ← map_pow, ← padicResidue_coe]; rfl
theorem padicResidue_natCast (n : ℕ) : rs (n : Qp p) = n := by
  have : ((n : Ol p) : Qp p) = n := by simp
  rw [← this, padicResidue_coe, map_natCast]
theorem padicResidue_one : rs (1 : Qp p) = 1 := by simpa using padicResidue_natCast (p := p) 1
theorem padicResidue_eq_of_norm_sub_lt_one {x y : Qp p} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : rs x = rs y := by
  obtain ⟨x, rfl⟩ := lift a
  obtain ⟨y, rfl⟩ := lift b
  rw [padicResidue_coe, padicResidue_coe, ← sub_eq_zero, ← map_sub]
  exact LocalLiftingRing.res_eq_zero.2 (by simpa using h)
theorem eq_of_Tm_of_rs_eq {x y : Qp p} (a : Tm x) (b : Tm y) (h : rs x = rs y) : x = y := by
  refine sep a b ?_
  obtain ⟨x, rfl⟩ := lift a.n.le
  obtain ⟨y, rfl⟩ := lift b.n.le
  rw [padicResidue_coe, padicResidue_coe, ← sub_eq_zero, ← map_sub] at h
  simpa using LocalLiftingRing.res_eq_zero.1 h

theorem inertia_apply_eq_self_of_teichmuller {g : PadicHodge.Γ p} (d : Deg g 0 0) {x : Qp p} (h : Tm x) : g x = x :=
  sep (h.g g) h (by simpa using d x h.n.le)
theorem cop : (p ^ 2 - 1).Coprime p := by
  refine ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => ?_).symm
  have l : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.out.pos
  have := Nat.dvd_sub (dvd_pow_self p two_ne_zero) h
  rw [Nat.sub_sub_self l] at this
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
theorem np1 : ‖(p : Qp p)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p))]
  exact (PadicAlgCl.norm_extends p _).trans_lt Padic.norm_p_lt_one

variable {π : Qp p}
def om (π : Qp p) (g : PadicHodge.Γ p) : Qp p := g π / π
variable (hπ : π ^ (p ^ 2 - 1) = p)
include hπ
theorem pi0 : π ≠ 0 := by
  rintro rfl
  rw [zero_pow (n0 cop)] at hπ
  exact hp.out.ne_zero (by exact_mod_cast hπ.symm)
theorem Tm_om (g : PadicHodge.Γ p) : Tm (om π g) := ⟨_, cop, by
  rw [om, div_pow, ← map_pow, hπ, map_natCast, div_self (by exact_mod_cast hp.out.ne_zero)]⟩
theorem levelTwoCharacter_ne_zero (g : PadicHodge.Γ p) : om π g ≠ 0 := div_ne_zero (by simpa using pi0 hπ) (pi0 hπ)
theorem galois_apply_eq_om_mul (g : PadicHodge.Γ p) : g π = om π g * π := (div_mul_cancel₀ _ (pi0 hπ)).symm
theorem levelTwoCharacter_mul_of_inertia {g : PadicHodge.Γ p} (d : Deg g 0 0) (h : PadicHodge.Γ p) : om π (g * h) = om π g * om π h := by
  rw [om, AlgEquiv.mul_apply, galois_apply_eq_om_mul hπ h, map_mul, inertia_apply_eq_self_of_teichmuller d (Tm_om hπ h), galois_apply_eq_om_mul hπ g]
  field_simp [pi0 hπ]
theorem levelTwoCharacter_conj {g : PadicHodge.Γ p} (d : Deg g 0 0) (h : PadicHodge.Γ p) : om π (h * g * h⁻¹) = h (om π g) := by
  have : g (h⁻¹ π) = om π g * h⁻¹ π := by
    rw [galois_apply_eq_om_mul hπ h⁻¹, map_mul, inertia_apply_eq_self_of_teichmuller d (Tm_om hπ _), galois_apply_eq_om_mul hπ g]; ring
  rw [om, AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, map_mul]
  have e : h (h⁻¹ π) = π := by rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  rw [e, mul_div_assoc, div_self (pi0 hπ), mul_one]

theorem exists_om_eq_of_pow_eq_one {ζ : Qp p} (hζ : ζ ^ (p ^ 2 - 1) = 1) : ∃ g, Deg g 0 0 ∧ om π g = ζ := by
  have N0 : p ^ 2 - 1 ≠ 0 := n0 cop
  have : NeZero (p ^ 2 - 1) := ⟨N0⟩
  let φ : PadicHodge.Z.InertiaSubgroup₂ p →* (Qp p)ˣ := MonoidHom.mk' (fun g => Units.mk0 (om π g.1) (levelTwoCharacter_ne_zero hπ g.1))
    (fun a b => Units.ext (levelTwoCharacter_mul_of_inertia hπ a.2 b.1))
  have hle : φ.range ≤ rootsOfUnity (p ^ 2 - 1) (Qp p) := by
    rintro _ ⟨g, rfl⟩
    rw [mem_rootsOfUnity]
    obtain ⟨n, a, b⟩ := Tm_om hπ g.1
    exact Units.ext (by
      show om π g.1 ^ (p ^ 2 - 1) = 1
      rw [om, div_pow, ← map_pow, hπ, map_natCast, div_self (by exact_mod_cast hp.out.ne_zero)])
  have fin : Finite φ.range := Finite.of_injective _ (Subgroup.inclusion_injective hle)
  have m0 : 0 < Nat.card φ.range := Nat.card_pos
  have hm : ∀ g : PadicHodge.Z.InertiaSubgroup₂ p, om π g.1 ^ Nat.card φ.range = 1 := fun g => by
    have := pow_card_eq_one' (x := (⟨φ g, g, rfl⟩ : φ.range))
    exact congrArg (fun x : φ.range => ((x : (Qp p)ˣ) : Qp p)) this
  have hx : ∀ g : PadicHodge.Γ p, Deg g 0 0 → g (π ^ Nat.card φ.range) = π ^ Nat.card φ.range := fun g d => by
    rw [map_pow, galois_apply_eq_om_mul hπ g, mul_pow, hm ⟨g, d⟩, one_mul]
  have r0 : 0 < ‖π‖ := norm_pos_iff.2 (pi0 hπ)
  have rN : ‖π‖ ^ (p ^ 2 - 1) = ‖(p : Qp p)‖ := by rw [← norm_pow, hπ]
  have r1 : ‖π‖ < 1 := by
    by_contra h
    exact (np1 (p := p)).not_ge (rN ▸ one_le_pow₀ (not_lt.1 h))
  have := disc hx (by rw [norm_pow]; exact pow_lt_one₀ r0.le r1 m0.ne')
  rw [norm_pow, ← rN] at this
  have ge : p ^ 2 - 1 ≤ Nat.card φ.range := (pow_le_pow_iff_right_of_lt_one₀ r0 r1).1 this
  have E : φ.range = rootsOfUnity (p ^ 2 - 1) (Qp p) :=
    Subgroup.eq_of_le_of_card_ge hle ((card_rootsOfUnity _ _).trans ge)
  have z0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow N0] at hζ; exact zero_ne_one hζ
  have : Units.mk0 ζ z0 ∈ φ.range := by
    rw [E, mem_rootsOfUnity]; exact Units.ext hζ
  obtain ⟨g, e⟩ := this
  exact ⟨g.1, g.2, congrArg Units.val e⟩
omit hπ

theorem zeta_norm {ζ : Qp p} (hζ : IsPrimitiveRoot ζ p) : ‖ζ - 1‖ ^ (p - 1) = ‖(p : Qp p)‖ := by
  have h := eval_one_cyclotomic_prime (R := Qp p) (p := p)
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod] at h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  rw [← h, norm_prod, ← Nat.totient_prime hp.out, ← hζ.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [mem_primitiveRoots hp.out.pos] at hw
  simp only [eval_sub, eval_X, eval_C]
  rw [norm_sub_rev 1]
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hw.pow_eq_one
  obtain ⟨j, -, e⟩ := hw.eq_pow_of_pow_eq_one hζ.pow_eq_one
  refine le_antisymm ?_ (norm_pow_sub_one_le₇ (norm_eq_one_of_pow_eq_one_padic hp.out.ne_zero hζ.pow_eq_one).le i)
  conv_lhs => rw [← e]
  exact norm_pow_sub_one_le₇ (norm_eq_one_of_pow_eq_one_padic hp.out.ne_zero hw.pow_eq_one).le j

theorem ex_n (g : PadicHodge.Γ p) : ∃ n : ℕ, ∀ ζ : Qp p, ζ ^ p = 1 → g ζ = ζ ^ n := by
  obtain ⟨ζ, hζ⟩ := prim (p := p) hp.out.ne_zero
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨n, -, e⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  refine ⟨n, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  rw [map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]

theorem det_res (hπ : π ^ (p ^ 2 - 1) = p) {g : PadicHodge.Γ p} (d : Deg g 0 0) {n : ℕ}
    (h : ∀ ζ : Qp p, ζ ^ p = 1 → g ζ = ζ ^ n) : ‖(n : Qp p) - om π g ^ (p + 1)‖ < 1 := by
  obtain ⟨ζ, hζ⟩ := prim (p := p) hp.out.ne_zero
  have hN := zeta_norm hζ
  have z1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one_padic hp.out.ne_zero hζ.pow_eq_one
  have p1 : p - 1 ≠ 0 := by have := hp.out.one_lt; omega
  have θ1 : ‖ζ - 1‖ < 1 := by
    by_contra c
    exact (np1 (p := p)).not_ge (hN ▸ one_le_pow₀ (not_lt.1 c))
  have np0 : ‖(p : Qp p)‖ ≠ 0 := norm_ne_zero_iff.2 (by exact_mod_cast hp.out.ne_zero)
  have π0 := pi0 hπ
  have rN : ‖π‖ ^ (p ^ 2 - 1) = ‖(p : Qp p)‖ := by rw [← norm_pow, hπ]
  have e : (p + 1) * (p - 1) = p ^ 2 - 1 := by simpa using (Nat.sq_sub_sq p 1).symm
  obtain ⟨y, hy⟩ : ∃ y, y = (ζ - 1) / π ^ (p + 1) := ⟨_, rfl⟩
  have y1 : ‖y‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) p1).1 (by
    rw [hy, norm_div, div_pow, norm_pow, ← pow_mul, e, rN, hN, div_self np0])
  have w1 : ‖om π g‖ = 1 := (Tm_om hπ g).n
  have w0 := levelTwoCharacter_ne_zero hπ g
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ i ∈ Finset.range n, ζ ^ i := ⟨_, rfl⟩
  have gθ : g (ζ - 1) = (ζ - 1) * s := by
    rw [map_sub, map_one, h ζ hζ.pow_eq_one, hs, mul_geom_sum]
  have gy : g y - y = y * (s - om π g ^ (p + 1)) / om π g ^ (p + 1) := by
    rw [hy, map_div₀, map_pow, gθ, galois_apply_eq_om_mul hπ g]
    field_simp
    ring
  have k := d y y1.le
  simp only [pow_zero, pow_one] at k
  rw [gy, norm_div, norm_mul, y1, one_mul, norm_pow, w1, one_pow, div_one] at k
  have hsn : ‖s - n‖ < 1 := by
    have t : s - n = ∑ i ∈ Finset.range n, (ζ ^ i - 1) := by simp [hs, Finset.sum_sub_distrib]
    rw [t]
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (ζ - 1))
      fun i _ => norm_pow_sub_one_le₇ z1.le i).trans_lt θ1
  have := norm_sub_lt_of_lt₃ k hsn
  rwa [show s - om π g ^ (p + 1) - (s - n) = (n : Qp p) - om π g ^ (p + 1) by ring] at this

theorem pow_ne_self_of_isPrimitiveRoot_sq_sub_one {ω : Qp p} (hω : IsPrimitiveRoot ω (p ^ 2 - 1)) : ω ^ p ≠ ω := fun h => by
  have l := hp.out.two_le
  have : p < p ^ 2 - 1 := by
    have : 2 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ l
    omega
  exact hp.out.ne_one (hω.pow_inj this (by omega) (by rwa [pow_one]))

open PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations in
theorem exists_isPrimitiveRoot_sq_sub_one_galois_orbit : ∃ ω : Qp p, IsPrimitiveRoot ω (p ^ 2 - 1) ∧ (∃ Fr : PadicHodge.Γ p, Fr ω = ω ^ p) ∧
    ∀ g : PadicHodge.Γ p, g ω = ω ∨ g ω = ω ^ p := by
  obtain ⟨N, z, hN, N0, hz, hb⟩ := TotallyRealModularity.FontaineLaffaille.e.ex_root (p := p) (n := 2) two_pos
  obtain ⟨ω, F, G, pω, hFG, hF, hg, hc, hr⟩ := TotallyRealModularity.FontaineLaffaille.e.core N0 hz hb
  have NN : p ^ 2 - 1 = N := by omega
  obtain ⟨Fr, hFr⟩ := hc (ω ^ p) (hr p (by
    have : tm (z ^ p) = φA (tm z) := (frobenius_teichmuller_ainf₂ z).symm
    rw [this, aeval_algHom_apply, hF, map_zero]))
  have yp : z ^ p ^ 2 = z := by rw [← hN, pow_succ, hz.pow_eq_one, one_mul]
  have w2 : ω ^ p ^ 2 = ω := by rw [← hN, pow_succ, pω.pow_eq_one, one_mul]
  have di : ∀ e : ℕ, ω ^ p ^ e = ω ∨ ω ^ p ^ e = ω ^ p := fun e => by
    induction e with
    | zero => left; simp
    | succ e ih =>
      rw [pow_succ, pow_mul]
      rcases ih with h | h
      · right; rw [h]
      · left; rw [h, ← pow_mul, ← sq, w2]
  refine ⟨ω, NN ▸ pω, ⟨Fr, hFr⟩, fun g => ?_⟩
  obtain ⟨e, he⟩ := TotallyRealModularity.FontaineLaffaille.e.frob_pow two_pos yp g
  rw [(hg g _).1 he]
  exact di e

theorem ex_fr {Z₀ : Subgroup (PadicHodge.Γ p)} (ho : IsOpen (Z₀ : Set (PadicHodge.Γ p))) (hI : ∀ g, Deg g 0 0 → g ∈ Z₀)
    {ω : Qp p} (hω : IsPrimitiveRoot ω (p ^ 2 - 1)) (hF : ∃ Fr : PadicHodge.Γ p, Fr ω = ω ^ p)
    (hd : ∀ g : PadicHodge.Γ p, g ω = ω ∨ g ω = ω ^ p) :
    ∃ f : PadicHodge.Γ p, f ω = ω ^ p ∧ ∀ g, ∃ j : ℕ, (f ^ j)⁻¹ * g ∈ Z₀ := by
  have ho' : IsOpen ((Z₀ ⊓ MulAction.stabilizer (PadicHodge.Γ p) ω : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_inf]
    exact ho.inter (stabilizer_isOpen_of_isIntegral ω)
  have Tω : Tm ω := ⟨_, cop, hω.pow_eq_one⟩
  obtain ⟨F, _, d, z', hadd, hsur, hmem, -, -, -⟩ := TotallyRealModularity.FontaineLaffaille.e.deg_ex ho'
    (fun g dg => ⟨hI g dg, MulAction.mem_stabilizer_iff.2 (inertia_apply_eq_self_of_teichmuller dg Tω)⟩)
  obtain ⟨f, hf⟩ := hsur 1
  have d1 : d 1 = 0 := by simpa using hadd 1 1
  have dp : ∀ j : ℕ, d (f ^ j) = j := fun j => by
    induction j with
    | zero => simpa using d1
    | succ j ih => rw [pow_succ, hadd, ih, hf]; simp
  have hx : ∀ g, (f ^ (d g).val)⁻¹ * g ∈ Z₀ ⊓ MulAction.stabilizer (PadicHodge.Γ p) ω := fun g => by
    rw [hmem]
    have := hadd (f ^ (d g).val) ((f ^ (d g).val)⁻¹ * g)
    rw [mul_inv_cancel_left, dp, ZMod.natCast_zmod_val] at this
    simpa using this.symm
  refine ⟨f, ?_, fun g => ⟨_, (hx g).1⟩⟩
  rcases hd f with e | e
  · exfalso
    obtain ⟨Fr, hFr⟩ := hF
    have fj : ∀ j : ℕ, (f ^ j) ω = ω := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, e, ih]
    have s : ((f ^ (d Fr).val)⁻¹ * Fr) ω = ω := MulAction.mem_stabilizer_iff.1 (hx Fr).2
    have : Fr ω = ω := by
      have := congrArg (f ^ (d Fr).val) s
      rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left, fj] at this
    exact pow_ne_self_of_isPrimitiveRoot_sq_sub_one hω (hFr.symm.trans this)
  · exact e
end TotallyRealModularity.FontaineLaffaille.v
end
end
