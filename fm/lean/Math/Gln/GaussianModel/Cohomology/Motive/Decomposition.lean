import Gln.GaussianModel.Cohomology.Motive.HodgeRiemann
import Gln.GaussianModel.Cohomology.Motive.Factorisation
import Gln.GaussianModel.Cohomology.Motive.Quaternion
noncomputable section
namespace GaussianCohomology
open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Motive
variable {k R : Type} [Field k] [OpField R] [Algebra k R] {E X Y : Variety k} [E.Projective] [E.IsSmooth] [X.Projective] [X.IsSmooth] [Y.Projective] [Y.IsSmooth] {o : ClassSpace E R}

structure IsOrigin (o : ClassSpace E R) : Prop where
  dim : E.PureDim 1
  ample : ∃ g, E.Ample g ∧ o ∣ logLine g
  chi_one : chi (1 : ClassSpace E R) = 0
  chi_eq : chi o = 1
  sq : o * o = 0
  mult_eq : mult o = o ⊠ o
  trace_Δ : trace (Δ E : CorrespondenceSpace E E R) = 0

def 𝔥 (o : ClassSpace E R) : CorrespondenceSpace E E R := Δ E - 1 ⊠ o - o ⊠ 1

variable (X) in
structure Decomp (o : ClassSpace E R) where
  {ι κ : Type}
  [finι : Fintype ι] [finκ : Fintype κ] [decι : DecidableEq ι] [decκ : DecidableEq κ]
  x : ι → ClassSpace X R
  c : ι → ℝ
  u : κ → CorrespondenceSpace E X R
  d : κ → ℝ
  dot_eq (i j) : c i * x i ⬝ x j = if i = j then 1 else 0
  comp_𝔥 (i) : u i ⊚ 𝔥 o = u i
  comp_eq (i j) : d i • (u i)ᵀ ⊚ u j = if i = j then 𝔥 o else 0
  Δ_eq : Δ X = ∑ i, c i • (x i ⊠ x i) + ∑ i, d i • u i ⊚ (u i)ᵀ

attribute [instance] Decomp.finι Decomp.finκ Decomp.decι Decomp.decκ

theorem Motive.simple_line {t : ClassSpace E R} (h : t ⬝ t = 1) : Simple (t ⊠ t) where
  idem := by simp [h]
  symm := by simp
  scalar {x} a b := by
    have c : x ⊚ (t ⊠ t) = x := transpose_injective (by rw [transpose_comp, transpose_box, b, a])
    exact ⟨t ⬝ app x t, by nth_rw 1 [← a, ← c]; simp⟩
  definite {x} a b := by
    obtain ⟨c, rfl⟩ : ∃ c : ℝ, x = c • (t ⊠ t) := ⟨_, by simpa using a.symm⟩
    simp_all

namespace IsOrigin
variable (O : IsOrigin o)
include O

theorem isProj : IsProj (𝔥 o) := ⟨by simp [𝔥, dot_def, O.chi_one, O.chi_eq, O.sq], by simp [𝔥, sub_right_comm]⟩
theorem trace_eq : trace (𝔥 o) = -2 := by simp [𝔥, dot_def, O.chi_eq, O.trace_Δ]; norm_num
theorem unit : (1 + (2⁻¹ : ℝ) • o) ⬝ (1 + (2⁻¹ : ℝ) • o) = 1 := by norm_num [dot_def, mul_add, O.chi_one, O.chi_eq, O.sq]

theorem primitive : ∃ g, E.Ample g ∧ mult (logLine g) ⊚ 𝔥 o = 0 := by
  obtain ⟨g, a, c, e⟩ := O.ample
  exact ⟨g, a, by simp [e, mul_comm o, mult_mul, O.mult_eq, 𝔥, dot_def, O.chi_eq, O.sq]⟩

variable [Infinite k] [IsHard (lin R)]

theorem app_𝔥 (x : ClassSpace E R) : app (𝔥 o) x = 0 := eq_zero_of_dot _ fun y => by
  obtain ⟨g, a, z⟩ := O.primitive
  have h (x) : app (𝔥 o) x ⬝ app (𝔥 o) x = 0 := primitive_odd O.dim a (by simpa using congr(app $z x)) odd_one
  have : app (𝔥 o) x ⬝ app (𝔥 o) y = 0 := by simpa [h, dot_comm (app _ y)] using h (x + y)
  rwa [dot_comm, app_dot, ← app_comp, O.isProj.symm, O.isProj.idem, dot_comm] at this

variable [AlgClosed R]

theorem square : ∃ x, Square (𝔥 o) x := by
  obtain ⟨g, a, z⟩ := O.primitive
  obtain ⟨n, x, d, e⟩ := (O.isProj.tensor O.isProj).primitive (m := 1) (O.dim.prod O.dim) (a.prod a) (by simp [logLine_prod, ← mult_tensor_mult, z])
  obtain rfl : 4 = n := by
    have := congr(trace $e)
    norm_num [O.trace_eq, d] at this; exact_mod_cast this
  exact ⟨x, O.isProj, O.trace_eq, by simpa using d, by simpa using e⟩

theorem simple : Simple (𝔥 o) := O.square.choose_spec.simple

theorem decomp {p q : CorrespondenceSpace X X R} {t : ClassSpace E R} (ht : t ⬝ t = 1) (hp : Copies (t ⊠ t) p) (hq : Copies (𝔥 o) q) (e : Δ X = p + q) : Nonempty (Decomp X o) := by
  obtain ⟨ι, _, _, v, c, a, b, rfl⟩ := hp
  obtain ⟨κ, _, _, u, d, a', b', rfl⟩ := hq
  obtain ⟨x, rfl⟩ : ∃ x : ι → ClassSpace X R, v = fun i => t ⊠ x i := ⟨fun i => app (v i) t, funext fun i => by simpa using (a i).symm⟩
  exact ⟨⟨x, c, u, d, fun i j => by simpa [ht, apply_ite trace] using congr(trace $(b i j)), a', b', by simpa [ht] using e⟩⟩

theorem exists_copies {e : CorrespondenceSpace X X R} {φ : CorrespondenceSpace Y X R} (he : IsProj e) (h : Through E φ) :
    ∃ p q, Copies ((1 + (2⁻¹ : ℝ) • o) ⊠ (1 + (2⁻¹ : ℝ) • o)) p ∧ Copies (𝔥 o) q ∧ IsProj (e - p - q) ∧ (e - p - q) ⊚ e = e - p - q ∧ (e - p - q) ⊚ φ = 0 := by
  have ht := O.unit
  generalize 1 + (2⁻¹ : ℝ) • o = t at ht
  let P (s : CorrespondenceSpace E E R) (φ : CorrespondenceSpace Y X R) := ∀ e, IsProj e → Catches s e φ
  have add {s φ ψ} (a : P s φ) (b : P s ψ) : P s (φ + ψ) := fun e he =>
    have ⟨p, c, l, z⟩ := a e he; .of_sub he c l z (b _ (he.sub c.isProj l))
  have one {s} (hs : Simple s) (a : CorrespondenceSpace E X R) (b : CorrespondenceSpace Y E R) : P s ((a ⊚ s) ⊚ b) := fun e he =>
    have ⟨p, c, l, z⟩ := hs.catches (u := a ⊚ s) he eq_zero_of_dot (by simp [hs.idem])
    ⟨p, c, l, by rw [← comp_assoc, z]; simp⟩
  obtain ⟨α, β, a, b, rfl⟩ : ∃ α β, P (t ⊠ t) α ∧ P (𝔥 o) β ∧ φ = α + β := by
    induction h with
    | comp a b =>
      have box (x y) : P (t ⊠ t) (x ⊠ y) := by simpa [ht] using one (simple_line ht) (t ⊠ y) (x ⊠ t)
      exact ⟨_, _, add (box (app bᵀ 1) (app a o)) (box (app bᵀ o) (app a 1)), one O.simple a b, by simp [𝔥]⟩
    | add _ _ h h' =>
      obtain ⟨_, _, a, b, rfl⟩ := h
      obtain ⟨_, _, a', b', rfl⟩ := h'
      exact ⟨_, _, add a a', add b b', by abel⟩
  obtain ⟨p, c, l, z⟩ := a e he
  have he' := he.sub c.isProj l
  obtain ⟨q, c', l', z'⟩ := b _ he'
  refine ⟨p, q, c, c', he'.sub c'.isProj l', ?_, by rw [map_add, z', ← he'.sub_comp c'.isProj l', z]; simp⟩
  rw [← comp_Δ (_ ⊚ e), comp_assoc, ← he'.sub_comp c'.isProj l', he.sub_comp c.isProj l, he'.sub_comp c'.isProj l', comp_Δ]

theorem through_proj {e : CorrespondenceSpace X X R} {m : ℕ} {g : X.G} (he : IsProj e) (hd : X.PureDim (2 * m)) (hg : X.Ample g)
    (h : Through E (e ⊚ mult (logLine g))) : Through E e := by
  obtain ⟨p, q, hp, hq, r, l, z⟩ := O.exists_copies he h
  have copies {s : CorrespondenceSpace E E R} {p : CorrespondenceSpace X X R} : Copies s p → Through E p := fun ⟨_, _, _, _, _, _, _, e⟩ => e ▸ .sum fun _ => .smul (.comp ..) _
  rw [← comp_assoc, l] at z
  obtain ⟨n, x, -, s⟩ := r.primitive hd hg (transpose_injective (by rw [transpose_comp, r.symm, transpose_mult, z, map_zero]))
  have : Through E (e - p - q) := s ▸ .smul (.sum fun _ => .box O.unit ..) _
  simpa using (this.add (copies hq)).add (copies hp)

theorem through_square : Through E (Δ (E.prod E) : CorrespondenceSpace _ _ R) := by
  obtain ⟨x, S⟩ := O.square
  have a : Through E (𝔥 o ⊛ 𝔥 o) := by simpa [S.eq] using (Through.sum fun i => .box O.unit (x i) (x i)).smul (-1)
  have b (x y : ClassSpace E R) := (Through.tensor_box (𝔥 o) x y).1.add (Through.tensor_box (Δ E) x y).2
  convert (a.add (b 1 o)).add (b o 1) using 1
  simp only [← Δ_tensor_Δ, 𝔥, map_sub, sub_apply]; abel

theorem through_pure {d : ℕ} (hd : X.PureDim d) : Through E (Δ X : CorrespondenceSpace X X R) := by
  induction d using Nat.strong_induction_on generalizing X with | _ d ih
  obtain ⟨g, hg, h⟩ : ∃ g, X.Ample g ∧ Through E (mult (logLine g : ClassSpace X R)) := by
    obtain _ | d := d
    · exact (Projective.exists_polarises (X := X)).imp fun g h => ⟨h.ample, by simpa [logLine_dim_zero hd] using .zero⟩
    obtain ⟨g, Y, _, _, i, _, hg, hY, c, e⟩ := hyperplane R hd
    exact ⟨g, hg, by rw [e, mult_mul]; exact ((ih d d.lt_succ_self hY).mult_push i).right _⟩
  obtain ⟨m, rfl | rfl⟩ := d.even_or_odd'
  · exact O.through_proj .Δ hd hg (h.left _)
  obtain ⟨l, hl, z⟩ := O.primitive
  replace z : 𝔥 o ⊚ mult (logLine l) = 0 := by simpa [O.isProj.symm] using congr($zᵀ)
  refine O.through_square.cancel (ψ := 𝔥 o) (by simp [O.trace_eq]) <|
    O.through_proj (m := m + 1) (IsProj.Δ.tensor O.isProj) (hd.prod O.dim) (hg.prod hl) ?_
  simpa [logLine_prod, ← mult_tensor_mult, z] using O.through_square.tensor h (𝔥 o)

theorem through : Through E (Δ X : CorrespondenceSpace X X R) := by
  rw [Δ, ← components R X, map_sum]
  exact .sum fun c => (O.through_pure c.1.pureDim_cut).mult_push _

variable (X) in
theorem nonempty_decomp : Nonempty (Decomp X o) := by
  obtain ⟨p, q, hp, hq, -, -, z⟩ := O.exists_copies .Δ (O.through (X := X))
  exact O.decomp O.unit hp hq (by rwa [comp_Δ, sub_sub, sub_eq_zero] at z)

end IsOrigin
end GaussianCohomology
