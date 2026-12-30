import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
section
namespace TransferCuspidality.BasedRingTensorNorm
open TransferCuspidality TransferCuspidality.Based

variable {R : Type} [CommRing R] {B : Based R}

theorem inner_self_of_mem_basis {x : R} (hx : x ∈ B.C) : B.ip x x = 1 := by
  rw [B.orth x hx x hx, if_pos rfl]

theorem ip_one_eq_zero_of_mul_theta_eq_one_add {π A : R} (hπ : π ∈ B.C) (hA : π * B.θ π = 1 + A) : B.ip 1 A = 0 := by
  have e := B.adj 1 π π
  rw [one_mul, hA, map_add, inner_self_of_mem_basis hπ, inner_self_of_mem_basis B.one] at e
  linarith

theorem rk_three (L : B.Lem) {π A : R} (hr : B.rk π = 2) (hA : π * B.θ π = 1 + A) : B.rk A = 3 := by
  have e := congrArg B.rk hA
  rw [map_mul, L.rkθ, map_add, map_one, hr] at e
  linarith

theorem adjoint_mem_basis_of_not_selfTwist (L : B.Lem) {π A : R} (hπ : π ∈ B.C) (hApos : A ∈ B.Pos) (hr : B.rk π = 2)
    (hA : π * B.θ π = 1 + A) (hS : ¬ B.Stw π) : A ∈ B.C := by
  have hr3 := rk_three L hr hA
  have h1 := ip_one_eq_zero_of_mul_theta_eq_one_add hπ hA
  have hne : A ≠ 0 := by
    rintro rfl
    rw [map_zero] at hr3
    omega
  obtain ⟨c, hc, hcA⟩ := L.ex A hApos hne
  have nochar : ∀ η, B.Char η → ¬ 0 < B.ip η A := by
    intro η hη h
    apply hS
    refine ⟨η, hη, ?_, ?_⟩
    · rintro rfl
      rw [h1] at h
      exact lt_irrefl _ h
    · have e := B.adj η π π
      rw [hA, map_add] at e
      have h0 : 0 ≤ B.ip η 1 := L.nonneg η (L.ofC η hη.1) 1 (L.ofC 1 B.one)
      have hC : η * π ∈ B.C := (L.chr η hη).2.2.1 π hπ
      rw [B.orth _ hC _ hπ] at e
      by_contra hn
      rw [if_neg hn] at e
      linarith
  obtain ⟨hle, heq⟩ := L.rkLe c hc A hApos hcA
  have hpos := (B.dual c hc).2.2.2
  rw [hr3] at hle heq
  have hcases : B.rk c = 1 ∨ B.rk c = 2 ∨ B.rk c = 3 := by omega
  rcases hcases with h | h | h
  · exact absurd hcA (nochar c ⟨hc, h⟩)
  · have hd : A - c ∈ B.Pos := (L.occ c hc A hApos).1 hcA
    have hrd : B.rk (A - c) = 1 := by
      rw [map_sub, hr3, h]
      norm_num
    have hdC := (L.rk0 _ hd).2.2 hrd
    refine absurd ((L.occ _ hdC A hApos).2 ?_) (nochar _ ⟨hdC, hrd⟩)
    rw [sub_sub_cancel]
    exact L.ofC c hc
  · rw [heq h]
    exact hc

theorem norm_eq (L : B.Lem) {π p A A' : R} (hπ : π ∈ B.C) (hp : p ∈ B.C)
    (hA : π * B.θ π = 1 + A) (hA' : p * B.θ p = 1 + A') :
    B.ip (π * p) (π * p) = 1 + B.ip A A' := by
  have e1 : π * p * B.θ p = (1 + A') * π := by
    rw [mul_assoc, hA', mul_comm]
  have e2 : B.ip (π * p) (π * p) = B.ip (1 + A') (1 + A) := by
    rw [B.adj π p, e1, L.symm, B.adj, hA]
  rw [e2]
  simp only [map_add, AddMonoidHom.add_apply]
  rw [inner_self_of_mem_basis B.one, ip_one_eq_zero_of_mul_theta_eq_one_add hπ hA, L.symm A' 1, ip_one_eq_zero_of_mul_theta_eq_one_add hp hA', L.symm A' A]
  ring

theorem of_char (L : B.Lem) {π p x y ω : R} (hπ : π ∈ B.C) (hp : p ∈ B.C) (hω : B.Char ω)
    (hθ : B.θ π * ω = π) (hx : B.Char x) (hy : y ∈ B.C) (hxy : x ≠ y) (he : π * p = x + y) :
    ∃ c, B.Char c ∧ p = c * π := by
  have hone : B.ip (π * p) x = 1 := by
    rw [he, map_add, AddMonoidHom.add_apply, inner_self_of_mem_basis hx.1, B.orth y hy x hx.1, if_neg (Ne.symm hxy)]
    norm_num
  have e := B.adj p π x
  rw [mul_comm p π, hone] at e
  have hC : x * B.θ π ∈ B.C := (L.chr x hx).2.2.1 _ (B.dual π hπ).1
  have hpe : p = x * B.θ π := by
    rw [B.orth p hp _ hC] at e
    by_contra hn
    rw [if_neg hn] at e
    norm_num at e
  have hωω := (L.chr ω hω).1
  refine ⟨x * B.θ ω, (L.chr x hx).2.2.2.1 _ (L.chr ω hω).2.1, ?_⟩
  rw [hpe]
  calc x * B.θ π = x * (B.θ π * (ω * B.θ ω)) := by rw [hωω, mul_one]
    _ = x * ((B.θ π * ω) * B.θ ω) := by ring
    _ = x * B.θ ω * π := by rw [hθ]; ring

end TransferCuspidality.BasedRingTensorNorm

namespace TransferCuspidality
open TransferCuspidality.BasedRingTensorNorm

theorem tensorGL2GL2Criterion_holds : TensorGL2GL2Criterion := by
  intro R _ B L π hπ p hp A hA A' hA' ω hr hr' hω hθ hpi hpp hS H
  have hAC : A ∈ B.C := adjoint_mem_basis_of_not_selfTwist L hπ hA hr hpi hS
  have hN := norm_eq L hπ hp hpi hpp
  have hr3 := rk_three L hr hpi
  have hr3' := rk_three L hr' hpp
  have hPos : π * p ∈ B.Pos := L.posMul π (L.ofC π hπ) p (L.ofC p hp)
  have twist : (∃ c, B.Char c ∧ p = c * π) → A = A' := by
    rintro ⟨c, hc, rfl⟩
    have hcc := (L.chr c hc).1
    have e : c * π * B.θ (c * π) = 1 + A := by
      rw [map_mul]
      calc c * π * (B.θ c * B.θ π) = (c * B.θ c) * (π * B.θ π) := by ring
        _ = 1 + A := by rw [hcc, one_mul, hpi]
    rw [e] at hpp
    exact add_left_cancel hpp
  have normTwo : A = A' → B.ip (π * p) (π * p) = 2 := by
    intro h
    rw [hN, ← h, inner_self_of_mem_basis hAC]
    norm_num
  have notC : A = A' → π * p ∉ B.C := by
    intro h hC
    have := (L.norm1 _ hPos).1 hC
    rw [normTwo h] at this
    norm_num at this
  have main : π * p ∉ B.C → ∃ c, B.Char c ∧ p = c * π := by
    intro hC
    have hne : B.ip (π * p) (π * p) ≠ 1 := fun h => hC ((L.norm1 _ hPos).2 h)
    have hnn : 0 ≤ B.ip A A' := L.nonneg A (L.ofC A hAC) A' hA'
    have hlt : 0 < B.ip A A' := by
      rcases hnn.lt_or_eq with h | h
      · exact h
      · exact absurd (by rw [hN, ← h]; norm_num) hne
    have hAA : A' = A := (L.rkLe A hAC A' hA' hlt).2 (by rw [hr3, hr3'])
    obtain ⟨x, hx, y, hy, hxy, he⟩ := L.norm2 _ hPos (normTwo hAA.symm)
    have hrk : B.rk x + B.rk y = 4 := by
      have := congrArg B.rk he
      rw [map_mul, map_add, hr, hr'] at this
      linarith
    have hx0 := (B.dual x hx).2.2.2
    have hy0 := (B.dual y hy).2.2.2
    have hcases : B.rk x = 1 ∨ B.rk y = 1 ∨ (B.rk x = 2 ∧ B.rk y = 2) := by omega
    rcases hcases with h | h | ⟨h2, h2'⟩
    · exact of_char L hπ hp hω hθ ⟨hx, h⟩ hy hxy he
    · exact of_char L hπ hp hω hθ ⟨hy, h⟩ hx hxy.symm (by rw [he, add_comm])
    · exfalso
      obtain ⟨χ, ψ, r, hrP, hχ, hψ, hq⟩ := H x hx y hy h2 h2' he
      rw [hAA] at hq
      have hψP : ψ * (A + A) ∈ B.Pos :=
        L.posMul ψ (L.ofC ψ hψ.1) _ (add_mem (L.ofC A hAC) (L.ofC A hAC))
      have hoc : 0 < B.ip χ (ψ * (A + A)) :=
        (L.occ χ hχ.1 _ hψP).2 (by rw [hq, add_sub_cancel_left]; exact hrP)
      have hψA : ψ * A ∈ B.C := (L.chr ψ hψ).2.2.1 A hAC
      rw [mul_add, map_add, B.orth χ hχ.1 _ hψA] at hoc
      by_cases hc : χ = ψ * A
      · have := congrArg B.rk hc
        rw [map_mul, hχ.2, hψ.2, hr3] at this
        norm_num at this
      · rw [if_neg hc] at hoc
        norm_num at hoc
  refine ⟨⟨?_, ?_⟩, ?_, twist⟩
  · intro hC hc
    exact notC (twist hc) hC
  · intro hc
    by_contra hC
    exact hc (main hC)
  · intro h
    exact main (notC h)

end TransferCuspidality

end
section
namespace TransferCuspidality.BasedRingRankTwoProduct
open TransferCuspidality TransferCuspidality.Based TransferCuspidality.BasedRingTensorNorm

variable {R : Type} [CommRing R] {B : Based R}

theorem ip_add_right_eq_add (x y z : R) : B.ip x (y + z) = B.ip x y + B.ip x z := map_add (B.ip x) y z

theorem inner_eq_zero_of_rank_ne {x y : R} (hx : x ∈ B.C) (hy : y ∈ B.C) (h : B.rk x ≠ B.rk y) : B.ip x y = 0 := by
  rw [B.orth x hx y hy, if_neg (fun e => h (by rw [e]))]

theorem eq_of_ip_pos {x y : R} (hx : x ∈ B.C) (hy : y ∈ B.C) (h : 0 < B.ip x y) : x = y := by
  rw [B.orth x hx y hy] at h
  by_contra hn
  rw [if_neg hn] at h
  exact lt_irrefl _ h

theorem char_mul_mem_basis (L : B.Lem) {χ x : R} (hχ : B.Char χ) (hx : x ∈ B.C) : χ * x ∈ B.C :=
  (L.chr χ hχ).2.2.1 x hx

theorem charMul (L : B.Lem) {χ ψ : R} (hχ : B.Char χ) (hψ : B.Char ψ) : B.Char (χ * ψ) :=
  (L.chr χ hχ).2.2.2.1 ψ hψ

theorem charθ (L : B.Lem) {χ : R} (hχ : B.Char χ) : B.Char (B.θ χ) := (L.chr χ hχ).2.1

theorem inner_char_eq_zero_of_mul_adjoint (L : B.Lem) {π A T ω ψ : R} (hπ : π ∈ B.C) (hr : B.rk π = 2) (hAC : A ∈ B.C)
    (hr3 : B.rk A = 3) (hω : B.Char ω) (hT : T ∈ B.Pos) (hTe : ω * (π * A) = T + ω * π)
    (hψ : B.Char ψ) : B.ip ψ T = 0 := by
  have hv : ω * π ∈ B.C := char_mul_mem_basis L hω hπ
  have hu : ψ * B.θ (ω * π) ∈ B.C := char_mul_mem_basis L hψ (B.dual _ hv).1
  have hru : B.rk (ψ * B.θ (ω * π)) = 2 := by
    rw [map_mul, L.rkθ, map_mul, hψ.2, hω.2, hr]; norm_num
  have e1 := B.adj ψ (B.θ (ω * π)) A
  rw [L.θθ, inner_eq_zero_of_rank_ne hu hAC (by rw [hru, hr3]; norm_num)] at e1
  have e2 : A * (ω * π) = T + ω * π := by rw [← hTe]; ring
  rw [e2, ip_add_right_eq_add] at e1
  have h1 := L.nonneg ψ (L.ofC ψ hψ.1) T hT
  have h2 := L.nonneg ψ (L.ofC ψ hψ.1) (ω * π) (L.ofC _ hv)
  linarith

theorem rk_of_ip_mul_pos (L : B.Lem) {π p A x : R} (hπ : π ∈ B.C) (hp : p ∈ B.C) (hr : B.rk π = 2)
    (hr' : B.rk p = 3) (hpi : π * B.θ π = 1 + A) (hx : x ∈ B.C) (h : 0 < B.ip x (π * p)) :
    2 ≤ B.rk x ∧ (B.rk x = 2 → ∃ c, B.Char c ∧ p = c * A) := by
  have e := B.adj x (B.θ π) p
  rw [L.θθ] at e
  rw [mul_comm π p, ← e, L.symm] at h
  have hxP : x * B.θ π ∈ B.Pos := L.posMul _ (L.ofC x hx) _ (L.ofC _ (B.dual π hπ).1)
  have hrk : B.rk (x * B.θ π) = 2 * B.rk x := by rw [map_mul, L.rkθ, hr]; ring
  obtain ⟨hle, -⟩ := L.rkLe p hp _ hxP h
  rw [hr', hrk] at hle
  refine ⟨by omega, fun h2 => ?_⟩
  have hd := (L.occ p hp _ hxP).1 h
  have hrd : B.rk (x * B.θ π - p) = 1 := by rw [map_sub, hrk, h2, hr']; norm_num
  have hdC := (L.rk0 _ hd).2.2 hrd
  obtain ⟨χ, hχdef⟩ : ∃ χ, χ = x * B.θ π - p := ⟨_, rfl⟩
  rw [← hχdef] at hdC hrd
  have hc : B.Char χ := ⟨hdC, hrd⟩
  have hxe : x * B.θ π = p + χ := by rw [hχdef]; ring
  have e2 := B.adj χ π x
  rw [hxe, ip_add_right_eq_add, inner_self_of_mem_basis hdC] at e2
  have h0 := L.nonneg χ (L.ofC _ hdC) p (L.ofC p hp)
  have hxx : χ * π = x := eq_of_ip_pos (char_mul_mem_basis L hc hπ) hx (by rw [e2]; linarith)
  refine ⟨χ, hc, ?_⟩
  have h3 : χ * (π * B.θ π) = p + χ := by rw [← hxe, ← hxx]; ring
  rw [hpi] at h3
  linear_combination -h3

theorem split (L : B.Lem) {P : R} (hP : P ∈ B.Pos) (hr : B.rk P = 6) (hC : P ∉ B.C)
    (hm : ∀ x ∈ B.C, 0 < B.ip x P → 3 ≤ B.rk x) :
    ∃ x ∈ B.C, ∃ y ∈ B.C, B.rk x = 3 ∧ B.rk y = 3 ∧ P = x + y := by
  have hne : P ≠ 0 := by rintro rfl; rw [map_zero] at hr; omega
  obtain ⟨x, hx, hxP⟩ := L.ex P hP hne
  obtain ⟨hle, heq⟩ := L.rkLe x hx P hP hxP
  have h3 := hm x hx hxP
  have hne6 : B.rk x ≠ 6 := fun h => hC (by rw [heq (by rw [h, hr])]; exact hx)
  have hd := (L.occ x hx P hP).1 hxP
  have hrd : B.rk (P - x) = 6 - B.rk x := by rw [map_sub, hr]
  have hdne : P - x ≠ 0 := by intro h; rw [h, map_zero] at hrd; omega
  obtain ⟨y, hy, hyd⟩ := L.ex _ hd hdne
  have hyP : 0 < B.ip y P := by
    have e : P = x + (P - x) := by ring
    have h0 := L.nonneg y (L.ofC y hy) x (L.ofC x hx)
    rw [e, ip_add_right_eq_add]; linarith
  have h3' := hm y hy hyP
  obtain ⟨hle', heq'⟩ := L.rkLe y hy _ hd hyd
  rw [hr] at hle
  rw [hrd] at hle' heq'
  have hx3 : B.rk x = 3 := by omega
  refine ⟨x, hx, y, hy, hx3, by omega, ?_⟩
  have h4 := heq' (by omega)
  rw [← h4]; ring

theorem char_eq_one_of_not_selfTwist (L : B.Lem) {π ω δ η : R} (hω : B.Char ω) (hδ : B.Char δ) (hS : ¬ B.Stw π)
    (hη : B.Char η) (he : η * B.θ (ω * δ * π) = B.θ (ω * δ * π)) : η = 1 := by
  by_contra hne
  apply hS
  refine ⟨B.θ η, charθ L hη, fun h => hne (by rw [← L.θθ η, h, map_one]), ?_⟩
  have e := congrArg B.θ he
  rw [map_mul, L.θθ] at e
  have hw := (L.chr _ (charMul L hω hδ)).1
  calc B.θ η * π = B.θ η * π * (ω * δ * B.θ (ω * δ)) := by rw [hw, mul_one]
    _ = B.θ (ω * δ) * (B.θ η * (ω * δ * π)) := by ring
    _ = B.θ (ω * δ) * (ω * δ * π) := by rw [e]
    _ = π * (ω * δ * B.θ (ω * δ)) := by ring
    _ = π := by rw [hw, mul_one]

theorem final (L : B.Lem) {π p A A' T ω χ χ' δ r : R} (hπ : π ∈ B.C) (hp : p ∈ B.C)
    (hr : B.rk π = 2) (hr' : B.rk p = 3) (hAC : A ∈ B.C) (hr3 : B.rk A = 3) (hA' : A' ∈ B.Pos)
    (hpp : p * B.θ p = 1 + A') (hlt : 0 < B.ip A A') (hω : B.Char ω) (hS : ¬ B.Stw π)
    (hTc : ∀ ψ, B.Char ψ → B.ip ψ T = 0) (hχ : B.Char χ) (hχ' : B.Char χ') (hδ : B.Char δ)
    (hrP : r ∈ B.Pos) (he : δ * T + ω * δ * (π * A') = χ + χ' + r) : False := by
  obtain ⟨v, hv⟩ : ∃ v, v = ω * δ * π := ⟨_, rfl⟩
  have hvC : v ∈ B.C := by rw [hv]; exact char_mul_mem_basis L (charMul L hω hδ) hπ
  have hrv : B.rk v = 2 := by rw [hv, map_mul, map_mul, hω.2, hδ.2, hr]; norm_num
  have huC : B.θ v ∈ B.C := (B.dual v hvC).1
  have hru : B.rk (B.θ v) = 2 := by rw [L.rkθ, hrv]
  have e0 : ω * δ * (π * A') = A' * v := by rw [hv]; ring
  rw [e0] at he
  have hW : ∀ ψ, B.Char ψ → B.ip ψ (χ + χ') ≤ B.ip (ψ * B.θ v) A' := by
    intro ψ hψ
    have e1 := congrArg (B.ip ψ) he
    simp only [ip_add_right_eq_add] at e1
    have e2 := B.adj ψ (B.θ δ) T
    rw [L.θθ, hTc _ (charMul L hψ (charθ L hδ)), mul_comm T δ] at e2
    have e3 := B.adj ψ (B.θ v) A'
    rw [L.θθ] at e3
    have h0 := L.nonneg ψ (L.ofC ψ hψ.1) r hrP
    rw [ip_add_right_eq_add]
    linarith
  have hzC : χ * B.θ v ∈ B.C := char_mul_mem_basis L hχ huC
  have hz'C : χ' * B.θ v ∈ B.C := char_mul_mem_basis L hχ' huC
  have hrz : B.rk (χ * B.θ v) = 2 := by rw [map_mul, hχ.2, hru]; norm_num
  have hrz' : B.rk (χ' * B.θ v) = 2 := by rw [map_mul, hχ'.2, hru]; norm_num
  have hzz : χ * B.θ v = χ' * B.θ v → χ = χ' := by
    intro h
    have hη := charMul L hχ (charθ L hχ')
    have h1 : χ * B.θ χ' * B.θ v = B.θ v := by
      calc χ * B.θ χ' * B.θ v = B.θ χ' * (χ' * B.θ v) := by rw [← h]; ring
        _ = B.θ v := by rw [← mul_assoc, mul_comm (B.θ χ') χ', (L.chr χ' hχ').1, one_mul]
    have h2 := char_eq_one_of_not_selfTwist L hω hδ hS hη (by rw [← hv]; exact h1)
    calc χ = χ * (χ' * B.θ χ') := by rw [(L.chr χ' hχ').1, mul_one]
      _ = (χ * B.θ χ') * χ' := by ring
      _ = χ' := by rw [h2, one_mul]
  have w1 := hW χ hχ
  rw [ip_add_right_eq_add, inner_self_of_mem_basis hχ.1, B.orth χ hχ.1 χ' hχ'.1] at w1
  have w2 := hW χ' hχ'
  rw [ip_add_right_eq_add, inner_self_of_mem_basis hχ'.1] at w2
  have w2' := L.nonneg χ' (L.ofC _ hχ'.1) χ (L.ofC _ hχ.1)
  have hAP := L.ofC A hAC
  have hsum : A + χ * B.θ v + χ' * B.θ v ∈ B.Pos :=
    add_mem (add_mem hAP (L.ofC _ hzC)) (L.ofC _ hz'C)
  have hν : A' - (A + χ * B.θ v + χ' * B.θ v) ∈ B.Pos := by
    apply L.sub _ hsum _ hA'
    intro c hc
    rw [ip_add_right_eq_add, ip_add_right_eq_add, B.orth c hc A hAC, B.orth c hc _ hzC, B.orth c hc _ hz'C]
    have hnn := L.nonneg c (L.ofC c hc) A' hA'
    by_cases h1 : c = A
    · subst h1
      rw [if_pos rfl, if_neg (fun e => by have h5 := congrArg B.rk e; rw [hr3, hrz] at h5; norm_num at h5),
        if_neg (fun e => by have h5 := congrArg B.rk e; rw [hr3, hrz'] at h5; norm_num at h5)]
      linarith
    · rw [if_neg h1, zero_add]
      by_cases h2 : c = χ * B.θ v
      · subst h2
        rw [if_pos rfl]
        by_cases h3 : χ * B.θ v = χ' * B.θ v
        · rw [if_pos h3]
          have h4 := hzz h3
          subst h4
          rw [if_pos rfl] at w1
          linarith
        · rw [if_neg h3]
          split_ifs at w1 <;> linarith
      · rw [if_neg h2]
        by_cases h3 : c = χ' * B.θ v
        · subst h3
          rw [if_pos rfl]
          linarith
        · rw [if_neg h3]
          linarith
  obtain ⟨ν, hνe⟩ : ∃ ν, ν = A' - (A + χ * B.θ v + χ' * B.θ v) := ⟨_, rfl⟩
  rw [← hνe] at hν
  have hrA' : B.rk A' = 8 := by
    have e := congrArg B.rk hpp
    rw [map_mul, L.rkθ, hr', map_add, map_one] at e
    linarith
  have hrν : B.rk ν = 1 := by
    rw [hνe, map_sub, map_add, map_add, hrA', hr3, hrz, hrz']; norm_num
  have hνC := (L.rk0 ν hν).2.2 hrν
  have hνc : B.Char ν := ⟨hνC, hrν⟩
  have hA'e : A' = A + χ * B.θ v + χ' * B.θ v + ν := by rw [hνe]; ring
  have hνA : 1 ≤ B.ip ν A' := by
    rw [hA'e, ip_add_right_eq_add, inner_self_of_mem_basis hνC]
    linarith [L.nonneg ν (L.ofC ν hνC) _ hsum]
  have hν1 : ν ≠ 1 := by
    intro h
    rw [h, ip_one_eq_zero_of_mul_theta_eq_one_add hp hpp] at hνA
    norm_num at hνA
  have hθA : B.θ A' = A' := by
    have e := congrArg B.θ hpp
    rw [map_mul, L.θθ, map_add, map_one, mul_comm, hpp] at e
    exact (add_left_cancel e).symm
  have hθc := charθ L hνc
  have hθν : B.θ ν = ν := by
    have e : B.ip (B.θ ν) A' = B.ip ν A' := by rw [← L.ipθ ν A', hθA]
    have e3 : B.ip (B.θ ν) A' = B.ip (B.θ ν) ν := by
      rw [hA'e]
      simp only [ip_add_right_eq_add]
      rw [inner_eq_zero_of_rank_ne hθc.1 hAC (by rw [hθc.2, hr3]; norm_num), inner_eq_zero_of_rank_ne hθc.1 hzC (by rw [hθc.2, hrz]; norm_num),
        inner_eq_zero_of_rank_ne hθc.1 hz'C (by rw [hθc.2, hrz']; norm_num)]
      ring
    exact eq_of_ip_pos hθc.1 hνC (by linarith)
  have hνν : ν * ν = 1 := by
    have h := (L.chr ν hνc).1
    rwa [hθν] at h
  have hνp : ν * p = p := by
    apply eq_of_ip_pos (char_mul_mem_basis L hνc hp) hp
    rw [B.adj, hpp, ip_add_right_eq_add]
    linarith [L.nonneg ν (L.ofC ν hνC) 1 (L.ofC 1 B.one)]
  have h3 := B.tw ν hνC p hp hrν hνp
  rw [hr'] at h3
  have h3' : ν ^ 3 = 1 := by simpa using h3
  apply hν1
  calc ν = ν * (ν * ν) := by rw [hνν, mul_one]
    _ = ν ^ 3 := by ring
    _ = 1 := h3'

end TransferCuspidality.BasedRingRankTwoProduct

namespace TransferCuspidality
open TransferCuspidality.Based TransferCuspidality.BasedRingTensorNorm TransferCuspidality.BasedRingRankTwoProduct

theorem tensorGL2GL3Criterion_holds : TensorGL2GL3Criterion := by
  intro R _ B L π hπ p hp A hA A' hA' T hT ω hr hr' hω hθ hpi hpp hTe hS H
  have hAC : A ∈ B.C := adjoint_mem_basis_of_not_selfTwist L hπ hA hr hpi hS
  have hN := norm_eq L hπ hp hpi hpp
  have hr3 := rk_three L hr hpi
  have hPos : π * p ∈ B.Pos := L.posMul π (L.ofC π hπ) p (L.ofC p hp)
  constructor
  · rintro hC ⟨c, hc, rfl⟩
    have hωω := (L.chr ω hω).1
    have e : π * (c * A) = c * B.θ ω * T + c * π := by
      linear_combination (c * B.θ ω) * hTe + (c * π - c * π * A) * hωω
    have hcπ : c * π ∈ B.C := char_mul_mem_basis L hc hπ
    have hpos : 0 < B.ip (c * π) (π * (c * A)) := by
      rw [e, ip_add_right_eq_add, inner_self_of_mem_basis hcπ]
      have := L.nonneg (c * π) (L.ofC _ hcπ) (c * B.θ ω * T)
        (L.posMul _ (L.ofC _ (charMul L hc (charθ L hω)).1) _ hT)
      linarith
    have h6 := congrArg B.rk (eq_of_ip_pos hcπ hC hpos)
    simp only [map_mul] at h6
    rw [hc.2, hr, hr3] at h6
    norm_num at h6
  · intro hno
    by_contra hC
    have hne : B.ip (π * p) (π * p) ≠ 1 := fun h => hC ((L.norm1 _ hPos).2 h)
    have hlt : 0 < B.ip A A' := by
      rcases (L.nonneg A (L.ofC A hAC) A' hA').lt_or_eq with h | h
      · exact h
      · exact (hne (by rw [hN, ← h]; norm_num)).elim
    have hm : ∀ x ∈ B.C, 0 < B.ip x (π * p) → 3 ≤ B.rk x := by
      intro x hx h
      obtain ⟨h2, h2'⟩ := rk_of_ip_mul_pos L hπ hp hr hr' hpi hx h
      rcases h2.lt_or_eq with h3 | h3
      · omega
      · exact absurd (h2' h3.symm) hno
    have hr6 : B.rk (π * p) = 6 := by rw [map_mul, hr, hr']; norm_num
    obtain ⟨x, hx, y, hy, hx3, hy3, hxy⟩ := split L hPos hr6 hC hm
    obtain ⟨χ, χ', δ, r, hrP, hχ, hχ', hδ, he⟩ := H x hx y hy hx3 hy3 hxy
    exact final L hπ hp hr hr' hAC hr3 hA' hpp hlt hω hS
      (fun ψ hψ => inner_char_eq_zero_of_mul_adjoint L hπ hr hAC hr3 hω hT hTe hψ) hχ hχ' hδ hrP he

end TransferCuspidality

end
