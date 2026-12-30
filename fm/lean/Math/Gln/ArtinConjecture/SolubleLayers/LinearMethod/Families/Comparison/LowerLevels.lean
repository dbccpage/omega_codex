import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TameFreeQuotients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Overconvergence.Values

namespace ArtinSoluble.L.Fam.FamilyComparison
open Edge
open Filter Topology IsLocalRing
open Iwasawa Chars

variable {p : ℕ} [Fact p.Prime] {G H A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {E : Edge p G} {E' : Edge p H}

section
variable {C K : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [NormedField K] [NormedAlgebra C K] [CompleteSpace K] [IsUltrametricDist K] [IsAlgClosed K] {x : E.𝔸 A}

open Laurent in
theorem exists_tame' {ι : A →+* C} (hι : IsPoint ι) (z : Roots p C) (hx : x.IsOver) (hp : x.Primitive) (δ : Chars G C) :
    ∃ ν : Chars G C, IsOfFinOrder ν ∧ (∀ d ∈ E.D, ν d = 1) ∧ ¬ ∀ᶠ χ in E.along δ, E.val ι x (ν * χ) = 0 := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  suffices k : ∀ᶠ χ in E.along δ, ∀ ν : Chars G C, IsOfFinOrder ν → (∀ d ∈ E.D, ν d = 1) → E.val ι x (χ * ν) = 0 by
    obtain ⟨_, k, ν, a, b, c⟩ := ((E.tendsto_along z δ).eventually (k.and ((E.exists_val_ne_zero hι hx hp).filter_mono (E.along_le δ)))).exists
    exact c (k ν a b)
  have := rim_neBot_of_pos p C one_pos
  obtain ⟨χ, k, e⟩ := (((E.eventually_mul_ball (E.overFun_val (C := C) hι hx).1.ann
    one_pos).filter_mono (E.along_le δ)).and (mem_inf_of_right (mem_principal_self _))).exists
  have e : E.along δ = E.top.along (E.centre χ) := by
    rw [top_along, along_centre, along, along]; congr 3; ext ψ; exact forall₂_congr fun g h => by rw [e g h]
  have t1 : max ‖E.t χ‖ (p : ℝ)⁻¹ < 1 := max_lt (E.norm_t_lt χ) (Pow.inv_p_lt p)
  obtain ⟨w, w0, w1⟩ := (eventually_rim_lt_norm C t1).exists
  rw [max_lt_iff] at w0
  rw [e, eventually_along E.top_D]
  filter_upwards [eventually_rim_lt_norm C w1] with u hu ν a b
  have k := k ν (mem_ball_of_eq_one le_rfl b)
  have ht : E.t (χ * ν) = E.t χ := by simp [t, b _ E.γ_mem]
  simp only [ht, show E.centre (χ * ν) = ν * E.centre χ by rw [centre, centre, ht, mul_comm, mul_div_assoc], mul_assoc] at k
  obtain ⟨c, hc⟩ := Ann.exists_series (x := w) (k.mono w0.1.le) (norm_pos_iff.1 ((Pow.inv_p_pos p).trans w0.2)) w1
  have h := h ν a b
  rw [e, eventually_along E.top_D] at h
  have c0 m := norm_le_zero_iff.1 (cauchy_norm_coeff_le_of_eventually_rim (((eventually_rim_lt_norm C w1).mono fun y h => hc y h.1.le h.2).and
    (h.mono fun _ e => norm_le_zero_iff.2 e)) m)
  simpa only [c0, zero_mul, tsum_zero, mul_comm ν] using (hc u hu.1.le hu.2).tsum_eq.symm

theorem exists_tame {ι : A →+* K} (hι : IsPoint ι) (z : Roots p C) (hx : x.IsOver) (hp : x.Primitive) (δ : Chars G C) :
    ∃ ν : Chars G C, IsOfFinOrder ν ∧ (∀ d ∈ E.D, ν d = 1) ∧ ∀ᶠ n in atTop, E.val ι x (E.θ z n * δ * ν) ≠ 0 := by
  let _ : NormedAlgebra ℚ_[p] K := .restrictScalars ℚ_[p] C K
  have iso := norm_algebraMap' (𝕜 := C) K
  obtain ⟨ν, a, b, c⟩ := exists_tame' hι (z.map (algebraMap C K)) hx hp (Chars.map _ iso δ)
  have m : (fun χ => E.val ι x (ν * χ)) ∈ E.valAlg K ι := Algebra.subset_adjoin ⟨x, ν, hx, rfl⟩
  have k := (E.tendsto_along (z.map (algebraMap C K)) _).eventually (eventually_inf_principal.2
    ((E.zero_or_ne_zero hι m (Chars.map _ iso δ)).resolve_left fun h => c (eventually_inf_principal.2 h)))
  obtain ⟨ν, a', rfl⟩ := exists_map_eq_of_finOrder _ iso a
  refine ⟨ν, a', fun d h => Units.ext ((algebraMap C K).injective ((congrArg Units.val (b d h)).trans (map_one _).symm)), ?_⟩
  simpa only [← E.map_θ _ iso, ← map_mul, E.val_chars_map (A := K) _ iso fun _ => rfl, mul_comm ν] using k

end

theorem near_fac {P : Chars G ℂ_[p] → Prop} (z : Roots p ℂ_[p]) (δ ν) (h : ∀ᶠ χ in E.near ℂ_[p], P χ) :
    ∀ᶠ j : ℕ in atTop, P (E.θ z j.factorial * δ * ν) := by
  simpa only [mul_assoc] using factorial_tendsto_atTop.eventually ((E.tendsto_θ_mul z (δ * ν)).eventually h)

variable (E) in
structure Ratio (x : A →+* Ultra ℂ_[p]) (z : Roots p ℂ_[p]) (δ : Chars G ℂ_[p]) (P Q : E.𝔸 A) (r : ℕ → Chars G ℂ_[p] → Ultra ℂ_[p]) : Prop where
  fst : OverAt E x P
  snd : OverAt E x Q
  eq : ∀ ξ ν : Chars G ℂ_[p], IsOfFinOrder ξ → IsOfFinOrder ν → (∀ d ∈ E.D, ν d = 1) → ∀ᶠ j : ℕ in atTop,
    valAt E x Q (E.θ z j.factorial * (δ * ξ) * ν) = r j (E.θ z j.factorial * (δ * ξ)) * valAt E x P (E.θ z j.factorial * (δ * ξ) * ν)

variable {x : A →+* Ultra ℂ_[p]} {z : Roots p ℂ_[p]} {u F : E.𝔸 A} {r : ℕ → Chars G ℂ_[p] → Ultra ℂ_[p]}

theorem Ratio.valAt_eq {δ} (h : Ratio E x z δ F (u * F) r) (hp : F.Primitive) : OverAt E x u ∧
    ∀ ξ, IsOfFinOrder ξ → ∀ᶠ j : ℕ in atTop, valAt E x u (E.θ z j.factorial * (δ * ξ)) = r j (E.θ z j.factorial * (δ * ξ)) := by
  obtain ⟨y, rfl, o⟩ := h.fst
  have hι := y.C.isPoint_ultralimitRing
  have pr : (E.spec y.f F).Primitive := (E.primitive_spec y.f).2 hp
  have v := (y.valAt_eq (C := ℂ_[p]) h.fst).and (y.valAt_eq h.snd)
  obtain ⟨b, hb, e⟩ := E.exists_quotient_of_cross hι z Subtype.val_injective o (y.overAt_iff.1 h.snd) pr δ fun ν f d ξ g =>
    factorial_tendsto_atTop.frequently (Eventually.frequently (by
      filter_upwards [h.eq ξ ν g f d, h.eq ξ 1 g .one fun _ _ => rfl, near_fac z (δ * ξ) ν v, near_fac z (δ * ξ) 1 v] with j a b c d
      rw [mul_one] at b d
      rw [← c.1, ← c.2, ← d.1, ← d.2, a, b]; ring))
  replace e : E.spec y.f u = E.ofD _ b := by
    simpa only [Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] using E.mem_of_primitive_mul ⊥ pr (y := E.spec y.f u - E.ofD _ b)
      (by rw [mul_comm, sub_mul, ← map_mul, e, sub_self]; exact zero_mem _)
  have ou : OverAt E y.x u := ⟨y, rfl, e ▸ Edge.isOver_map _ E.isHom_incl hb⟩
  refine ⟨ou, fun ξ g => ?_⟩
  obtain ⟨ν, f, d, ne⟩ := exists_tame hι z o pr (δ * ξ)
  have w := (y.valAt_eq (C := ℂ_[p]) ou).and (E.units.val_map hι E.isHom_incl (.id _) hb)
  filter_upwards [h.eq ξ ν g f d, factorial_tendsto_atTop.eventually ne, near_fac z (δ * ξ) ν (v.and (w.and (ou.valAt_mul h.fst))),
    near_fac z (δ * ξ) 1 w] with j a ne ⟨v, w, m⟩ w₁
  rw [mul_one] at w₁
  rw [mul_right_cancel₀ (v.1.trans_ne ne) (a.symm.trans m), w.1, w₁.1, e, w.2, w₁.2]
  exact congrArg _ (ext_val fun g => by simp [d g g.2])

theorem Ratio.lower {φ : G →ₜ* H} (k : E.IsHom E' φ) (hℓ : ∀ g, E'.ℓ (φ g) = E.ℓ g) {δ : Chars H ℂ_[p]} {P Q : E'.𝔸 A}
    (h : Ratio E x z (δ.comp φ) F (u * F) r) (hp : F.Primitive) (l : Ratio E' x z δ P Q fun j χ => r j (χ.comp φ)) :
    EqAt E' x Q (Edge.map k (.id A) u * P) := by
  obtain ⟨y, rfl, -⟩ := h.fst
  obtain ⟨o, v⟩ := h.valAt_eq hp
  have o' := y.overAt_map (.id A) k o
  refine l.snd.eqAt (o'.mul l.fst) z δ fun ξ f => factorial_tendsto_atTop.frequently (Eventually.frequently ?_)
  filter_upwards [l.eq ξ 1 f .one fun _ _ => rfl, v _ ((pull φ).isOfFinOrder f),
    near_fac z (δ * ξ) 1 ((o'.valAt_mul l.fst).and (y.valAt_map (.id A) k o))] with j a b c
  rw [mul_one] at a c
  rw [← E.θ_comp hℓ] at b
  rw [a, c.1, c.2]; exact congrArg (· * _) b.symm

end ArtinSoluble.L.Fam.FamilyComparison
