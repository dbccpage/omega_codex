import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Count.Weierstrass
open Polynomial IsLocalRing

variable {K : Type} [Field K] {O : ValuationSubring K}

theorem isUnit_one_add_mul {m : O} (hm : m ∈ maximalIdeal O) (a : O) : IsUnit (1 + m * a) := by
  simpa using isUnit_one_sub_self_of_mem_nonunits _ ((maximalIdeal O).mul_mem_right (-a) hm)

theorem exists_common_dvd {m n : O} (hm : m ∈ maximalIdeal O) (hn : n ∈ maximalIdeal O) :
    ∃ d ∈ maximalIdeal O, d ∣ m ∧ d ∣ n :=
  (ValuationRing.dvd_total m n).elim (⟨m, hm, dvd_rfl, ·⟩) (⟨n, hn, ·, dvd_rfl⟩)

theorem exists_eq_of_forall_eval_ne_zero [IsAlgClosed K] {G : O[X]} (hG : ∀ a, G.eval a ≠ 0) :
    ∃ m ∈ maximalIdeal O, ∃ H, G = C (G.eval 0) * (1 + C m * H) := by
  have key (P : K[X]) (hs : P.Splits) (hP : ∀ a ∈ O, P.eval a ≠ 0) :
      ∃ m ∈ maximalIdeal O, ∃ H, P = C (P.eval 0) * (1 + C m * H).map O.subtype := by
    induction hs using Submonoid.closure_induction with
    | mem P h =>
      obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h
      · exact ⟨0, zero_mem _, 0, by simp⟩
      have ha : a ∉ O := fun h => hP (-a) (neg_mem h) (by simp)
      have h0 : a ≠ 0 := fun h => ha (h ▸ zero_mem O)
      obtain ⟨_, hm⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.1
        (O.inv_mem_nonunits_iff.2 (.inr ha))
      exact ⟨_, hm, X, by simp [mul_add, ← mul_assoc, ← C_mul, h0, add_comm]⟩
    | one => exact ⟨0, zero_mem _, 0, by simp⟩
    | mul P Q _ _ ihP ihQ =>
      simp only [eval_mul, mul_ne_zero_iff] at hP
      obtain ⟨m, hm, H, eP⟩ := ihP fun a ha => (hP a ha).1
      obtain ⟨n, hn, H', eQ⟩ := ihQ fun a ha => (hP a ha).2
      obtain ⟨d, hd, ⟨m, rfl⟩, ⟨n, rfl⟩⟩ := exists_common_dvd hm hn
      refine ⟨d, hd, C m * H + C n * H' * (1 + C d * C m * H), congr($eP * $eQ).trans ?_⟩
      simp only [eval_mul, C_mul, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one]
      ring
  obtain ⟨m, hm, H, e⟩ := key (G.map O.subtype) (IsAlgClosed.splits _) fun a ha h =>
    hG ⟨a, ha⟩ (Subtype.ext ((eval_map_apply O.subtype ⟨a, ha⟩).symm.trans h))
  exact ⟨m, hm, H, map_injective O.subtype Subtype.val_injective (by simpa using e)⟩

theorem exists_eq_mul_eval [IsAlgClosed K] {c : O} (hc : c ∈ maximalIdeal O) (R : O[X]) :
    ∃ b, b = c * R.eval b := by
  by_contra! h
  obtain ⟨m, -, H, e⟩ := exists_eq_of_forall_eval_ne_zero (G := X - C c * R)
    (by simpa [sub_eq_zero] using h)
  simpa [(residue_eq_zero_iff c).2 hc] using congr(residue O (eval 1 $e))

variable {B : Type} [CommRing B] [Algebra O B] {t : B}

variable (O t) in
structure IsDiscRing : Prop where
  sub_ne_zero : ∀ a, t - algebraMap O B a ≠ 0
  centre : ∀ α, t ∣ algebraMap O B α → α = 0
  value : ∀ a b, ∃ β, t - algebraMap O B a ∣ b - algebraMap O B β
  dense : ∀ α ≠ 0, ∀ b, ∃ m ∈ maximalIdeal O, ∃ G : O[X], algebraMap O B (α * m) ∣ b - aeval t G

namespace IsDiscRing
variable [IsDomain B] (h : IsDiscRing O t)
include h

theorem dvd_coeff {β : O} {G : O[X]} (hG : algebraMap O B β ∣ aeval t G) (i : ℕ) :
    β ∣ G.coeff i := by
  have step {G : O[X]} : algebraMap O B β ∣ aeval t G →
      β ∣ G.coeff 0 ∧ algebraMap O B β ∣ aeval t G.divX := by
    rintro ⟨b, e⟩
    obtain ⟨γ, b', hb⟩ := h.value 0 b
    rw [← divX_mul_X_add G, map_add, map_mul, aeval_X, aeval_C] at e
    rw [map_zero] at hb
    have h0 : G.coeff 0 = β * γ := sub_eq_zero.1 <| h.centre _
      ⟨algebraMap O B β * b' - aeval t G.divX, by
        rw [map_sub, map_mul]; linear_combination e + algebraMap O B β * hb⟩
    rw [h0, map_mul] at e
    have ht : t ≠ 0 := by simpa using h.sub_ne_zero 0
    exact ⟨⟨γ, h0⟩, b', mul_left_cancel₀ ht (by linear_combination e + algebraMap O B β * hb)⟩
  induction i generalizing G with
  | zero => exact (step hG).1
  | succ i ih => exact coeff_divX (p := G) ▸ ih (step hG).2

theorem eq_zero_of_dvd {a α : O} (hα : t - algebraMap O B a ∣ algebraMap O B α) : α = 0 := by
  by_contra h0
  obtain ⟨b, e⟩ := hα
  obtain ⟨m, hm, G, hG⟩ := h.dense α h0 b
  have : C (α * m) ∣ C α - (X - C a) * G := (C_dvd_iff_dvd_coeff _ _).2 <| h.dvd_coeff <|
    hG.trans (Dvd.intro_left (t - algebraMap O B a) (by simp [e, mul_sub]))
  have : α * m ∣ α * 1 := by simpa using eval_dvd (x := a) this
  exact hm (isUnit_of_dvd_one ((mul_dvd_mul_iff_left h0).1 this))

theorem exists_algHom (a : O) :
    ∃ φ : B →ₐ[O] O, φ t = a ∧ ∀ b, φ b = 0 ↔ t - algebraMap O B a ∣ b := by
  let I := Ideal.span {t - algebraMap O B a}
  have hI : Function.Bijective (Algebra.ofId O (B ⧸ I)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun α hα =>
      h.eq_zero_of_dvd ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 hα), ?_⟩
    rintro ⟨b⟩
    exact (h.value a b).imp fun β hβ => (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 hβ)).symm
  obtain ⟨φ, hφ⟩ : ∃ φ : B →ₐ[O] O, ∀ b, φ b = 0 ↔ t - algebraMap O B a ∣ b :=
    ⟨(AlgEquiv.ofBijective _ hI).symm.toAlgHom.comp (Ideal.Quotient.mkₐ O I), fun b =>
      (map_eq_zero_iff _ (AlgEquiv.ofBijective _ hI).symm.injective).trans
        (Ideal.Quotient.eq_zero_iff_dvd _ b)⟩
  exact ⟨φ, by simpa [sub_eq_zero] using (hφ _).2 dvd_rfl, hφ⟩

theorem prime (a : O) : Prime (t - algebraMap O B a) := by
  obtain ⟨φ, -, hφ⟩ := h.exists_algHom a
  exact ⟨h.sub_ne_zero a, by simp [isUnit_iff_dvd_one, ← hφ], by simp [← hφ]⟩

variable [IsAlgClosed K]

theorem exists_eq_of_forall_dvd {g : B} {α : O} (h0 : α ≠ 0) (hg : ∀ φ : B →ₐ[O] O, φ g ∣ α) :
    ∃ β : O, ∃ m ∈ maximalIdeal O, ∃ b, g = algebraMap O B β * (1 + algebraMap O B m * b) := by
  obtain ⟨m, hm, G, b, e⟩ := h.dense α h0 g
  have hG (a : O) : G.eval a ∣ α := by
    obtain ⟨φ, rfl, -⟩ := h.exists_algHom a
    obtain ⟨γ, hγ⟩ := hg φ
    have e' : φ g - G.eval (φ t) = α * m * φ b := by
      simpa [← aeval_algHom_apply] using congr(φ $e)
    rw [show G.eval (φ t) = φ g * (1 + m * -(γ * φ b)) by linear_combination -e' - m * φ b * hγ]
    exact (isUnit_one_add_mul hm _).mul_right_dvd.2 (hg φ)
  obtain ⟨n, hn, H, eG⟩ :=
    exists_eq_of_forall_eval_ne_zero fun a => ne_zero_of_dvd_ne_zero h0 (hG a)
  obtain ⟨γ, rfl⟩ := hG 0
  obtain ⟨d, hd, ⟨m, rfl⟩, ⟨n, rfl⟩⟩ := exists_common_dvd hm hn
  refine ⟨G.eval 0, d, hd, algebraMap O B n * aeval t H + algebraMap O B (γ * m) * b, ?_⟩
  replace eG := congr(aeval t $eG)
  simp only [map_mul, map_add, map_one, aeval_C] at e eG ⊢
  linear_combination e + eG

theorem preparation {g : B} {G : O[X]} (h0 : G ≠ 0) (hg : g ∣ aeval t G) :
    ∃ (s : Multiset O) (β : O), ∃ m ∈ maximalIdeal O, ∃ b, g =
      (s.map fun a => t - algebraMap O B a).prod *
        (algebraMap O B β * (1 + algebraMap O B m * b)) := by
  induction hn : G.natDegree using Nat.strong_induction_on generalizing g G with | _ n ih =>
  by_cases! hG : ∀ a, G.eval a ≠ 0
  · obtain ⟨m, hm, H, e⟩ := exists_eq_of_forall_eval_ne_zero hG
    rw [e] at hg
    use 0
    simpa using h.exists_eq_of_forall_dvd (g := g) (hG 0) fun φ =>
      (isUnit_one_add_mul hm (φ (aeval t H))).dvd_mul_right.1 (by simpa using _root_.map_dvd φ hg)
  obtain ⟨a, ha⟩ := hG
  obtain ⟨G, rfl⟩ := dvd_iff_isRoot.2 ha
  replace h0 := right_ne_zero_of_mul h0
  have hlt : G.natDegree < n := by simp [← hn, natDegree_mul (X_sub_C_ne_zero a) h0]
  rw [map_mul, map_sub, aeval_X, aeval_C] at hg
  obtain ⟨g, rfl⟩ | hg := (h.prime a).left_dvd_or_dvd_right_of_dvd_mul hg
  · obtain ⟨s, β, m, hm, b, rfl⟩ := ih _ hlt h0 ((mul_dvd_mul_iff_left (h.sub_ne_zero a)).1 hg) rfl
    exact ⟨a ::ₘ s, β, m, hm, b, by simp [mul_assoc]⟩
  · exact ih _ hlt h0 hg rfl

end IsDiscRing
end MainClauses.AnabelianReciprocity.PadicSection.Count.Weierstrass
