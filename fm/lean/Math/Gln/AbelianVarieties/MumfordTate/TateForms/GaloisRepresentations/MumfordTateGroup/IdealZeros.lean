import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorForms.SubspaceAsLine
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.CircleEigenforms

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

section
variable {S S' : Type} [CommRing S] [CommRing S'] {δ : ℕ}

def formFamilyValue (R : Mat S n) (w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) : S := ∑ c, ev (w c) (plus R 1) c

theorem map_plus_one (f : S →+* S') (R : Mat S n) : (plus R 1).map f = plus (R.map f) 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [plus]

theorem map_formFamilyValue (f : S →+* S') (R : Mat S n) (w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) :
    f (formFamilyValue R w) = formFamilyValue (R.map f) fun c i => f (w c i) := by
  simp only [formFamilyValue, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← map_plus_one]
  exact congrFun (ev_map f (w c) (plus R 1)) c

theorem eval2Hom_tensor_family (f : S →+* S') (R : Mat S' n) (w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) :
    MvPolynomial.eval₂Hom f (fun s => R s.1 s.2) (pw w) = formFamilyValue R fun c i => f (w c i) := by
  have := map_formFamilyValue (MvPolynomial.eval₂Hom f fun s : Fin n × Fin n => R s.1 s.2)
    (of fun a b => MvPolynomial.X (a, b)) fun c i => MvPolynomial.C (w c i)
  refine Eq.trans this ?_
  congr 1
  · ext a b; simp
  · ext c i; simp

theorem eval_pw_eq_formFamilyValue (R : Mat S n) (w : (Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) :
    MvPolynomial.eval (fun s => R s.1 s.2) (pw w) = formFamilyValue R w := eval2Hom_tensor_family (RingHom.id S) R w

def familiesVanishingOn (P : Set (Mat S n)) (δ : ℕ) : Submodule S ((Fin δ → Fin (n + 1)) → Ten S (Fin δ) (n + 1)) where
  carrier := {w | ∀ R ∈ P, formFamilyValue R w = 0}
  zero_mem' R _ := by simp [formFamilyValue, ev]
  add_mem' {a b} ha hb R h := by
    have : formFamilyValue R (a + b) = formFamilyValue R a + formFamilyValue R b := by
      simp [formFamilyValue, ev, add_mul, Finset.sum_add_distrib]
    rw [this, ha R h, hb R h, add_zero]
  smul_mem' t a ha R h := by
    have : formFamilyValue R (t • a) = t * formFamilyValue R a := by
      simp [formFamilyValue, ev, Finset.mul_sum, mul_assoc]
    rw [this, ha R h, mul_zero]
end

theorem aeval_pw_eq_formFamilyValue {S : Type} [Field S] [CharZero S] {δ : ℕ} (R : Mat S n)
    (w : (Fin δ → Fin (n + 1)) → Ten ℚ (Fin δ) (n + 1)) :
    MvPolynomial.aeval (fun s => R s.1 s.2) (pw w) = formFamilyValue R fun c i => algebraMap ℚ S (w c i) :=
  eval2Hom_tensor_family (algebraMap ℚ S) R w

theorem map_mem_mumfordTateMonoid {ξ : Mat ℝ n} (σ : ℂ ≃+* ℂ) {T : Mat ℂ n} (h : T ∈ MumfordTateMonoid ξ) :
    T.map σ ∈ MumfordTateMonoid ξ := by
  induction h using Submonoid.closure_induction with
  | mem T h =>
    obtain ⟨τ, a, b, h, rfl⟩ := h
    exact Submonoid.subset_closure ⟨τ.trans σ, a, b, h, rfl⟩
  | one => rw [Matrix.map_one _ (map_zero σ) (map_one σ)]; exact one_mem _
  | mul x y _ _ hx hy =>
    have : (x * y).map σ = x.map σ * y.map σ := Matrix.map_mul (f := σ.toRingHom)
    rw [this]; exact mul_mem hx hy

theorem familiesVanishingOn_mumfordTateMonoid_le {ξ : Mat ℝ n} {δ : ℕ}
    {U : Submodule ℂ ((Fin δ → Fin (n + 1)) → Ten ℂ (Fin δ) (n + 1))}
    (hU : ∀ y : (Fin δ → Fin (n + 1)) → Ten ℚ (Fin δ) (n + 1), pw y ∈ MumfordTateVanishingIdeal ξ →
      (fun c i => algebraMap ℚ ℂ (y c i)) ∈ U) : familiesVanishingOn (MumfordTateMonoid ξ : Set (Mat ℂ n)) δ ≤ U := by
  let q := (LinearEquiv.curry ℂ ℂ (Fin δ → Fin (n + 1)) (Fin δ → Fin (n + 1))).toLinearMap
  have := submodule_le_of_aut_stable_of_rat_mem ((familiesVanishingOn (MumfordTateMonoid ξ : Set (Mat ℂ n)) δ).comap q) (U := U.comap q)
    (fun σ v hv R hR => by
      have h1 := map_formFamilyValue σ.toRingHom (R.map σ.symm) (q v)
      rw [hv _ (map_mem_mumfordTateMonoid σ.symm hR), map_zero] at h1
      have h2 : (R.map σ.symm).map σ.toRingHom = R := by ext; simp
      rw [h2] at h1
      exact h1.symm)
    (fun y hy => hU (fun c i => y (c, i)) fun T hT => (aeval_pw_eq_formFamilyValue T _).trans (hy T hT))
  intro w hw
  exact this (x := fun s => w s.1 s.2) hw

theorem eval_eq_zero_of_vanishing_on_mumfordTateMonoid {ξ : Mat ℝ n} {x : Mat ℂ n}
    (hx : ∀ q ∈ MumfordTateVanishingIdeal ξ, MvPolynomial.aeval (fun s => x s.1 s.2) q = 0)
    {p : MvPolynomial (Fin n × Fin n) ℂ}
    (h : ∀ T ∈ MumfordTateMonoid ξ, MvPolynomial.eval (fun s => T s.1 s.2) p = 0) :
    MvPolynomial.eval (fun s => x s.1 s.2) p = 0 := by
  obtain ⟨w, hw⟩ := exists_tensorPolynomial_eq (p := p) le_rfl
  have := familiesVanishingOn_mumfordTateMonoid_le (ξ := ξ) (U := familiesVanishingOn {x} _) (fun y hy => by
    rintro _ rfl; exact (aeval_pw_eq_formFamilyValue _ y).symm.trans (hx _ hy))
    (show w ∈ _ from fun T hT => by rw [← eval_pw_eq_formFamilyValue, hw]; exact h T hT) x rfl
  rwa [← eval_pw_eq_formFamilyValue, hw] at this

theorem aeval_mumfordTateIdeal_eq_zero_of_hodge_scaling {ξ : Mat ℝ n} (hξ : ξ * ξ = -1) : ∃ j : ℕ,
    ∀ (S : Type) [Field S] [CharZero S] (R : Mat S n) (c : S), c ≠ 0 →
      (∀ w ∈ bc S (Hdg ξ (Fin (2 * j))), ev w R = c • w) →
      ∀ p ∈ MumfordTateVanishingIdeal ξ, MvPolynomial.aeval (fun s => R s.1 s.2) p = 0 := by
  let Id : Ideal (MvPolynomial (Fin n × Fin n) ℚ) :=
    ⨅ T : MumfordTateMonoid ξ, RingHom.ker (MvPolynomial.aeval (R := ℚ) fun s : Fin n × Fin n => T.1 s.1 s.2)
  have hId : ∀ p, p ∈ Id ↔ p ∈ MumfordTateVanishingIdeal ξ := fun p => by
    simp only [Id, Ideal.mem_iInf, RingHom.mem_ker, Subtype.forall]; rfl
  obtain ⟨G, hG⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance Id
  let δ := G.sup MvPolynomial.totalDegree
  let L : Submodule ℚ ((Fin δ → Fin (n + 1)) → Ten ℚ (Fin δ) (n + 1)) :=
    ((familiesVanishingOn (MumfordTateMonoid ξ : Set (Mat ℂ n)) δ).restrictScalars ℚ).comap
      (((Algebra.linearMap ℚ ℂ).compLeft _).compLeft _)
  have hL : ∀ w, w ∈ L ↔ pw w ∈ MumfordTateVanishingIdeal ξ := fun w =>
    forall₂_congr fun T _ => by rw [aeval_pw_eq_formFamilyValue]; rfl
  obtain ⟨T, _, d, e, ⟨t₀, h₀⟩, H⟩ := exists_line L
  have eig : ∀ a b : ℝ, (a, b) ≠ 0 → ∃ c : ℝ, ∀ t,
      ev (fun i => (e t i : ℝ)) (a • 1 + b • ξ) = c • fun i => (e t i : ℝ) := by
    intro a b hab
    have hm : cx (a • 1 + b • ξ) ∈ MumfordTateMonoid ξ :=
      Submonoid.subset_closure ⟨RingEquiv.refl ℂ, a, b, hab, rfl⟩
    obtain ⟨c, hc⟩ := (H ℂ (algebraMap ℚ ℂ)).1 (cx (a • 1 + b • ξ)) fun w hw => by
      have hw' : w ∈ familiesVanishingOn (MumfordTateMonoid ξ : Set (Mat ℂ n)) δ :=
        Submodule.span_le.2 (by rintro _ ⟨y, hy, rfl⟩; exact hy) hw
      refine familiesVanishingOn_mumfordTateMonoid_le (ξ := ξ) (fun y hy => ?_) fun R hR => ?_
      · exact Submodule.subset_span ⟨y, (hL y).2 hy, rfl⟩
      rw [← eval_pw_eq_formFamilyValue, eval_tensorPolynomial_mul, eval_pw_eq_formFamilyValue]
      exact hw' _ (mul_mem hm hR)
    refine ⟨c.re, fun t => funext fun i => ?_⟩
    have h1 := congrFun (ev_map ofRealHom (fun i => (e t i : ℝ)) (a • 1 + b • ξ)) i
    have h2 := congrArg re (h1.trans (congrFun (hc t) i))
    simpa using h2
  have ne : ∀ t, e t ≠ 0 → (fun i => (e t i : ℝ)) ≠ 0 := fun t h k =>
    h (funext fun i => Rat.cast_eq_zero.1 (congrFun k i))
  have cir := fun t h => even_card_and_der_eq_zero_of_circle_eigenform hξ (ne t h) fun a b hab => (eig a b hab).imp fun c k => k t
  obtain ⟨j, hj⟩ := (cir t₀ h₀).1
  obtain ⟨c₂, h₂⟩ := eig 2 0 (by simp)
  have two : ∀ t, e t ≠ 0 → (2 : ℝ) ^ d t = c₂ := fun t h => by
    have := h₂ t
    rw [zero_smul, add_zero, ev_smul_right, ev_one, Fintype.card_fin] at this
    exact smul_left_injective ℝ (ne t h) this
  have deg : ∀ t, e t ≠ 0 → d t = 2 * j := fun t h => by
    have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
      ((two t h).trans (two t₀ h₀).symm)
    rw [Fintype.card_fin] at hj
    omega
  refine ⟨j, fun S _ _ R c hc hR => ?_⟩
  have key : ∀ (m : ℕ) (u : Ten ℚ (Fin m) n), m = 2 * j → der ξ (fun i => (u i : ℝ)) = 0 →
      ev (fun i => algebraMap ℚ S (u i)) R = c • fun i => algebraMap ℚ S (u i) := by
    rintro m u rfl hu
    exact hR _ (Submodule.subset_span ⟨u, Submodule.subset_span hu, rfl⟩)
  have st := (H S (algebraMap ℚ S)).2.1 R c hc fun t => by
    by_cases h : e t = 0
    · funext i; simp [h, ev]
    · exact key _ _ (deg t h) (cir t h).2
  have one : ∀ y ∈ L, formFamilyValue (1 : Mat S n) (fun c i => algebraMap ℚ S (y c i)) = 0 := fun y hy => by
    have h1 := map_formFamilyValue (algebraMap ℚ ℂ) 1 y
    have h2 := map_formFamilyValue (algebraMap ℚ S) 1 y
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h1 h2
    have h3 : formFamilyValue (1 : Mat ℂ n) (fun c i => algebraMap ℚ ℂ (y c i)) = 0 := hy 1 (one_mem _)
    rw [← h2, (map_eq_zero _).1 (h1.trans h3), map_zero]
  have gen : Id ≤ RingHom.ker (MvPolynomial.aeval (R := ℚ) fun s : Fin n × Fin n => R s.1 s.2) := by
    rw [← hG, Ideal.span_le]
    intro p hp
    obtain ⟨w, hw⟩ := exists_tensorPolynomial_eq (p := p) (δ := δ) (Finset.le_sup hp)
    have hwL : w ∈ L := (hL w).2 (hw ▸ (hId p).1 (hG ▸ Ideal.subset_span hp))
    have h1 : _ ∈ familiesVanishingOn ({1} : Set (Mat S n)) δ := Submodule.span_le.2 (by
      rintro _ ⟨y, hy, rfl⟩ _ rfl; exact one y hy) (st _ (Submodule.subset_span ⟨w, hwL, rfl⟩))
    have h2 := h1 1 rfl
    rw [← eval_pw_eq_formFamilyValue, eval_tensorPolynomial_mul, eval_pw_eq_formFamilyValue, mul_one] at h2
    rw [SetLike.mem_coe, RingHom.mem_ker, ← hw, aeval_pw_eq_formFamilyValue]
    exact h2
  exact fun p hp => gen ((hId p).2 hp)

theorem aeval_mumfordTateIdeal_mul_eq_zero {ξ : Mat ℝ n} {x y : Mat ℂ n}
    (hx : ∀ q ∈ MumfordTateVanishingIdeal ξ, MvPolynomial.aeval (fun s => x s.1 s.2) q = 0)
    (hy : ∀ q ∈ MumfordTateVanishingIdeal ξ, MvPolynomial.aeval (fun s => y s.1 s.2) q = 0) :
    ∀ q ∈ MumfordTateVanishingIdeal ξ, MvPolynomial.aeval (fun s => (x * y) s.1 s.2) q = 0 := by
  intro q hq
  have E : ∀ (A B : Mat ℂ n), ∃ p : MvPolynomial (Fin n × Fin n) ℂ, ∀ T : Mat ℂ n,
      MvPolynomial.eval (fun s => T s.1 s.2) p
        = MvPolynomial.aeval (fun s => (A * T * B) s.1 s.2) q := fun A B => by
    refine ⟨MvPolynomial.aeval (fun s => ∑ b, (∑ a, MvPolynomial.C (A s.1 a) *
      MvPolynomial.X (a, b)) * MvPolynomial.C (B b s.2)) q, fun T => ?_⟩
    rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
    congr 2
    · exact Subsingleton.elim _ _
    · funext s; simp [Matrix.mul_apply]
  obtain ⟨p, hp⟩ := E 1 y
  have := eval_eq_zero_of_vanishing_on_mumfordTateMonoid hx (p := p) fun T hT => by
    obtain ⟨p', hp'⟩ := E T 1
    have := eval_eq_zero_of_vanishing_on_mumfordTateMonoid hy (p := p') fun T' hT' => by
      rw [hp', mul_one]; exact hq _ (mul_mem hT hT')
    rw [hp, one_mul]
    rwa [hp', mul_one] at this
  rwa [hp, one_mul] at this

end MumfordTateTateForms
