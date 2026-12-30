import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers

open Matrix IsLocalRing MvPolynomial
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace LocalGlobalTorsion.T
namespace QuotientInclusionSum
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

noncomputable def cvar (H : Subgroup G) (X : Type) (g : G) : MvPolynomial (X ⊕ H) (Ol l) :=
  open Classical in if hg : g ∈ H then MvPolynomial.X (Sum.inr ⟨g, hg⟩) else 0

theorem hom_one {H : Subgroup G} {A : Type} [CommRing A] {m : ℕ} {ρ : Rep m A} (h : IsHom H ρ) : ρ 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact left_eq_mul.1 this

theorem tr_map {A B : Type} [CommRing A] [CommRing B] (v : A →+* B) {m : ℕ}
    (M : Matrix (Fin m) (Fin m) A) : (M.map v).trace = v M.trace :=
  (AddMonoidHom.map_trace v.toAddMonoidHom M).symm

theorem relat {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {n : ℕ} {X J : Type} {x : X → T.R} {t : G → T.R}
    {r : J → Rep n (Ol l)} {val : J → X → Ol l} (hF : Fam H T n x t r val) {B : Type} [CommRing B]
    (u : Ol l →+* B) (v : T.R →+* B) (hc : Cmp T u v) (y : G →₀ MvPolynomial X (Ol l))
    (hs : ∀ g ∈ y.support, g ∈ H)
    (hj : ∀ j, (y.sum fun g Q => MvPolynomial.eval (val j) Q • (r j g).val) = 0) {h : G} (hh : h ∈ H) :
    ∑ g ∈ y.support, MvPolynomial.eval₂ u (fun a => v (x a)) (y g) * v (t (g * h)) = 0 := by
  let Qh : MvPolynomial (X ⊕ H) (Ol l) := ∑ g ∈ y.support, rename Sum.inl (y g) * cvar H X (g * h)
  have h0 : ∀ j, MvPolynomial.eval (Sum.elim (val j) fun g : H => (r j g).val.trace) Qh = 0 := fun j => by
    have hj' := hj j
    rw [Finsupp.sum] at hj'
    have e : ∀ g ∈ y.support, MvPolynomial.eval (Sum.elim (val j) fun g : H => (r j g).val.trace)
        (rename Sum.inl (y g) * cvar H X (g * h)) =
        ((MvPolynomial.eval (val j) (y g) • (r j g).val) * (r j h).val).trace := fun g hg => by
      have hgh := H.mul_mem (hs g hg) hh
      rw [map_mul, eval_rename, cvar, dif_pos hgh, eval_X, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      simp only [Sum.elim_comp_inl, Sum.elim_inr]
      rw [(hF.rep j).1 g (hs g hg) h hh, Units.val_mul]
    simp only [Qh]
    rw [map_sum, Finset.sum_congr rfl e, ← Matrix.trace_sum, ← Finset.sum_mul, hj', zero_mul, Matrix.trace_zero]
  have h1 := hF.clo B u v hc Qh h0
  simp only [Qh, eval₂_sum, eval₂_mul, eval₂_rename] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgh := H.mul_mem (hs g hg) hh
  have e1 : eval₂ u (fun a => v (Sum.elim x (fun g : H => t g) a)) (cvar H X (g * h)) = v (t (g * h)) := by
    rw [cvar, dif_pos hgh, eval₂_X]
    rfl
  rw [e1]
  rfl

theorem pair {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {t : G → T.R} {ρ₁ ρ₂ : Rep 2 T.R} (hB : Blk H T t ρ₁ ρ₂)
    {B : Type} [CommRing B] (v : T.R →+* B) (s : Finset G) (c : G → B) (hs : ∀ g ∈ s, g ∈ H)
    (h0 : ∀ h ∈ H, ∑ g ∈ s, c g * v (t (g * h)) = 0) :
    (∑ g ∈ s, c g • (ρ₁ g).val.map v) = 0 ∧ (∑ g ∈ s, c g • (ρ₂ g).val.map v) = 0 := by
  set Y₁ := ∑ g ∈ s, c g • (ρ₁ g).val.map v
  set Y₂ := ∑ g ∈ s, c g • (ρ₂ g).val.map v
  have h1 : ∀ h ∈ H, (Y₁ * (ρ₁ h).val.map v).trace + (Y₂ * (ρ₂ h).val.map v).trace = 0 := fun h hh => by
    rw [← h0 h hh]
    simp only [Y₁, Y₂, Finset.sum_mul, Matrix.trace_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [hB.tr _ (H.mul_mem (hs g hg) hh), hB.h₁ g (hs g hg) h hh, hB.h₂ g (hs g hg) h hh,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      ← Matrix.map_mul, ← Matrix.map_mul, tr_map, tr_map, ← mul_add, map_add]
    rfl
  have h2 : ∀ M₁ M₂ : Matrix (Fin 2) (Fin 2) T.R, (Y₁ * M₁.map v).trace + (Y₂ * M₂.map v).trace = 0 := by
    intro M₁ M₂
    obtain ⟨y, hy, e₁, e₂⟩ := hB.srj M₁ M₂
    have m : ∀ ρ : Rep 2 T.R, ∀ Y : Matrix (Fin 2) (Fin 2) B,
        (Y * (y.sum fun g c => c • (ρ g).val).map v).trace = ∑ g ∈ y.support, v (y g) * (Y * (ρ g).val.map v).trace := by
      intro ρ Y
      have e : (y.sum fun g c => c • (ρ g).val).map v = ∑ g ∈ y.support, v (y g) • (ρ g).val.map v := by
        ext i j
        simp [Finsupp.sum, Matrix.sum_apply]
      rw [e, Finset.mul_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← e₁, ← e₂, m, m, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun g hg => ?_
    rw [← mul_add, h1 g (hy g hg), mul_zero]
  have tr1 : ∀ (Y : Matrix (Fin 2) (Fin 2) B) (i j : Fin 2),
      (Y * (single i j (1 : T.R)).map v).trace = Y j i := fun Y i j => by
    have e : (single i j (1 : T.R)).map v = single i j (1 : B) := by
      ext p q
      simp [Matrix.single_apply, apply_ite v]
    rw [e, Matrix.trace_mul_comm]
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]
  have z : (0 : Matrix (Fin 2) (Fin 2) T.R).map v = 0 := by
    ext p q
    simp
  refine ⟨Matrix.ext fun j i => ?_, Matrix.ext fun j i => ?_⟩
  · have := h2 (single i j 1) 0
    rwa [tr1, z, mul_zero, Matrix.trace_zero, add_zero] at this
  · have := h2 0 (single i j 1)
    rwa [tr1, z, mul_zero, Matrix.trace_zero, zero_add] at this

theorem both {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {n : ℕ} {X J : Type} {x : X → T.R} {t : G → T.R}
    {r : J → Rep n (Ol l)} {val : J → X → Ol l} {ρ₁ ρ₂ : Rep 2 T.R} (hF : Fam H T n x t r val)
    (hB : Blk H T t ρ₁ ρ₂) {B : Type} [CommRing B]
    (u : Ol l →+* B) (v : T.R →+* B) (hc : Cmp T u v) (y : G →₀ MvPolynomial X (Ol l))
    (hs : ∀ g ∈ y.support, g ∈ H)
    (hj : ∀ j, (y.sum fun g Q => MvPolynomial.eval (val j) Q • (r j g).val) = 0) :
    (y.sum fun g Q => MvPolynomial.eval₂ u (fun a => v (x a)) Q • (ρ₁ g).val.map v) = 0 ∧
    (y.sum fun g Q => MvPolynomial.eval₂ u (fun a => v (x a)) Q • (ρ₂ g).val.map v) = 0 :=
  pair hB v y.support _ hs fun _ hh => relat hF u v hc y hs hj hh

theorem finsupp_sum_single_sub_single {R M : Type} [Ring R] [AddCommGroup M] (f : G → R → M) (h0 : ∀ a, f a 0 = 0)
    (hsub : ∀ a b c, f a (b - c) = f a b - f a c) (g : G) :
    (Finsupp.single g (1 : R) - Finsupp.single 1 1).sum f = f g 1 - f 1 1 := by
  rw [Finsupp.sum_sub_index hsub, Finsupp.sum_single_index (h0 _), Finsupp.sum_single_index (h0 _)]

end QuotientInclusionSum

open QuotientInclusionSum in
theorem QuotientInclusionSum.quo_main : QuoOf := by
  classical
  intro l _ E k T n X J x t r val ρ₁ ρ₂ hS hF hB
  refine ⟨fun B _ u v hc y hs hj => (both hF hB u v hc y hs hj).1,
    fun B _ u v hc y hs hj => (both hF hB u v hc y hs hj).2, fun g hg hr => ?_⟩
  obtain ⟨B, _, u, v, hc, hv⟩ := exists_inj T hS.2.1
  let y : G →₀ MvPolynomial X (Ol l) := Finsupp.single g 1 - Finsupp.single 1 1
  have hs : ∀ a ∈ y.support, a ∈ Gal k := fun a ha => by
    have := Finsupp.support_sub ha
    simp only [Finset.mem_union] at this
    rcases this with h | h
    · have := Finsupp.support_single_subset h
      simp only [Finset.mem_singleton] at this
      exact this ▸ hg
    · have := Finsupp.support_single_subset h
      simp only [Finset.mem_singleton] at this
      exact this ▸ (Gal k).one_mem
  have hj : ∀ j, (y.sum fun g Q => MvPolynomial.eval (val j) Q • (r j g).val) = 0 := fun j => by
    rw [finsupp_sum_single_sub_single _ (by simp) (by intro a b c; simp [sub_smul])]
    simp [hr j, hom_one (hF.rep j).1]
  have fin : ∀ ρ : Rep 2 T.R, IsHom (Gal k) ρ →
      (y.sum fun g Q => MvPolynomial.eval₂ u (fun a => v (x a)) Q • (ρ g).val.map v) = 0 → ρ g = 1 := by
    intro ρ hρ h
    rw [finsupp_sum_single_sub_single _ (by simp) (by intro a b c; simp [MvPolynomial.eval₂_sub, sub_smul]), hom_one hρ] at h
    simp only [eval₂_one, one_smul, sub_eq_zero] at h
    refine Units.ext (Matrix.ext fun i j => hv ?_)
    exact congrFun (congrFun h i) j
  have hh := both hF hB u v hc y hs hj
  exact ⟨fin ρ₁ hB.h₁ hh.1, fin ρ₂ hB.h₂ hh.2⟩

end LocalGlobalTorsion.T
