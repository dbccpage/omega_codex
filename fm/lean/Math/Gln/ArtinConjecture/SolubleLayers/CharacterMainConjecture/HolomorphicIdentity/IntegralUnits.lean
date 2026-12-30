import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Defs
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T : Set (Place p)} {F : Z.Flip B} {τ : GQ}

section
open Polynomial
variable {O O' R κ : Type} [CommRing O] [CommRing O'] [Field κ] {φ : O →+* κ} {μ ν : O[X]} {x y : κ}

def Root (φ : O →+* κ) (μ : O[X]) (x : κ) : Prop := x ≠ 0 ∧ μ.eval₂ φ x = 0 ∧ μ.eval₂ φ x⁻¹ = 0

theorem Root.inv (h : Root φ μ x) : Root φ μ x⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by simpa using h.2.1⟩

theorem Root.dvd (h : Root φ μ x) (d : μ ∣ ν) : Root φ ν x :=
  ⟨h.1, eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ d h.2.1, eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ d h.2.2⟩

theorem root_map {φ : O' →+* κ} {f : O →+* O'} : Root φ (μ.map f) x ↔ Root (φ.comp f) μ x := by simp only [Root, eval₂_map]

variable (κ) in
theorem exists_root_mul (a : μ.Monic) (b : ν.Monic) : ∃ π : O[X], π.Monic ∧ ∀ {φ} {x y : κ}, Root φ μ x → Root φ ν y → Root φ π (x * y) := by
  let Y := {y : (O →+* κ) × κ × κ // μ.eval₂ y.1 y.2.1 = 0 ∧ ν.eval₂ y.1 y.2.2 = 0}
  have e (π : O[X]) (z : Y → κ) (y) : π.eval₂ (RingHom.pi fun y : Y => y.1.1) z y = π.eval₂ y.1.1 (z y) := hom_eval₂ π _ (Pi.evalRingHom _ y) z
  obtain ⟨π, m, h⟩ := RingHom.IsIntegralElem.mul (RingHom.pi fun y : Y => y.1.1) (x := (·.1.2.1)) (y := (·.1.2.2))
    ⟨μ, a, funext fun y => (e ..).trans y.2.1⟩ ⟨ν, b, funext fun y => (e ..).trans y.2.2⟩
  have k (y : Y) := (e ..).symm.trans (congrFun h y)
  exact ⟨π, m, fun {φ x y} a b => ⟨mul_ne_zero a.1 b.1, k ⟨(φ, x, y), a.2.1, b.2.1⟩, mul_inv x y ▸ k ⟨(φ, x⁻¹, y⁻¹), a.2.2, b.2.2⟩⟩⟩

variable (κ) in
theorem exists_root_unit [Nontrivial O] (a : μ.Monic) (u : IsUnit (μ.coeff 0)) : ∃ π : O[X], π.Monic ∧ ∀ {φ} {x : κ}, μ.eval₂ φ x = 0 → Root φ π x := by
  obtain ⟨v, hv⟩ := u.exists_left_inv
  refine ⟨_, a.mul (monic_C_mul_of_mul_leadingCoeff_eq_one (p := μ.reverse) (b := v) (by
    rwa [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero u.ne_zero])), fun {φ x} h => ?_⟩
  have x0 : x ≠ 0 := fun e => (u.map φ).ne_zero (by simpa [e] using h)
  let _ := invertibleOfNonzero x0
  simp [Root, x0, h, show μ.reverse.eval₂ φ x⁻¹ = 0 from (eval₂_reverse_eq_zero_iff φ x μ).2 h]

theorem dvd_of_scale [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (f : O →+* R) (m : μ.Monic) {a b : O}
    (h : f ((μ.scaleRoots b).eval a) = 0) : f b ∣ f a := by
  rw [← eval₂_at_apply, ← eval_map, map_scaleRoots _ _ _ (by simp [m.leadingCoeff])] at h
  by_cases z : f b = 0
  · simp [z, (m.map f).leadingCoeff] at h; simp [h.1]
  have inj := IsFractionRing.injective R (FractionRing R)
  replace z := (map_ne_zero_iff _ inj).2 z
  have := scaleRoots_eval₂_mul (p := μ.map f) (algebraMap R (FractionRing R)) (algebraMap _ _ (f a) / algebraMap _ _ (f b)) (f b)
  rw [mul_div_cancel₀ _ z, eval₂_at_apply, h, map_zero] at this
  exact (IsIntegrallyClosed.isIntegral_iff.1 ⟨_, m.map f, (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ z)⟩).imp
    fun c e => inj (by rw [map_mul, e, mul_div_cancel₀ _ z])

theorem associated_of_shift [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (f : O →+* R) (m : μ.Monic) {Y : Type} (φ : Y → O →+* κ)
    (dense : ∀ a, (∀ y, φ y a = 0) → f a = 0) (sh : O →+* O) {a b c : O} (ua : IsUnit (f (sh a))) (ub : IsUnit (f (c * sh b)))
    (h : ∀ y, ∃ u x x', Root (φ y) μ x ∧ Root ((φ y).comp sh) μ x' ∧ φ y a = u * x * φ y b ∧ φ y (sh a) = u * φ y c * x' * φ y (sh b)) :
    Associated (f b) (f a) := by
  obtain ⟨π, m, H⟩ := exists_root_mul κ m (m.map sh)
  have key {a b a' b' : O} (u : IsUnit (f a')) (h : ∀ y, ∃ x, Root (φ y) π x ∧ φ y (a * a') = φ y (b * b') * x) : f b ∣ f a := by
    have := dvd_of_scale f m (a := a * a') (b := b * b') (dense _ fun y => (h y).elim fun x k => by
      rw [← eval₂_at_apply, k.2]; exact scaleRoots_eval₂_eq_zero _ k.1.2.1)
    rw [map_mul, map_mul, u.dvd_mul_right] at this
    exact dvd_of_mul_right_dvd this
  choose u x x' r r' e e' using h
  refine associated_of_dvd_dvd (key (b' := sh a) ub fun y => ⟨_, H (r y) (root_map.2 (r' y).inv), ?_⟩)
    (key (b' := c * sh b) ua fun y => ⟨_, H (r y).inv (root_map.2 (r' y)), ?_⟩) <;>
  · have := (r y).1; have := (r' y).1
    simp only [map_mul, e, e']; field_simp
end

open P.Disc in
variable (p) in
def boundedSeries₂ (σ : Type) [Fintype σ] : Subalgebra (𝕌 p) (MvPowerSeries σ (𝕌 p)) where
  carrier := {a | P.Bdd a}
  algebraMap_mem' c := ⟨‖c‖, fun m => by classical rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]; split_ifs <;> simp⟩
  add_mem' := fun ⟨M, h⟩ ⟨N, k⟩ => ⟨M + N, fun m => norm_add_le_of_le (h m) (k m)⟩
  mul_mem' := fun ⟨M, h⟩ ⟨N, k⟩ => ⟨|M * N|, fun m => by
    classical rw [MvPowerSeries.coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (abs_nonneg _) fun _ _ => (norm_mul_le_of_le (h _) (k _)).trans (le_abs_self _)⟩

open P.Disc in
variable (p) in
def boundedSeriesFunctions (σ : Type) [Fintype σ] : Subalgebra (𝕌 p) (P.Chars p σ → 𝕌 p) where
  carrier := {y | ∃ a, P.Bdd a ∧ ∀ ξ, y ξ = P.ev a ξ}
  algebraMap_mem' c := ⟨.C c, (boundedSeries₂ p σ).algebraMap_mem c, by simp⟩
  add_mem' := fun ⟨a, h, e⟩ ⟨b, k, f⟩ => ⟨a + b, (boundedSeries₂ p σ).add_mem h k, fun ξ => by rw [add_ev h k, Pi.add_apply, e, f]⟩
  mul_mem' := fun ⟨a, h, e⟩ ⟨b, k, f⟩ => ⟨a * b, (boundedSeries₂ p σ).mul_mem h k, fun ξ => by rw [mul_ev h k, Pi.mul_apply, e, f]⟩

variable (K T) in
def boundedHolomorphicSubalgebra₂ : Subalgebra (𝕌 p) (Z.Twist K → 𝕌 p) where
  carrier := {y | ∀ χ, IsPt T χ → ∀ (σ : Type) [Fintype σ] (γ : Z.Coords K σ), Z.UnrOut T γ → (fun ξ : P.Chars p σ => y (χ * ξ.comp γ)) ∈ boundedSeriesFunctions p σ}
  algebraMap_mem' c _ _ σ _ _ _ := (boundedSeriesFunctions p σ).algebraMap_mem c
  add_mem' a b χ h σ _ γ u := (boundedSeriesFunctions p σ).add_mem (a χ h σ γ u) (b χ h σ γ u)
  mul_mem' a b χ h σ _ γ u := (boundedSeriesFunctions p σ).mul_mem (a χ h σ γ u) (b χ h σ γ u)

def atPt {O : Subalgebra (𝕌 p) (Z.Twist K → 𝕌 p)} (χ : Z.Twist K) : O →+* 𝕌 p := (Pi.evalRingHom _ χ).comp O.val.toRingHom

variable (T) in
structure Pres (fr : Frame t K) (i : Fin fr.n) where
  x : Fin ((fr.H i).index + 2) → fr.H i
  r : Fin ((fr.H i).index + 2) → Iwasawa ℤ_[p] (Cl K.toSubgroup T)
  u : Γ p → Fin ((fr.H i).index + 2) → Iwasawa ℤ_[p] (Cl K.toSubgroup T)
  u_x : ∀ k, u (x k) = Pi.single k 1
  span : Ideal.span (.range r) = .span (.range fun g : fr.H i =>
    Iwasawa.of ℤ_[p] (toCl _ T (inK _ (decAt B (fr.base i) g))) - algebraMap ℤ_[p] _ (ArtinSoluble.eps p (decAt B (fr.base i) g)))
  iff : ∀ χ, IsPt T χ → ∀ y : _ →+* Qp p, (∀ a, emb (y a) = ev T ℤ_[p] χ a) → ∀ h, h ∈ P.Z1 (fr.H i) (P.ofChar (fr.loc χ i)) ↔
    (y ∘ r ⬝ᵥ fun k => h (x k)) = 0 ∧ ∀ g ∈ fr.H i, h g = y ∘ u g ⬝ᵥ fun k => h (x k)

end ArtinSoluble.C.Mix.HolomorphicIdentity
