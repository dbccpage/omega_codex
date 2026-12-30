import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.PullbackAlongSection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.LevelOfFunction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Measures.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.QuotientRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P F : Type} [Group P] [TopologicalSpace P] [Pf P] [Group F] [TopologicalSpace F] [Pf F]
theorem k1_per (S : ProPSurfaceGroup p g n F) (σ : MulAut F) (hσ : Continuous σ) (a : F) {j : ℕ} {R : Type} (φ : (Fin j → F) → R) (hφ : IsLocallyConstant φ) :
    ∃ r, 0 < r ∧ ∀ t, φ ((fun t => (fun y => a * σ y) ∘ t)^[r] t) = φ t := by
  obtain ⟨U, hU⟩ := exists_level_of_locallyConstant_pi φ hφ
  obtain ⟨r, hr, H⟩ := exists_iterate_quotient_eq_of_surjective S σ.toMonoidHom hσ σ.surjective U
  have := finite_quotient_openNormalSubgroup U
  have e1 : ∀ r : ℕ, ∃ b, ∀ y, (fun y => a * σ y)^[r] y = b * σ.toMonoidHom^[r] y := fun r => by
    induction r with
    | zero => exact ⟨1, by simp⟩
    | succ r ih =>
      obtain ⟨b, hb⟩ := ih
      exact ⟨a * σ b, fun y => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hb, map_mul, mul_assoc]; rfl⟩
  obtain ⟨b, hb⟩ := e1 r
  have e2 : ∀ (m : ℕ) y, QuotientGroup.mk' U.toSubgroup (((fun y => a * σ y)^[r])^[m] y) = QuotientGroup.mk' U.toSubgroup b ^ m * QuotientGroup.mk' U.toSubgroup y := fun m y => by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', hb, map_mul, H, ih, pow_succ', mul_assoc]
  have e3 : ∀ (r : ℕ) (t : Fin j → F) i, (fun t => (fun y => a * σ y) ∘ t)^[r] t i = (fun y => a * σ y)^[r] (t i) := fun r => by
    induction r with
    | zero => simp
    | succ r ih => intro t i; rw [Function.iterate_succ_apply, ih]; rfl
  refine ⟨r * Nat.card (F ⧸ U.toSubgroup), mul_pos hr Nat.card_pos, fun t => hU _ _ fun i => ?_⟩
  have := e2 (Nat.card (F ⧸ U.toSubgroup)) (t i)
  rw [pow_card_eq_one', one_mul, ← Function.iterate_mul, ← e3] at this
  exact QuotientGroup.eq.1 this.symm
omit [Pf P] [Pf F] in
theorem k1_pow {A : FilledCuspSurfaceGroup p g n P F} (Λ : KernelMeasureFiltration A) (z : Multiplicative ℤ_[p] →ₜ* P) {j : ℕ} (h : z (ofAdd 1) ∈ Λ.H j) (k φ) (u : ℤ_[p]) :
    Λ.pr j (z (ofAdd u)) k φ = PadicInt.toZModPow k u * Λ.pr j (z (ofAdd 1)) k φ := by
  let _ : TopologicalSpace (ZMod (p ^ k)) := ⊥
  have : DiscreteTopology (ZMod (p ^ k)) := ⟨rfl⟩
  refine PadicInt.denseRange_natCast.induction_on u (isClosed_eq ?_ ?_) fun m => ?_
  · exact (Λ.lc j k φ).continuous.comp (z.continuous.comp continuous_ofAdd)
  · exact ((isLocallyConstant_toZModPow₉ k).comp (· * _)).continuous
  · rw [map_natCast (PadicInt.toZModPow k), ← nsmul_one (A := ℤ_[p]), ofAdd_nsmul, map_pow]
    induction m with
    | zero => simpa using (Λ.ker j 1 (one_mem _)).1 (one_mem _) k φ
    | succ m ih => rw [pow_succ, Λ.mul _ _ _ _ (pow_mem h _) _ h, ih]; push_cast; ring
end
theorem K1_of : FilledCuspLemma2 → SurfaceGroupPairLemma → K1 := by
  intro fi lx p _ g n P F _ _ _ _ _ _ A β q z ⟨b1, b2, b3, _⟩ hu hq h1 ea
  obtain ⟨Λ⟩ := fi p g n P F A
  obtain ⟨S, -⟩ := quotientRelation_QS_holds p g n P F A
  have c2 : Continuous β.2.1 := by
    rw [(A.φ.continuous.isClosedMap.isQuotientMap A.φ.continuous A.onto).continuous_iff]
    exact (A.φ.continuous.comp b1).congr b2
  have en : A.MovesKernelCusps ((MulAut.conj q).toMonoidHom.comp β.1.toMonoidHom) β.2.2 fun y => A.φ q * β.2.1 y :=
    ⟨(continuous_const.mul b1).mul continuous_const, fun y => ⟨q * β.1 y, by rw [map_mul, b2], by
      change q * β.1 _ * q⁻¹ = _
      rw [map_mul, map_mul, map_inv, b3, mul_one]; group⟩⟩
  have a1 : z (ofAdd 1) ∈ Λ.H 1 := by rw [Λ.one]; exact h1
  have key : ∀ j, z (ofAdd 1) ∈ Λ.H (j + 2) := fun j => by
    induction j with
    | zero =>
      refine (Λ.ker 1 _ a1).2 fun k ψ => ?_
      obtain ⟨T, ⟨U, u1, u2, u3⟩, -, hT⟩ := lx p g n P F A Λ k ψ
      obtain ⟨l, l1, l2⟩ := hT U u1
      have m1 : z (ofAdd 1) ^ 1 ∈ A.N := pow_mem (show _ ∈ A.N from h1) 1
      have m2 : z (ofAdd 1) ^ 1 ∈ U.comap A.φ.toMonoidHom := by rw [Subgroup.mem_comap, show A.φ.toMonoidHom _ = 1 from m1]; exact one_mem _
      have := l2 ⟨_, m2⟩ m1
      rw [ea U k l 1 m2 (pow_mem (one_mem _) 1) u2 u3 l1, show (⟨1 ^ 1, _⟩ : U.comap A.φ.toMonoidHom) = 1 from Subtype.ext (one_pow 1), map_one] at this
      simpa using this.symm
    | succ j ih =>
      refine (Λ.ker _ _ ih).2 (measures_MZ_holds p _ _ ((fun y => A.φ q * β.2.1 y) ∘ ·) (β.2.2 ^ (j + 1)) (Λ.ms _ _ ih)
        (continuous_pi fun i => continuous_const.mul (c2.comp (continuous_apply i))) (fun H => hu (H.of_pow (by simp)))
        (fun k φ => k1_per S _ c2 _ φ φ.isLocallyConstant) fun k φ ψ hT => ?_)
      let θ := AddMonoidHom.mulLeft (PadicInt.toZModPow k (β.2.2 : ℤ_[p]))
      have e1 := (Λ.en _ _ _ en _ _ ih).2 k φ (ψ.map θ) fun t => by
        change _ * ψ t = _
        rw [hT t, ← mul_assoc, ← map_mul, Units.val_pow_eq_pow_val, ← pow_succ']
      rw [(Λ.ms _ _ ih).2 k k θ ψ _ fun _ => rfl] at e1
      change Λ.pr _ (q * β.1 _ * q⁻¹) k φ = _ * _ at e1
      rw [hq, k1_pow Λ z ih] at e1
      exact (β.2.2.isUnit.map (PadicInt.toZModPow k)).mul_left_cancel e1
  exact Λ.sep _ fun j => Λ.anti _ (Λ.anti _ (key j))
end ProPGrothendieck.CuspidalExtension
