import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.AffineLift

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open Multiplicative ProPGrothendieck.MeasureValuedCocycles PadicInt
theorem measure_eq_zero_of_vanishing_on_diagonal {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [Pf G] (χ : G →* ℤ_[p]ˣ) (cχ : Continuous χ) (κ : G → ℤ_[p]) (cκ : Continuous κ) (kk : ∀ g h, κ (g * h) = χ g * κ h + κ g)
    {j : ℕ} (m : G → ∀ k, LC p (j + 1) k → ZMod (p ^ k)) (ms : ∀ g, IsPadicMeasure (m g)) (lc : ∀ k φ, IsLocallyConstant fun g => m g k φ)
    (co : ∀ g h k φ ψ, MeasureValuedCocycles.IsTwistedPullback₂ (χ g : ℤ_[p]) (fun t => (χ g : ℤ_[p]) * t + κ g) φ ψ → m (g * h) k φ = m g k φ + m h k ψ) (D : Subgroup G) (d0 : ∀ d ∈ D, ∀ k φ, m d k φ = 0)
    (ar : ∀ (U : OpenSubgroup G) (ψ : U →* Multiplicative ℤ_[p]), Continuous ψ → (∀ (σ : G) (g : U), σ⁻¹ * g * σ ∈ D → ψ g = 1) → ψ = 1) {d} (dD : d ∈ D) (di : ¬ IsOfFinOrder (χ d))
    (g) (hg : χ g = 1) (k) (φ : LC p (j + 1) k) (h0 : ∀ t, φ (fun _ => t) = 0) : m g k φ = 0 := by
  obtain ⟨J, hJ⟩ := exists_integral_against_measure (p := p) (j + 1)
  let a (g : G) (Φ : C(Fin (j + 1) → ℤ_[p], ℤ_[p])) : C(Fin (j + 1) → ℤ_[p], ℤ_[p]) := ⟨fun t => χ g ^ (j + 1) * Φ fun i => χ g * t i + κ g, by fun_prop⟩
  have jc : ∀ g h Φ, J (m (g * h)) Φ = J (m g) Φ + J (m h) (a g Φ) := fun g h Φ => padicInt_ext_toZModPow fun k => by
    rw [map_add, (hJ _ (ms _) _).1, (hJ _ (ms _) _).1, (hJ _ (ms _) _).1]
    exact co g h k _ _ fun t => (map_mul (toZModPow k) _ _).trans (by rw [map_pow]; rfl)
  have j0 : ∀ d ∈ D, ∀ Φ, J (m d) Φ = 0 := fun d u Φ => padicInt_ext_toZModPow fun k => by rw [(hJ _ (ms _) _).1, d0 d u, map_zero]
  obtain ⟨M, hM⟩ := exists_level_of_isLocallyConstant φ φ.2
  have k1 : κ 1 = 0 := by simpa using kk 1 1
  have oc : ∀ n, IsOpen {g | toZModPow n (χ g : ℤ_[p]) = 1} := fun n => ((isLocallyConstant_toZModPow₉ n).comp_continuous (Units.continuous_val.comp cχ)).isOpen_fiber 1
  let C (n : ℕ) : Subgroup G := (((toZModPow n).toMonoidHom.comp (Units.coeHom ℤ_[p])).comp χ).ker
  let U : OpenSubgroup G := ⟨⟨⟨⟨{g | g ∈ C M ∧ toZModPow M (κ g) = 0}, fun {x y} u v => ⟨mul_mem u.1 v.1, by simp [kk, u.2, v.2]⟩⟩, one_mem _, by simp [k1]⟩, fun {x} u =>
    ⟨inv_mem u.1, by simpa [k1, u.2] using congrArg (toZModPow M) (kk x⁻¹ x).symm⟩⟩, (oc M).inter (((isLocallyConstant_toZModPow₉ M).comp_continuous cκ).isOpen_fiber 0)⟩
  have uM : ∀ g ∈ U, ∀ t : ℤ_[p], toZModPow M ((χ g : ℤ_[p]) * t + κ g) = toZModPow M t := fun g u t => by rw [map_add, map_mul, u.2, show toZModPow M (χ g : ℤ_[p]) = 1 from u.1]; simp
  have aL : ∀ g ∈ U, a g (enL φ) = (χ g : ℤ_[p]) ^ (j + 1) • enL φ := fun g u => ContinuousMap.ext fun t => congrArg (fun z : ZMod _ => _ * ((z.val : ℕ) : ℤ_[p])) (hM _ t fun i => uM g u _)
  have A : ∀ v ∈ U, χ v = 1 → J (m v) (enL φ) = 0 := fun v u e => padicInt_ext_toZModPow fun k' => by
    choose n Φ c1 c2 c3 using fun z : ZMod (p ^ M) => measure_cocycle_lemma_four_holds p (j + 1) k' (j + 1) ((reduceContinuousFunction (enL φ).2 k').comap ⟨fun t i => t i + z.val, by fun_prop⟩)
      (show toZModPow k' ((φ fun _ => 0 + (z.val : ℤ_[p])).val : ℤ_[p]) = 0 by simp [h0])
    let Ψ : C(Fin (j + 1) → ℤ_[p], ℤ_[p]) := ⟨fun t => Φ (toZModPow M (t 0)) fun i => t i - t 0, continuous_iff_continuousAt.2 fun t =>
      (((c1 (toZModPow M (t 0))).comp (by fun_prop)).continuousAt).congr ((((isLocallyConstant_toZModPow₉ M).comp_continuous (f := fun t : Fin (j + 1) → ℤ_[p] => t 0) (continuous_apply 0)).eventually_eq t).mono fun y e => congrArg (Φ · _) e.symm)⟩
    let V : OpenSubgroup G := U ⊓ ⟨⨅ z, C (n z), show IsOpen ((⨅ z, C (n z) : Subgroup G) : Set G) by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun z => oc _⟩
    have aV : ∀ g ∈ V, a g Ψ = Ψ := fun g u => ContinuousMap.ext fun t => by
      refine Eq.trans (congrArg ((χ g : ℤ_[p]) ^ (j + 1) * ·) (congrArg₂ Φ (uM g u.1 (t 0)) (funext fun i => ?_))) (c3 _ (χ g) ((Subgroup.mem_iInf (S := fun z => C (n z))).1 u.2 _) fun i => t i - t 0)
      ring
    have := DFunLike.congr_fun (ar V (MonoidHom.mk' (fun g => ofAdd (J (m g) Ψ)) fun x y => (jc _ _ _).trans (by rw [aV x x.2]; rfl))
      (continuous_of_isLocallyConstant_toZModPow₂ _ fun k => (congrArg IsLocallyConstant (funext fun x : V => (hJ _ (ms x) Ψ).1 k)).mpr ((lc k (reduceContinuousFunction Ψ.2 k)).comp_continuous continuous_subtype_val)) fun σ x u => by
        have := jc σ (σ⁻¹ * x * σ) Ψ
        rw [j0 _ u, ← mul_assoc, mul_inv_cancel_left, jc, aV x x.2] at this
        exact show J (m x) Ψ = 0 by simpa using this) ⟨v, u, (Subgroup.mem_iInf (S := fun z => C (n z))).2 fun z => by simp [C, e]⟩
    rw [(hJ _ (ms _) _).1, show reduceContinuousFunction (enL φ).2 k' = reduceContinuousFunction Ψ.2 k' from LocallyConstant.ext fun t => Eq.symm ((c2 _ _).trans
      (congrArg (fun z : ZMod _ => toZModPow k' ((z.val : ℕ) : ℤ_[p])) (hM _ t fun i => by simp))), ← (hJ _ (ms _) _).1]
    exact congrArg _ this
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  obtain ⟨n, n0, -, u⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := U.toSubgroup) Subgroup.index_ne_zero_of_finite d
  replace di : ¬ IsOfFinOrder (χ (d ^ n)) := fun h => di ((map_pow χ d n ▸ h).of_pow n0.ne')
  replace dD := pow_mem dD n
  generalize d ^ n = d at u di dD
  have v1 : χ (d * g * d⁻¹ * g⁻¹) = 1 := by simp [hg]
  have v2 : d * g * d⁻¹ * g⁻¹ ∈ U := ⟨by simp [C, v1], by
    have := congrArg (toZModPow M) (kk (d * g * d⁻¹ * g⁻¹) (g * d))
    rw [show d * g * d⁻¹ * g⁻¹ * (g * d) = d * g by group, kk, kk g, uM d u, v1, hg] at this
    simpa [u.2] using this⟩
  have := jc (d * g * d⁻¹ * g⁻¹) (g * d) (enL φ)
  rw [show d * g * d⁻¹ * g⁻¹ * (g * d) = d * g by group, A _ v2 v1, aL _ v2, v1, jc, jc, j0 d dD, j0 d dD, aL d u, (hJ _ (ms _) _).2] at this
  rw [← reduction_lift_eq φ, ← (hJ _ (ms _) _).1, not_not.1 fun z : J (m g) (enL φ) ≠ 0 => di (isOfFinOrder_iff_pow_eq_one.2 ⟨_, j.succ_pos, Units.ext (mul_right_cancel₀ z (by simpa using this))⟩), map_zero]
end ProPGrothendieck.FourPuncturedLine
