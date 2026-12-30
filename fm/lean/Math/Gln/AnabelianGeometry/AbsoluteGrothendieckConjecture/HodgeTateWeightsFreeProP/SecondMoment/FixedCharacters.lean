import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.TorsionPointStabilizer

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B Filter Topology Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def coordinateExponentHom {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ} (n : ℕ)
    (f : Fin d → V → ℤ_[p]) (hf : ∀ l, IsContinuousPadicAddHom p (f l)) :
    V →* Multiplicative (Fin d → ZMod (p ^ n)) where
  toFun w := Multiplicative.ofAdd fun l => PadicInt.toZModPow n (f l w)
  map_one' := by
    have h0 : ∀ l, f l 1 = 0 := fun l => by
      have := (hf l).2 1 1
      rw [mul_one] at this
      linear_combination -this
    simp [h0]
    rfl
  map_mul' x y := by
    rw [← ofAdd_add]
    congr 1
    funext l
    rw [(hf l).2 x y, map_add, Pi.add_apply]

theorem coordinateExponentHom_lc {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    (n : ℕ) (f : Fin d → V → ℤ_[p]) (hf : ∀ l, IsContinuousPadicAddHom p (f l)) :
    IsLocallyConstant (coordinateExponentHom p n f hf) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun w => ?_
  have h : ∀ l, ∀ᶠ w' in 𝓝 w, PadicInt.toZModPow n (f l w') = PadicInt.toZModPow n (f l w) :=
    fun l => (IsLocallyConstant.iff_eventually_eq _).1
      ((toZModPow_isLocallyConstant p n).comp_continuous (hf l).1) w
  filter_upwards [Filter.eventually_all.2 h] with w' hw'
  show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
  congr 1
  funext l
  exact hw' l

theorem basisExponentHom_eq_coordinateExponentHom {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    {g : Fin d → V} (hF : IsFreeProPBasis p V d g) (n : ℕ) (f : Fin d → V → ℤ_[p])
    (hf : ∀ l, IsContinuousPadicAddHom p (f l)) (hfg : ∀ l i, f l (g i) = if i = l then 1 else 0) :
    basisExponentHom p hF n = coordinateExponentHom p n f hf := by
  classical
  refine (hF _ (isPGroup_exp p n d) (fun i => Multiplicative.ofAdd (Pi.single i 1))).unique
    (basisExponentHom_spec p hF n) ⟨coordinateExponentHom_lc p n f hf, fun i => ?_⟩
  show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
  congr 1
  funext l
  rw [hfg l i]
  by_cases h : i = l
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), map_zero]

theorem char_action_eq_of_matrixCongrOneModPow {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) {V : Subgroup F} {d : ℕ} {g : Fin d → V} (hF : IsFreeProPBasis p V d g)
    (n : ℕ) (ψ : PPowerTorsionChars p V n) (σ : H0) (hKσ : ∀ u : F, ρ σ u ∈ V ↔ u ∈ V)
    (hcσ : Continuous fun u : F => ρ σ u)
    (f : Fin d → V → ℤ_[p]) (hf : ∀ l, IsContinuousPadicAddHom p (f l))
    (hfg : ∀ l i, f l (g i) = if i = l then 1 else 0)
    (a : Matrix (Fin d) (Fin d) ℤ_[p])
    (ha : ∀ l i, f l ⟨ρ σ (g i : F), (hKσ (g i : F)).2 (g i).2⟩ = ∑ j, a i j * f l (g j))
    (hfix : matrixCongrOneModPow p n a) :
    ∀ (v : V) (h : ρ σ (v : F) ∈ V), (ψ.1 ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = ψ.1 v := by
  classical
  let α : V →* V :=
    { toFun := fun w => ⟨ρ σ (w : F), (hKσ (w : F)).2 w.2⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp }
  have hαc : Continuous α := (hcσ.comp continuous_subtype_val).subtype_mk _
  have hAB := basisExponentHom_eq_coordinateExponentHom p hF n f hf hfg
  have hAg : ∀ i, basisExponentHom p hF n (α (g i)) = basisExponentHom p hF n (g i) := fun i => by
    rw [hAB]
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1
    funext l
    show PadicInt.toZModPow n (f l ⟨ρ σ (g i : F), _⟩) = PadicInt.toZModPow n (f l (g i))
    rw [ha l i]
    simp only [hfg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h1 : PadicInt.toZModPow n (a i l - (1 : Matrix (Fin d) (Fin d) ℤ_[p]) i l) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact Ideal.mem_span_singleton.2 (hfix i l)
    rw [map_sub, sub_eq_zero, Matrix.one_apply] at h1
    rw [h1]
  let ψ' : V →* ℂ_[p]ˣ := ψ.1.comp α
  have hψ'lc : IsLocallyConstant ψ' := ψ.2.1.comp_continuous hαc
  have hψ'pow : ∀ w, ψ' w ^ (p ^ n) = 1 := fun w => ψ.2.2 (α w)
  have hψ'g : ∀ j, (ψ' (g j) : ℂ_[p]) = ψ.1 (g j) := fun j => by
    show (ψ.1 (α (g j)) : ℂ_[p]) = _
    rw [char_eq_prod_pow_basisExponentHom p hF n ψ.1 ψ.2.1 ψ.2.2 (α (g j)), hAg j,
      ← char_eq_prod_pow_basisExponentHom p hF n ψ.1 ψ.2.1 ψ.2.2 (g j)]
  intro v h
  have e : (⟨ρ σ (v : F), h⟩ : V) = α v := rfl
  rw [e]
  show (ψ' v : ℂ_[p]) = _
  rw [char_eq_prod_pow_basisExponentHom p hF n ψ' hψ'lc hψ'pow v, char_eq_prod_pow_basisExponentHom p hF n ψ.1 ψ.2.1 ψ.2.2 v]
  simp only [hψ'g]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
