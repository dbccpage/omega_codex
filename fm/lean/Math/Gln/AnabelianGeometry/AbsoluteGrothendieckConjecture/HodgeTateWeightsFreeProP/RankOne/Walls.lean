import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.LineWeight

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

theorem crossedHom_apply_one_eq_zero {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : φ ∈ crossedHomSubmodule p ⊤ ψ) : φ 1 = 0 := by
  have h := hφ.2 1 1
  rw [mul_one, map_one, Units.val_one, one_mul] at h
  linear_combination -h

theorem crossedHom_conj_of_char_eq_one {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : φ ∈ crossedHomSubmodule p ⊤ ψ) (g w : (⊤ : Subgroup F)) (hw : ψ w = 1) :
    φ (g * w * g⁻¹) = ψ g * φ w := by
  have h1 := hφ.2 (g * w) g⁻¹
  have h2 := hφ.2 g w
  have h3 := hφ.2 g g⁻¹
  rw [mul_inv_cancel, crossedHom_apply_one_eq_zero hφ] at h3
  have hψgw : ((ψ (g * w) : ℂ_[p]ˣ) : ℂ_[p]) = ψ g := by rw [map_mul, hw, mul_one]
  rw [hψgw] at h1
  linear_combination h1 + h2 - h3

theorem crossedHom_pow_of_char_eq_one {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} {φ : (⊤ : Subgroup F) → ℂ_[p]}
    (hφ : φ ∈ crossedHomSubmodule p ⊤ ψ) (u : (⊤ : Subgroup F)) (hu : ψ u = 1) (n : ℕ) :
    φ (u ^ n) = n * φ u := by
  induction n with
  | zero => simp [crossedHom_apply_one_eq_zero hφ]
  | succ n ih =>
    rw [pow_succ, hφ.2, ih, map_pow, hu, one_pow, Units.val_one, one_mul]
    push_cast
    ring

theorem crossedHom_cusp_marking_of_char_eq_one {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ)
    {φ : (⊤ : Subgroup F) → ℂ_[p]} (hφ : φ ∈ crossedHomSubmodule p ⊤ ψ) (e : Multiplicative ℤ_[p] →* F)
    (he : Continuous e) {xc : F} (he1 : e (Multiplicative.ofAdd 1) = xc)
    (hu : ψ (toTopSubgroup xc) = 1) (a : ℤ_[p]) :
    ψ (toTopSubgroup (e (Multiplicative.ofAdd a))) = 1 ∧
      φ (toTopSubgroup (e (Multiplicative.ofAdd a))) = padicIntToPadicComplex p a * φ (toTopSubgroup xc) := by
  have hE : Continuous fun a : ℤ_[p] => toTopSubgroup (e (Multiplicative.ofAdd a)) :=
    (he.comp continuous_ofAdd).subtype_mk (fun a => Subgroup.mem_top _)
  have hnat : ∀ n : ℕ, toTopSubgroup (e (Multiplicative.ofAdd (n : ℤ_[p]))) = (toTopSubgroup xc) ^ n := by
    intro n
    apply Subtype.ext
    have : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
      rw [← ofAdd_nsmul, nsmul_one]
    simp only [toTopSubgroup, SubgroupClass.coe_pow, this, map_pow, he1]
  have h1 : (fun a : ℤ_[p] => ((ψ (toTopSubgroup (e (Multiplicative.ofAdd a))) : ℂ_[p]ˣ) : ℂ_[p])) =
      fun _ => 1 := by
    refine PadicInt.denseRange_natCast.equalizer
      (Units.continuous_val.comp (hψ.1.continuous.comp hE)) continuous_const ?_
    funext n
    simp only [Function.comp_apply, hnat, map_pow, hu, one_pow, Units.val_one]
  have h2 : (fun a : ℤ_[p] => φ (toTopSubgroup (e (Multiplicative.ofAdd a)))) =
      fun a => padicIntToPadicComplex p a * φ (toTopSubgroup xc) := by
    refine PadicInt.denseRange_natCast.equalizer (hφ.1.comp hE)
      ((rankOneBaseCp p).ι_cont.mul continuous_const) ?_
    funext n
    simp only [Function.comp_apply, hnat, crossedHom_pow_of_char_eq_one hφ _ hu, map_natCast]
  refine ⟨Units.ext (congrFun h1 a), congrFun h2 a⟩

theorem factor_pow_eq_cyclotomicChar_pow_on_wall {H0 : Subgroup (padicInertiaSubgroup p)} {x y : F} {ρ : H0 →* MulAut F}
    (hD : crossedHomDeterminedOnGenerators p F x y) (hM : isCuspMarkedAction p H0 F ρ x y)
    {ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ} (hψ : IsPPowerOrderChar p ⊤ ψ) (hne : ψ ≠ 1)
    (i : Fin 3) (hi : ψ (toTopSubgroup (threeCusps x y i)) = 1)
    {φ : (⊤ : Subgroup F) → ℂ_[p]} {H : Subgroup (padicInertiaSubgroup p)} {c : padicInertiaSubgroup p → ℂ_[p]}
    (hL : isCrossedHomLine p ρ ψ φ H c) :
    ∃ G' : Subgroup (padicInertiaSubgroup p), IsOpen (G' : Set (padicInertiaSubgroup p)) ∧ G' ≤ H ∧ ∃ m : ℕ,
      ∀ σ ∈ G', c σ ^ (p ^ m) = padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ) ^ (p ^ m) := by
  obtain ⟨hφZ, hφB, -, ⟨G0, hG0, hfix⟩, hHo, hHH0, -, hline⟩ := hL
  obtain ⟨n, hn⟩ := hψ.2
  have hu0 : φ (toTopSubgroup (threeCusps x y i)) ≠ 0 := by
    intro h0
    apply hφB
    refine mem_coboundary_of_coboundaryKillingForm_eq_zero hD hψ hne hφZ ?_
    simp only [coboundaryKillingForm]
    fin_cases i
    · simp only [threeCusps, Fin.zero_eta, Matrix.cons_val_zero] at hi h0
      rw [hi, h0, Units.val_one]
      ring
    · simp only [threeCusps, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hi h0
      rw [hi, h0, Units.val_one]
      ring
    · simp only [threeCusps, Fin.reduceFinMk, Matrix.cons_val] at hi h0
      have hz : toTopSubgroup (x * y)⁻¹ = (toTopSubgroup x * toTopSubgroup y)⁻¹ := rfl
      rw [hz] at hi h0
      have hxy : ψ (toTopSubgroup x * toTopSubgroup y) = 1 := by
        rw [map_inv, inv_eq_one] at hi
        exact hi
      have e2 : ((ψ (toTopSubgroup x) : ℂ_[p]ˣ) : ℂ_[p]) * ψ (toTopSubgroup y) = 1 := by
        rw [← Units.val_mul, ← map_mul, hxy, Units.val_one]
      have e0 := hφZ.2 (toTopSubgroup x * toTopSubgroup y) (toTopSubgroup x * toTopSubgroup y)⁻¹
      rw [mul_inv_cancel, crossedHom_apply_one_eq_zero hφZ, h0, mul_zero, add_zero] at e0
      have e1 := hφZ.2 (toTopSubgroup x) (toTopSubgroup y)
      rw [← e0] at e1
      linear_combination -(((ψ (toTopSubgroup y) : ℂ_[p]ˣ) : ℂ_[p]) - 1) * e1 -
        φ (toTopSubgroup y) * e2
  obtain ⟨e, he, he1, hρe⟩ := hM i
  refine ⟨H ⊓ G0, ?_, inf_le_left, n, ?_⟩
  · rw [Subgroup.coe_inf]
    exact hHo.inter hG0
  intro σ hσ
  rw [Subgroup.mem_inf] at hσ
  obtain ⟨hσH, hσ0⟩ := hσ
  obtain ⟨g, hg⟩ := hρe ⟨σ, hHH0 hσH⟩
  obtain ⟨hψe, hφe⟩ := crossedHom_cusp_marking_of_char_eq_one hψ hφZ e he he1 hi (inertiaCyclotomicCharVal p σ)
  have htop : toTopSubgroup (ρ ⟨σ, hHH0 hσH⟩ (threeCusps x y i)) =
      toTopSubgroup g * toTopSubgroup (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ))) * (toTopSubgroup g)⁻¹ := by
    apply Subtype.ext
    simp only [toTopSubgroup, Subgroup.coe_mul, Subgroup.coe_inv]
    exact hg
  have hval : φ (toTopSubgroup (ρ ⟨σ, hHH0 hσH⟩ (threeCusps x y i))) =
      ψ (toTopSubgroup g) * (padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ) * φ (toTopSubgroup (threeCusps x y i))) := by
    rw [htop, crossedHom_conj_of_char_eq_one hφZ _ _ hψe, hφe]
  obtain ⟨l, hl⟩ := (mem_coboundarySubmodule_top_iff ψ _).1 (hline ⟨σ, hHH0 hσH⟩ hσH)
  have h1 := congrFun hl (toTopSubgroup (threeCusps x y i))
  simp only [Pi.smul_apply, smul_eq_mul, hi, Units.val_one, sub_self, mul_zero] at h1
  have h1' : φ (toTopSubgroup (ρ ⟨σ, hHH0 hσH⟩ (threeCusps x y i))) =
      c σ * φ (toTopSubgroup (threeCusps x y i)) := by
    rw [← hfix σ hσ0 (toTopSubgroup (threeCusps x y i))]
    linear_combination -h1
  have hc : c σ = ψ (toTopSubgroup g) * padicIntToPadicComplex p (inertiaCyclotomicCharVal p σ) := by
    rw [hval] at h1'
    apply mul_right_cancel₀ hu0
    linear_combination -h1'
  rw [hc, mul_pow, ← Units.val_pow_eq_pow_val, hn, Units.val_one, one_mul]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
