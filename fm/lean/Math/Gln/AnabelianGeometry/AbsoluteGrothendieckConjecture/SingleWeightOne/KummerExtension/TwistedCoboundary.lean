import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.Main

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

namespace AbsoluteGrothendieck.MultivariableSenOperator.Inst

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem padicInertia_smul_algebraMap (σ : padicInertiaSubgroup p) (q : ℚ_[p]) :
    σ • algebraMap ℚ_[p] ℂ_[p] q = algebraMap ℚ_[p] ℂ_[p] q :=
  padicAbsGalois_smul_algebraMap (p := p) (σ : padicAbsGaloisGroup p) q

theorem padicInertia_smul_sum₂ (σ : padicInertiaSubgroup p) {ι : Type*} (s : Finset ι) (f : ι → ℂ_[p]) :
    σ • ∑ i ∈ s, f i = ∑ i ∈ s, σ • f i :=
  map_sum (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) f s

theorem padicInertia_smul_neg (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ • (-x) = -(σ • x) :=
  map_neg (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x

theorem twisted_coboundary_of_zero_on_open (d : padicInertiaSubgroup p → ℂ_[p])
    (hd : ∀ σ τ, d (σ * τ) = d σ + (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • d τ)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (h0 : ∀ σ ∈ H, d σ = 0) :
    ∃ y : ℂ_[p], ∀ σ, d σ = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • y - y := by
  have : Finite (padicInertiaSubgroup p ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  have : Fintype (padicInertiaSubgroup p ⧸ H) := Fintype.ofFinite _
  set S : ℂ_[p] := ∑ x : padicInertiaSubgroup p ⧸ H, d x.out with hS
  set n : ℕ := Fintype.card (padicInertiaSubgroup p ⧸ H) with hn
  have hn0 : (n : ℂ_[p]) ≠ 0 := by
    have : 0 < n := Fintype.card_pos
    exact_mod_cast this.ne'
  refine ⟨-((n : ℂ_[p])⁻¹ * S), fun σ => ?_⟩
  have hrep : ∀ x : padicInertiaSubgroup p ⧸ H, d (σ * x.out) = d (σ • x).out := by
    intro x
    have hq : (QuotientGroup.mk (σ * x.out) : padicInertiaSubgroup p ⧸ H) = σ • x := by
      conv_rhs => rw [← QuotientGroup.out_eq' x]
      rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    have hmem : ((σ • x).out)⁻¹ * (σ * x.out) ∈ H :=
      QuotientGroup.eq.1 (by rw [QuotientGroup.out_eq', hq])
    have e : σ * x.out = (σ • x).out * (((σ • x).out)⁻¹ * (σ * x.out)) := by group
    rw [e, hd _ (((σ • x).out)⁻¹ * (σ * x.out)), h0 _ hmem, padicInertiaSubgroup_smul_zero, mul_zero, add_zero]
  have hsum : ∑ x : padicInertiaSubgroup p ⧸ H, d (σ * x.out) = S := by
    rw [Finset.sum_congr rfl (fun x _ => hrep x)]
    exact Equiv.sum_comp (MulAction.toPerm σ) (fun x : padicInertiaSubgroup p ⧸ H => d x.out)
  have hsum2 : ∑ x : padicInertiaSubgroup p ⧸ H, d (σ * x.out) =
      (n : ℂ_[p]) * d σ + (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • S := by
    simp only [hd]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      hS, padicInertia_smul_sum₂]
  have key : (n : ℂ_[p]) * d σ = S - (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • S := by
    linear_combination hsum2.symm.trans hsum
  have hσS : σ • ((n : ℂ_[p])⁻¹ * S) = (n : ℂ_[p])⁻¹ * σ • S := by
    show galoisExtendCompletion (σ : padicAbsGaloisGroup p) _ = _ * galoisExtendCompletion (σ : padicAbsGaloisGroup p) _
    rw [map_mul, map_inv₀, map_natCast]
  calc d σ = (n : ℂ_[p])⁻¹ * ((n : ℂ_[p]) * d σ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    _ = _ := by rw [key, padicInertia_smul_neg, hσS]; ring

theorem twisted_coboundary_of_open_subgroup (e : padicInertiaSubgroup p → ℂ_[p])
    (he : ∀ σ τ, e (σ * τ) = e σ + (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • e τ)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (δ₀ : ℂ_[p])
    (h0 : ∀ σ ∈ H, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • δ₀ - δ₀ = e σ) :
    ∃ δ : ℂ_[p], ∀ σ, (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • δ - δ = e σ := by
  obtain ⟨y, hy⟩ := twisted_coboundary_of_zero_on_open
    (fun σ => e σ - ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • δ₀ - δ₀)) (by
      intro σ τ
      simp only [he, inertiaCyclotomicCharVal_mul, map_mul, smul_mul_grp, padicInertiaSubgroup_smul_sub, padicInertiaSubgroup_smul_mul,
        padicInertiaSubgroup_smul_padicInt_coe]
      ring) H hH (fun σ hσ => by simp only [h0 σ hσ, sub_self])
  refine ⟨δ₀ + y, fun σ => ?_⟩
  have := hy σ
  rw [padicInertiaSubgroup_smul_add]
  linear_combination -this

end AbsoluteGrothendieck.MultivariableSenOperator.Inst
