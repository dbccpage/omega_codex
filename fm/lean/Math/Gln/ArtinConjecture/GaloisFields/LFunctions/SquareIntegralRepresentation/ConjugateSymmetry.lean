import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.SeriesProperties
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places

set_option linter.unusedSectionVars false
variable {P : Places}

theorem bar_of_split {p : P.P} (h : P.split p.1.1) : bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ := dif_pos h

theorem bar_of_not {p : P.P} (h : ¬ P.split p.1.1) : bar p = p := dif_neg h

theorem bar_bar (p : P.P) : bar (bar p) = p := by
  by_cases h : P.split p.1.1
  · rw [bar_of_split h, bar_of_split (show P.split (⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ : P.P).1.1 from h)]
    apply Subtype.ext
    simp
  · rw [bar_of_not h, bar_of_not h]

theorem place_bar₂ (p : P.P) : pl (bar p) = pl p := by
  by_cases h : P.split p.1.1
  · rw [bar_of_split h]; rfl
  · rw [bar_of_not h]

theorem deg_bar (p : P.P) : deg (bar p) = deg p := by
  by_cases h : P.split p.1.1
  · rw [bar_of_split h]; rfl
  · rw [bar_of_not h]

theorem norm_bar₃ (p : P.P) : nm (bar p) = nm p := by
  simp only [nm, place_bar₂, deg_bar]

def barEquiv₃ : P.P ≃ P.P := ⟨bar, bar, bar_bar, bar_bar⟩

def monomialCompBar (μ : P.P →₀ ℕ) : P.P →₀ ℕ := Finsupp.equivMapDomain barEquiv₃ μ

theorem monomialCompBar_apply (μ : P.P →₀ ℕ) (p : P.P) : monomialCompBar μ p = μ (bar p) := rfl

theorem mbar_mbar_eq_self (μ : P.P →₀ ℕ) : monomialCompBar (monomialCompBar μ) = μ := by
  ext p; simp [monomialCompBar_apply, bar_bar]

theorem monomialCompBar_add (μ ν : P.P →₀ ℕ) : monomialCompBar (μ + ν) = monomialCompBar μ + monomialCompBar ν := by
  ext p; simp [monomialCompBar_apply]

theorem monomialCompBar_zero : monomialCompBar (0 : P.P →₀ ℕ) = 0 := by ext p; simp [monomialCompBar_apply]

theorem monomialCompBar_eq_zero (μ : P.P →₀ ℕ) : monomialCompBar μ = 0 ↔ μ = 0 := by
  constructor
  · intro h; rw [← mbar_mbar_eq_self μ, h, monomialCompBar_zero]
  · intro h; rw [h, monomialCompBar_zero]

theorem monomialCompBar_single (p : P.P) (k : ℕ) : monomialCompBar (Finsupp.single p k) = Finsupp.single (bar p) k := by
  simp [monomialCompBar, barEquiv₃]

theorem eq_of_mbar_eq {μ ν : P.P →₀ ℕ} (h : monomialCompBar μ = monomialCompBar ν) : μ = ν := by
  rw [← mbar_mbar_eq_self μ, h, mbar_mbar_eq_self]

theorem mono_mbar_eq_mono_comp_bar (a : P.P → ℂ) (μ : P.P →₀ ℕ) : mono a (monomialCompBar μ) = mono (fun p => a (bar p)) μ := by
  simp [mono, monomialCompBar, barEquiv₃]

theorem len_mbar_eq (μ : P.P →₀ ℕ) : len (monomialCompBar μ) = len μ := by
  simp [len, monomialCompBar, barEquiv₃, norm_bar₃]

theorem fact_mbar_eq (μ : P.P →₀ ℕ) : fact (monomialCompBar μ) = fact μ := by
  simp [fact, monomialCompBar, barEquiv₃]

theorem sum_exponents_mbar (μ : P.P →₀ ℕ) : (monomialCompBar μ).sum (fun _ k => k) = μ.sum (fun _ k => k) := by
  simp [monomialCompBar, barEquiv₃]

theorem mbar_le_mbar {μ ν : P.P →₀ ℕ} (h : μ ≤ ν) : monomialCompBar μ ≤ monomialCompBar ν := fun p => by
  simp only [monomialCompBar_apply]; exact h _

def cs (Φ : MvPowerSeries P.P ℂ) : MvPowerSeries P.P ℂ := fun μ => conj (MvPowerSeries.coeff (monomialCompBar μ) Φ)

theorem coeff_cs (Φ : MvPowerSeries P.P ℂ) (μ : P.P →₀ ℕ) :
    MvPowerSeries.coeff μ (cs Φ) = conj (MvPowerSeries.coeff (monomialCompBar μ) Φ) := rfl

theorem cs_add (Φ Ψ : MvPowerSeries P.P ℂ) : cs (Φ + Ψ) = cs Φ + cs Ψ := by
  ext μ; rw [map_add, coeff_cs, coeff_cs, coeff_cs, map_add, map_add]

theorem cs_sub (Φ Ψ : MvPowerSeries P.P ℂ) : cs (Φ - Ψ) = cs Φ - cs Ψ := by
  ext μ; rw [map_sub, coeff_cs, coeff_cs, coeff_cs, map_sub, map_sub]

theorem cs_smul (c : ℂ) (Φ : MvPowerSeries P.P ℂ) : cs (c • Φ) = conj c • cs Φ := by
  ext μ; simp only [MvPowerSeries.coeff_smul, coeff_cs, map_mul]

theorem cs_mul (Φ Ψ : MvPowerSeries P.P ℂ) : cs (Φ * Ψ) = cs Φ * cs Ψ := by
  ext μ
  rw [coeff_cs, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]
  refine Finset.sum_nbij' (fun x => (monomialCompBar x.1, monomialCompBar x.2)) (fun x => (monomialCompBar x.1, monomialCompBar x.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← monomialCompBar_add, hx, mbar_mbar_eq_self]
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← monomialCompBar_add, hx]
  · intro x _; dsimp only; rw [mbar_mbar_eq_self, mbar_mbar_eq_self]
  · intro x _; dsimp only; rw [mbar_mbar_eq_self, mbar_mbar_eq_self]
  · intro x _
    simp only [coeff_cs, map_mul, mbar_mbar_eq_self]

theorem cs_one : cs (1 : MvPowerSeries P.P ℂ) = 1 := by
  ext μ
  rw [coeff_cs, MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
  by_cases h : μ = 0
  · simp [h, monomialCompBar_zero]
  · have : monomialCompBar μ ≠ 0 := fun e => h ((monomialCompBar_eq_zero μ).mp e)
    simp [h, this]

theorem cs_pow (Φ : MvPowerSeries P.P ℂ) (k : ℕ) : cs (Φ ^ k) = cs Φ ^ k := by
  induction k with
  | zero => simp [cs_one]
  | succ k ih => rw [pow_succ, cs_mul, ih, pow_succ]

theorem cs_mexp_eq_mexp_cs (L : MvPowerSeries P.P ℂ) : cs (powerSeriesExp L) = powerSeriesExp (cs L) := by
  ext μ
  rw [coeff_cs]
  show conj (∑ k ∈ Finset.range ((monomialCompBar μ).sum (fun _ k => k) + 1), ((k.factorial : ℂ)⁻¹) •
      MvPowerSeries.coeff (monomialCompBar μ) (L ^ k)) =
    ∑ k ∈ Finset.range (μ.sum (fun _ k => k) + 1), ((k.factorial : ℂ)⁻¹) • MvPowerSeries.coeff μ (cs L ^ k)
  rw [sum_exponents_mbar, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← cs_pow, coeff_cs, smul_eq_mul, smul_eq_mul, map_mul, map_inv₀, map_natCast]

theorem coeff_lin_single (l : P.P → ℂ) (p : P.P) : MvPowerSeries.coeff (Finsupp.single p 1) (lin l) = l p := by
  show (∑ q ∈ (Finsupp.single p 1).support, if Finsupp.single p 1 = Finsupp.single q 1 then l q else 0) = l p
  rw [Finsupp.support_single p one_ne_zero, Finset.sum_singleton, if_pos rfl]

theorem coeff_lin_not (l : P.P → ℂ) (μ : P.P →₀ ℕ) (h : ∀ p, μ ≠ Finsupp.single p 1) :
    MvPowerSeries.coeff μ (lin l) = 0 :=
  Finset.sum_eq_zero fun p _ => if_neg (h p)

theorem cs_lin (l : P.P → ℂ) : cs (lin l) = lin (fun p => conj (l (bar p))) := by
  ext μ
  rw [coeff_cs]
  by_cases h : ∃ p, μ = Finsupp.single p 1
  · obtain ⟨p, rfl⟩ := h
    rw [monomialCompBar_single, coeff_lin_single, coeff_lin_single]
  · push Not at h
    have h' : ∀ q, monomialCompBar μ ≠ Finsupp.single q 1 := by
      intro q e
      apply h (bar q)
      rw [← mbar_mbar_eq_self μ, e, monomialCompBar_single]
    rw [coeff_lin_not _ _ h', coeff_lin_not _ _ h, map_zero]

theorem cs_quad : cs (quad : MvPowerSeries P.P ℂ) = quad := by
  ext μ
  rw [coeff_cs]
  show conj (∑ p ∈ (monomialCompBar μ).support, if monomialCompBar μ = Finsupp.single p 1 + Finsupp.single (bar p) 1 then (1 : ℂ) else 0) =
    ∑ p ∈ μ.support, if μ = Finsupp.single p 1 + Finsupp.single (bar p) 1 then (1 : ℂ) else 0
  rw [map_sum]
  refine Finset.sum_nbij' bar bar ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finsupp.mem_support_iff, monomialCompBar_apply] at hp ⊢
    exact hp
  · intro p hp
    simp only [Finsupp.mem_support_iff, monomialCompBar_apply, bar_bar] at hp ⊢
    exact hp
  · intro p _; exact bar_bar p
  · intro p _; exact bar_bar p
  · intro p _
    have : (monomialCompBar μ = Finsupp.single p 1 + Finsupp.single (bar p) 1) ↔
        (μ = Finsupp.single (bar p) 1 + Finsupp.single (bar (bar p)) 1) := by
      rw [bar_bar]
      constructor
      · intro e; rw [← mbar_mbar_eq_self μ, e, monomialCompBar_add, monomialCompBar_single, monomialCompBar_single, bar_bar, add_comm]
      · intro e; rw [e, monomialCompBar_add, monomialCompBar_single, monomialCompBar_single, bar_bar, add_comm]
    by_cases hc : monomialCompBar μ = Finsupp.single p 1 + Finsupp.single (bar p) 1
    · rw [if_pos hc, if_pos (this.mp hc), map_one]
    · rw [if_neg hc, if_neg (fun e => hc (this.mpr e)), map_zero]

theorem cs_quadraticExpSeries (l : P.P → ℂ) (hl : ∀ p, l (bar p) = conj (l p)) : cs (QuadraticExpSeries l) = QuadraticExpSeries l := by
  unfold QuadraticExpSeries
  rw [cs_mexp_eq_mexp_cs, cs_sub, cs_lin, cs_smul, cs_quad]
  congr 3
  · funext p; rw [hl, Complex.conj_conj]
  · simp [map_ofNat]

theorem coeff_mbar_quadraticExpSeries (l : P.P → ℂ) (hl : ∀ p, l (bar p) = conj (l p)) (μ : P.P →₀ ℕ) :
    MvPowerSeries.coeff (monomialCompBar μ) (QuadraticExpSeries l) = conj (MvPowerSeries.coeff μ (QuadraticExpSeries l)) := by
  have := congrArg (MvPowerSeries.coeff μ) (cs_quadraticExpSeries l hl)
  rw [coeff_cs] at this
  rw [← this, Complex.conj_conj]

end ArtinGaloisProofs.A6Flat
