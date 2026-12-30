import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.AlmostInvariantBound.TateBoundPolynomials

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.R MvPolynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def trivialAtLevel (S : W4Base p Cp G) (ν : ℕ) (σ : G) : Prop :=
  (∀ v j, ‖(latticeRepresentation S σ v - v) j‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) ∧
    ‖(S.chi σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ))

def tateBoundOnField (S : W4Base p Cp G) (F : Subfield Cp) (H : Subgroup G) (i : ℕ) (cT : ℝ) : Prop :=
  ∀ (ν : ℕ) (x : Cp), x ∈ F → ∀ δ : ℝ,
    (∀ σ ∈ H, trivialAtLevel S ν σ → ‖S.ι (S.chi σ : ℤ_[p]) ^ i * σ • x - x‖ ≤ δ) →
    ‖x‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * δ

theorem trivialAtLevel_one (S : W4Base p Cp G) (ν : ℕ) : trivialAtLevel S ν 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun v j => ?_, ?_⟩
  · rw [map_one]; simp only [LinearEquiv.coe_one, id_eq, sub_self, Pi.zero_apply, norm_zero]
    exact (zpow_pos hp0 _).le
  · rw [map_one, Units.val_one, sub_self, norm_zero]; exact (zpow_pos hp0 _).le

theorem eval_map_toRingHom_eq_smul {τ : Type} (σ : G) (t : τ → Cp) (ht : ∀ j, σ • t j = t j) (P : MvPolynomial τ Cp) :
    eval t (map (MulSemiringAction.toRingHom G Cp σ) P) = σ • eval t P := by
  have h := map_eval (MulSemiringAction.toRingHom G Cp σ) t P
  have h2 : (⇑(MulSemiringAction.toRingHom G Cp σ) ∘ t) = t := funext fun j => ht j
  rw [h2] at h
  exact h.symm

theorem eval_memC (S : W4Base p Cp G) {τ : Type} [Fintype τ] (t : τ → Cp)
    (ht : ∀ j, t j ∈ S.C) {P : MvPolynomial τ Cp} (hP : P ∈ coeffSubringPoly S τ) : eval t P ∈ S.C := by
  rw [eval_eq]
  exact sum_mem fun u _ => mul_mem (hP u) (prod_mem fun j _ => pow_mem (ht j) _)

theorem eq_and_eq_of_mul_eq_of_le {a b A B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B)
    (hApos : 0 < A) (hBpos : 0 < B) (h : a * b = A * B) : a = A ∧ b = B := by
  constructor
  · by_contra hne
    have hlt := lt_of_le_of_ne hA hne
    have : a * b < A * B := calc a * b ≤ a * B := mul_le_mul_of_nonneg_left hB ha
      _ < A * B := mul_lt_mul_of_pos_right hlt hBpos
    linarith
  · by_contra hne
    have hlt := lt_of_le_of_ne hB hne
    have : a * b < A * B := calc a * b ≤ A * b := mul_le_mul_of_nonneg_right hA hb
      _ < A * B := mul_lt_mul_of_pos_left hlt hApos
    linarith

theorem exists_tateBoundOnField_of_tateBoundCyclotomicPow (S : W4Base p Cp G) (hB : admissibleBase S) (hTBi : tateBoundCyclotomicPow S)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) (i : ℕ) (hi : 1 ≤ i) :
    ∃ cT : ℝ, tateBoundOnField S S.F' H i cT := by
  obtain ⟨cT, hcT⟩ := hTBi H hH i hi
  refine ⟨cT, fun ν x hx δ hδ => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set K := (p : ℝ) ^ ((ν : ℝ) + cT) with hKdef
  have hK : 0 < K := Real.rpow_pos_of_pos hp0 _
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 1 H.one_mem (trivialAtLevel_one S ν))
  have hlam : ∀ σ : G, ‖S.ι (S.chi σ : ℤ_[p]) ^ i‖ = 1 := fun σ => by
    rw [norm_pow, iota_unit, one_pow]
  have hlamC : ∀ σ : G, S.ι (S.chi σ : ℤ_[p]) ^ i ∈ S.C := fun σ => pow_mem (iota_memC S _) _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε / (K + 1) with hη
  have hηpos : 0 < η := div_pos hε (by linarith)
  have hKη : K * η + η = ε := by rw [hη]; field_simp
  obtain ⟨P, Q, hPC, hQC, hQ0, hclose⟩ := hB.closure_generated x hx η hηpos
  have hPC' : P ∈ coeffSubringPoly S (Fin (S.d + 1)) := hPC
  have hQC' : Q ∈ coeffSubringPoly S (Fin (S.d + 1)) := hQC
  set pp := eval S.ta P with hpp
  set qq := eval S.ta Q with hqq
  set y := pp / qq with hy
  have hgoal : ∀ A : ℝ, A ≤ K * max δ η → ‖x‖ ≤ max η A → ‖x‖ ≤ K * δ + ε := by
    intro A hA hx'
    have h1 : K * max δ η ≤ K * δ + K * η :=
      (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg hδ0 hηpos.le) hK.le).trans (by rw [mul_add])
    refine hx'.trans (max_le ?_ ?_)
    · nlinarith
    · linarith
  by_cases hpp0 : pp = 0
  · have : y = 0 := by rw [hy, hpp0, zero_div]
    rw [this, sub_zero] at hclose
    exact hgoal 0 (mul_nonneg hK.le (le_max_of_le_left hδ0)) (hclose.le.trans (le_max_left _ _))
  have hfixta : ∀ σ : G, ∀ j, σ • S.ta j = S.ta j := fun σ j => S.H'_fix σ _ (S.pointCoordMem j)
  set R := P * Q with hR
  have hRC : R ∈ coeffSubringPoly S (Fin (S.d + 1)) := mul_mem hPC' hQC'
  have hevR : eval S.ta R = pp * qq := by rw [hR, map_mul]
  have hR0 : dehomogenizeFirstVar S.d R ≠ 0 := by
    intro h
    have := eval_eq_eval_dehomogenize R S.ta S.auxiliary_zero_case
    rw [h, map_zero, hevR] at this
    exact mul_ne_zero hpp0 hQ0 this
  obtain ⟨w, hw, hwR⟩ := exists_norm_eval_eq_norm_eval_ta S hB _ (dehomogenizeFirstVar_mem S hRC) hR0
  set t0 : Fin (S.d + 1) → Cp := Fin.cons 1 w with ht0
  have ht00 : t0 0 = 1 := rfl
  have ht0s : (fun j : Fin S.d => t0 j.succ) = w := by funext j; rfl
  have ht0C : ∀ j, t0 j ∈ S.C := by
    intro j
    induction j using Fin.cases with
    | zero => exact one_mem _
    | succ j => exact S.K'_le_C (hw j).1
  have ht0fix : ∀ σ : G, ∀ j, σ • t0 j = t0 j := by
    intro σ j
    induction j using Fin.cases with
    | zero => show σ • (1 : Cp) = 1; exact smul_one σ
    | succ j => exact S.K'_fix σ _ (hw j).1
  have hev0 : ∀ T, eval t0 T = eval w (dehomogenizeFirstVar S.d T) := fun T => by
    rw [eval_eq_eval_dehomogenize T t0 ht00, ht0s]
  have hle0 : ∀ T ∈ coeffSubringPoly S (Fin (S.d + 1)), ‖eval t0 T‖ ≤ ‖eval S.ta T‖ := fun T hT => by
    rw [hev0, eval_eq_eval_dehomogenize T S.ta S.auxiliary_zero_case]
    exact norm_eval_le_norm_eval_ta S hB _ (dehomogenizeFirstVar_mem S hT) w (fun j => (hw j).2)
  have heqR : ‖eval t0 R‖ = ‖eval S.ta R‖ := by
    rw [hev0, eval_eq_eval_dehomogenize R S.ta S.auxiliary_zero_case, hwR]
  set p0 := eval t0 P with hyp463
  set q0 := eval t0 Q with hyp470
  have hpppos : 0 < ‖pp‖ := norm_pos_iff.mpr hpp0
  have hqqpos : 0 < ‖qq‖ := norm_pos_iff.mpr hQ0
  have hprod : ‖p0‖ * ‖q0‖ = ‖pp‖ * ‖qq‖ := by
    rw [← norm_mul, ← norm_mul, ← hevR, ← heqR, hR, map_mul]
  obtain ⟨hyp464, hq0eq⟩ := eq_and_eq_of_mul_eq_of_le (norm_nonneg _) (norm_nonneg _) (hle0 P hPC')
    (hle0 Q hQC') hpppos hqqpos hprod
  have hq00 : q0 ≠ 0 := by rw [← norm_pos_iff, hq0eq]; exact hqqpos
  set o := p0 / q0 with ho
  have hoC : o ∈ S.C := div_mem (eval_memC S t0 ht0C hPC') (eval_memC S t0 ht0C hQC')
  have hyo : ‖y‖ = ‖o‖ := by rw [hy, ho, norm_div, norm_div, hyp464, hq0eq]
  have hbd := hcT ν o hoC (max δ η) fun σ h1 h2 => by
    set s : G := (σ : G) with hs
    have hl : trivialAtLevel S ν s := ⟨h1, h2⟩
    set m := MulSemiringAction.toRingHom G Cp s with hm
    set lam := S.ι (S.chi s : ℤ_[p]) ^ i with hlamdef
    set Dσ := MvPolynomial.C lam * map m P * Q - P * map m Q with hD
    have hDC : Dσ ∈ coeffSubringPoly S (Fin (S.d + 1)) :=
      sub_mem (mul_mem (mul_mem (C_mem_coeffSubringPoly S (hlamC s)) (map_mem_coeffSubringPoly S s hPC')) hQC')
        (mul_mem hPC' (map_mem_coeffSubringPoly S s hQC'))
    have hDta : eval S.ta Dσ = lam * (s • pp) * qq - pp * (s • qq) := by
      rw [hD, map_sub, map_mul, map_mul, map_mul, eval_C, eval_map_toRingHom_eq_smul s _ (hfixta s),
        eval_map_toRingHom_eq_smul s _ (hfixta s)]
    have hDt0 : eval t0 Dσ = lam * (s • p0) * q0 - p0 * (s • q0) := by
      rw [hD, map_sub, map_mul, map_mul, map_mul, eval_C, eval_map_toRingHom_eq_smul s _ (ht0fix s),
        eval_map_toRingHom_eq_smul s _ (ht0fix s)]
    have hsq : ‖s • qq‖ = ‖qq‖ := S.isom s qq
    have hsq0 : ‖s • q0‖ = ‖q0‖ := S.isom s q0
    have hsqne : s • qq ≠ 0 := by rw [← norm_pos_iff, hsq]; exact hqqpos
    have hsq0ne : s • q0 ≠ 0 := by rw [← norm_pos_iff, hsq0]; exact norm_pos_iff.mpr hq00
    have hdiv : ∀ a b : Cp, s • (a / b) = s • a / s • b := fun a b => map_div₀ m a b
    have hidy : lam * s • y - y = (lam * (s • pp) * qq - pp * (s • qq)) / ((s • qq) * qq) := by
      rw [hy, hdiv]; field_simp
    have hido : lam * s • o - o = (lam * (s • p0) * q0 - p0 * (s • q0)) / ((s • q0) * q0) := by
      rw [ho, hdiv]; field_simp
    have hyb : ‖lam * s • y - y‖ ≤ max δ η := by
      have h1' := hδ s σ.2 hl
      have e : lam * s • y - y = (lam * s • x - x) + (lam * s • (y - x)) + (x - y) := by
        rw [smul_sub]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1'.trans (le_max_left _ _)) ?_))
        (hclose.le.trans (le_max_right _ _)))
      rw [norm_mul, hlam, one_mul, S.isom, norm_sub_rev]; exact hclose.le.trans (le_max_right _ _)
    have hle := hle0 Dσ hDC
    rw [hDta, hDt0] at hle
    show ‖lam * s • o - o‖ ≤ max δ η
    rw [hido, norm_div, norm_mul, hsq0, hq0eq]
    rw [hidy, norm_div, norm_mul, hsq] at hyb
    calc _ ≤ ‖lam * s • pp * qq - pp * s • qq‖ / (‖qq‖ * ‖qq‖) :=
          div_le_div_of_nonneg_right hle (by positivity)
      _ ≤ max δ η := hyb
  refine hgoal ‖y‖ (by rw [hyo]; exact hbd) ?_
  have : x = (x - y) + y := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max hclose.le le_rfl)

end

end AbsoluteGrothendieck.UniformSenBounds.Core
