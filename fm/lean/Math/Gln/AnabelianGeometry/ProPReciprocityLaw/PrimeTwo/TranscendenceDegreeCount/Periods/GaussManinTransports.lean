import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Statement
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnsAndPeriodBound
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Symplectic.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Periods
open Filter Matrix PadicInt Topology ProP.Family ProP.Family.Varieties ProP.Count
open ProP.Reduction.Rosati (map_riemannForm)

variable {ι : ℂ ≃+* ℂ_[2]} {g l : ℕ} [Fact l.Prime] {ε : ℝ} {A A' B : Mat g ℂ}

variable (ι) in
def identity (hε : 0 < ε) (h : IsPeriodMatrix A) : Transport ι ε A A where
  step := 0
  deRham := 1
  label _ := 1
  scalar := 1
  isPeriodMatrix := h
  isSymm := isSymm_zero
  small := by simp [hε.le]
  symplectic := by simp
  jets N _ m β d := by
    simp only [smul_zero, add_zero, one_mulVec, one_mul, HasTaylorSum, iteratedDeriv_const]
    convert hasSum_ite_eq 0 (ι ((thetaJet A 1 N m β).coeff d)) using 2 with j
    split_ifs with zero <;> simp [zero]

theorem eq_of_map_toZModPow {γ γ' : Mat g ℤ_[l]} (h : ∀ a, γ.map (toZModPow a) = γ'.map (toZModPow a)) : γ = γ' :=
  Matrix.ext fun i j => ext_of_toZModPow.1 fun a => congrFun₂ (h a) i j

theorem transport_tate_eq {x : Transport ι ε A A'} {γ : Mat (g + g) ℤ_[l]}
    (h : ∀ a, γ.map (toZModPow a) = (x.label (l ^ a)).map Int.cast) : x.tate l = γ := by
  have H : ∃ γ : Mat (g + g) ℤ_[l], ∀ a, γ.map (toZModPow a) = (x.label (l ^ a)).map Int.cast := ⟨γ, h⟩
  rw [Transport.tate, dite_eq_left H]
  exact eq_of_map_toZModPow fun a => (H.choose_spec a).trans (h a).symm

theorem hasMultiplier_transport_tate (hl : l ≠ 2) {x : Transport ι ε A A'} (h : x.IsRegular) :
    HasMultiplier (x.tate l) 1 := by
  refine eq_of_map_toZModPow fun a => ?_
  have := h.label_symplectic (l ^ a) ((Fact.out : l.Prime).odd_of_ne_two hl).pow
  change Matrix.map _ (Int.castRingHom _) = _ at this
  simp only [one_smul, Matrix.map_mul, transpose_map, map_riemannForm, h.map_tate_of_ne_two l hl] at this ⊢
  exact this

theorem hasMultiplier_deRham (x : Transport ι ε A A') : HasMultiplier x.deRham 1 :=
  x.symplectic.trans (one_smul _ _).symm

theorem eventually_isRegular (regular : TransportsAreRegular ι) (hg : 0 < g) (h : IsPeriodMatrix A) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ A' (x : Transport ι ε A A'), x.IsRegular :=
  let ⟨_, pos, H⟩ := regular g A hg h
  ((eventually_le_nhds pos).mono H).filter_mono nhdsWithin_le_nhds

theorem exists_transport_prod (products : ProductFacts ι) (hl : l ≠ 2) (hε : 0 < ε) (hA : IsPeriodMatrix A)
    (hB : IsPeriodMatrix B) {z : Transport ι ε A A'} (h : z.IsRegular) :
    ∃ x : Transport ι ε (prod A B) (prod A' B), x.deRham = prodMatrix z.deRham 1 ∧
      x.tate l = prodMatrix (z.tate l) 1 := by
  obtain ⟨x, deRham, label⟩ := products.transport hε hA hB z (identity ι hε hB)
  refine ⟨x, deRham, transport_tate_eq fun a => ?_⟩
  rw [label, prodMatrix_map, h.map_tate_of_ne_two l hl]
  refine .trans ?_ (prodMatrix_map _ _ (Int.castRingHom (ZMod (l ^ a)))).symm
  simp [identity]

theorem isPartnerEntry_mul {F P : Mat (g + g) ℂ} {χ : ℂ} (hF : HasMultiplier F χ) (hχ : χ ≠ 0)
    (hP : IsPartnerEntry A P) : IsPartnerEntry A (F * P) := by
  obtain ⟨h, a, symplectic, commute, rfl⟩ := hP
  obtain ⟨r, rfl⟩ := IsAlgClosed.exists_pow_nat_eq χ two_pos
  have r0 : r ≠ 0 := by simpa using hχ
  exact ⟨r⁻¹ • (F * h), r • a, by simpa [r0] using (hF.mul symplectic).smul r⁻¹,
    fun φ hφ => (commute φ hφ).smul_left r, by simp [r0, mul_assoc]⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Periods
