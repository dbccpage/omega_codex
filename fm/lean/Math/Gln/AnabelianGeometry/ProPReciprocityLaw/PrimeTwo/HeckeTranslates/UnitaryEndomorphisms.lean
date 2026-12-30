import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.ThetaJets
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.HeckeTranslates.ThetaRecurrenceStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Hecke
open Filter Topology Matrix MvPowerSeries ProP.Family ProP.Family.Varieties Jets
open ProP.Count (Mat)
open ProP.Comparison (HasTaylor)

variable {g D : ℕ} {Ω Ω' : Mat g ℂ} {ι : ℂ ≃+* ℂ_[2]} {M M' L : Mat (g + g) ℤ}

namespace UnitaryEndomorphisms

def quotient (M : Mat (g + g) ℤ) (D : ℕ) : Mat (g + g) ℂ := (D : ℂ)⁻¹ • M.map Int.cast

theorem smul_quotient (hD : D ≠ 0) (M : Mat (g + g) ℤ) : (D : ℂ) • quotient M D = M.map Int.cast :=
  smul_inv_smul₀ (by simpa) _

theorem quotient_symplectic (h : IsOddSymplectic M D) :
    (quotient M D)ᵀ * riemannForm ℂ g * quotient M D = riemannForm ℂ g := by
  have e := congr($(h.symplectic).map (Int.cast : ℤ → ℂ))
  have := h.odd.pos.ne'
  simp only [← natCast_zsmul, Motives.Subvarieties.intCast_mul, Motives.Subvarieties.intCast_smul,
    Motives.Subvarieties.riemannForm_map, transpose_map] at e
  simp only [quotient, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, e]
  match_scalars
  field_simp

theorem isHom_iff (hD : D ≠ 0) : IsHom Ω' Ω M ↔ ∃ A : Mat g ℂ, periods Ω * quotient M D = A * periods Ω' :=
  ⟨fun ⟨A, h⟩ => ⟨(D : ℂ)⁻¹ • A, by simp [quotient, h]⟩,
    fun ⟨A, h⟩ => ⟨(D : ℂ) • A, by simp [← smul_quotient hD, h]⟩⟩

def thetaJetTorsionSum (Ω : Mat g ℂ) (T : Mat (g + g) ℂ) (D : ℕ) (M : Mat (g + g) ℤ) (β : Quarter g) :
    MvPowerSeries (Fin (g + g)) ℂ := ∑ m : Fin (g + g) → Fin D, thetaJet Ω T D (M *ᵥ fun i => (m i : ℕ)) β

theorem exists_thetaJetTorsionSum_eq_mumford_isogeny (formula : MumfordIsogenyFormula₂) (hM : IsOddSymplectic M D) (h' : IsPeriodMatrix Ω')
    (h : IsPeriodMatrix Ω) (hom : IsHom Ω' Ω M) (T : Mat (g + g) ℂ) :
    ∃ κ ≠ (0 : ℂ), ∀ β, thetaJetTorsionSum Ω (quotient M D * T) D M β = C κ * thetaJet Ω' T 1 0 β := by
  obtain ⟨κ, hκ, H⟩ := formula g D M Ω' Ω hM h' h hom
  refine ⟨κ, hκ, fun β => (HasTaylor.sum _ fun _ => hasTaylor_thetaJet h ..).unique
    ((hasTaylor_thetaJet h' ..).const_mul κ) (.of_forall fun u => ?_)⟩
  rw [← H, mulVec_mulVec, quotient]

theorem sum_mulVec {A : Type} [AddCommMonoid A] (hD : D ≠ 0) {F : (Fin (g + g) → ℤ) → A}
    (hF : ∀ m n, F (m + D • n) = F m) (hL : IsUnit (L.map (Int.cast : ℤ → ZMod D))) :
    ∑ m : Fin (g + g) → Fin D, F (L *ᵥ fun i => (m i : ℕ)) = ∑ m : Fin (g + g) → Fin D, F fun i => (m i : ℕ) := by
  have : NeZero D := ⟨hD⟩
  choose lift hlift using toLevel_surjective (g := g + g) D
  have eq m : F (lift (toLevel D m)) = F m := by
    obtain ⟨n, hn⟩ := toLevel_eq_iff.1 (hlift (toLevel D m))
    rw [hn, hF]
  have bij : Function.Bijective fun m : Fin (g + g) → Fin D => toLevel D fun i => (m i : ℕ) :=
    (Fintype.bijective_iff_surjective_and_card _).2
      ⟨fun x => ⟨fun i => ⟨_, (x i).val_lt⟩, by ext; simp [toLevel]⟩, by simp⟩
  refine .trans ?_ (Fintype.sum_bijective _ bij _ (F ∘ lift) fun _ => (eq _).symm).symm
  refine Fintype.sum_bijective _ ((mulVec_injective_of_isUnit hL).bijective_of_finite.comp bij) _ _ fun m => ?_
  rw [← eq]
  exact congrArg (F ∘ lift) (by ext; simp [toLevel, mulVec, dotProduct])

theorem thetaJetTorsionSum_mul_add_eq (h : IsPeriodMatrix Ω) (hM : IsOddSymplectic M D) (hL : IsUnit (L.map (Int.cast : ℤ → ZMod D)))
    (K T β) : thetaJetTorsionSum Ω T D (M * L + D ^ 2 • K) β = thetaJetTorsionSum Ω T D M β := by
  have hD := hM.odd.pos.ne'
  refine .trans (Finset.sum_congr rfl fun m _ => ?_)
    (sum_mulVec hD (F := fun m => thetaJet Ω T D (M *ᵥ m) β) (fun m n => ?_) hL)
  · rw [add_mulVec, smul_mulVec, sq, mul_smul, mulVec_mulVec, thetaJet_add_nsmul h hD]
    rw [smul_dotProduct]
    exact dvd_mul_right ..
  · rw [mulVec_add, mulVec_smul, thetaJet_add_nsmul h hD]
    rw [← vecMul_transpose M n, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hM.symplectic, smul_mulVec,
      dotProduct_smul, sq, mul_smul]
    exact dvd_mul_right ..

theorem sumsTo_thetaJetTorsionSum {ε : ℝ} (h : IsPeriodMatrix Ω) {t : Transport ι ε Ω Ω'} (ht : t.IsRegular)
    (hM' : IsOddSymplectic M' D) {K} (hK : t.label (D ^ 2) * M = M' * t.label (D ^ 2) + D ^ 2 • K) (R β d) :
    SumsTo ι (fun z => coeff d (thetaJetTorsionSum (Ω + z • t.step) R D M β))
      (t.scalar * coeff d (thetaJetTorsionSum Ω' (t.deRham * R) D M' β)) := by
  have unit : IsUnit ((t.label (D ^ 2)).map (Int.cast : ℤ → ZMod D)) := by
    rw [ht.label_of_dvd D _ hM'.odd.pow (dvd_pow_self _ two_ne_zero)]
    refine .of_mul_eq_one_right _ (rosati_mul_self_of_symplectic ?_)
    simpa only [Motives.Subvarieties.intCast_mul, Motives.Subvarieties.riemannForm_map, transpose_map]
      using ht.label_symplectic D hM'.odd
  rw [← thetaJetTorsionSum_mul_add_eq t.isPeriodMatrix hM' unit K, ← hK]
  simp only [thetaJetTorsionSum, map_sum, Finset.mul_sum]
  refine .sum _ fun m => ?_
  simpa only [mulVec_smul, thetaJet_nsmul hM'.odd.pos.ne', mulVec_mulVec]
    using sumsTo_thetaJet h t (hM'.odd.pow (n := 2)) R (D • M *ᵥ fun i => (m i : ℕ)) β d

theorem exists_line (converge : JetsConverge ι) (hg : 0 < g) (h : IsPeriodMatrix Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ P : ℂ → Mat g ℂ, P 0 = 0 → (∀ i j, IsBoundedGerm ι δ (P · i j)) →
      (∀ᶠ z in 𝓝 0, (P z).IsSymm) → ∃ S : Mat g ℂ, S.IsSymm ∧ (∀ i j, ‖ι (S i j)‖ ≤ ε) ∧ ∀ β d, ∃ v,
        SumsTo ι (fun z => coeff d (thetaJet (Ω + P z) 1 1 0 β)) v ∧
        SumsTo ι (fun z => coeff d (thetaJet (Ω + z • S) 1 1 0 β)) v := by
  obtain ⟨c, hc⟩ := converge g Ω hg h
  obtain ⟨δ, hδ, H⟩ := exists_sumsTo_comp ι (Fin g × Fin g) c
  refine ⟨min ε (δ / 2), by positivity, fun P h0 hP symm => ?_⟩
  choose S sums small using fun i j => (hP i j).exists_sumsTo
  refine ⟨of S, .ext fun i j => (sums j i).unique (sums i j) (symm.mono fun _ h => h.apply i j),
    fun i j => (small i j).trans (min_le_left ..), fun β d => ?_⟩
  obtain ⟨b, hb⟩ := hc β d
  obtain ⟨v, hv⟩ := H _ b (analyticAt_thetaJet (e := 0) (Ω := fun S : Fin g × Fin g → ℂ => Ω + of S.curry)
    ((add_zero Ω).symm ▸ h : IsPeriodMatrix (Ω + 0))
    (fun i j => analyticAt_const.fun_add (analyticAt_pi_iff.1 analyticAt_id (i, j))) ..) hb S.uncurry
  have := min_le_right ε (δ / 2)
  exact ⟨v, hv (fun z q => P z q.1 q.2) (by rw [h0]; rfl) fun q => ⟨(hP ..).mono (by linarith), sums ..⟩,
    hv (fun z q => z * S q.1 q.2) (by simp [Pi.zero_def]) fun ⟨i, j⟩ =>
      ⟨.linear (by linarith [small i j]), by simpa using SumsTo.id.mul (.const (ι := ι) (S i j))⟩⟩

end UnitaryEndomorphisms

open UnitaryEndomorphisms in
theorem unitaryEndomorphismsAreHorizontal₂ (formula : MumfordIsogenyFormula₂) (converge : JetsConverge ι)
    (determined : TransportsAreDetermined ι) (regular : TransportsAreRegular ι) : UnitaryEndomorphismsAreHorizontal ι := by
  intro g D M Ω hg h hM hom
  have hD := hM.odd.pos.ne'
  obtain ⟨ε₀, h₀, regular⟩ := regular g Ω hg h
  obtain ⟨ε₁, h₁, determined⟩ := determined g Ω hg h
  obtain ⟨δ, hδ, line⟩ := exists_line converge hg h h₁
  obtain ⟨A, hA⟩ := (isHom_iff hD).1 hom
  obtain ⟨ε, hε, path, le₀, le₁⟩ := ((Mobius.eventually_exists_path ι h.1 (quotient_symplectic hM) hA hδ).and
    ((eventually_le_nhds h₀).and (eventually_le_nhds h₁))).exists_gt
  refine ⟨ε, hε, fun Ω' t M' hM' hom' ⟨K, hK⟩ => ?_⟩
  have ht := regular ε le₀ Ω' t
  obtain ⟨T, hT⟩ : ∃ T, quotient M' D * T = t.deRham * quotient M D := ⟨rosati (quotient M' D) * _, by
    rw [← mul_assoc, mul_eq_one_comm.1 (rosati_mul_self_of_symplectic (quotient_symplectic hM')), one_mul]⟩
  suffices T = t.deRham by simp only [← smul_quotient hD, Matrix.mul_smul, Matrix.smul_mul, ← hT, this]
  obtain ⟨P, h0, hP, near⟩ := path t.step t.isSymm t.small
  obtain ⟨symm, near⟩ := eventually_and.1 near
  obtain ⟨S, hS, small, sums⟩ := line P h0 hP symm
  choose v right sums using sums
  obtain ⟨β₀, hβ₀⟩ : ∃ β, null Ω' β ≠ 0 := Function.ne_iff.1 (null_ne_zero t.isPeriodMatrix)
  refine determined Ω' (t.mono le₁) S T (v β₀ 0 / null Ω' β₀) hS small ?_ fun β d => ?_
  · have pull (X Y : Mat (g + g) ℂ) :
        (X * Y)ᵀ * riemannForm ℂ g * (X * Y) = Yᵀ * (Xᵀ * riemannForm ℂ g * X) * Y := by
      simp only [transpose_mul, mul_assoc]
    simpa only [pull, quotient_symplectic hM, quotient_symplectic hM', t.symplectic]
      using congr(($hT)ᵀ * riemannForm ℂ g * $hT)
  obtain ⟨κ, hκ, eq⟩ := exists_thetaJetTorsionSum_eq_mumford_isogeny formula hM' t.isPeriodMatrix t.isPeriodMatrix hom' T
  have left := sumsTo_thetaJetTorsionSum h ht hM' hK (quotient M D)
  simp only [← hT, eq, coeff_C_mul] at left
  have cross := ((left β d).mul (right β₀ 0)).unique ((left β₀ 0).mul (right β d)) <| by
    have cont : ContinuousAt P 0 := continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      (hP i j).exists_sumsTo.elim fun _ h => h.1.1.continuousAt
    filter_upwards [near, Mobius.eventually_isPeriodMatrix h cont h0 symm,
      Mobius.eventually_isPeriodMatrix_line h t.isSymm] with z hom source target
    obtain ⟨c, -, hc⟩ := exists_thetaJetTorsionSum_eq_mumford_isogeny formula hM source target ((isHom_iff hD).2 hom) 1
    rw [mul_one] at hc
    simp only [hc, coeff_C_mul]
    ring
  convert (sums β d).2
  rw [coeff_zero_thetaJet_eq_null] at cross
  rw [div_mul_eq_mul_div, div_eq_iff hβ₀]
  exact mul_left_cancel₀ (mul_ne_zero ht.scalar_ne_zero hκ) (by linear_combination cross)

end MainClauses.AnabelianReciprocity.ProP.Two.Hecke
