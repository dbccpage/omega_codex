import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.DoubleCosetInclusion
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelInclusion
open ArtinGalois.Fam ArtinGaloisProofs.PositiveMonoidSymmetry ArtinGaloisProofs.OperatorSupportExpansion

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

theorem reps_off (hcc : 1 ≤ cc) {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ D.P w) {t : FiniteAdelicGL₁₁ D} (ht : IsSupportedOnPlaces (· = w) t) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D n cc) t Rs ∧ IsReps D (LevelSubgroup D n (cc + 1)) t Rs ∧
      ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n (cc + 1) := by
  obtain ⟨Rs, hR, hRt, hRs⟩ := loc_reps (n := n) (Nat.le_succ_of_le hcc) (· = w) ht
  refine ⟨Rs, reps_down hcc ht hR hRt hRs (fun v hv hvs => ?_) (fun a _ has h => ?_), hR, hRt⟩
  · exact ⟨v, lev_up_off hw hv hvs, 1, (LevelSubgroup D n cc).one_mem, by group⟩
  · exact lev_up_off hw h (isSupportedOnPlaces_mul (isSupportedOnPlaces_mul (isSupportedOnPlaces_inv ht) has) ht)

theorem reps_on (hcc : 1 ≤ cc) {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w) {π : w.adicCompletion D.K}
    (hπ : IsUnif (D := D) π) {t : FiniteAdelicGL₁₁ D} (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D (LevelSubgroup D n cc) t Rs ∧ IsReps D (LevelSubgroup D n (cc + 1)) t Rs ∧
      ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n (cc + 1) := by
  obtain ⟨Rs, hR, hRt, hRs⟩ := loc_reps (n := n) (Nat.le_succ_of_le hcc) (· = w) ht.2
  refine ⟨Rs, reps_down hcc ht.2 hR hRt hRs (fun v hv hvs => ?_) (fun a ha has h => G_glob hP hπ ht ha has h), hR, hRt⟩
  obtain ⟨b, hb, b', hb', e⟩ := F_glob hcc hP hπ ht hv hvs
  exact ⟨b, hb, b', levelSubgroup_le₂ n cc hb', e⟩

lemma notP_of_G {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) : ¬ D.LiesAbovePlaceSet₂ D.P w :=
  fun ⟨v, hv, hov⟩ => hw ⟨v, Or.inl (ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv), hov⟩

lemma notP_of_R {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) : ¬ D.LiesAbovePlaceSet₂ D.P w :=
  fun hP => ArtinGaloisProofs.ColumnClearing.not_Rn hP hw

theorem K_inv (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w)
    {π : w.adicCompletion D.K} (hπ : IsUnif (D := D) π) {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t)
    {ψ' : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)}
    (hψ' : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) t (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ')
    (G : Fu D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1))) {v : FiniteAdelicGL₁₁ D} (hv : v ∈ LevelSubgroup D n cc)
    (hvs : IsSupportedOnPlaces (· = w) v) (g : FiniteAdelicGL₁₁ D) :
    (Rep.fn D ψ' G).1 (g * v) = coefficientModuleRep D c W0 n 𝔞 cc (⟨v, hv⟩⁻¹) ((Rep.fn D ψ' G).1 g) := by
  have hcc : 1 ≤ cc := hop.2.1
  have hle := levelSubgroup_le₂ (D := D) n cc
  obtain ⟨Rs, hR, hRt, hRs⟩ := loc_reps (n := n) hop'.2.1 (· = w) ht.2
  have hA := ArtinGaloisProofs.UOperatorCommutation.comm_z c W0 n 𝔞 cc hop.2.2 w π (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ) t ht
  have memVX : ∀ v0 ∈ LevelSubgroup D n cc, IsSupportedOnPlaces (· = w) v0 → ∀ x ∈ Rs,
      ∃ a ∈ LevelSubgroup D n (cc + 1), ∃ a' ∈ LevelSubgroup D n (cc + 1), v0 * x = a * t * a' := by
    intro v0 hv0 hv0s x hx
    have h1 : v0 * (x * t⁻¹) ∈ LevelSubgroup D n cc := (LevelSubgroup D n cc).mul_mem hv0 (hle (hRt x hx))
    have h1s : IsSupportedOnPlaces (· = w) (v0 * (x * t⁻¹)) := isSupportedOnPlaces_mul hv0s (isSupportedOnPlaces_mul (hRs x hx) (isSupportedOnPlaces_inv ht.2))
    obtain ⟨b, hb, b', hb', e⟩ := F_glob hcc hP hπ ht h1 h1s
    exact ⟨b, hb, b', hb', by rw [← e]; group⟩
  have ex : ∀ x ∈ Rs, ∃ y, y ∈ Rs ∧ y⁻¹ * (v * x) ∈ LevelSubgroup D n (cc + 1) :=
    fun x hx => (hR.2 _ (memVX v hv hvs x hx)).exists
  rw [hψ' Rs hR hRt G (g * v), hψ' Rs hR hRt G g, map_sum]
  refine Finset.sum_bij (fun x hx => (ex x hx).choose) (fun x hx => (ex x hx).choose_spec.1) ?_ ?_ ?_
  · intro x1 hx1 x2 hx2 h12
    have s1 := (ex x1 hx1).choose_spec
    have s2 := (ex x2 hx2).choose_spec
    rw [h12] at s1
    have h : x1⁻¹ * x2 ∈ LevelSubgroup D n (cc + 1) := by
      have := (LevelSubgroup D n (cc + 1)).mul_mem ((LevelSubgroup D n (cc + 1)).inv_mem s1.2) s2.2
      convert this using 1; group
    exact (hR.2 x2 (hR.1 x2 hx2)).unique ⟨hx1, h⟩ ⟨hx2, by simp [(LevelSubgroup D n (cc + 1)).one_mem]⟩
  · intro y hy
    obtain ⟨x, hx, hxu⟩ := (hR.2 _ (memVX v⁻¹ ((LevelSubgroup D n cc).inv_mem hv) (isSupportedOnPlaces_inv hvs) y hy)).exists
    refine ⟨x, hx, ?_⟩
    have s := (ex x hx).choose_spec
    have hyv : y⁻¹ * (v * x) ∈ LevelSubgroup D n (cc + 1) := by
      have := (LevelSubgroup D n (cc + 1)).inv_mem hxu
      convert this using 1; group
    exact (hR.2 _ (memVX v hv hvs x hx)).unique s ⟨hy, hyv⟩
  · intro x hx
    have s := (ex x hx).choose_spec
    generalize (ex x hx).choose = y at s ⊢
    have hk := s.2
    rw [dif_pos (hRt x hx), dif_pos (hRt y s.1)]
    simp only [LinearMap.comp_apply]
    have eg : g * v * x = g * y * (y⁻¹ * (v * x)) := by group
    rw [eg, G.2 ⟨_, hk⟩ (g * y), rho_eq hop hop', rho_eq hop hop', rho_eq hop hop']
    have h1 : t * (y⁻¹ * (v * x))⁻¹ * t⁻¹ ∈ LevelSubgroup D n cc := by
      have e : t * (y⁻¹ * (v * x))⁻¹ * t⁻¹ = (x * t⁻¹)⁻¹ * v⁻¹ * (y * t⁻¹) := by group
      rw [e]
      exact (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem (hle (hRt x hx)))
        ((LevelSubgroup D n cc).inv_mem hv)) (hle (hRt y s.1))
    have key : ∀ m, coefficientModuleRep D c W0 n 𝔞 cc ⟨x * t⁻¹, hle (hRt x hx)⟩ (normalizedActionOnCoefficients D c W0 n 𝔞 w π
        (coefficientModuleRep D c W0 n 𝔞 cc ⟨(y⁻¹ * (v * x))⁻¹, hle ((LevelSubgroup D n (cc + 1)).inv_mem hk)⟩ m)) =
        coefficientModuleRep D c W0 n 𝔞 cc (⟨v, hv⟩⁻¹) (coefficientModuleRep D c W0 n 𝔞 cc ⟨y * t⁻¹, hle (hRt y s.1)⟩
          (normalizedActionOnCoefficients D c W0 n 𝔞 w π m)) := by
      intro m
      rw [hA ⟨_, hle ((LevelSubgroup D n (cc + 1)).inv_mem hk)⟩ h1, ArtinGaloisProofs.UOperatorCommutation.rho_mul, ArtinGaloisProofs.UOperatorCommutation.rho_mul]
      congr 1
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    exact key _

end ArtinGaloisProofs.LevelInclusion
