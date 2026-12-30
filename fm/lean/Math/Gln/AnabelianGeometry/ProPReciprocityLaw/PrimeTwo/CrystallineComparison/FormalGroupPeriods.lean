import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.FormalGroupTorsion
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.PeriodMatrixExtension
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Periods.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Ring.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open Matrix ProP.Family ProP.Count TensorProduct
open ProP.Comparison (BoundedBy IsBounded HasCoeffsIn integers ofInt evalAt PeriodRing IsRootSystem Torsion
  IsPeriodMap)
open ProP.Comparison.Fontaine hiding exists_large_field isSimilitude_per connectedPart tatePoint weilRoot
  isRootSystem_weilRoot
open AnabelianReciprocityLaw.DeRham (AxSenTate)

theorem nonempty_periodRing {p : ℕ} [Fact p.Prime] (sen : AxSenTate p) (K : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] K] [Normal ℚ_[p] K] {ε : ℕ → ℂ_[p]} (hε : IsRootSystem ε) :
    Nonempty (PeriodRing K ε) :=
  (ProP.Comparison.BMax.nonempty_localData K).map fun S => S.periodRing hε sen

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω : Mat g ℂ} {M : Model ι Ω}

theorem legendre_div {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ_[2] B] (j : A →+* B)
    {u v : Fin (g + g) → A} {s t : Fin (g + g) → ℤ_[2]} {b : B}
    (h : j (u ⬝ᵥ riemannForm A g *ᵥ v) = toComplex 2 ((8 : ℤ) • s ⬝ᵥ riemannForm ℤ_[2] g *ᵥ (8 : ℤ) • t) • b) :
    (8⁻¹ : ℂ_[2]) • j ∘ u ⬝ᵥ riemannForm B g *ᵥ (8⁻¹ : ℂ_[2]) • j ∘ v =
      toComplex 2 (s ⬝ᵥ riemannForm ℤ_[2] g *ᵥ t) • b := by
  rw [RingHom.map_dotProduct, comp_mulVec, ProP.Comparison.Transport.map_riemannForm] at h
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, h, map_zsmul, smul_smul]
  exact congrArg (· • b) (by ring)

section period
variable {K : IntermediateField ℚ_[2] ℂ_[2]} {ε : ℕ → ℂ_[2]} {P : PeriodRing K ε} {D : Torsion ε M.law}
  {π : D.T → Fin (g + g) → P.B} {s t : D.T}

variable (π) in
def eighthOfPeriods (t : D.T) : Fin (g + g) → ℂ_[2] ⊗[K] P.B :=
  (8⁻¹ : ℂ_[2]) • (Algebra.TensorProduct.includeRight.toRingHom : P.B →+* ℂ_[2] ⊗[K] P.B) ∘ π t

theorem eighth_apply (t : D.T) (k) : eighthOfPeriods π t k = 8⁻¹ ⊗ₜ π t k := by
  simp [eighthOfPeriods, smul_tmul']

variable (hπ : IsPeriodMap P D π)
include hπ

theorem eighth_add (s t : D.T) : eighthOfPeriods π (s + t) = eighthOfPeriods π s + eighthOfPeriods π t := funext fun k => by
  simp only [Pi.add_apply, eighth_apply, hπ.map_add, tmul_add]

theorem eighth_smul (c : ℤ_[2]) (t : D.T) : eighthOfPeriods π (c • t) = toComplex 2 c • eighthOfPeriods π t := funext fun k => by
  simp only [Pi.smul_apply, eighth_apply, hπ.map_smul]
  exact tmul_smul ..

theorem eighth_legendre {u v : Fin (g + g) → ℤ_[2]} (hs : s.1 = (8 : ℤ) • u) (ht : t.1 = (8 : ℤ) • v) :
    eighthOfPeriods π s ⬝ᵥ riemannForm (ℂ_[2] ⊗[K] P.B) g *ᵥ eighthOfPeriods π t =
      toComplex 2 (u ⬝ᵥ riemannForm ℤ_[2] g *ᵥ v) • 1 ⊗ₜ P.t := legendre_div _ <| by
  rw [hπ.legendre, hs, ht]
  exact tmul_smul ..

theorem eighth_gal [Normal ℚ_[2] K] {σ τ : ℂ ≃+* ℂ} (hτ : IsInertial ι τ) (h : σ ∈ galoisGroup ι K)
    (point : ∀ m a, ι (σ (ι.symm (D.point m s a))) = D.point m t a) :
    (periodAlgebra P hτ).gal σ ∘ eighthOfPeriods π s = eighthOfPeriods π t := funext fun k => by
  rw [Function.comp_apply, eighth_apply, eighth_apply,
    ← hπ.gal _ s t (fixes_transfer.2 h) fun m => funext (point m)]
  rfl

variable (hF : M.law.IsOver (integers K))
include hF

theorem eighth_natural [FiniteDimensional ℚ_[2] K] {ψ : Fin g → MvPowerSeries (Fin g) ℂ_[2]}
    (ψ0 : ∀ a, (ψ a).constantCoeff = 0) (ψ1 : ∀ a, BoundedBy 1 (ψ a))
    (near : ∀ a, ∃ h, MvPowerSeries.constantCoeff h = 0 ∧ HasCoeffsIn (integers K) h ∧ BoundedBy 2⁻¹ (ψ a - h))
    {A : Mat (g + g) ℂ_[2]} (hA : classes (fun k => (M.law.quasiLog k).subst ψ) = act A (classes M.integrals))
    (hst : ∀ m a, D.point m t a = evalAt (D.point m s) (ψ a)) :
    eighthOfPeriods π t = (A * M.per⁻¹.map ι).map (algebraMap ℂ_[2] (ℂ_[2] ⊗[K] P.B)) *ᵥ eighthOfPeriods π s := by
  rw [← classes_act, integrals_eq_act_quasiLog, act_act, classes_eq] at hA
  simp only [act_apply] at hA
  generalize A * M.per⁻¹.map ι = A at hA
  rw [eighthOfPeriods, eighthOfPeriods, mulVec_smul]
  exact congrArg _ (funext fun k => (tmul_period_eq hπ hF ψ0 ψ1 near hA hst k).trans
    (Finset.sum_congr rfl fun a _ => by simp))

theorem mulVec_eighth_eq_zero [FiniteDimensional ℚ_[2] K] (origin : ∀ m, D.point m 0 = 0)
    {A : Mat (g + g) ℂ_[2]} (hA : act A (classes M.integrals) = 0) (t : D.T) :
    (A * M.per⁻¹.map ι).map (algebraMap ℂ_[2] (ℂ_[2] ⊗[K] P.B)) *ᵥ eighthOfPeriods π t = 0 := by
  refine (eighth_natural hπ hF (ψ := 0) (t := 0) (by simp) (by simp [BoundedBy])
    (fun a => ⟨0, by simp [HasCoeffsIn, BoundedBy]⟩) ?_ (by simp [origin, evalAt])).symm.trans ?_
  · simp [hA, MvPowerSeries.subst_zero_of_constantCoeff_zero (hF.constantCoeff_quasiLog _), ← Pi.zero_def]
  · simpa using eighth_add hπ 0 0

theorem eighth_hodge [Normal ℚ_[2] K] (I : FormalGroupHypotheses₂ ι) {σ τ : ℂ ≃+* ℂ} (hτ : IsInertial ι τ)
    (hσ : IsInertial ι σ) {Ω' : Mat g ℂ} {M' : Model ι Ω'} (conj : M.Conjugates σ M') {A : Mat (g + g) ℂ}
    (hA : classes M'.law.quasiLog = act (A.map ι) (classes M.integrals)) {H : M.HasPoints}
    {u : connectedPart H} (point : ∀ m, D.point m t = tatePoint M m u) :
    ((firstKind A).map ι * M.per⁻¹.map ι) *ᵥ
      (periodAlgebra P hτ).θ ∘ (periodAlgebra P hτ).gal σ ∘ eighthOfPeriods π t = 0 := by
  rw [show eighthOfPeriods π t = _ from funext (eighth_apply t)]
  ext a
  change ∑ b, (A.map ι * M.per⁻¹.map ι) (a.castAdd g) b * (8⁻¹ * P.θ (P.gal (transfer ι σ) (π t b))) = 0
  obtain ⟨γ, hγ⟩ := Varieties.exists_isTateMatrix 2 M.isPeriodMatrix M'.isPeriodMatrix conj.1
  obtain ⟨t', -, pt⟩ := exists_conjugate_tatePoint H I (I.points g Ω' M') hσ.1 conj hγ u
  rw [← classes_act, integrals_eq_act_quasiLog, act_act, classes_eq] at hA
  simp only [act_apply] at hA
  have := sum_θ_period_eq_zero hπ hF (fixesResidues_transfer hσ) (t := t)
    (isBounded_pderiv_quasiLog (law_isOver_top M' I.law) _) (hA (a.castAdd g)) one_pos fun m =>
      ⟨tatePoint M' m t', by rw [ProP.Comparison.Periods.quasiLog_castAdd, log_tatePoint _ I],
        by simp [point, transfer_apply, pt]⟩
  simp only [mul_left_comm _ (8⁻¹ : ℂ_[2]), ← Finset.mul_sum, this, mul_zero]

end period

theorem classes_subst_quasiLog {φ : Mat (g + g) ℤ} (h : M.IsIntegralMap M φ) :
    classes (fun k => (M.law.quasiLog k).subst (M.mapSeries M φ)) =
      act (M.per.map ι * φ.map (Int.cast : ℤ → ℂ_[2])) (classes M.integrals) := by
  simp only [quasiLog_eq, subst_act (MvPowerSeries.hasSubst_of_constantCoeff_zero h.constantCoeff_eq)]
  rw [classes_act, ← act_act]
  refine congrArg _ ?_
  rw [← classes_act, classes_eq]
  simpa [act_apply] using h.integrals

variable (I : FormalGroupHypotheses₂ ι)
  (finite : ∃ K : IntermediateField ℚ_[2] ℂ_[2], FiniteDimensional ℚ_[2] K ∧ M.IsOver K)
  (alg : ∀ β β', IsAlgebraic ℚ_[2] (ι (null Ω β / null Ω β'))) {N : Set (ℂ ≃+* ℂ)} (hN : N ∈ decomposition ι)
  {S : Finset (Mat (g + g) ℤ)} (hS : ∀ φ ∈ S, IsHom Ω Ω φ)
include I finite alg hN hS

theorem exists_large_field : ∃ K : IntermediateField ℚ_[2] ℂ_[2], FiniteDimensional ℚ_[2] K ∧ Normal ℚ_[2] K ∧
    M.IsOver K ∧ (∀ σ ∈ galoisGroup ι K, σ ∈ N ∧ IsConjugate σ Ω Ω) ∧ ∀ φ ∈ S, ∀ a, ∃ h,
      MvPowerSeries.constantCoeff h = 0 ∧ HasCoeffsIn (integers K) h ∧
        BoundedBy 2⁻¹ (M.mapSeries M φ a - h) := by
  have key {P : IntermediateField ℚ_[2] ℂ_[2] → Prop} (h : ∀ᶠ K in largeFields 2, P K) :
      ∃ K : IntermediateField ℚ_[2] ℂ_[2], FiniteDimensional ℚ_[2] K ∧ Normal ℚ_[2] K ∧ P K := by
    obtain ⟨L, _, h⟩ := h
    obtain ⟨K, le, fin, normal⟩ := ProP.Comparison.Rational.exists_normal_ge L
    exact ⟨K, fin, normal, h K le⟩
  obtain ⟨L, fin, hL⟩ := finite
  refine key (.and ?_ (.and ?_ (S.eventually_all.2 fun φ hφ => ?_)))
  · exact ⟨L, fin, fun K le => ⟨fun ζ h => le (hL.1 ζ h), fun j β β' => le (hL.2 j β β')⟩⟩
  · have variety : IsVarietyOver {c | IsAlgebraic ℚ_[2] (ι c)} Ω := ⟨M.isPeriodMatrix, fun β β' =>
      isAlgebraic_algebraMap (R := IntermediateField.adjoin ℚ {c | IsAlgebraic ℚ_[2] (ι c)})
        ⟨_, IntermediateField.subset_adjoin _ _ (alg β β')⟩⟩
    exact exists_galoisGroup_subset (Filter.inter_mem hN
      (decomposition_le_fixing (fun _ => id) (Varieties.eventually_isConjugate variety)))
  · obtain ⟨L, fin, hL⟩ := (I.homs _ _ _ _ M M φ (hS φ hφ)).finite L fin hL
    exact ⟨L, fin, fun K le a => (hL a).imp fun _ k => ⟨k.1, fun d => ⟨le (k.2.1 d).1, (k.2.1 d).2⟩, k.2.2⟩⟩

theorem exists_periods (sen : AxSenTate 2) {τ : ℂ ≃+* ℂ} (hτ : IsInertial ι τ) {e : ℕ} {f : ℕ → Mat (g + g) ℂ}
    (hf : ∀ k ≤ e, ∃ (Ω' : Mat g ℂ) (M' : Model ι Ω'), M.Conjugates (τ ^ k) M' ∧
      classes M'.law.quasiLog = act ((f k).map ι) (classes M.integrals)) :
    ∃ (H : Subgroup (ℂ ≃+* ℂ)) (B : Type) (_ : CommRing B) (_ : Algebra ℂ_[2] B) (P : PeriodAlgebra 2 H τ B)
      (W : Submodule ℂ_[2] (Fin (g + g) → ℂ_[2])) (X : Mat (g + g) B),
      (H : Set (ℂ ≃+* ℂ)) ∈ decomposition ι ∧ (H : Set (ℂ ≃+* ℂ)) ⊆ N ∧ IsPeriodMatrixOn ι Ω e f P S W X ∧
        ∀ A, act A (classes M.integrals) = 0 → Kills A W X := by
  have H := I.points g Ω M
  obtain ⟨Z, hZ, commutator⟩ := exists_commutator_mem H I
  have fix : ∀ᶠ σ in decomposition ι, ∀ c ∈ Z, σ c = c := Z.eventually_all.2 fun c hc =>
    decomposition_le_fixing (S := ∅) (by simp) <| Filter.mem_iInf_of_mem c <|
      Filter.mem_iInf_of_mem ((hZ c hc).tower_top _) (Filter.mem_principal_self _)
  obtain ⟨K, fin, normal, hK, small, maps⟩ := exists_large_field I finite alg (Filter.inter_mem hN fix) hS
  obtain ⟨D, i, label, point⟩ := exists_torsion_connectedPart_weilPairing H
  obtain ⟨P⟩ := nonempty_periodRing sen K (isRootSystem_weilRoot ι)
  have hF := I.law g Ω M K hK
  obtain ⟨π, hπ⟩ := ProP.Comparison.periodMapExists 2 g K _ _ P D (isRootSystem_weilRoot ι) hF
  have per := isSimilitude_periodMatrix M
  refine (exists_periodMatrix (ι := ι) (e := e) (f := f) (S := S) (periodAlgebra P hτ)
    (fun t => eighthOfPeriods π (i t)) (M.per⁻¹.map ι) (per.inv.map (ι : ℂ →+* ℂ_[2]))
    (fun σ h => (small σ h).2) (commutator _ fun σ h => ⟨h.1, (small σ h).2, (small σ h).1.2⟩)
    (fun s t => ?_) (fun c t => ?_) (fun s t => eighth_legendre hπ (label s) (label t)) (fun σ h s => ?_)
    (fun φ hφ => ?_) fun k hk t => ?_).elim
    fun X hX => ⟨_, _, _, _, _, _, X, galoisGroup_mem_decomposition, fun σ h => (small σ h).1.1, hX.1,
      fun A hA => hX.2 A fun t => mulVec_eighth_eq_zero hπ hF (fun m => ?_) hA _⟩
  · exact (congrArg (eighthOfPeriods π) (i.map_add s t)).trans (eighth_add hπ ..)
  · exact (congrArg (eighthOfPeriods π) (i.map_smul c t)).trans (eighth_smul hπ ..)
  · obtain ⟨t, ht, pt⟩ := exists_conjugate_tatePoint H I H h.1
      ⟨(small σ h).2, fun a β β' => h.2 _ (hK.2 a β β')⟩
      (Varieties.isTateMatrix_tate 2 M.isPeriodMatrix (small σ h).2) s
    simp only [← point] at pt
    exact ⟨t, ht, eighth_gal hπ hτ h pt⟩
  · have h := I.homs _ _ _ _ M M φ (hS φ hφ)
    refine ⟨1, one_ne_zero, M.per.map ι * φ.map (Int.cast : ℤ → ℂ_[2]) * M.per⁻¹.map ι, ?_, fun s => ?_⟩
    · rw [← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ per.isUnit_det]
      simp
    obtain ⟨t, ht, pt⟩ := exists_map_tatePoint H h s
    simp only [← point] at pt
    exact ⟨t, by rwa [one_smul],
      eighth_natural hπ hF h.constantCoeff_eq h.integral (maps φ hφ) (classes_subst_quasiLog h) pt⟩
  · obtain ⟨Ω', M', conj, bounded⟩ := hf k hk
    exact eighth_hodge hπ hF I hτ (Varieties.isInertial_pow hτ k) conj bounded (point · t)
  · rw [← i.map_zero, point, Submodule.coe_zero, tatePoint_eq H labels_zero, map_zero, H.zero.2]

end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
