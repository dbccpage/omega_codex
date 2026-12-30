import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.TrivialFamily
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField ArtinGalois.Par Filter
open LocalCorrespondence (lf WD)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InductionFunctionalEquation
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem isLS_induced_of_isLS_above (hW : ArtinGalois.EL.WDc) {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W}
    {Φ' : ∀ w : RamanujanSelberg.Pl K, (lf w).W} (hΦ : IsGeometricFrobeniusFamily Φ) (hΦ' : IsGeometricFrobeniusFamily Φ') {S : Finset (RamanujanSelberg.Pl F)} {Λ : ℂ → ℂ}
    (hL : IsPartialLFunction₃ Φ' (PlacesAboveFinset S) φ' Λ) : IsPartialLFunction₃ Φ S φ Λ := by
  obtain ⟨x₀, hx⟩ := hL
  refine ⟨x₀, fun s hs => ⟨?_, (hx s hs).2⟩⟩
  let p : {w : RamanujanSelberg.Pl K // w ∉ PlacesAboveFinset S} → {v : RamanujanSelberg.Pl F // v ∉ S} :=
    fun w => ⟨w.1.under (𝓞 F), fun h' => w.2 (mem_placesAboveFinset.2 h')⟩
  have H := (Equiv.hasProd_iff (Equiv.sigmaFiberEquiv p)).2 (hx s hs).1
  refine H.sigma fun v => ?_
  rw [inverse_lFactor_induced_eq_prod hW h hΦ hΦ' v.1 s, ← Finset.prod_inv_distrib]
  let e : {w // p w = v} ≃ {w : RamanujanSelberg.Pl K // w ∈ fib v.1} :=
    { toFun := fun c => ⟨c.1.1, mem_fib.2 (congrArg Subtype.val c.2)⟩
      invFun := fun w => ⟨⟨w.1, fun h' => v.2 (by rw [← mem_fib.1 w.2]; exact mem_placesAboveFinset.1 h')⟩,
        Subtype.ext (mem_fib.1 w.2)⟩
      left_inv := fun c => rfl
      right_inv := fun w => rfl }
  exact (e.hasProd_iff (f := fun w : {w : RamanujanSelberg.Pl K // w ∈ fib v.1} => ((φ'.fin w.1).WeilDeligneLFactorInv (Φ' w.1) s)⁻¹)).2
    (Finset.hasProd (fib v.1) fun w => ((φ'.fin w).WeilDeligneLFactorInv (Φ' w) s)⁻¹)

theorem hasProd_compl_mono {β : Type} (f : β → ℂ) {T T' : Finset β} (hT : T ⊆ T') {a : ℂ}
    (h : HasProd (fun x : {x // x ∉ T'} => f x) a) :
    HasProd (fun x : {x // x ∉ T} => f x) (a * ∏ x ∈ T' \ T, f x) := by
  have h1 : HasProd (({x | x ∉ T'} : Set β).mulIndicator f) a :=
    (hasProd_subtype_iff_mulIndicator (s := {x | x ∉ T'})).1 h
  have h2 : HasProd (((T' \ T : Finset β) : Set β).mulIndicator f) (∏ x ∈ T' \ T, f x) :=
    (hasProd_subtype_iff_mulIndicator (s := ((T' \ T : Finset β) : Set β))).1 (Finset.hasProd _ f)
  have h3 := h1.mul h2
  refine (hasProd_subtype_iff_mulIndicator (s := {x | x ∉ T})).2 ?_
  convert h3 using 1
  funext x
  simp only [Set.mulIndicator, Set.mem_ofPred_eq, Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe]
  by_cases hx : x ∈ T <;> by_cases hx' : x ∈ T' <;> simp [hx, hx']
  all_goals exact absurd (hT hx) hx'

theorem isLS_of_subset_mul_inv_prod (φ : Fam K) {Φ : ∀ w : RamanujanSelberg.Pl K, (lf w).W} {T T' : Finset (RamanujanSelberg.Pl K)} (hT : T ⊆ T')
    {Λ : ℂ → ℂ} (hL : IsPartialLFunction₃ Φ T' φ Λ) : IsPartialLFunction₃ Φ T φ (fun s => Λ s * (∏ w ∈ T' \ T, (φ.fin w).WeilDeligneLFactorInv (Φ w) s)⁻¹) := by
  obtain ⟨x₀, hx₀⟩ := hL
  choose y hy using fun w => inverse_lFactor_ne_zero_of_large_re (φ.fin w) (Φ w)
  refine ⟨|x₀| + ∑ w ∈ T' \ T, |y w|, fun s hs => ?_⟩
  have hsum : 0 ≤ ∑ w ∈ T' \ T, |y w| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs0 : x₀ < s.re := by linarith [le_abs_self x₀]
  obtain ⟨h1, h2⟩ := hx₀ s hs0
  have hne : ∀ w ∈ T' \ T, (φ.fin w).WeilDeligneLFactorInv (Φ w) s ≠ 0 := fun w hw => hy w s (by
    have := Finset.single_le_sum (f := fun w => |y w|) (fun _ _ => abs_nonneg _) hw
    linarith [le_abs_self (y w), abs_nonneg x₀])
  refine ⟨?_, mul_ne_zero h2 (inv_ne_zero (Finset.prod_ne_zero_iff.2 hne))⟩
  have := hasProd_compl_mono (fun w => ((φ.fin w).WeilDeligneLFactorInv (Φ w) s)⁻¹) hT h1
  rwa [Finset.prod_inv_distrib] at this

theorem tr_cast {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : WD x n) : (h ▸ V : WD x m).tr = V.tr := by
  subst h; rfl

theorem poly_dual {φ φd : Fam K} (hp : Poly φ) (hd : Dual φ φd) : Poly φd := by
  obtain ⟨h, hv, -, -⟩ := hd
  obtain ⟨B, hB⟩ := hp
  refine ⟨B, hB.mono fun v hv' w => ?_⟩
  rw [ArtinGaloisProofs.FunctionalEquationGammaDivision.tr_dual (hv v) w, tr_cast, ← h]
  have := hv' w⁻¹
  have hdeg : LocalCorrespondence.LF.deg w⁻¹ = -LocalCorrespondence.LF.deg w := by simp [LocalCorrespondence.LF.deg]
  rwa [hdeg, Int.cast_neg, abs_neg] at this

theorem eventually_codiscrete_prod_inverseLFactor_ne_zero (φ : Fam K) (Φ : ∀ w : RamanujanSelberg.Pl K, (lf w).W) (U : Finset (RamanujanSelberg.Pl K)) :
    (∀ᶠ s in codiscrete ℂ, ∏ w ∈ U, (φ.fin w).WeilDeligneLFactorInv (Φ w) s ≠ 0) ∧
    ∀ᶠ s in codiscrete ℂ, ∏ w ∈ U, (φ.fin w).WeilDeligneLFactorInv (Φ w) (1 - s) ≠ 0 := by
  choose x₀ hx₀ using fun w => inverse_lFactor_ne_zero_of_large_re (φ.fin w) (Φ w)
  set t : ℝ := ∑ w ∈ U, |x₀ w| + 1
  have hne : ∏ w ∈ U, (φ.fin w).WeilDeligneLFactorInv (Φ w) (t : ℂ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro w hw
    refine hx₀ w _ ?_
    simp only [Complex.ofReal_re, t]
    have := Finset.single_le_sum (f := fun w => |x₀ w|) (fun _ _ => abs_nonneg _) hw
    linarith [le_abs_self (x₀ w)]
  have hd : Differentiable ℂ fun s => ∏ w ∈ U, (φ.fin w).WeilDeligneLFactorInv (Φ w) s :=
    diff_prod U _ fun w => ArtinGaloisProofs.FunctionalEquationGammaDivision.differentiable_inverseLFactor₂ (φ.fin w) (Φ w)
  have hd' : Differentiable ℂ fun s => ∏ w ∈ U, (φ.fin w).WeilDeligneLFactorInv (Φ w) (1 - s) :=
    diff_prod U (fun w s => (φ.fin w).WeilDeligneLFactorInv (Φ w) (1 - s)) fun w =>
      (ArtinGaloisProofs.FunctionalEquationGammaDivision.differentiable_inverseLFactor₂ (φ.fin w) (Φ w)).comp ((differentiable_const 1).sub differentiable_id)
  refine ⟨?_, ?_⟩
  · exact AnalyticOnNhd.preimage_zero_mem_codiscrete (x := (t : ℂ)) (fun z _ => hd.analyticAt z) hne
  · refine AnalyticOnNhd.preimage_zero_mem_codiscrete (x := 1 - (t : ℂ)) (fun z _ => hd'.analyticAt z) ?_
    simpa using hne

theorem meromorphicOn_mul_inv_prod_inverseLFactor (φ : Fam K) (Φ : ∀ w : RamanujanSelberg.Pl K, (lf w).W) (U : Finset (RamanujanSelberg.Pl K)) {Λ : ℂ → ℂ}
    (hm : MeromorphicOn Λ Set.univ) :
    MeromorphicOn (fun s => Λ s * (∏ w ∈ U, (φ.fin w).WeilDeligneLFactorInv (Φ w) s)⁻¹) Set.univ := by
  have hd : Differentiable ℂ fun s => ∏ w ∈ U, (φ.fin w).WeilDeligneLFactorInv (Φ w) s :=
    diff_prod U _ fun w => ArtinGaloisProofs.FunctionalEquationGammaDivision.differentiable_inverseLFactor₂ (φ.fin w) (Φ w)
  have ha : AnalyticOnNhd ℂ (fun s => ∏ w ∈ U, (φ.fin w).WeilDeligneLFactorInv (Φ w) s) Set.univ := fun z _ => hd.analyticAt z
  exact hm.mul ha.meromorphicOn.inv

end ArtinGaloisProofs.InductionFunctionalEquation
