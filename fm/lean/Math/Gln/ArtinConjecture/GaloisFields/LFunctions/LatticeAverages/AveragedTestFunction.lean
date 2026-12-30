import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.ProperSection
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.WhittakerOfAverage
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem col (Q : QL G) {n r c : ℕ} (hc : r ≤ c) (l : ℕ) {ω : Q.x.Kˣ →* ℂˣ}
    {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ} (hΦ : Q.Test ω Φ) :
    Q.Test ω (Q.colInt n r c l Φ) ∧ Q.InertWhittakerOfTestFunction (Q.colInt n r c l Φ) = columnAverage Q.Dx n r c l (Q.InertWhittakerOfTestFunction Φ) := by
  have hK := ArtinGaloisProofs.TestFunctionAverage.box_cpt (x := Q.x) r ((Q.x.q : ℝ) ^ l)
  have hKm := ArtinGaloisProofs.TestFunctionAverage.box_meas (x := Q.x) r ((Q.x.q : ℝ) ^ l)
  have hT := ArtinGaloisProofs.TestFunctionAverage.test_weightedAverage_inert Q hc hΦ hK hKm (fun _ => 1) (Measure.pi fun _ => Q.Dx.dx)
  have hW := fun g => whittaker_average_eq_integral_translate Q hc hΦ hK hKm (fun _ => 1) continuous_const g
  simp only [one_mul] at hT hW
  exact ⟨hT, funext hW⟩

theorem fold (Q : QL G) {n r : ℕ} (lv : ℕ → ℕ) {ω : Q.x.Kˣ →* ℂˣ} :
    ∀ (l : List ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ), Q.Test ω Φ →
      Q.InertWhittakerOfTestFunction (l.foldl (fun Ψ i => Q.colInt n r (r + 1 + i) (lv i) Ψ) Φ) =
        l.foldl (fun Ψ i => columnAverage Q.Dx n r (r + 1 + i) (lv i) Ψ) (Q.InertWhittakerOfTestFunction Φ)
  | [], _, _ => rfl
  | i :: l, Φ, h => by
    have hc := col Q (r := r) (c := r + 1 + i) (by omega) (lv i) h
    rw [List.foldl_cons, List.foldl_cons, fold Q lv l _ hc.1, hc.2]

end ArtinGaloisProofs.WhittakerOfAverage

theorem ArtinGalois.EllipticWhittakerLocal.inertWhittakerOfAverageAllFields_holds : ArtinGalois.EllipticWhittakerLocal.InertWhittakerOfAverageAllFields := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertWhittakerOfAverageAllFields
  intro F k _ _ _ _ _ G m r' _ Q ω Φ hΦ L lv g
  have hK := ArtinGaloisProofs.TestFunctionAverage.box_cpt (x := Q.x) (r' + 1) ((Q.x.q : ℝ) ^ L)
  have hKm := ArtinGaloisProofs.TestFunctionAverage.box_meas (x := Q.x) (r' + 1) ((Q.x.q : ℝ) ^ L)
  have hφ : Continuous fun z : Fin (r' + 1) → Q.x.K => (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ) :=
    continuous_subtype_val.comp (Q.Dx.cont.comp (continuous_apply _).neg)
  refine (congrFun (ArtinGaloisProofs.WhittakerOfAverage.fold Q (r := r' + 1) lv _ _
    (ArtinGaloisProofs.TestFunctionAverage.test_weightedAverage_inert Q le_rfl hΦ hK hKm _ (Measure.pi fun _ => Q.Dx.dx))) g).trans ?_
  refine congrFun (congrArg (fun W => List.foldl _ W _) (funext fun g' => ?_)) g
  exact ArtinGaloisProofs.WhittakerOfAverage.whittaker_average_eq_integral_translate Q le_rfl hΦ hK hKm _ hφ g'
