import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.QuotientStokes
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.AlternatingMapIntegrals
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {q : ℕ}
omit [FiniteDimensional ℝ E] in
theorem expand {ι' : Type} [Fintype ι'] [DecidableEq ι'] (b : Module.Basis ι' ℝ E) (A : E [⋀^Fin q]→ₗ[ℝ] G)
    (v : Fin q → E) : A v = ∑ s : Fin q → ι', (∏ k, b.coord (s k) (v k)) • A (fun k => b (s k)) := by
  have hv : v = fun k => ∑ i, b.coord i (v k) • b i := funext fun k => by
    simp only [Module.Basis.coord_apply]; exact (b.sum_repr (v k)).symm
  conv_lhs => rw [hv]
  rw [show A (fun k => ∑ i, b.coord i (v k) • b i) = A.toMultilinearMap (fun k => ∑ i, b.coord i (v k) • b i) from rfl,
    MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [MultilinearMap.map_smul_univ]; rfl

theorem cont_alt (A : E [⋀^Fin q]→ₗ[ℝ] G) : Continuous A := by
  classical
  let b := Module.finBasis ℝ E
  have h : (A : (Fin q → E) → G) = fun v => ∑ s : Fin q → Fin (Module.finrank ℝ E),
      (∏ k, b.coord (s k) (v k)) • A (fun k => b (s k)) := funext (expand b A)
  rw [h]
  refine continuous_finsetSum _ fun s _ => Continuous.smul ?_ continuous_const
  exact continuous_finsetProd _ fun k _ =>
    (LinearMap.continuous_of_finiteDimensional (b.coord (s k))).comp (continuous_apply k)

theorem mk_int {α : Type} [MeasurableSpace α] (μ : Measure α) (F : (Fin q → E) → α → G)
    (hint : ∀ v, Integrable (F v) μ) (halt : ∀ᵐ z ∂μ, ∃ f : E [⋀^Fin q]→L[ℝ] G, ∀ v, f v = F v z) :
    ∃ w : E [⋀^Fin q]→L[ℝ] G, ∀ v, w v = ∫ z, F v z ∂μ := by
  let A : E [⋀^Fin q]→ₗ[ℝ] G :=
    { toFun := fun v => ∫ z, F v z ∂μ
      map_update_add' := fun {_} v i x y => by
        rw [← integral_add (hint _) (hint _)]
        refine integral_congr_ae (halt.mono fun z ⟨f, hf⟩ => ?_)
        simp only [← hf]; exact f.map_update_add v i x y
      map_update_smul' := fun {_} v i c x => by
        rw [← integral_smul]
        refine integral_congr_ae (halt.mono fun z ⟨f, hf⟩ => ?_)
        simp only [← hf]; exact f.map_update_smul v i c x
      map_eq_zero_of_eq' := fun v i j hij hne => by
        rw [← integral_zero α G]
        refine integral_congr_ae (halt.mono fun z ⟨f, hf⟩ => ?_)
        simp only [← hf]; exact f.map_eq_zero_of_eq v hij hne }
  exact ⟨⟨⟨A.toMultilinearMap, cont_alt A⟩, A.map_eq_zero_of_eq'⟩, fun v => rfl⟩

theorem contDiffOn_alternating_of_basis [FiniteDimensional ℝ G] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : P → E [⋀^Fin q]→L[ℝ] G) (s : Set P)
    (h : ∀ t : Fin q → Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞ (fun x => g x (fun k => Module.finBasis ℝ E (t k))) s) :
    ContDiffOn ℝ ∞ g s := by
  classical
  let b := Module.finBasis ℝ E
  let Ψ : (E [⋀^Fin q]→L[ℝ] G) →ₗ[ℝ] ((Fin q → Fin (Module.finrank ℝ E)) → G) :=
    { toFun := fun w t => w (fun k => b (t k))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : LinearMap.ker Ψ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun w hw => ?_
    ext v
    have e := expand b w.toAlternatingMap v
    have h0 : ∀ t : Fin q → Fin (Module.finrank ℝ E), w.toAlternatingMap (fun k => b (t k)) = 0 :=
      fun t => by simpa [Ψ] using congrFun hw t
    have h1 : w.toAlternatingMap v = 0 := by
      rw [e]; exact Finset.sum_eq_zero fun t _ => by rw [h0 t, smul_zero]
    simpa using h1
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective Ψ hinj
  let Lc : ((Fin q → Fin (Module.finrank ℝ E)) → G) →L[ℝ] (E [⋀^Fin q]→L[ℝ] G) :=
    ⟨L, LinearMap.continuous_of_finiteDimensional L⟩
  have hg : g = fun x => Lc (fun t => g x (fun k => b (t k))) := funext fun x => by
    have := congrArg (fun f => f (g x)) hL
    simpa [Lc, Ψ] using this.symm
  rw [hg]
  exact Lc.contDiff.comp_contDiffOn (contDiffOn_pi.2 h)

end ArtinGaloisProofs.AlternatingMapIntegrals
