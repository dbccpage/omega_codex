import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.RootChain.Congruence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SphericalRootChain
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {d : Bool}

def RootElementProduct {m : ℕ} (L : Fin m → RadicalRoot d n) (x : Fin m → kv v) : SpinorGL (kv v) n :=
  (List.ofFn fun j => nb (Pi.single (L j) (x j))).prod

theorem PL_fin_zero_eq_one (L : Fin 0 → RadicalRoot d n) (x : Fin 0 → kv v) : RootElementProduct L x = 1 := by simp [RootElementProduct]

theorem PL_succ_eq_nb_mul {m : ℕ} (L : Fin (m + 1) → RadicalRoot d n) (x : Fin (m + 1) → kv v) :
    RootElementProduct L x = nb (Pi.single (L 0) (x 0)) * RootElementProduct (fun j => L j.succ) (fun j => x j.succ) := by
  simp [RootElementProduct, List.ofFn_succ]

theorem PL_mem_Gs (hnn : GeneralLinearForms.SpinorGroup.St_nn) {m : ℕ} (L : Fin m → RadicalRoot d n) (x : Fin m → kv v) : RootElementProduct L x ∈ SpinorNormaliser (kv v) n d := by
  induction m with
  | zero => rw [PL_fin_zero_eq_one]; exact Subgroup.one_mem _
  | succ m ih => rw [PL_succ_eq_nb_mul]; exact Subgroup.mul_mem _ ((hnn (kv v) n d).mem _).2 (ih _ _)

theorem continuous_oppositeUnipotent₂ (hcont : GeneralLinearForms.SpinorGroup.St_cont) : Continuous (nb : (RadicalRoot d n → kv v) → SpinorGL (kv v) n) := by
  have h := (hcont (kv v) n d).2.1
  show Continuous fun x => ww (kv v) n * nn x * (ww (kv v) n)⁻¹
  exact (continuous_const.mul h).mul continuous_const

theorem continuous_PL (hcont : GeneralLinearForms.SpinorGroup.St_cont) {m : ℕ} (L : Fin m → RadicalRoot d n) :
    Continuous (fun x : Fin m → kv v => RootElementProduct L x) := by
  induction m with
  | zero => simp only [PL_fin_zero_eq_one]; exact continuous_const
  | succ m ih =>
    simp only [PL_succ_eq_nb_mul]
    have c1 : Continuous fun x : Fin (m + 1) → kv v => nb (Pi.single (L 0) (x 0)) :=
      (continuous_oppositeUnipotent₂ hcont).comp ((continuous_single (L 0)).comp (continuous_apply (0 : Fin (m + 1))))
    have c2 : Continuous fun x : Fin (m + 1) → kv v => RootElementProduct (fun j => L j.succ) (fun j => x j.succ) :=
      (ih fun j => L j.succ).comp (continuous_pi fun j => continuous_apply j.succ)
    exact c1.mul c2

theorem F_cont (hsec : St_sec) {θ : ℤ} {ε : ℂ} (hε : ε ≠ 0) {χ : Fin n → ℂ} {τ : ℤ} {F : SpinorGL (kv v) n → ℂ}
    (h : ChamberTransformationLaws d θ ε χ τ F) : ContinuousOn F (SpinorNormaliser (kv v) n d) :=
  (hsec k v n d θ ε 1 hε one_ne_zero).2 F fun g hg κ hκ hK => by rw [h.rt g hg κ hκ 0 hK]; simp

theorem base (hmuv : LocalHaarMeasureProperties) (L : Fin 0 → RadicalRoot d n) (F : SpinorGL (kv v) n → ℂ) (g : SpinorGL (kv v) n) :
    Integrable (fun x => F (RootElementProduct L x * g)) (localProductMeasure v (Fin 0)) ∧ ∫ x, F (RootElementProduct L x * g) ∂localProductMeasure v (Fin 0) = F g := by
  haveI : ProperSpace (kv v) := (hmuv k v).1
  haveI : (normalizedLocalHaarMeasure v).IsAddHaarMeasure := (hmuv k v).2.1
  have hu : (localProductMeasure v (Fin 0)) Set.univ = 1 := by simp [localProductMeasure]
  haveI : IsProbabilityMeasure (localProductMeasure v (Fin 0)) := ⟨hu⟩
  simp only [PL_fin_zero_eq_one, one_mul]
  exact ⟨integrable_const _, by simp⟩

theorem aestronglyMeasurable_of_continuous (hmuv : LocalHaarMeasureProperties) {m : ℕ} (Ψ : kv v × (Fin m → kv v) → ℂ) (hc : Continuous Ψ) :
    AEStronglyMeasurable Ψ ((normalizedLocalHaarMeasure v).prod (localProductMeasure v (Fin m))) := by
  haveI : ProperSpace (kv v) := (hmuv k v).1
  exact hc.aestronglyMeasurable

theorem split (hmuv : LocalHaarMeasureProperties) (hnn : GeneralLinearForms.SpinorGroup.St_nn) (hcont : GeneralLinearForms.SpinorGroup.St_cont) {m : ℕ} (L : Fin (m + 1) → RadicalRoot d n)
    (F : SpinorGL (kv v) n → ℂ) (hF : ContinuousOn F (SpinorNormaliser (kv v) n d)) (g : SpinorGL (kv v) n) (hg : g ∈ SpinorNormaliser (kv v) n d)
    (h1 : ∀ h ∈ SpinorNormaliser (kv v) n d, Integrable (fun y => F (nb (Pi.single (L 0) y) * h)) (normalizedLocalHaarMeasure v))
    (h2 : Integrable (fun x' : Fin m → kv v => ∫ y, ‖F (nb (Pi.single (L 0) y) * (RootElementProduct (fun j => L j.succ) x' * g))‖ ∂normalizedLocalHaarMeasure v)
      (localProductMeasure v (Fin m))) :
    Integrable (fun x => F (RootElementProduct L x * g)) (localProductMeasure v (Fin (m + 1))) ∧ ∫ x, F (RootElementProduct L x * g) ∂localProductMeasure v (Fin (m + 1)) =
      ∫ x', (∫ y, F (nb (Pi.single (L 0) y) * (RootElementProduct (fun j => L j.succ) x' * g)) ∂normalizedLocalHaarMeasure v) ∂localProductMeasure v (Fin m) := by
  haveI : ProperSpace (kv v) := (hmuv k v).1
  haveI : (normalizedLocalHaarMeasure v).IsAddHaarMeasure := (hmuv k v).2.1
  let Ψ : kv v × (Fin m → kv v) → ℂ := fun p => F (nb (Pi.single (L 0) p.1) * (RootElementProduct (fun j => L j.succ) p.2 * g))
  have hc : Continuous Ψ := by
    refine hF.comp_continuous ?_ fun p => ?_
    · exact ((continuous_oppositeUnipotent₂ hcont).comp ((continuous_single (L 0)).comp continuous_fst)).mul
        (((continuous_PL hcont _).comp continuous_snd).mul continuous_const)
    · exact Subgroup.mul_mem _ ((hnn (kv v) n d).mem _).2 (Subgroup.mul_mem _ (PL_mem_Gs hnn _ _) hg)
  haveI : SigmaFinite (localProductMeasure v (Fin m)) := by unfold localProductMeasure; infer_instance
  have hΨi : Integrable Ψ ((normalizedLocalHaarMeasure v).prod (localProductMeasure v (Fin m))) := by
    refine (integrable_prod_iff' (aestronglyMeasurable_of_continuous hmuv Ψ hc)).2 ⟨Filter.Eventually.of_forall fun x' => ?_, h2⟩
    show Integrable (fun y => F (nb (Pi.single (L 0) y) * (RootElementProduct (fun j => L j.succ) x' * g))) (normalizedLocalHaarMeasure v)
    exact h1 (RootElementProduct (fun j => L j.succ) x' * g) (Subgroup.mul_mem _ (PL_mem_Gs hnn _ _) hg)
  have e : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => kv v) 0) (localProductMeasure v (Fin (m + 1)))
      ((normalizedLocalHaarMeasure v).prod (localProductMeasure v (Fin m))) := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => normalizedLocalHaarMeasure v) 0
  have hcomp : (fun x => F (RootElementProduct L x * g)) = Ψ ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => kv v) 0 := by
    funext x
    simp [Ψ, PL_succ_eq_nb_mul, mul_assoc, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hcomp]; exact (e.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hΨi
  · rw [hcomp]
    exact (e.integral_comp' Ψ).trans (integral_prod_symm Ψ hΨi)

end GeneralLinearForms.Proofs₂.SphericalRootChain
