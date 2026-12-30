import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.RayArgumentIndependence
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

section rho
variable {J : Type} [Fintype J] [DecidableEq J] {m : ℕ} (j0 : J) (e : Fin m ≃ {j : J // j ≠ j0})

def Aof (W : Fin m → J → J → ℂ) : J → J → J → ℂ := fun j => if h : j = j0 then 0 else W (e.symm ⟨j, h⟩)

lemma Aof_e (W : Fin m → J → J → ℂ) (k : Fin m) : Aof j0 e W (e k) = W k := by
  have h : (e k : J) ≠ j0 := (e k).2
  simp only [Aof, h, dif_neg, not_false_eq_true, Subtype.coe_eta, Equiv.symm_apply_apply]

lemma Aof_update (W : Fin m → J → J → ℂ) (k : Fin m) (w : J → J → ℂ) :
    Aof j0 e (Function.update W k w) = Function.update (Aof j0 e W) (e k) w := by
  funext j
  by_cases hk : j = e k
  · subst hk; rw [Aof_e, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hk]
    by_cases hj : j = j0
    · simp [Aof, hj]
    · have hne : e.symm ⟨j, hj⟩ ≠ k := fun h => hk (by rw [← h, Equiv.apply_symm_apply])
      simp only [Aof, hj, dif_neg, not_false_eq_true, Function.update_of_ne hne]

variable (h1a : T1a) (h1b : ThetaDecayAtZero) [Nonempty J] {α : Frac J} (hα : Good α)

def rayFormMultilinear {H : J → J → ℂ} (hH : H ∈ Dom J) : MultilinearMap ℝ (fun _ : Fin m => J → J → ℂ) ℂ where
  toFun W := ray j0 α H (Aof j0 e W)
  map_update_add' := fun {inst} W k p p' => by
          have := Subsingleton.elim inst (instDecidableEqFin m); subst this
          rw [Aof_update, Aof_update, Aof_update]
          exact ray_row_add h1a h1b hα j0 hH _ (e k).2 p p'
  map_update_smul' := fun {inst} W k c p => by
          have := Subsingleton.elim inst (instDecidableEqFin m); subst this
          rw [Aof_update, Aof_update, show c • p = (c : ℂ) • p from (by ext; simp [Complex.real_smul]),
            ray_row_smul j0 α H _ (e k).2, Complex.real_smul]

def rho (H : J → J → ℂ) : (J → J → ℂ) [⋀^Fin m]→L[ℝ] ℂ :=
  if hH : H ∈ Dom J then
  { toContinuousMultilinearMap := ⟨rayFormMultilinear j0 e h1a h1b hα hH, multilinearMap_continuous _⟩
    map_eq_zero_of_eq' := fun W i k hW hik =>
      ray_eq_zero j0 α H _ (fun h => hik (e.injective (Subtype.ext h))) (e i).2 (e k).2
        (by rw [Aof_e, Aof_e, hW]) }
  else 0

lemma rho_apply {H : J → J → ℂ} (hH : H ∈ Dom J) (W : Fin m → J → J → ℂ) :
    rho j0 e h1a h1b hα H W = ray j0 α H (Aof j0 e W) := by
  simp only [rho, hH, dif_pos]; rfl

include h1a h1b hα in
lemma differentiableAt_ray (h2 : T2) {H : J → J → ℂ} (hH : H ∈ Dom J) (A : J → J → J → ℂ) :
    DifferentiableAt ℂ (fun G => ray j0 α G A) H := by
  have h := ((h2 h1a h1b) J α hα j0).1
  have hc := (h.differentiableAt (prod_mem_nhds (ArtinGaloisProofs.ThetaSmoothness.dom_open.mem_nhds hH) Filter.univ_mem)).comp
    (f := fun G : J → J → ℂ => (G, A)) H (differentiableAt_id.prodMk (differentiableAt_const A))
  exact hc

def evV : ((J → J → ℂ) [⋀^Fin m]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin m → Fin (Module.finrank ℝ (J → J → ℂ))) → ℂ) where
  toFun f k := f (fun i => Module.finBasis ℝ (J → J → ℂ) (k i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ker_evaluation_eq_bot : LinearMap.ker (evV (J := J) (m := m)) = ⊥ := by
  refine LinearMap.ker_eq_bot'.2 fun f hf => ?_
  have h : f.toContinuousMultilinearMap.toMultilinearMap = 0 :=
    Module.Basis.ext_multilinear (fun _ => Module.finBasis ℝ (J → J → ℂ)) fun k => by
      have := congrFun hf k
      simpa [evV] using this
  refine ContinuousAlternatingMap.ext fun u => ?_
  have := congrArg (fun F : MultilinearMap ℝ (fun _ : Fin m => J → J → ℂ) ℂ => F u) h
  simpa using this

lemma rho_diff (h2 : T2) {H : J → J → ℂ} (hH : H ∈ Dom J) :
    DifferentiableAt ℝ (rho j0 e h1a h1b hα) H := by
  obtain ⟨g, hg⟩ := (evV (J := J) (m := m)).exists_leftInverse_of_injective ker_evaluation_eq_bot
  let gc := LinearMap.toContinuousLinearMap g
  have e1 : rho j0 e h1a h1b hα = fun G => gc (evV (rho j0 e h1a h1b hα G)) := by
    funext G
    exact (LinearMap.congr_fun hg _).symm
  rw [e1]
  refine gc.differentiableAt.comp H ?_
  have hd : DifferentiableAt ℝ (fun G => fun k : Fin m → Fin (Module.finrank ℝ (J → J → ℂ)) =>
      ray j0 α G (Aof j0 e (fun i => Module.finBasis ℝ (J → J → ℂ) (k i)))) H :=
    differentiableAt_pi.2 fun k => (differentiableAt_ray j0 h1a h1b hα h2 hH _).restrictScalars ℝ
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [ArtinGaloisProofs.ThetaSmoothness.dom_open.mem_nhds hH] with G hG
  funext k
  simp only [evV, LinearMap.coe_mk, AddHom.coe_mk, rho_apply j0 e h1a h1b hα hG]

end rho
end ArtinGaloisProofs.RayFormClosedness
