import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Cochains
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms.TaylorExpansion
noncomputable section
open Filter Topology
open MvPolynomial (eval)
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
namespace Pt
variable (x : Pt p R) {F G : (R → ℂ_[p]) → ℂ_[p]}
theorem tendsto_eval (P : MvPolynomial R ℂ_[p]) : Tendsto (fun u => ‖eval u P‖) x.near (𝓝 (x (MvPolynomial.aeval id P))) := 
  tendsto_iInf' P tendsto_comap
theorem tendsto_coord (a : R) : Tendsto (fun u => ‖u a‖) x.near (𝓝 (x a)) := by simpa using x.tendsto_eval (.X a)
theorem near_eq : x.near = AnalyticGerms₂.nearTo fun P => x (MvPolynomial.aeval id P) := rfl
theorem thick : AnalyticGerms₂.Thick x.near := AnalyticGerms₂.thick_nearTo _
variable {x} in
theorem isAnalytic_iff_mem_germs : x.IsAnalyticNear F ↔ F ∈ AnalyticGerms₂.germs x.near := by
  rw [AnalyticGerms₂.mem_germs]
  refine ⟨fun ⟨N, m, h⟩ => ?_, fun ⟨N, m, h⟩ => ⟨N, m, fun ε e => ?_⟩⟩
  · obtain ⟨P, Q, k⟩ := h 1 one_pos
    refine ⟨_, inter_mem m ((x.tendsto_eval P).eventually (ge_mem_nhds (lt_add_one _))), ⟨x (MvPolynomial.aeval id P) + 1 + 1, fun u m => ?_⟩, fun ε e => ?_⟩
    · exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add ((norm_div _ _).trans_le ((div_le_self (norm_nonneg _) (k u m.1).1).trans m.2)) (k u m.1).2)
    · obtain ⟨P, Q, k⟩ := h ε e
      exact ⟨fun u => eval u P / eval u Q, ⟨P, Q, fun u m => ⟨(k u m.1).1, rfl⟩⟩, fun u m => (k u m.1).2⟩
  · obtain ⟨g, ⟨P, Q, a⟩, k⟩ := h.2 ε e
    exact ⟨P, Q, fun u m => ⟨(a u m).1, (a u m).2 ▸ k u m⟩⟩
theorem tendsto_comp (f : S →ₐ[ℂ_[p]] R) : Tendsto (· ∘ f) x.near (x.comap f).near := AnalyticGerms₂.tendsto_nearTo.2 fun P => by
  simpa [MvPolynomial.eval_rename, MvPolynomial.aeval_rename, MvPolynomial.comp_aeval_apply] using x.tendsto_eval (P.rename f)
theorem isOpen_near (N : Set (R → ℂ_[p])) : IsOpen {x : Pt p R | N ∈ x.near} := 
  (AnalyticGerms₂.isOpen_nearTo N).preimage (f := fun (x : Pt p R) P => x (MvPolynomial.aeval id P)) (by fun_prop)
theorem isOpen_setOf_isAnalytic (F : (R → ℂ_[p]) → ℂ_[p]) : IsOpen {x : Pt p R | x.IsAnalyticNear F} := 
  isOpen_iff_eventually.2 fun _ ⟨N, m, h⟩ => ((isOpen_near N).eventually_mem m).mono fun _ m => ⟨N, m, h⟩
theorem isAnalytic_const (c : ℂ_[p]) : x.IsAnalyticNear fun _ => c := isAnalytic_iff_mem_germs.2 ((AnalyticGerms₂.germs _).algebraMap_mem c)
theorem isAnalytic_coord (a : R) : x.IsAnalyticNear (· a) := isAnalytic_iff_mem_germs.2 (x.thick.coord a)
variable {x}
theorem IsAnalyticNear.congr (h : x.IsAnalyticNear F) (e : F =ᶠ[x.near] G) : x.IsAnalyticNear G := isAnalytic_iff_mem_germs.2 (AnalyticGerms₂.germs_congr (isAnalytic_iff_mem_germs.1 h) e)
theorem IsAnalyticNear.mul (h : x.IsAnalyticNear F) (k : x.IsAnalyticNear G) : x.IsAnalyticNear (F * G) := isAnalytic_iff_mem_germs.2 (mul_mem (isAnalytic_iff_mem_germs.1 h) (isAnalytic_iff_mem_germs.1 k))
theorem IsAnalyticNear.inv (h : x.IsAnalyticNear F) {c : ℝ} (c0 : 0 < c) (e : ∀ᶠ u in x.near, c ≤ ‖F u‖) : x.IsAnalyticNear F⁻¹ := isAnalytic_iff_mem_germs.2 (AnalyticGerms₂.germs_inv (isAnalytic_iff_mem_germs.1 h) c0 e)
theorem isAnalytic_cylinderInv {ε : ℝ} {a : R} (h : ε < x a) : x.IsAnalyticNear (CylinderFunction.inv ε a : CylinderFunction ℂ_[p] R) := by
  have l := (x.tendsto_coord a).eventually (lt_mem_nhds h)
  by_cases e : 0 < ε
  · exact ((x.isAnalytic_coord a).inv e (l.mono fun _ => le_of_lt)).congr (l.mono fun u l => by simp [CylinderFunction.inv_apply, e, l])
  · exact x.isAnalytic_zero.congr (.of_forall fun u => by simp [CylinderFunction.inv_apply, e])
theorem IsAnalyticNear.rename {f : S →ₐ[ℂ_[p]] R} {F} (h : (x.comap f).IsAnalyticNear F) : x.IsAnalyticNear fun u => F (u ∘ f) := 
  isAnalytic_iff_mem_germs.2 ((x.comap f).thick.comp (isAnalytic_iff_mem_germs.1 h) (x.tendsto_comp f) fun i => x.thick.coord (f i))
theorem IsAnalyticNear.pd {F : CylinderFunction ℂ_[p] R} (h : x.IsAnalyticNear F) (a : R) : x.IsAnalyticNear (CylinderFunction.pd a F) := isAnalytic_iff_mem_germs.2 (x.thick.pd (isAnalytic_iff_mem_germs.1 h) a)
theorem IsAnalyticNear.exists_tendsto (h : x.IsAnalyticNear F) : ∃ r, Tendsto (‖F ·‖) x.near (𝓝 r) := by
  obtain e | _ := x.near.eq_or_neBot
  · simp [e]
  obtain ⟨N, m, h⟩ := h
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε e => ?_⟩)
  obtain ⟨P, Q, k⟩ := h (ε / 4) (by positivity)
  have t := (x.tendsto_eval P).div (x.tendsto_eval Q)
    (one_pos.trans_le (ge_of_tendsto (x.tendsto_eval Q) (eventually_of_mem m fun u m => (k u m).1))).ne'
  refine ⟨_, image_mem_map ((eventually_of_mem m fun u m => (abs_norm_sub_norm_le _ _).trans (k u m).2).and
    (Metric.tendsto_nhds.1 t (ε / 4) (by positivity))), ?_⟩
  simp only [Set.forall_mem_image, Real.dist_eq, abs_le, abs_lt, norm_div, Pi.div_apply]
  rintro u ⟨⟨_, _⟩, _, _⟩ v ⟨⟨_, _⟩, _, _⟩
  constructor <;> linarith
theorem IsAnalyticNear.exists_cylinderFunction_of_isAnalyticNear (h : x.IsAnalyticNear F) : ∃ G : CylinderFunction ℂ_[p] R, F =ᶠ[x.near] G := x.thick.exists_cylinderFunction_of_mem_germs (isAnalytic_iff_mem_germs.1 h)
end Pt
end ArtinSoluble.L.BerkovichSpaces
