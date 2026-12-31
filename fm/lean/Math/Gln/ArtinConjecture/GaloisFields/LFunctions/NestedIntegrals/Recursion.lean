import Gln.ArtinConjecture.GaloisFields.LFunctions.NestedIntegrals.OneLevelExpansion
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Nest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGalois.NestingAssembly
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

theorem aux_succ (e₂ : ℝ) (k : ℕ) (Ψ : List (Grp B) → ℂ) :
    aux' W c i e₂ M (k + 1) Ψ = (2 * Real.pi : ℂ)⁻¹ * ∫ θ₀ : ℝ, ga W i e₂ θ₀ *
      nu' W c i M (fun l => aux' W c i e₂ M k fun gs => Ψ ((vv W i θ₀, l.flatMap kindPointMembers) :: gs)) := rfl

theorem measurable_cons {n : ℕ} {α : Fin (n + 1) → Type*} [∀ j, MeasurableSpace (α j)] :
    Measurable fun p : α 0 × ((j : Fin n) → α j.succ) => (Fin.cons p.1 p.2 : (j : Fin (n + 1)) → α j) := by
  rw [measurable_pi_iff]
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Fin.cons_zero]; exact measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

theorem nestedGroups_succ {k : ℕ} (θ : Fin (k + 1) → ℝ) (d : Fin (k + 1) → KindTuple B) (t : (j : Fin (k + 1)) → Fin (d j).1 → ℝ) :
    gsD W i M θ d t = (vv W i (θ 0), l1 W i M (d 0).2 (t 0)) :: gsD W i M (Fin.tail θ) (Fin.tail d) (Fin.tail t) := by
  rw [gsD, List.ofFn_succ]; rfl

theorem nestedWeight_succ {k : ℕ} (d : Fin (k + 1) → KindTuple B) (t : (j : Fin (k + 1)) → Fin (d j).1 → ℝ) :
    wD W c i M d t = w1 W c i M (d 0).2 (t 0) * wD W c i M (Fin.tail d) (Fin.tail t) := by
  rw [wD, Fin.prod_univ_succ]; rfl

theorem mem_cons {P : Finset (Kind B)} {k : ℕ} {d₀ : KindTuple B} {d' : Fin k → KindTuple B} (h₀ : d₀ ∈ LL c P)
    (h' : d' ∈ Fintype.piFinset fun _ : Fin k => LL c P) :
    (Fin.cons d₀ d' : Fin (k + 1) → KindTuple B) ∈ Fintype.piFinset fun _ : Fin (k + 1) => LL c P := by
  rw [Fintype.mem_piFinset] at h' ⊢
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa using h₀
  · simpa using h' j

theorem box_cons {k : ℕ} {d : Fin (k + 1) → KindTuple B} {t₀ : Fin (d 0).1 → ℝ} {t' : (j : Fin k) → Fin (d j.succ).1 → ℝ}
    (h₀ : ∀ a, t₀ a ∈ rng W c i ((d 0).2 a)) (h' : ∀ j a, t' j a ∈ rng W c i ((d j.succ).2 a)) :
    ∀ j a, (Fin.cons t₀ t' : (j : Fin (k + 1)) → Fin (d j).1 → ℝ) j a ∈ rng W c i ((d j).2 a) := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa using h₀
  · simpa using h' j

structure Good (P : Finset (Kind B)) (k : ℕ) (Ψ : List (Grp B) → ℂ) : Prop where
  van : ∀ gs, c.R < rkG gs → Ψ gs = 0
  meas : ∀ d ∈ Fintype.piFinset (fun _ : Fin k => LL c P),
    Measurable fun q : (Fin k → ℝ) × ((j : Fin k) → Fin (d j).1 → ℝ) => Ψ (gsD W i M q.1 d q.2)
  bd : ∃ K, ∀ d ∈ Fintype.piFinset (fun _ : Fin k => LL c P), ∀ θ t,
    (∀ j a, t j a ∈ rng W c i ((d j).2 a)) → ‖Ψ (gsD W i M θ d t)‖ ≤ K

theorem levelSum_congr {P : Finset (Kind B)} {Φ Φ' : List (Ptc B) → ℂ}
    (h : ∀ d ∈ LL c P, ∀ t, (∀ a, t a ∈ rng W c i (d.2 a)) → Φ (l1 W i M d.2 t) = Φ' (l1 W i M d.2 t)) :
    nuQ W c i M P Φ = nuQ W c i M P Φ' := by
  unfold nuQ
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_range_boxMeasure W c i d.2] with t ht
  rw [h d hd t ht]

theorem nestedIntegral_zero (e₂ : ℝ) (P : Finset (Kind B)) (Ψ : List (Grp B) → ℂ) : DD W c i M e₂ P 0 Ψ = Ψ [] := by
  simp [DD, cD, gD, wD, gsD, productBoxMeasure, volume_pi, measureReal_def, Measure.pi_univ]

end ArtinGaloisProofs.A6Nest
