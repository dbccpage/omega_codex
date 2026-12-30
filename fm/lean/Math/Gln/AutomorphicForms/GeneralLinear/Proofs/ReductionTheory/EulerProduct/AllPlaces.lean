import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductAllPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem countable_finite_places (k : Type) [Field k] [NumberField k] : Countable (Pl k) := by
  have h : Function.Injective (fun v : Pl k => v.asIdeal) := fun a b e => HeightOneSpectrum.ext e
  have hc : Countable (Ideal (𝓞 k)) := by
    rw [← Set.countable_univ_iff]
    have : (Set.univ : Set (Ideal (𝓞 k))) = ⋃ n : ℕ, {I | Ideal.absNorm I = n} := by ext; simp
    rw [this]
    exact Set.countable_iUnion fun n => (Ideal.finite_setOfPred_absNorm_eq n).countable
  exact h.countable

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem unipotentCompact_mul_left_iff (hm : St_mat) (v : Pl k) (y g : G k n) (hy : IsUnipotentTrivialColumns₂ 0 y) : NK v (y * g) ↔ NK v g := by
  have A := hm (v.adicCompletion k) n
  have hy' : IsUnipotentTrivialColumns₂ 0 (gv v y) := (((hm (Ad k) n).map _ (pv v)).2.2.2 y).2.2.2 0 hy
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨u * gv v y, ((A.z0 _).2.1).2 ((A.zs 0).2.1 _ _ (((A.z0 _).2.1).1 hu) hy'), ?_⟩
    rwa [map_mul, ← mul_assoc] at h
  · rintro ⟨u, hu, h⟩
    refine ⟨u * (gv v y)⁻¹, ((A.z0 _).2.1).2 ((A.zs 0).2.1 _ _ (((A.z0 _).2.1).1 hu) ((A.zs 0).2.2 _ hy')), ?_⟩
    rw [map_mul]; simpa [mul_assoc] using h

theorem unipotentCompact_localEmbedding_mul_iff (hc : St_cmp) (v w : Pl k) (h : w ≠ v) (x : GL (Fin n) (v.adicCompletion k)) (g : G k n) :
    NK w (finitePlaceEmbedding v x * g) ↔ NK w g := by
  unfold NK; rw [map_mul, ((hc k n).jF v x).2.2 w h, one_mul]

theorem isClopen_unipotentCompact [AdeleTopologyProperties k] (h1 : St_eu1) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) : IsClopen {g : G k n | NK v g} :=
  (h1 k n v ϖ (fun _ => 0) (fun _ => 0) hϖ measurable_const (fun _ _ _ => rfl) (fun _ _ _ => by simp)).1

def IwasawaSetAtPlaces (S : Finset (Pl k)) (n : ℕ) (T : Finset {v // v ∉ S}) : Set (G k n) := {g | ∀ v ∈ T, NK v.1 g}

theorem measurableSet_of_isClopen_places {S : Finset (Pl k)} (hcl : ∀ v : {v // v ∉ S}, IsClopen {g : G k n | NK v.1 g}) (T : Finset {v // v ∉ S}) :
    MeasurableSet (IwasawaSetAtPlaces S n T) := by
  have : IwasawaSetAtPlaces S n T = ⋂ v ∈ T, {g : G k n | NK v.1 g} := by ext; simp [IwasawaSetAtPlaces]
  rw [this]
  exact (isClosed_biInter fun v _ => (hcl v).1).measurableSet

theorem step [AdeleTopologyProperties k] (hc : St_cmp) (hm : St_mat) (h1 : St_eu1) (S : Finset (Pl k)) (H : G k n → ℂ) (hH : Measurable H)
    (hZ : IsInvariantUnipotentTrivialColumns 0 H) (hI : Integrable H (qm k n 0)) (hcl : ∀ v : {v // v ∉ S}, IsClopen {g : G k n | NK v.1 g})
    (T : Finset {v // v ∉ S}) (v : {v // v ∉ S}) (hv : v ∉ T) (ϖ : (v.1.adicCompletion k)ˣ) (c : (Fin n → ℤ) → ℂ)
    (hϖ : Unif v.1 ϖ) (hr : ∀ g (l : Fin n → ℤ), NK v.1 g → H (finitePlaceEmbedding v.1 (dg fun j => ϖ ^ l j) * g) = c l * H g) :
    HasSum (fun l => c l * (q v.1 : ℂ) ^ twoRhoPairing l * ∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm k n 0)
      (∫ g in IwasawaSetAtPlaces S n T, H g ∂qm k n 0) := by
  have hT := measurableSet_of_isClopen_places hcl T
  have e : IwasawaSetAtPlaces S n (insert v T) = IwasawaSetAtPlaces S n T ∩ {g | NK v.1 g} := by
    ext g; simp [IwasawaSetAtPlaces, and_comm]
  have := (h1 k n v.1 ϖ ((IwasawaSetAtPlaces S n T).indicator H) c hϖ (hH.indicator hT) ?_ ?_).2.2 (hI.indicator hT)
  · simp only [integral_indicator hT, Measure.restrict_restrict hT] at this
    rw [e]; exact this
  · intro y g hy
    have : y * g ∈ IwasawaSetAtPlaces S n T ↔ g ∈ IwasawaSetAtPlaces S n T := forall₂_congr fun w _ => unipotentCompact_mul_left_iff hm w.1 y g hy
    simp only [Set.indicator_apply, this, hZ y g hy]
  · intro g l hg
    have : finitePlaceEmbedding v.1 (dg fun j => ϖ ^ l j) * g ∈ IwasawaSetAtPlaces S n T ↔ g ∈ IwasawaSetAtPlaces S n T :=
      forall₂_congr fun w hw => unipotentCompact_localEmbedding_mul_iff hc v.1 w.1 (fun e => hv (Subtype.ext e ▸ hw)) _ g
    simp only [Set.indicator_apply, this]
    split_ifs
    · exact hr g l hg
    · simp

theorem lim [AdeleTopologyProperties k] (S : Finset (Pl k)) (H : G k n → ℂ) (hH : Measurable H) (hI : Integrable H (qm k n 0))
    (hcl : ∀ v : {v // v ∉ S}, IsClopen {g : G k n | NK v.1 g}) :
    Tendsto (fun T => ∫ g in IwasawaSetAtPlaces S n T, H g ∂qm k n 0) atTop (𝓝 (∫ g in {g | ∀ v ∉ S, NK v g}, H g ∂qm k n 0)) := by
  have := countable_finite_places k
  have hA : MeasurableSet {g : G k n | ∀ v ∉ S, NK v g} := by
    have : {g : G k n | ∀ v ∉ S, NK v g} = ⋂ v : {v // v ∉ S}, {g : G k n | NK v.1 g} := by ext; simp
    rw [this]
    exact (isClosed_iInter fun v => (hcl v).1).measurableSet
  rw [← integral_indicator hA]
  simp only [← integral_indicator (measurableSet_of_isClopen_places hcl _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun g => ‖H g‖)
    (Eventually.of_forall fun T => (hH.indicator (measurableSet_of_isClopen_places hcl T)).aestronglyMeasurable)
    (Eventually.of_forall fun T => Eventually.of_forall fun g => norm_indicator_le_norm_self _ _) hI.norm
    (Eventually.of_forall fun g => ?_)
  by_cases hg : g ∈ {g : G k n | ∀ v ∉ S, NK v g}
  · refine tendsto_const_nhds.congr fun T => ?_
    have : g ∈ IwasawaSetAtPlaces S n T := fun v _ => hg v.1 v.2
    rw [Set.indicator_of_mem hg, Set.indicator_of_mem this]
  · have hg' := hg
    simp only [Set.mem_ofPred_eq, not_forall] at hg'
    obtain ⟨v, hv, hn⟩ := hg'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({⟨v, hv⟩} : Finset {v // v ∉ S})] with T hT
    have : g ∉ IwasawaSetAtPlaces S n T := fun h => hn (h ⟨v, hv⟩ (hT (Finset.mem_singleton_self _)))
    rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem this]

theorem main : AdelicAnalysis.St_cmp → St_mat → St_eu1 → St_eu := by
  intro hc hm h1 k _ _ _ n S H E hH hZ hI hE hne
  have hcl : ∀ v : {v // v ∉ S}, IsClopen {g : G k n | NK v.1 g} := fun v => by
    obtain ⟨ϖ, c, hϖ, -⟩ := hE v.1 v.2
    exact isClopen_unipotentCompact h1 v.1 ϖ hϖ
  have hl := lim S H hH hI hcl
  have hs : ∀ (T : Finset {v // v ∉ S}) (v : {v // v ∉ S}), v ∉ T → ∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm k n 0 ≠ 0 →
      E v.1 ≠ 0 ∧ ∫ g in IwasawaSetAtPlaces S n T, H g ∂qm k n 0 = (E v.1)⁻¹ * ∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm k n 0 := by
    intro T v hv h0
    obtain ⟨ϖ, c, hϖ, hr, hL⟩ := hE v.1 v.2
    have h2 := (step hc hm h1 S H hH hZ hI hcl T v hv ϖ c hϖ hr).mul_right (∫ g in IwasawaSetAtPlaces S n (insert v T), H g ∂qm k n 0)⁻¹
    simp only [mul_inv_cancel_right₀ h0] at h2
    have h3 := hL _ h2
    have he : E v.1 ≠ 0 := by
      intro h; rw [h, mul_zero] at h3; exact zero_ne_one h3
    refine ⟨he, ?_⟩
    field_simp at h3 ⊢
    exact h3
  have hp : ∀ T : Finset {v // v ∉ S}, ∫ g in IwasawaSetAtPlaces S n T, H g ∂qm k n 0 ≠ 0 →
      ∫ g, H g ∂qm k n 0 = (∏ v ∈ T, (E v.1)⁻¹) * ∫ g in IwasawaSetAtPlaces S n T, H g ∂qm k n 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      have : IwasawaSetAtPlaces S n (∅ : Finset {v // v ∉ S}) = Set.univ := by ext; simp [IwasawaSetAtPlaces]
      rw [this, setIntegral_univ]; simp
    | insert v T hv ih =>
      intro h0
      obtain ⟨he, h4⟩ := hs T v hv h0
      have : ∫ g in IwasawaSetAtPlaces S n T, H g ∂qm k n 0 ≠ 0 := by
        rw [h4]; exact mul_ne_zero (inv_ne_zero he) h0
      rw [ih this, h4, Finset.prod_insert hv]; ring
  rw [HasProd, SummationFilter.unconditional_filter]
  refine (tendsto_const_nhds.div hl hne).congr' ?_
  filter_upwards [hl.eventually_ne hne] with T hT
  show (∫ g, H g ∂qm k n 0) / (∫ g in IwasawaSetAtPlaces S n T, H g ∂qm k n 0) = _
  rw [hp T hT, mul_div_assoc, div_self hT, mul_one]

end GeneralLinearForms.Proofs₂.EulerProductAllPlaces
