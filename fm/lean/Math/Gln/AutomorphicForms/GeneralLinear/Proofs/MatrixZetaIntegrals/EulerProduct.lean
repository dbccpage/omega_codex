import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.IwasawaCells
import Gln.AutomorphicForms.GeneralLinear.Proofs.PeriodLemmas.CountablePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaEulerProduct
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.DeepCharacters GeneralLinearForms.MatrixZetaIntegrals

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

def A (T : Set (Pl k)) : Set (G k n) := {y | ∀ v ∈ T, gv v y ∈ KO v n}

theorem A_meas (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (T : Set (Pl k)) : MeasurableSet (A T : Set (G k n)) := by
  have := CountablePlaces.countable_places k
  have : (A T : Set (G k n)) = ⋂ v ∈ T, gv v ⁻¹' (KO v n : Set (GL (Fin n) (kv v))) := by
    ext x
    simp [A]
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable T) fun v _ =>
    ((EulerProductOnePlace.isOpen_integralGL_adicCompletion₂ hb hc v).preimage (hc.cont.2.2 v)).measurableSet

theorem mem_B (hc : AdelicGLComponentProperties k n) {T : Set (Pl k)} {v : Pl k} (hv : v ∉ T) (x : GL (Fin n) (kv v) ⧸ KO v n) (y : G k n) :
    (finitePlaceEmbedding v x.out)⁻¹ * y ∈ A (insert v T) ↔ y ∈ A T ∧ ((gv v y : GL (Fin n) (kv v)) : _ ⧸ KO v n) = x := by
  have h1 : gv v ((finitePlaceEmbedding v x.out)⁻¹ * y) = x.out⁻¹ * gv v y := by
    rw [map_mul, map_inv, (hc.jF v x.out).2.1]
  have h2 : ∀ w ∈ T, gv w ((finitePlaceEmbedding v x.out)⁻¹ * y) = gv w y := fun w hw => by
    have hne : w ≠ v := fun e => hv (e ▸ hw)
    rw [map_mul, map_inv, (hc.jF v x.out).2.2 w hne, inv_one, one_mul]
  have h3 : x.out⁻¹ * gv v y ∈ KO v n ↔ ((gv v y : GL (Fin n) (kv v)) : _ ⧸ KO v n) = x := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact eq_comm
  constructor
  · intro h
    refine ⟨fun w hw => ?_, ?_⟩
    · rw [← h2 w hw]
      exact h w (Set.mem_insert_of_mem _ hw)
    · rw [← h3, ← h1]
      exact h v (Set.mem_insert _ _)
  · rintro ⟨ha, hq⟩ w hw
    rcases Set.mem_insert_iff.1 hw with rfl | hw
    · rw [h1, h3]
      exact hq
    · rw [h2 w hw]
      exact ha w hw

theorem piece (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (T : Set (Pl k)) (v : Pl k) (H : G k n → ℂ)
    (c : GL (Fin n) (kv v) → ℂ) (hcH : ∀ x y, gv v y ∈ KO v n → H (finitePlaceEmbedding v x * y) = c x * H y) (x : GL (Fin n) (kv v)) :
    ∫ y in {y | (finitePlaceEmbedding v x)⁻¹ * y ∈ A (insert v T)}, H y ∂Measure.haar = c x * ∫ y in A (insert v T), H y ∂Measure.haar := by
  have hm : MeasurableSet {y : G k n | (finitePlaceEmbedding v x)⁻¹ * y ∈ A (insert v T)} :=
    (measurable_const_mul _) (A_meas hb hc _)
  rw [← integral_indicator hm, ← integral_mul_left_eq_self _ (finitePlaceEmbedding v x), ← integral_const_mul,
    ← integral_indicator (A_meas hb hc _)]
  congr 1
  ext y
  by_cases hy : y ∈ A (insert v T)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (by simpa using hy), hcH x y (hy v (Set.mem_insert _ _))]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (by simpa using hy)]

theorem one_step (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) {T : Set (Pl k)} {v : Pl k} (hv : v ∉ T) (H : G k n → ℂ)
    (hH : Integrable H Measure.haar) (c : GL (Fin n) (kv v) → ℂ)
    (hcH : ∀ x y, gv v y ∈ KO v n → H (finitePlaceEmbedding v x * y) = c x * H y) (E : ℂ)
    (hE : HasSum (fun x : _ ⧸ KO v n => c x.out) E) :
    ∫ y in A T, H y ∂Measure.haar = E * ∫ y in A (insert v T), H y ∂Measure.haar := by
  set s : Set (GL (Fin n) (kv v) ⧸ KO v n) := Function.support fun x => c x.out with hs
  have hcount : Countable s := hE.summable.countable_support
  let B : s → Set (G k n) := fun x => {y | (finitePlaceEmbedding v x.1.out)⁻¹ * y ∈ A (insert v T)}
  have hBm : ∀ x, MeasurableSet (B x) := fun x => (measurable_const_mul _) (A_meas hb hc _)
  have hBd : Pairwise (Function.onFun Disjoint B) := fun x x' hne => by
    rw [Function.onFun, Set.disjoint_left]
    intro y hy hy'
    exact hne (Subtype.ext (((mem_B hc hv x.1 y).1 hy).2.symm.trans ((mem_B hc hv x'.1 y).1 hy').2))
  have h1 := hasSum_integral_iUnion (μ := (Measure.haar : Measure (G k n))) (f := H) hBm hBd hH.integrableOn
  have h2 : ∫ y in A T, H y ∂Measure.haar = ∫ y in ⋃ x, B x, H y ∂Measure.haar := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (A_meas hb hc T) ?_ ?_
    · intro y hy
      obtain ⟨x, hx⟩ := Set.mem_iUnion.1 hy
      exact ((mem_B hc hv x.1 y).1 hx).1
    · rintro y ⟨hy, hy'⟩
      set x : GL (Fin n) (kv v) ⧸ KO v n := ((gv v y : GL (Fin n) (kv v)) : _ ⧸ KO v n) with hx
      have hm := (mem_B hc hv x y).2 ⟨hy, rfl⟩
      have hcx : c x.out = 0 := by
        by_contra hne
        exact hy' (Set.mem_iUnion.2 ⟨⟨x, hne⟩, hm⟩)
      have := hcH x.out _ (hm v (Set.mem_insert _ _))
      rwa [mul_inv_cancel_left, hcx, zero_mul] at this
  rw [h2]
  refine h1.unique ?_
  have h3 := hE.mul_right (∫ y in A (insert v T), H y ∂Measure.haar)
  rw [← hasSum_subtype_iff_of_support_subset (s := s)] at h3
  · have he : (fun x : s => ∫ y in B x, H y ∂Measure.haar) =
        (fun x : GL (Fin n) (kv v) ⧸ KO v n => c x.out * ∫ y in A (insert v T), H y ∂Measure.haar) ∘ (↑) :=
      funext fun x => piece hb hc T v H c hcH x.1.out
    rw [he]
    exact h3
  · intro x hx
    exact left_ne_zero_of_mul hx

theorem fin_step (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (H : G k n → ℂ) (E : Pl k → ℂ)
    (hH : Integrable H Measure.haar)
    (hF : ∀ v ∉ S, ∃ c : GL (Fin n) (kv v) → ℂ, (∀ x y, gv v y ∈ KO v n → H (finitePlaceEmbedding v x * y) = c x * H y) ∧
      HasSum (fun x : _ ⧸ KO v n => c x.out) (E v)) (T : Finset (Pl k)) :
    (∀ v ∈ T, v ∉ S) → ∫ y, H y ∂Measure.haar = (∏ v ∈ T, E v) * ∫ y in A (T : Set (Pl k)), H y ∂Measure.haar := by
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have : (A (∅ : Set (Pl k)) : Set (G k n)) = Set.univ := by
      ext x
      simp [A]
    simp [this]
  | insert v T hv ih =>
    intro hT
    obtain ⟨c, f1, f2⟩ := hF v (hT v (Finset.mem_insert_self _ _))
    rw [ih fun w hw => hT w (Finset.mem_insert_of_mem hw), Finset.prod_insert hv,
      one_step hb hc (T := (T : Set (Pl k))) (by simpa using hv) H hH c f1 (E v) f2, Finset.coe_insert]
    ring

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q2 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LocalSphericalIntegrals.LocalHaarMeasureProperties → St_eul := by
  intro _ _ hb hc _ k _ _ _ n S H E L hH hF hL
  have := CountablePlaces.countable_places k
  rw [HasProd, SummationFilter.unconditional_filter] at hL
  let s : Finset {v // v ∉ S} → Set (G k n) := fun t => A ((t.map (Function.Embedding.subtype _) : Finset (Pl k)) : Set (Pl k))
  have hJ := tendsto_setIntegral_of_antitone (μ := (Measure.haar : Measure (G k n))) (f := H) (s := s)
    (fun t => A_meas (hb k) (hc k n) _)
    (fun t t' htt x hx v hv => hx v (by
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hv ⊢
      obtain ⟨w, hw, e⟩ := hv
      exact ⟨w, htt hw, e⟩)) ⟨∅, hH.integrableOn⟩
  have hI : (⋂ t, s t) = IntegralAwayFrom S := by
    ext x
    simp only [Set.mem_iInter, IntegralAwayFrom, Set.mem_ofPred_eq]
    constructor
    · intro h v hv
      exact h {⟨v, hv⟩} v (by simp)
    · intro h t v hv
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hv
      obtain ⟨w, _, e⟩ := hv
      exact h v (e ▸ w.2)
  rw [hI] at hJ
  refine tendsto_nhds_unique (f := fun _ : Finset {v // v ∉ S} => ∫ y, H y ∂Measure.haar) (l := atTop) tendsto_const_nhds ?_
  refine (hL.mul hJ).congr fun t => ?_
  rw [fin_step (hb k) (hc k n) S H E hH hF (t.map (Function.Embedding.subtype _)) (fun v hv => by
    simp only [Finset.mem_map] at hv
    obtain ⟨w, _, e⟩ := hv
    exact e ▸ w.2), Finset.prod_map]
  rfl

end GeneralLinearForms.Proofs₂.MatrixZetaEulerProduct
