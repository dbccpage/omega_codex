import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.LeibnizRule

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem extendZero_apply_of_mem (f : BaseFunction Φ) (τ : Fin n → ℂ) (hτ : τ ∈ Φ.T) : ext Φ f τ = f ⟨τ, hτ⟩ :=
  Subtype.val_injective.extend_apply f 0 ⟨τ, hτ⟩

theorem eventually_section_coordinate_sub (h : Φ.Fam l) {z} (hz : z ∈ Φ.T) :
    ∀ᶠ τ in 𝓝 z, Φ.sec z (Φ.y τ - Φ.y z) = τ := by
  obtain ⟨hsa, hs0, hsy⟩ := h.chart.2 z hz
  have hya : AnalyticAt ℂ Φ.y z := h.chart.1 z hz
  set L := fderiv ℂ Φ.y z
  set M := fderiv ℂ (Φ.sec z) 0
  have hLM : L.comp M = ContinuousLinearMap.id ℂ _ := by
    have hyz : HasFDerivAt Φ.y L (Φ.sec z 0) := by rw [hs0]; exact hya.differentiableAt.hasFDerivAt
    have e1 : HasFDerivAt (fun ξ => Φ.y (Φ.sec z ξ)) (L.comp M) 0 :=
      hyz.comp 0 hsa.differentiableAt.hasFDerivAt
    have e2 : HasFDerivAt (fun ξ => Φ.y (Φ.sec z ξ)) (ContinuousLinearMap.id ℂ _) 0 :=
      ((hasFDerivAt_id (0 : Fin n → ℂ)).const_add (Φ.y z)).congr_of_eventuallyEq hsy
    exact e1.unique e2
  have hML : M.comp L = ContinuousLinearMap.id ℂ _ := by
    have h1 : (L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) ∘ₗ (M : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = LinearMap.id := by
      exact LinearMap.ext fun x => congrArg (fun T : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) => T x) hLM
    have h2 := (LinearMap.comp_eq_id_comm _ _).mp h1
    exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun h2 x
  let e := ContinuousLinearEquiv.equivOfInverse' L M hLM hML
  have hs : HasStrictFDerivAt Φ.y (e : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) z := by
    rw [ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse']; exact hya.hasStrictFDerivAt
  have hli := hs.eventually_left_inverse
  have ht : Tendsto (fun τ => Φ.y τ - Φ.y z) (𝓝 z) (𝓝 0) := by
    exact tendsto_sub_nhds_zero_iff.mpr hya.continuousAt.tendsto
  have hc : Tendsto (fun τ => Φ.sec z (Φ.y τ - Φ.y z)) (𝓝 z) (𝓝 z) := by
    have := hsa.continuousAt.tendsto.comp ht; rwa [hs0] at this
  filter_upwards [hc.eventually hli, ht.eventually hsy, hli] with τ h1 h2 h3
  rw [h2, add_sub_cancel, h3] at h1; exact h1.symm

theorem eventually_section_section_eq_add (h : Φ.Fam l) {z} (hz : z ∈ Φ.T) :
    ∀ᶠ ξ in 𝓝 0, Φ.sec z ξ ∈ Φ.T ∧ ∀ᶠ η in 𝓝 0, Φ.sec (Φ.sec z ξ) η = Φ.sec z (ξ + η) := by
  obtain ⟨hsa, hs0, hsy⟩ := h.chart.2 z hz
  have hs : Tendsto (Φ.sec z) (𝓝 0) (𝓝 z) := by
    have := hsa.continuousAt.tendsto; rwa [hs0] at this
  filter_upwards [hs.eventually (eventually_section_coordinate_sub h hz).eventually_nhds,
    hs.eventually (h.dom.1.mem_nhds hz), hsy] with ξ hA hB hC
  refine ⟨hB, ?_⟩
  obtain ⟨hsa', hs0', hsy'⟩ := h.chart.2 _ hB
  have hs' : Tendsto (Φ.sec (Φ.sec z ξ)) (𝓝 0) (𝓝 (Φ.sec z ξ)) := by
    have := hsa'.continuousAt.tendsto; rwa [hs0'] at this
  filter_upwards [hs'.eventually hA, hsy'] with η h1 h2
  rw [← h1, h2, hC]; congr 1; abel

theorem foldr_partialDeriv_translate (G : (Fin n → ℂ) → ℂ) (c : Fin n → ℂ) (L : List (Fin n)) :
    L.foldr partialDerivAt (fun η => G (c + η)) = fun η => L.foldr partialDerivAt G (c + η) := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    simp only [List.foldr_cons, ih]
    funext η
    unfold partialDerivAt
    rw [fderiv_comp_add_left]

theorem coordDeriv_apply_eq_foldr_partialDeriv (β : Fin n →₀ ℕ) (f : BaseFunction Φ) (τ : Fin n → ℂ) (hτ : τ ∈ Φ.T) :
    dy Φ β f ⟨τ, hτ⟩ = β.toMultiset.toList.foldr partialDerivAt (ext Φ f ∘ Φ.sec τ) 0 := by
  have := prod_factorial_cast_ne_zero β
  simp only [dy, Raw.ser]
  rw [coeff_taylorSeries_apply, Nat.cast_prod]
  field_simp

theorem coordDeriv_comp_section_eventuallyEq (h : Φ.Fam l) (β) (f : BaseFunction Φ) {z} (hz : z ∈ Φ.T) :
    (ext Φ (dy Φ β f) ∘ Φ.sec z) =ᶠ[𝓝 0] β.toMultiset.toList.foldr partialDerivAt (ext Φ f ∘ Φ.sec z) := by
  filter_upwards [eventually_section_section_eq_add h hz] with ξ ⟨hT, hev⟩
  rw [Function.comp_apply, extendZero_apply_of_mem _ _ hT, coordDeriv_apply_eq_foldr_partialDeriv _ _ _ hT]
  have e : (ext Φ f ∘ Φ.sec (Φ.sec z ξ)) =ᶠ[𝓝 0] fun η => (ext Φ f ∘ Φ.sec z) (ξ + η) := by
    filter_upwards [hev] with η hη; simp only [Function.comp_apply, hη]
  rw [(foldr_partialDeriv_eventuallyEq e _).eq_of_nhds, foldr_partialDeriv_translate]; simp only [add_zero]

theorem analyticAt_extendZero_comp_section (h : Φ.Fam l) {f} (hf : f ∈ AnalyticFunctionRing h) {z} (hz : z ∈ Φ.T) :
    AnalyticAt ℂ (ext Φ f ∘ Φ.sec z) 0 := by
  obtain ⟨hsa, hs0, -⟩ := h.chart.2 z hz
  have hf' : AnalyticOnNhd ℂ (ext Φ f) Φ.T := hf
  apply AnalyticAt.comp _ hsa; rw [hs0]; exact hf' z hz

theorem coordDeriv_mem_analyticSubring (h : Φ.Fam l) (β) {f} (hf : f ∈ AnalyticFunctionRing h) : dy Φ β f ∈ AnalyticFunctionRing h := by
  show AnalyticOnNhd ℂ (ext Φ (dy Φ β f)) Φ.T
  intro z hz
  have hH : AnalyticAt ℂ (β.toMultiset.toList.foldr partialDerivAt (ext Φ f ∘ Φ.sec z)) 0 :=
    analyticAt_foldr_partialDeriv (analyticAt_extendZero_comp_section h hf hz) _
  have hy : AnalyticAt ℂ (fun τ => Φ.y τ - Φ.y z) z := (h.chart.1 z hz).sub analyticAt_const
  have hcomp : AnalyticAt ℂ (β.toMultiset.toList.foldr partialDerivAt (ext Φ f ∘ Φ.sec z) ∘ fun τ => Φ.y τ - Φ.y z) z := by
    apply AnalyticAt.comp _ hy; simpa using hH
  apply hcomp.congr
  have ht : Tendsto (fun τ => Φ.y τ - Φ.y z) (𝓝 z) (𝓝 0) := by
    have := hy.continuousAt.tendsto; simpa using this
  filter_upwards [eventually_section_coordinate_sub h hz, ht.eventually (coordDeriv_comp_section_eventuallyEq h β f hz)] with τ h1 h2
  simp only [Function.comp_apply, h1] at h2 ⊢; exact h2.symm

theorem coordinateDeriv_coordinateDeriv (h : Φ.Fam l) (β β') {f} (hf : f ∈ AnalyticFunctionRing h) : dy Φ β (dy Φ β' f) = dy Φ (β + β') f := by
  funext ⟨τ, hτ⟩
  rw [coordDeriv_apply_eq_foldr_partialDeriv _ _ _ hτ, coordDeriv_apply_eq_foldr_partialDeriv _ _ _ hτ,
    (foldr_partialDeriv_eventuallyEq (coordDeriv_comp_section_eventuallyEq h β' f hτ) _).eq_of_nhds, ← List.foldr_append]
  refine (foldr_partialDeriv_toList_eq ?_ (analyticAt_extendZero_comp_section h hf hτ)).symm
  rw [← Multiset.coe_add, Multiset.coe_toList, Multiset.coe_toList, Finsupp.toMultiset_add]

theorem coordDeriv_zero_eq_self (h : Φ.Fam l) (f : BaseFunction Φ) : dy Φ 0 f = f := by
  funext ⟨τ, hτ⟩
  rw [coordDeriv_apply_eq_foldr_partialDeriv _ _ _ hτ]
  obtain ⟨-, hs0, -⟩ := h.chart.2 τ hτ
  simp [hs0, extendZero_apply_of_mem _ _ hτ]

theorem foldr_coordDeriv_eq_and_mem (h : Φ.Fam l) (L : List (Fin n)) {f} (hf : f ∈ AnalyticFunctionRing h) :
    L.foldr (fun ν => dy Φ (Finsupp.single ν 1)) f = dy Φ (Multiset.toFinsupp (L : Multiset (Fin n))) f ∧
    L.foldr (fun ν => dy Φ (Finsupp.single ν 1)) f ∈ AnalyticFunctionRing h := by
  induction L with
  | nil => simp [coordDeriv_zero_eq_self h, hf]
  | cons a L ih =>
    obtain ⟨ih1, ih2⟩ := ih
    simp only [List.foldr_cons]
    refine ⟨?_, coordDeriv_mem_analyticSubring h _ ih2⟩
    rw [ih1, coordinateDeriv_coordinateDeriv h _ _ hf, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton]

theorem coordDeriv_eq_foldr_single (h : Φ.Fam l) (β : Fin n →₀ ℕ) {f} (hf : f ∈ AnalyticFunctionRing h) :
    dy Φ β f = β.toMultiset.toList.foldr (fun ν => dy Φ (Finsupp.single ν 1)) f := by
  rw [(foldr_coordDeriv_eq_and_mem h _ hf).1, Multiset.coe_toList, Finsupp.toMultiset_toFinsupp]

theorem eq_zero_of_eval_coordinates_eq_zero (h : Φ.Fam l) (P : MvPolynomial (Fin n) ℂ) (hP : ∀ τ ∈ Φ.T, MvPolynomial.eval (Φ.y τ) P = 0) : P = 0 := by
  obtain ⟨z, hz⟩ := h.dom.2.1.nonempty
  obtain ⟨hsa, hs0, hsy⟩ := h.chart.2 z hz
  have hs : Tendsto (Φ.sec z) (𝓝 0) (𝓝 z) := by
    have := hsa.continuousAt.tendsto; rwa [hs0] at this
  have han : AnalyticOnNhd ℂ (fun x => MvPolynomial.eval x P) Set.univ :=
    AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Fin n → ℂ)) P
  have h0 : ∀ᶠ ξ in 𝓝 (0 : Fin n → ℂ), MvPolynomial.eval (Φ.y z + ξ) P = 0 := by
    filter_upwards [hs.eventually (h.dom.1.mem_nhds hz), hsy] with ξ h1 h2
    rw [← h2]; exact hP _ h1
  have ht : Tendsto (fun w => w - Φ.y z) (𝓝 (Φ.y z)) (𝓝 0) := by
    exact tendsto_sub_nhds_zero_iff.mpr tendsto_id
  have h1 : (fun x => MvPolynomial.eval x P) =ᶠ[𝓝 (Φ.y z)] 0 := by
    filter_upwards [ht.eventually h0] with w hw; simpa using hw
  have h2 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ _) h1
  exact MvPolynomial.funext fun x => by simpa using h2 (Set.mem_univ x)

end MumfordTateTateForms.LG
