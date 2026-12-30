import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK)
namespace InducedModuleComparison
variable {K : Type} [Field K] [NumberField K]

theorem levi_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {r : ℕ} {m : Fin r → ℕ}
    {p : GL (Fin (∑ i, m i)) A} {y : ∀ i, GL (Fin (m i)) A} (h : HasLeviBlocks p y) :
    HasLeviBlocks (GeneralLinearGroup.map f p) fun i => GeneralLinearGroup.map f (y i) := by
  refine ⟨fun a b hab => ?_, fun i a b => ?_⟩
  · show f (p.val a b) = 0
    rw [h.1 hab, map_zero]
  · show f (p.val _ _) = f ((y i).val a b)
    rw [h.2]

theorem ent_eq {n N : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e) (e' : RamanujanSelberg.G K N ≃ₜ* GK K N) (he' : RamanujanSelberg.IsAdelicModelComparison e')
    (g : RamanujanSelberg.G K n) (g' : RamanujanSelberg.G K N) {a b : Fin n} {a' b' : Fin N}
    (h1 : ∀ w, ((e g).1.1 w).val a b = ((e' g').1.1 w).val a' b')
    (h2 : ∀ w, ((e g).1.2 w).val a b = ((e' g').1.2 w).val a' b')
    (h3 : (e g).2.val a b = (e' g').2.val a' b') : g.val a b = g'.val a' b' := by
  refine RamanujanSelberg.UnipotentRadicalParametrization.ad_ext (fun w => ?_) (fun w => ?_) ?_
  · have := h1 w
    rw [((he g).1 w), ((he' g').1 w)] at this
    exact (ringEquivRealOfIsReal w.2).injective this
  · have := h2 w
    rw [((he g).2.1 w), ((he' g').2.1 w)] at this
    exact (ringEquivComplexOfIsComplex w.2).injective this
  · have := h3
    rw [((he g).2.2), ((he' g').2.2)] at this
    exact this

theorem ent_zero {n : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e) (g : RamanujanSelberg.G K n) {a b : Fin n}
    (h1 : ∀ w, ((e g).1.1 w).val a b = 0) (h2 : ∀ w, ((e g).1.2 w).val a b = 0)
    (h3 : (e g).2.val a b = 0) : g.val a b = 0 := by
  refine RamanujanSelberg.UnipotentRadicalParametrization.ad_ext (fun w => ?_) (fun w => ?_) ?_
  · have := h1 w
    rw [((he g).1 w)] at this
    exact (ringEquivRealOfIsReal w.2).injective (by rw [map_zero (RamanujanSelberg.evI w.1), map_zero]; exact this)
  · have := h2 w
    rw [((he g).2.1 w)] at this
    exact (ringEquivComplexOfIsComplex w.2).injective (by rw [map_zero (RamanujanSelberg.evI w.1), map_zero]; exact this)
  · have := h3
    rw [((he g).2.2)] at this
    exact this

theorem levi_iff {r : ℕ} {m : Fin r → ℕ} (e : ∀ n, RamanujanSelberg.G K n ≃ₜ* GK K n) (he : ∀ n, RamanujanSelberg.IsAdelicModelComparison (e n))
    (p : RamanujanSelberg.G K (∑ i, m i)) (y : ∀ i, RamanujanSelberg.G K (m i)) :
    HasLeviBlocks p y ↔ HasAdelicLeviComponent (e _ p) fun i => e _ (y i) := by
  constructor
  · intro h
    refine ⟨fun w => ?_, fun w => ?_, ?_⟩
    · simp only [(he _ _).1 w]
      exact levi_map _ h
    · simp only [((he _ _).2.1 w)]
      exact levi_map _ h
    · simp only [((he _ _).2.2)]
      exact levi_map _ h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a b hab => ?_, fun i a b => ?_⟩
    · exact ent_zero _ (he _) p (fun w => (h1 w).1 hab) (fun w => (h2 w).1 hab) (h3.1 hab)
    · exact ent_eq _ (he _) _ (he _) p (y i) (fun w => (h1 w).2 i a b) (fun w => (h2 w).2 i a b) (h3.2 i a b)

theorem prods_comp {r : ℕ} {H H' : Fin r → Type} {V : ∀ i, Set (H i → ℂ)} {V' : ∀ i, Set (H' i → ℂ)}
    (t : ∀ i, H' i → H i) (ht : ∀ i, ∀ φ ∈ V i, φ ∘ t i ∈ V' i) {Φ : (∀ i, H i) → ℂ} (h : Φ ∈ prods V) :
    (fun y => Φ fun i => t i (y i)) ∈ prods V' := by
  unfold prods at h ⊢
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    exact Submodule.subset_span ⟨fun i => φ i ∘ t i, fun i => ht i _ (hφ i), rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

theorem e0K (h0 : E0) {n : ℕ} (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (he : RamanujanSelberg.IsAdelicModelComparison e) :
    (∀ g, g ∈ AdelicMaximalCompact ↔ e g ∈ StandardMaximalCompactAdelic K n) ∧ ∀ g : RamanujanSelberg.G K n, adelicAbs g.val.det = abI (adelicDet (e g)) := by
  obtain ⟨c, l, _, _, _, _, _, _, hK, hA, _, _⟩ := h0 K n e he
  exact ⟨hK, hA⟩
end InducedModuleComparison

theorem e3 : E3 := by
  intro h0 h1 K _ _ r m e he σ π hV f
  have hK := (InducedModuleComparison.e0K h0 (e _) (he (∑ i, m i))).1
  have hA : ∀ n (g : RamanujanSelberg.G K n), adelicAbs g.val.det = abI (adelicDet (e n g)) := fun n => (InducedModuleComparison.e0K h0 (e n) (he n)).2
  have hS := ((h1 h0 K _ (e (∑ i, m i)) (he _)) f).1
  constructor
  · rintro ⟨hs, hk⟩
    refine ⟨hS.1 hs, fun k' hk' => ?_⟩
    obtain ⟨Φ, hΦ, hf⟩ := hk ((e _).symm k') ((hK _).2 (by simpa using hk'))
    refine ⟨fun y => Φ fun i => (e _).symm (y i), InducedModuleComparison.prods_comp _ (fun i φ hφ => ?_) hΦ, fun p y hl => ?_⟩
    · rw [hV i] at hφ
      obtain ⟨ψ, hψ, rfl⟩ := hφ
      convert hψ using 1
      ext x
      simp
    · have hl' : HasLeviBlocks ((e _).symm p) fun i => (e _).symm (y i) :=
        (InducedModuleComparison.levi_iff e he _ _).2 (by simpa using hl)
      have := hf _ _ hl'
      simp only [Function.comp, map_mul, ContinuousMulEquiv.apply_symm_apply] at this
      rw [this]
      simp only [hA, ContinuousMulEquiv.apply_symm_apply]
  · rintro ⟨hs, hk⟩
    refine ⟨hS.2 hs, fun k hk' => ?_⟩
    obtain ⟨Φ, hΦ, hf⟩ := hk (e _ k) ((hK _).1 hk')
    refine ⟨fun y => Φ fun i => e _ (y i), InducedModuleComparison.prods_comp _ (fun i φ hφ => ?_) hΦ, fun p y hl => ?_⟩
    · rw [hV i]
      exact ⟨φ, hφ, rfl⟩
    · have := hf _ _ ((InducedModuleComparison.levi_iff e he _ _).1 hl)
      simp only [Function.comp, map_mul]
      rw [this]
      simp only [hA]
end AutomorphicRepComparison
