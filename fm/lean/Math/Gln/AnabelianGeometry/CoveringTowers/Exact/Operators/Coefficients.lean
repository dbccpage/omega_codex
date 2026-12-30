import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Imprimitivity

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

open Filter MonoidAlgebra

variable {k T H H' H'' : Type} [Field k] [AddCommGroup H] [Module k H] [AddCommGroup H'] [Module k H']
  [AddCommGroup H''] [Module k H'']

theorem Intertwines.comp {τ : T → Module.End k H} {τ' : T → Module.End k H'} {τ'' : T → Module.End k H''}
    {f : H →ₗ[k] H'} {f' : H' →ₗ[k] H''} (h' : Intertwines τ' τ'' f') (h : Intertwines τ τ' f) :
    Intertwines τ τ'' (f' ∘ₗ f) := fun x t => (congrArg f' (h x t)).trans (h' x _)

variable [CommGroup T] {τ : Representation k T H}

theorem Intertwines.map_asAlgebraHom {τ' : Representation k T H'} {f : H →ₗ[k] H'} (h : Intertwines τ τ' f)
    (a : k[T]) (t : H) : f (τ.asAlgebraHom a t) = τ'.asAlgebraHom a (f t) := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single x c => simp [h x]

variable [TopologicalSpace T] (hτ : ∀ t, IsLocallyConstant (τ · t))

include hτ in
theorem IsRigid.exists_mem_invariants {E : Type} {γ : E → T →* T} (h : IsRigid k γ) {ν : k[T]} (hν : ν ≠ 0) :
    ∃ (F : Finset E) (U : OpenSubgroup T), ∀ t,
      (∀ e ∈ F, τ.asAlgebraHom (push (γ e) ν) t = 0) → t ∈ invariants τ U := by
  obtain ⟨F, U, h⟩ := h ν hν
  refine ⟨F, U, fun t ht x hx => ?_⟩
  let I : Ideal k[T] := .comap τ.asAlgebraHom (Ideal.torsionOf (Module.End k H) H t)
  have hI (x : T) : single x 1 - 1 ∈ I ↔ τ x t = t := by simp [I, sub_eq_zero]
  exact (hI x).1 (h I ht (by simpa [hI] using (hτ t).eventually_eq 1) x hx)

variable [IsTopologicalGroup T]

def coefficient (ℓ : Module.Dual k H) : H →ₗ[k] LocallyConstant T k where
  toFun t := ⟨fun x => ℓ (τ x⁻¹ t), ((hτ t).comp_continuous continuous_inv).comp ℓ⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp]
theorem coefficient_apply (ℓ : Module.Dual k H) (t : H) (x : T) : coefficient hτ ℓ t x = ℓ (τ x⁻¹ t) := rfl

theorem intertwines_coefficient (ℓ : Module.Dual k H) : Intertwines τ (regular k) (coefficient hτ ℓ) :=
  fun x t => by ext; simp

theorem HasEnoughCoefficients.eventually_exists (h : HasEnoughCoefficients τ) {ι : Type} {l : Filter ι}
    {η : ι → H} (hη : ∀ s, ∀ᶠ i in l, ∀ a, τ.asAlgebraHom a (η i) = 0 → τ.asAlgebraHom a s = 0)
    (f : LocallyConstant T k) : ∀ᶠ i in l, ∃ ℓ, coefficient hτ ℓ (η i) = f := by
  have key : ∀ᶠ i in l, ∀ a, τ.asAlgebraHom a (η i) = 0 → convolution a f = 0 := by
    induction Submodule.eq_top_iff'.1 h f using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨α, t, hα, rfl⟩ := hf
      exact (hη t).mono fun i hi a ha => by rw [← hα.map_asAlgebraHom, hi a ha, map_zero]
    | zero => simp
    | add f f' _ _ hf hf' => exact (hf.and hf').mono fun i hi a ha => by simp [hi.1 a ha, hi.2 a ha]
    | smul c f _ hf => exact hf.mono fun i hi a ha => by simp [hi a ha]
  filter_upwards [key] with i hi
  obtain ⟨ℓ, hℓ⟩ : LocallyConstant.evalₗ k 1 ∘ₗ convolution.toLinearMap.flip f ∈
      LinearMap.range (τ.asAlgebraHom.toLinearMap.flip (η i)).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun a ha => DFunLike.congr_fun (hi a ha) 1
  exact ⟨ℓ, LocallyConstant.ext fun x => by simpa using LinearMap.congr_fun hℓ (single x⁻¹ 1)⟩

theorem IsRigid.exists_eventually_separates {E ι : Type} {γ : E → T →* T} (h : IsRigid k γ)
    (hfin : ∀ U, Finite (invariants τ U)) {l : Filter ι} {η : ι → H} {L : ι → OpenSubgroup T}
    (hη : ∀ s, ∀ᶠ i in l, ∀ x, τ x (η i) - η i = s → x ∈ L i) (ν : k[T]) (hν : ν ≠ 0) :
    ∃ F : Finset E, ∀ᶠ i in l, ∀ x ∉ L i, ∃ e ∈ F, ∃ f ∈ Set.range (coefficient hτ · (η i)),
      convolution (push (γ e) ν) f x ≠ convolution (push (γ e) ν) f 1 := by
  obtain ⟨F, U, hU⟩ := h.exists_mem_invariants hτ hν
  refine ⟨F, (eventually_all.2 fun s : invariants τ U => hη s).mono fun i hi x hx => ?_⟩
  contrapose! hx
  refine inv_mem_iff.1 (hi ⟨τ x⁻¹ (η i) - η i, hU _ fun e he => ?_⟩ _ rfl)
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun ℓ => ?_
  have := hx e he _ ⟨ℓ, rfl⟩
  rw [← (intertwines_coefficient hτ ℓ).map_asAlgebraHom] at this
  simpa [intertwines_asAlgebraHom τ _ x⁻¹, sub_eq_zero] using this

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
