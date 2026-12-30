import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.Defs
noncomputable section
open CategoryTheory MonoidalCategory TensorProduct IsLocalRing
namespace ArtinAllFields.Top.ChartAux
variable {Λ Γ M N : Type} [CommRing Λ] [Group Γ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {I : Ideal Λ}

theorem map_mem (f : M →ₗ[Λ] N) {x : M} (h : x ∈ I • (⊤ : Submodule Λ M)) : f x ∈ I • (⊤ : Submodule Λ N) :=
  Submodule.smul_top_le_comap_smul_top I f h

theorem map_sub_mem (f : M →ₗ[Λ] N) {x y : M} (h : x - y ∈ I • (⊤ : Submodule Λ M)) : f x - f y ∈ I • (⊤ : Submodule Λ N) :=
  map_sub f x y ▸ map_mem f h

theorem nakayama (hI : IsNilpotent I) (U : Submodule Λ M) (h : ∀ x, ∃ u ∈ U, x - u ∈ I • (⊤ : Submodule Λ M)) : U = ⊤ := by
  have h1 : U ⊔ I • ⊤ = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨u, hu, hx⟩ := h x
    exact Submodule.mem_sup.2 ⟨u, hu, _, hx, by abel⟩
  have h2 : ∀ n : ℕ, ⊤ ≤ U ⊔ I ^ n • ⊤ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      conv_lhs => rw [← h1]
      rw [Submodule.smul_sup, pow_succ, Submodule.mul_smul]
      exact sup_le_sup_right Submodule.smul_le_right _
  obtain ⟨n, hn⟩ := hI
  simpa [hn] using h2 n

theorem isUnit_of_sub (hI : IsNilpotent I) (u : Module.End Λ M) (h : ∀ x, u x - x ∈ I • (⊤ : Submodule Λ M)) : IsUnit u := by
  have h2 : ∀ (n : ℕ) x, ((u - 1) ^ n) x ∈ I ^ n • (⊤ : Submodule Λ M) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [pow_succ' (u - 1), Module.End.mul_apply, pow_succ I, Submodule.mul_smul]
      refine Submodule.smul_induction_on (p := fun y => (u - 1) y ∈ I ^ n • I • (⊤ : Submodule Λ M)) (ih x)
        (fun a ha y _ => ?_) fun y z hy hz => ?_
      · rw [map_smul]; exact Submodule.smul_mem_smul ha (h y)
      · rw [map_add]; exact add_mem hy hz
  obtain ⟨n, hn⟩ := hI
  have : IsNilpotent (u - 1) := ⟨n, LinearMap.ext fun x => by simpa [hn] using h2 n x⟩
  simpa using this.isUnit_add_one

theorem one_tmul_eq_zero [IsLocalRing Λ] (x : M) :
    (1 : ResidueField Λ) ⊗ₜ[Λ] x = 0 ↔ x ∈ maximalIdeal Λ • (⊤ : Submodule Λ M) := by
  change (1 : Λ ⧸ maximalIdeal Λ) ⊗ₜ[Λ] x = 0 ↔ _
  rw [← (quotTensorEquivQuotSMul M (maximalIdeal Λ)).map_eq_zero_iff, quotTensorEquivQuotSMul_mk_one_tmul,
    Submodule.Quotient.mk_eq_zero]

theorem flat_of_pure [IsLocalRing Λ] (hm : IsNilpotent (maximalIdeal Λ)) [Module.Flat Λ N] (f : M →ₗ[Λ] N)
    (h : ∀ x, f x ∈ maximalIdeal Λ • (⊤ : Submodule Λ N) → x ∈ maximalIdeal Λ • (⊤ : Submodule Λ M)) : Module.Flat Λ M := by
  let b := Module.Basis.ofVectorSpace (ResidueField Λ) (ResidueField Λ ⊗[Λ] M)
  have hs := TensorProduct.mk_surjective Λ M (ResidueField Λ) residue_surjective
  choose v hv using fun i => hs (b i)
  have hf : LinearMap.ker (f.baseChange (ResidueField Λ)) = ⊥ := LinearMap.ker_eq_bot'.2 fun y hy => by
    obtain ⟨x, rfl⟩ := hs y
    exact (one_tmul_eq_zero x).2 (h x ((one_tmul_eq_zero _).1 hy))
  have li : LinearIndependent Λ (f ∘ v) := Module.IsLocalRing.linearIndependent_of_flat _ (by
    have : TensorProduct.mk Λ (ResidueField Λ) N 1 ∘ f ∘ v = f.baseChange (ResidueField Λ) ∘ b := funext fun i => by
      simp [← hv]
    rw [this]
    exact b.linearIndependent.map' _ hf)
  have sp : Submodule.span Λ (Set.range v) = ⊤ := nakayama hm _ fun x => by
    have : (Submodule.span Λ (Set.range v)).map (TensorProduct.mk Λ (ResidueField Λ) M 1) = ⊤ := by
      rw [Submodule.map_span, ← Set.range_comp, show _ ∘ v = b from funext hv,
        ← Submodule.restrictScalars_span Λ (ResidueField Λ) residue_surjective, b.span_eq, Submodule.restrictScalars_top]
    obtain ⟨u, hu, e⟩ := this.ge (Submodule.mem_top (x := 1 ⊗ₜ x))
    exact ⟨u, hu, (one_tmul_eq_zero _).1 (by rw [tmul_sub, ← e]; exact sub_self _)⟩
  have := Module.Free.of_basis (Module.Basis.mk li.of_comp sp.ge)
  infer_instance

theorem tmul_eq_zero (hN : ∀ a ∈ I, ∀ m : N, a • m = 0) {x : M} (h : x ∈ I • (⊤ : Submodule Λ M)) (n : N) : x ⊗ₜ[Λ] n = 0 :=
  Submodule.smul_induction_on (p := fun x => x ⊗ₜ[Λ] n = 0) h (fun a ha y _ => by rw [smul_tmul, hN a ha, tmul_zero])
    fun y z hy hz => by rw [add_tmul, hy, hz, add_zero]

theorem tmul_eq (hN : ∀ a ∈ I, ∀ m : N, a • m = 0) {x y : M} (h : x - y ∈ I • (⊤ : Submodule Λ M)) (n : N) :
    x ⊗ₜ[Λ] n = y ⊗ₜ[Λ] n := by
  rw [← sub_eq_zero, ← sub_tmul, tmul_eq_zero hN h]

theorem rTensor_bijective {M' : Type} [AddCommGroup M'] [Module Λ M'] (hN : ∀ a ∈ I, ∀ m : N, a • m = 0) (α : M →ₗ[Λ] M')
    (hs : Function.Surjective α) (hk : ∀ x, α x = 0 → x ∈ I • (⊤ : Submodule Λ M)) : Function.Bijective (α.rTensor N) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, α.rTensor_surjective N hs⟩
  obtain ⟨y, rfl⟩ := (rTensor_exact N α.exact_subtype_ker_map hs x).1 hx
  have : (LinearMap.ker α).subtype.rTensor N = 0 := TensorProduct.ext' fun x n => tmul_eq_zero hN (hk x x.2) n
  rw [this]; rfl

theorem small_of_congr [IsLocalRing Λ] (hI : I ≠ ⊤) {P P₀ : Rep.{0} Λ Γ} {T : P ⟶ P} {T₀ : P₀ ⟶ P₀} {k g : ℕ}
    (h : Small I P₀ T₀ k g) (α : P.V →ₗ[Λ] P₀.V) (hs : Function.Surjective α) (hk : ∀ x, α x = 0 → x ∈ I • (⊤ : Submodule Λ P.V))
    (hρ : ∀ γ x, α (P.ρ γ x) - P₀.ρ γ (α x) ∈ I • (⊤ : Submodule Λ P₀.V))
    (hT : ∀ x, α (T.hom x) - T₀.hom (α x) ∈ I • (⊤ : Submodule Λ P₀.V)) : Small I P T k g := by
  have key : ∀ (N : Type) [AddCommGroup N] [Module Λ N], (∀ a ∈ I, ∀ m : N, a • m = 0) →
      ∃ i : P ⊗ Rep.trivial Λ Γ N ≅ P₀ ⊗ Rep.trivial Λ Γ N, T ▷ _ ≫ i.hom = i.hom ≫ T₀ ▷ _ := fun N _ _ hN => by
    let f : P ⊗ Rep.trivial Λ Γ N ⟶ P₀ ⊗ Rep.trivial Λ Γ N :=
      Rep.ofHom ⟨α.rTensor N, fun γ => TensorProduct.ext' fun x n => tmul_eq hN (hρ γ x) n⟩
    have hb := rTensor_bijective hN α hs hk
    have : Mono f := (Rep.mono_iff_injective f).2 hb.1
    have : Epi f := (Rep.epi_iff_surjective f).2 hb.2
    have : IsIso f := isIso_of_mono_of_epi f
    refine ⟨asIso f, ?_⟩
    ext : 2
    exact TensorProduct.ext' fun x n => tmul_eq hN (hT x) n
  constructor
  · obtain ⟨i, -⟩ := key (ResidueField Λ) fun a ha m => by
      rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff a).2 (le_maximalIdeal hI ha), zero_mul]
    exact (ENat.card_congr ((groupHomology.functor Λ Γ k).mapIso i).toLinearEquiv.toEquiv).trans_le h.card
  · intro N _ _ _ hN
    obtain ⟨i, hi⟩ := key N hN
    rw [← cancel_mono ((groupHomology.functor Λ Γ k).map i.hom), ← Functor.map_comp, hi, Functor.map_comp, h.kills N hN,
      Limits.comp_zero, Limits.zero_comp]
end ArtinAllFields.Top.ChartAux
