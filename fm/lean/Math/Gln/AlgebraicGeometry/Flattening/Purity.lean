import Gln.AlgebraicGeometry.Flattening.Saturation

open MvPolynomial TensorProduct

universe u

namespace FlatteningTheory

namespace Pure

variable {A : Type u} [CommRing A] (I : Ideal A)

noncomputable def mu (M : Type u) [AddCommGroup M] [Module A M] : I ⊗[A] M →ₗ[A] M :=
  (TensorProduct.lid A M).toLinearMap ∘ₗ LinearMap.rTensor M I.subtype

variable {F Q : Type u} [AddCommGroup F] [Module A F] [AddCommGroup Q] [Module A Q]

lemma mu_tmul (a : I) (w : F) : mu I F (a ⊗ₜ w) = (a : A) • w := by simp [mu]

lemma flat_iff : Module.Flat A F ↔ ∀ I : Ideal A, Function.Injective (mu I F) := by
  rw [Module.Flat.iff_rTensor_injective']
  exact forall_congr' fun I => by simp [mu]

lemma mu_nat (p : F →ₗ[A] Q) (y : I ⊗[A] F) : mu I Q (p.lTensor I y) = p (mu I F y) := by
  induction y with
  | tmul a w => simp [mu_tmul]
  | add x y hx hy => simp [hx, hy]

lemma mem_smul (N : Submodule A F) (w : F) :
    w ∈ I • N ↔ ∃ z, mu I F (N.subtype.lTensor I z) = w := by
  constructor
  · intro h
    refine Submodule.smul_induction_on h (fun a ha v hv => ⟨⟨a, ha⟩ ⊗ₜ ⟨v, hv⟩, by simp [mu_tmul]⟩) ?_
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, by simp⟩
  · rintro ⟨z, rfl⟩
    induction z with
    | tmul a v => simpa [mu_tmul] using Submodule.smul_mem_smul a.2 v.2
    | add x y hx hy => simpa using add_mem hx hy

lemma main [hF : Module.Flat A F] (p : F →ₗ[A] Q) (hp : Function.Surjective p) :
    Module.Flat A Q ↔ ∀ I : Ideal A, ∀ w ∈ LinearMap.ker p, w ∈ I • (⊤ : Submodule A F) →
      w ∈ I • LinearMap.ker p := by
  rw [flat_iff]
  refine forall_congr' fun I => ⟨fun h w hw hI => ?_, fun h => ?_⟩
  · obtain ⟨z, rfl⟩ := (mem_smul I _ _).1 hI
    have h0 : p.lTensor I ((⊤ : Submodule A F).subtype.lTensor I z) = 0 :=
      h (by rw [mu_nat, map_zero]; exact hw)
    obtain ⟨y, hy⟩ := (lTensor_exact I p.exact_subtype_ker_map hp _).1 h0
    exact (mem_smul I _ _).2 ⟨y, by rw [hy]⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective I hp x
    rw [mu_nat] at hx
    obtain ⟨t, ht⟩ := LinearMap.lTensor_surjective I (g := (⊤ : Submodule A F).subtype)
      (fun v => ⟨⟨v, trivial⟩, rfl⟩) y
    obtain ⟨z, hz⟩ := (mem_smul I _ _).1 (h _ hx ((mem_smul I _ _).2 ⟨t, by rw [ht]⟩))
    exact (lTensor_exact I p.exact_subtype_ker_map hp _).2 ⟨z, flat_iff.1 hF I hz⟩

end Pure

theorem rowPure : RowPure.{u} := by
  intro n r A _ L
  have hk : LinearMap.ker (L.mkQ.restrictScalars A) = L.restrictScalars A := by
    ext w; simp
  have hs : ∀ (I : Ideal A) (N : Sub n r A) (w : Fr n r A),
      w ∈ (I.map (C : A →+* MvPolynomial (Fin n) A)) • N ↔ w ∈ I • N.restrictScalars A :=
    fun I N w => by rw [← Ideal.smul_restrictScalars]; rfl
  rw [FlatQ, Pure.main (L.mkQ.restrictScalars A) L.mkQ_surjective, hk]
  refine forall_congr' fun I => forall_congr' fun w => ?_
  rw [coefIn_iff, hs, hs]
  rfl

end FlatteningTheory
