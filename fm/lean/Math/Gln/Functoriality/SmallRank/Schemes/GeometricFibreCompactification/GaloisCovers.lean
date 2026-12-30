import Mathlib
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.UniformisedVarieties
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
import Gln.Functoriality.SmallRank.Schemes.GeometricFibreCompactification.Statement
section
open TensorProduct
noncomputable section
namespace UniformisedCompactification
namespace SeparabilityIdempotentGalois

theorem exists_char {P : Type} [CommRing P] {f : P} (hf : ¬ IsNilpotent f) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (χ : P →+* Ω), χ f ≠ 0 := by
  have h : f ∉ nilradical P := fun h => hf (mem_nilradical.1 h)
  rw [nilradical_eq_sInf, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨I, hI, hfI⟩ := h
  have : I.IsPrime := hI
  refine ⟨AlgebraicClosure I.ResidueField, inferInstance, inferInstance,
    (algebraMap I.ResidueField (AlgebraicClosure I.ResidueField)).comp (algebraMap P I.ResidueField), ?_⟩
  intro h0
  rw [RingHom.comp_apply, map_eq_zero, Ideal.algebraMap_residueField_eq_zero] at h0
  exact hfI h0

theorem idem_zero {P : Type} [CommRing P] {e : P} (he : IsIdempotentElem e)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (χ : P →+* Ω), χ e = 0) : e = 0 := by
  by_contra hne
  have hn : ¬ IsNilpotent e := by
    rintro ⟨n, hn⟩
    rcases n with _ | n
    · apply hne
      have h1 : (1 : P) = 0 := by simpa using hn
      rw [← mul_one e, h1, mul_zero]
    · exact hne (by rw [← he.pow_succ_eq n]; exact hn)
  obtain ⟨Ω, _, _, χ, hχ⟩ := exists_char hn
  exact hχ (h Ω χ)

theorem exists_algebraMap_eq_of_faithfullyFlat {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] (b : B)
    (hb : b ⊗ₜ[A] (1 : B) = 1 ⊗ₜ[A] b) : ∃ x, algebraMap A B x = b := by
  let q := (LinearMap.range (Algebra.linearMap A B)).mkQ
  have h1 : q 1 = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨1, by simp⟩
  have h2 := congrArg (LinearMap.lTensor B q) hb
  simp only [LinearMap.lTensor_tmul, h1, TensorProduct.tmul_zero] at h2
  have h3 : q b = 0 := (Module.FaithfullyFlat.one_tmul_eq_zero_iff A _ (A := B) (q b)).1 h2.symm
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h3
  obtain ⟨x, hx⟩ := h3
  exact ⟨x, by simpa using hx⟩

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B]
open Algebra.FormallyUnramified

theorem elem_mul (u : B ⊗[A] B) :
    elem A B * u = elem A B * (Algebra.TensorProduct.lmul' A u ⊗ₜ[A] 1) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have h : (x ⊗ₜ[A] y : B ⊗[A] B) = (x ⊗ₜ 1) * (1 ⊗ₜ y) := by simp
    have h2 : ((x * y) ⊗ₜ[A] (1 : B) : B ⊗[A] B) = (x ⊗ₜ 1) * (y ⊗ₜ 1) := by simp
    have h3 := one_tmul_mul_elem (R := A) y
    rw [Algebra.TensorProduct.lmul'_apply_tmul]
    calc elem A B * (x ⊗ₜ[A] y) = (x ⊗ₜ 1) * ((1 ⊗ₜ y) * elem A B) := by rw [h]; ring
      _ = (x ⊗ₜ 1) * ((y ⊗ₜ 1) * elem A B) := by rw [h3]
      _ = _ := by rw [h2]; ring
  | add x y hx hy => simp only [mul_add, map_add, TensorProduct.add_tmul, hx, hy]

theorem elem_idem : IsIdempotentElem (elem A B) := by
  have := elem_mul (elem A B)
  rw [lmul_elem] at this
  rw [IsIdempotentElem, this, ← Algebra.TensorProduct.one_def, mul_one]

variable {Δ : Type} [Group Δ] (a : Δ → B →ₐ[A] B)

def muMap (δ : Δ) : B ⊗[A] B →ₐ[A] B := Algebra.TensorProduct.productMap (AlgHom.id A B) (a δ)
def idTensorAction (δ : Δ) : B ⊗[A] B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.map (AlgHom.id A B) (a δ)

omit [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B] [Group Δ] in
@[simp] theorem mu_tmul (δ : Δ) (x y : B) : muMap a δ (x ⊗ₜ y) = x * a δ y := by simp [muMap]
omit [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B] [Group Δ] in
@[simp] theorem idTensorAction_tmul (δ : Δ) (x y : B) : idTensorAction a δ (x ⊗ₜ y) = x ⊗ₜ a δ y := by simp [idTensorAction]

theorem lmul_idTensorAction (δ : Δ) (u : B ⊗[A] B) : Algebra.TensorProduct.lmul' A (idTensorAction a δ u) = muMap a δ u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable (h1 : a 1 = AlgHom.id A B) (hm : ∀ δ δ', a (δ * δ') = (a δ').comp (a δ))
include h1 hm

omit hm in
theorem mu_one (u : B ⊗[A] B) : muMap a 1 u = Algebra.TensorProduct.lmul' A u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [h1]
  | add x y hx hy => simp only [map_add, hx, hy]

omit h1 in
theorem muMap_idTensorAction (δ δ' : Δ) (u : B ⊗[A] B) : muMap a δ' (idTensorAction a δ u) = muMap a (δ * δ') u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [hm]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem idTensorAction_apply_inv (δ : Δ) (u : B ⊗[A] B) : idTensorAction a δ (idTensorAction a δ⁻¹ u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have : a δ (a δ⁻¹ y) = y := by
      have := hm δ⁻¹ δ
      rw [inv_mul_cancel, h1] at this
      exact (DFunLike.congr_fun this y).symm
    simp [this]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem idTensorAction_elem_mul_eq_zero (t : B ⊗[A] B) (ht : ∀ δ, muMap a δ t = 0) (δ : Δ) : idTensorAction a δ (elem A B) * t = 0 := by
  rw [← idTensorAction_apply_inv a h1 hm δ t, ← map_mul, elem_mul, lmul_idTensorAction, ht]
  simp

variable (ht : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (χ₁ χ₂ : B →+* Ω),
  χ₁.comp (algebraMap A B) = χ₂.comp (algebraMap A B) → ∃! δ, χ₁.comp (a δ : B →+* B) = χ₂)
include ht

omit hm in
theorem mu_elem (δ : Δ) (hδ : δ ≠ 1) : muMap a δ (elem A B) = 0 := by
  have hi : IsIdempotentElem (muMap a δ (elem A B)) := (elem_idem (A := A) (B := B)).map (muMap a δ)
  refine idem_zero hi fun Ω _ _ χ => ?_
  by_contra hne
  have hx : ∀ x, χ (a δ x) = χ x := fun x => by
    have h0 := congrArg (muMap a δ) (one_tmul_sub_tmul_one_mul_elem (R := A) x)
    simp only [map_mul, map_sub, mu_tmul, map_one, mul_one, one_mul, map_zero] at h0
    have h2 := congrArg χ h0
    rw [map_mul, map_sub, map_zero] at h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hne)
  have hc : χ.comp (a δ : B →+* B) = χ := RingHom.ext fun x => by simpa using hx x
  have hc1 : χ.comp (a 1 : B →+* B) = χ := RingHom.ext fun x => by simp [h1]
  exact hδ ((ht Ω χ χ rfl).unique hc hc1)

theorem tens_zero [Finite Δ] (t : B ⊗[A] B) (h : ∀ δ, muMap a δ t = 0) : t = 0 := by
  classical
  have := Fintype.ofFinite Δ
  let g : Δ → B ⊗[A] B := fun δ => idTensorAction a δ (elem A B)
  have hg : ∀ δ, g δ * t = 0 := idTensorAction_elem_mul_eq_zero a h1 hm t h
  have hgi : ∀ δ, IsIdempotentElem (g δ) := fun δ => (elem_idem (A := A) (B := B)).map (idTensorAction a δ)
  have hf : ∀ S : Finset Δ, (∏ δ ∈ S, (1 - g δ)) * t = t := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert δ S hδ ih => rw [Finset.prod_insert hδ, mul_assoc, ih, sub_mul, one_mul, hg, sub_zero]
  have hi : IsIdempotentElem (∏ δ, (1 - g δ)) :=
    Finset.prod_induction _ IsIdempotentElem (fun _ _ h h' => h.mul h') IsIdempotentElem.one
      fun δ _ => (hgi δ).one_sub
  have h0 : ∏ δ, (1 - g δ) = 0 := by
    refine idem_zero hi fun Ω _ _ χ => ?_
    let χ₁ : B →+* Ω := χ.comp (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toRingHom
    let χ₂ : B →+* Ω := χ.comp (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom
    have hc : χ₁.comp (algebraMap A B) = χ₂.comp (algebraMap A B) := RingHom.ext fun x => by
      simp only [χ₁, χ₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    obtain ⟨δ, hδ, -⟩ := ht Ω χ₁ χ₂ hc
    have hχ : ∀ u, χ u = χ₁ (muMap a δ u) := fun u => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        have e1 : (x ⊗ₜ[A] y : B ⊗[A] B) = (x ⊗ₜ 1) * (1 ⊗ₜ y) := by simp
        have e2 : χ₁ (a δ y) = χ₂ y := DFunLike.congr_fun hδ y
        rw [mu_tmul, map_mul, e2, e1, map_mul]
        rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ δ⁻¹) ?_
    rw [map_sub, map_one, hχ (g δ⁻¹), muMap_idTensorAction a hm, inv_mul_cancel, mu_one a h1, lmul_elem, map_one, sub_self]
  have := hf Finset.univ
  rwa [h0, zero_mul, eq_comm] at this

theorem inv_range [Finite Δ] [Module.FaithfullyFlat A B] (b : B) (hb : ∀ δ, a δ b = b) :
    ∃ x, algebraMap A B x = b := by
  refine exists_algebraMap_eq_of_faithfullyFlat b (sub_eq_zero.1 (tens_zero a h1 hm ht _ fun δ => ?_))
  simp [hb]

omit hm in
theorem exists_dual [DecidableEq Δ] : ∃ S : Finset (B × B), ∀ δ, ∑ q ∈ S, q.1 * a δ q.2 = if δ = 1 then 1 else 0 := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (elem A B)
  refine ⟨S, fun δ => ?_⟩
  have h2 : ∑ q ∈ S, q.1 * a δ q.2 = muMap a δ (elem A B) := by
    rw [hS, map_sum]; simp
  rw [h2]
  split_ifs with hδ
  · rw [hδ, mu_one a h1, lmul_elem]
  · exact mu_elem a h1 ht δ hδ

end

theorem ring_main {A B Δ : Type} [CommRing A] [CommRing B] [Group Δ] [Finite Δ] [DecidableEq Δ] (f : A →+* B)
    (hE : f.Etale) (hF : f.Finite) (hFF : f.FaithfullyFlat) (a : Δ → B →+* B) (h1 : a 1 = RingHom.id B)
    (hm : ∀ δ δ', a (δ * δ') = (a δ').comp (a δ)) (hfix : ∀ δ, (a δ).comp f = f)
    (ht : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (χ₁ χ₂ : B →+* Ω),
      χ₁.comp f = χ₂.comp f → ∃! δ, χ₁.comp (a δ) = χ₂) :
    (∀ b, (∀ δ, a δ b = b) → ∃ x, f x = b) ∧
      ∃ S : Finset (B × B), ∀ δ, ∑ q ∈ S, q.1 * a δ q.2 = if δ = 1 then 1 else 0 := by
  algebraize [f]
  let a' : Δ → B →ₐ[A] B := fun δ => { a δ with commutes' := fun x => DFunLike.congr_fun (hfix δ) x }
  have hco : ∀ δ, (a' δ : B →+* B) = a δ := fun δ => RingHom.ext fun _ => rfl
  have h1' : a' 1 = AlgHom.id A B := AlgHom.ext fun x => DFunLike.congr_fun h1 x
  have hm' : ∀ δ δ', a' (δ * δ') = (a' δ').comp (a' δ) := fun δ δ' =>
    AlgHom.ext fun x => DFunLike.congr_fun (hm δ δ') x
  have ht' : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (χ₁ χ₂ : B →+* Ω),
      χ₁.comp (algebraMap A B) = χ₂.comp (algebraMap A B) → ∃! δ, χ₁.comp (a' δ : B →+* B) = χ₂ := by
    intro Ω _ _ χ₁ χ₂ h
    simpa only [hco] using ht Ω χ₁ χ₂ h
  exact ⟨fun b hb => inv_range a' h1' hm' ht' b hb, exists_dual a' h1' ht'⟩

end SeparabilityIdempotentGalois
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace SeparabilityIdempotentGalois
variable {Z Y : SmallScheme₂} {p : Y ⟶ Z} {Δ : Type} [Group Δ] {σ : Δ → (Y ⟶ Y)}

theorem le_pre (hσ : IsGal p σ) (U : Z.Opens) (δ : Δ) : p ⁻¹ᵁ U ≤ σ δ ⁻¹ᵁ (p ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, hσ.ovr]

def galoisActionOnSections₂ (hσ : IsGal p σ) (U : Z.Opens) (δ : Δ) : Γ(Y, p ⁻¹ᵁ U) →+* Γ(Y, p ⁻¹ᵁ U) :=
  ((σ δ).appLE (p ⁻¹ᵁ U) (p ⁻¹ᵁ U) (le_pre hσ U δ)).hom

theorem act_one (hσ : IsGal p σ) (U : Z.Opens) : galoisActionOnSections₂ hσ U 1 = RingHom.id _ := by
  have : ∀ (f : Y ⟶ Y) (_ : f = 𝟙 Y) (W : Y.Opens) (e : W ≤ f ⁻¹ᵁ W), (f.appLE W W e).hom = RingHom.id _ := by
    rintro _ rfl W e
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    have h3 : 𝟙 Γ(Y, W) ≫ Y.presheaf.map (homOfLE (show W ≤ W from e)).op = 𝟙 Γ(Y, W) :=
      (Category.id_comp _).trans (Y.presheaf.map_id (op W))
    exact congrArg CommRingCat.Hom.hom h3
  exact this _ hσ.one _ _

theorem act_mul (hσ : IsGal p σ) (U : Z.Opens) (δ δ' : Δ) :
    galoisActionOnSections₂ hσ U (δ * δ') = (galoisActionOnSections₂ hσ U δ').comp (galoisActionOnSections₂ hσ U δ) := by
  have : ∀ (f g h : Y ⟶ Y) (_ : h = f ≫ g) (W : Y.Opens) (e : W ≤ h ⁻¹ᵁ W) (e₁ : W ≤ g ⁻¹ᵁ W) (e₂ : W ≤ f ⁻¹ᵁ W),
      (h.appLE W W e).hom = (f.appLE W W e₂).hom.comp (g.appLE W W e₁).hom := by
    rintro f g _ rfl W e e₁ e₂
    rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_comp_appLE]
  exact this _ _ _ (hσ.mul δ δ') _ _ _ _

theorem act_fix (hσ : IsGal p σ) (U : Z.Opens) (δ : Δ) : (galoisActionOnSections₂ hσ U δ).comp (p.app U).hom = (p.app U).hom := by
  have : ∀ (f : Y ⟶ Y) (_ : f ≫ p = p) (W : Z.Opens) (e : p ⁻¹ᵁ W ≤ f ⁻¹ᵁ (p ⁻¹ᵁ W)),
      (f.appLE _ _ e).hom.comp (p.app W).hom = (p.app W).hom := by
    intro f hf W e
    have h2 : ∀ (g : Y ⟶ Z) (_ : g = p) (e), g.appLE W (p ⁻¹ᵁ W) e = p.appLE W (p ⁻¹ᵁ W) le_rfl := by
      rintro _ rfl e
      rfl
    rw [← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, h2 _ hf]
  exact this _ (hσ.ovr δ) _ _

theorem act_res (hσ : IsGal p σ) {U V : Z.Opens} (h : V ≤ U) (δ : Δ) (y : Γ(Y, p ⁻¹ᵁ U)) :
    restrictSection₂ (p.preimage_mono h) (galoisActionOnSections₂ hσ U δ y) = galoisActionOnSections₂ hσ V δ (restrictSection₂ (p.preimage_mono h) y) := by
  have e1 := (σ δ).appLE_map (le_pre hσ U δ) (homOfLE (p.preimage_mono h)).op
  have e2 := (σ δ).map_appLE (le_pre hσ V δ) (homOfLE (p.preimage_mono h)).op
  have := congrArg (fun m => m.hom y) (e1.trans e2.symm)
  exact this

theorem app_res {U V : Z.Opens} (h : V ≤ U) (x : Γ(Z, U)) :
    p.app V (restrictSection₂ h x) = restrictSection₂ (p.preimage_mono h) (p.app U x) := by
  have := congrArg (fun m => m.hom x) (p.naturality (homOfLE h).op)
  simp [restrictSection₂]

theorem app_faithfullyFlat [Flat p] [Surjective p] [IsAffineHom p] {V : Z.Opens} (hV : IsAffineOpen V) :
    (p.app V).hom.FaithfullyFlat := by
  have hpV : IsAffineOpen (p ⁻¹ᵁ V) := hV.preimage p
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  refine ⟨?_, fun P => ?_⟩
  · rw [Scheme.Hom.app_eq_appLE]
    exact p.flat_appLE hV hpV le_rfl
  · obtain ⟨y, hy⟩ := p.surjective (hV.fromSpec P)
    have hyV : y ∈ p ⁻¹ᵁ V := by
      change p y ∈ V
      rw [hy]
      have h2 : hV.fromSpec P ∈ Set.range hV.fromSpec := ⟨P, rfl⟩
      rwa [hV.range_fromSpec] at h2
    have : y ∈ Set.range hpV.fromSpec := by rw [hpV.range_fromSpec]; exact hyV
    obtain ⟨Q, rfl⟩ := this
    have h0 := hV.SpecMap_appLE_fromSpec p hpV le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at h0
    refine ⟨Q, hV.fromSpec.isOpenEmbedding.injective ?_⟩
    rw [← hy]
    exact congrArg (fun m => m Q) h0

theorem tors_ring (hσ : IsGal p σ) {V : Z.Opens} [IsAffineHom p] (hV : IsAffineOpen V) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    (χ₁ χ₂ : Γ(Y, p ⁻¹ᵁ V) →+* Ω) (h : χ₁.comp (p.app V).hom = χ₂.comp (p.app V).hom) :
    ∃! δ, χ₁.comp (galoisActionOnSections₂ hσ V δ) = χ₂ := by
  have hpV : IsAffineOpen (p ⁻¹ᵁ V) := hV.preimage p
  let pt : (Γ(Y, p ⁻¹ᵁ V) →+* Ω) → (Sp Ω ⟶ Y) := fun χ => specMapOfRingHom₂ χ ≫ hpV.fromSpec
  have hinj : ∀ χ χ', pt χ = pt χ' → χ = χ' := fun χ χ' e => by
    have := (cancel_mono hpV.fromSpec).1 e
    have := Spec.map_injective this
    exact congrArg CommRingCat.Hom.hom this
  have hp : ∀ χ, pt χ ≫ p = specMapOfRingHom₂ (χ.comp (p.app V).hom) ≫ hV.fromSpec := fun χ => by
    have h0 := hV.SpecMap_appLE_fromSpec p hpV le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at h0
    simp only [pt, Category.assoc, ← h0]
    rw [← Spec.map_comp_assoc]
    rfl
  have hs : ∀ χ δ, pt χ ≫ σ δ = pt (χ.comp (galoisActionOnSections₂ hσ V δ)) := fun χ δ => by
    have h0 := hpV.SpecMap_appLE_fromSpec (σ δ) hpV (le_pre hσ V δ)
    simp only [pt, Category.assoc, ← h0]
    rw [← Spec.map_comp_assoc]
    rfl
  obtain ⟨δ, h1, h2⟩ := hσ.tors ⟨Ω, pt χ₁⟩ (pt χ₂) (by simp only [hp, h])
  refine ⟨δ, hinj _ _ ((hs _ _).symm.trans h1), fun δ' e => h2 δ' ?_⟩
  change pt χ₁ ≫ σ δ' = pt χ₂
  rw [hs, e]

theorem aff_dat [IsFinite p] [Etale p] [Surjective p] [Finite Δ] [DecidableEq Δ] (hσ : IsGal p σ) {V : Z.Opens}
    (hV : IsAffineOpen V) : Function.Injective (p.app V) ∧
    (∀ b, (∀ δ, galoisActionOnSections₂ hσ V δ b = b) → ∃ x, p.app V x = b) ∧
    ∃ S : Finset (Γ(Y, p ⁻¹ᵁ V) × Γ(Y, p ⁻¹ᵁ V)), ∀ δ,
      ∑ q ∈ S, q.1 * galoisActionOnSections₂ hσ V δ q.2 = if δ = 1 then 1 else 0 := by
  have hpV : IsAffineOpen (p ⁻¹ᵁ V) := hV.preimage p
  have hFF := app_faithfullyFlat (p := p) hV
  have hE : (p.app V).hom.Etale := by
    rw [Scheme.Hom.app_eq_appLE]
    exact HasRingHomProperty.appLE (P := @Etale) p inferInstance ⟨V, hV⟩ ⟨_, hpV⟩ le_rfl
  refine ⟨hFF.injective, ring_main (p.app V).hom hE (p.finite_app V hV) hFF (galoisActionOnSections₂ hσ V) (act_one hσ V) (act_mul hσ V)
    (act_fix hσ V) fun Ω _ _ χ₁ χ₂ h => tors_ring hσ hV Ω χ₁ χ₂ h⟩

end SeparabilityIdempotentGalois
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace SpreadingOutAffineOpens
theorem locNoeth {S : Type} [CommRing S] [IsNoetherianRing S] {Z : SmallScheme₂} (h : Z ⟶ Sp S)
    [LocallyOfFiniteType h] : IsLocallyNoetherian Z := by
  refine ⟨fun V => ?_⟩
  have hft := (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) h ‹_› ⟨⊤, isAffineOpen_top _⟩ V le_top)
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ h.appLE ⊤ V le_top).hom.FiniteType := by
    rw [CommRingCat.hom_comp]
    exact RingHom.FiniteType.comp hft (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of S)).inv).2)
  letI := ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ h.appLE ⊤ V le_top).hom.toAlgebra
  have : Algebra.FiniteType S Γ(Z, V) := h2
  exact Algebra.FiniteType.isNoetherianRing S _
theorem noeth {S : Type} [CommRing S] [IsNoetherianRing S] {Z : SmallScheme₂} [IsQuasiCompactSeparated Z] (h : Z ⟶ Sp S)
    [LocallyOfFiniteType h] : IsNoetherian Z :=
  haveI := locNoeth h
  { }
theorem flatC (S : Type) [CommRing S] [IsDomain S] [Algebra S ℂ] [FaithfulSMul S ℂ] : Module.Flat S ℂ := by
  letI : Algebra (FractionRing S) ℂ :=
    (IsFractionRing.lift (K := FractionRing S) (FaithfulSMul.algebraMap_injective S ℂ)).toAlgebra
  haveI : IsScalarTower S (FractionRing S) ℂ := .of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := FractionRing S) (FaithfulSMul.algebraMap_injective S ℂ) x).symm
  exact Module.Flat.trans S (FractionRing S) ℂ
theorem flatSpec (S : Type) [CommRing S] [IsDomain S] [Algebra S ℂ] [FaithfulSMul S ℂ] :
    Flat (specMapOfRingHom₂ (algebraMap S ℂ)) := by
  haveI := flatC S
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  change (algebraMap S ℂ).Flat
  exact RingHom.flat_algebraMap_iff.mpr inferInstance
end SpreadingOutAffineOpens
theorem flatBaseChangeSections_holds : FlatBaseChangeSections := by
  intro S _ _ _ _ _ Z ZC _ h _ hC eC hpb U
  haveI := SpreadingOutAffineOpens.noeth h
  haveI := SpreadingOutAffineOpens.flatSpec S
  have hc : IsCompact (X := Z) U := TopologicalSpace.NoetherianSpace.isCompact _
  have hq : IsQuasiSeparated (α := Z) U := .of_quasiSeparatedSpace _
  have key := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right hpb (US := ⊤) (UT := ⊤) (UX := U)
    (UY := eC ⁻¹ᵁ U) le_top le_top (by simp) (isAffineOpen_top _) (isAffineOpen_top _) hc hq
  have k2 := ((isIso_pushoutSection_iff ..).mp key).flip
  refine IsPushout.of_iso k2 (Scheme.ΓSpecIso (CommRingCat.of S)) (Scheme.ΓSpecIso (CommRingCat.of ℂ))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · have e1 : Scheme.Hom.appLE (specMapOfRingHom₂ (algebraMap S ℂ)) ⊤ ⊤ le_top = (specMapOfRingHom₂ (algebraMap S ℂ)).appTop :=
      (Scheme.Hom.app_eq_appLE ..).symm
    rw [e1]
    exact Scheme.ΓSpecIso_naturality _
  · simp [sectionsStructureHom]
  · simp [sectionsStructureHom]
  · simp [Scheme.Hom.app_eq_appLE]
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Topology
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace SpreadingOutAffineOpens
theorem constr_gap {S : Type} [CommRing S] [IsDomain S] {C : Set (PrimeSpectrum S)}
    (hC : IsConstructible C) (hb : (⊥ : PrimeSpectrum S) ∉ C) :
    ∃ s : S, s ≠ 0 ∧ ∀ p ∈ C, s ∈ p.asIdeal := by
  classical
  obtain ⟨D, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hC
  have step : ∀ x ∈ D, ∃ t : S, t ≠ 0 ∧ ∀ p ∈ x.toSet, t ∈ p.asIdeal := by
    intro x hx
    by_cases hf : x.f = 0
    · refine ⟨1, one_ne_zero, fun p hp => (hp.2 ?_).elim⟩
      simp [hf]
    by_cases hg : ∀ i, x.g i = 0
    · refine (hb ?_).elim
      simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion]
      refine ⟨x, hx, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        simp [hg i]
      · simpa [PrimeSpectrum.mem_zeroLocus] using hf
    · push Not at hg
      obtain ⟨i, hi⟩ := hg
      exact ⟨x.g i, hi, fun p hp => hp.1 ⟨i, rfl⟩⟩
  choose! t ht0 ht using step
  refine ⟨∏ x ∈ D, t x, Finset.prod_ne_zero_iff.mpr ht0, fun p hp => ?_⟩
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion] at hp
  obtain ⟨x, hx, hp⟩ := hp
  exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem t hx) (ht x hx p hp)
theorem specMap_algebraMap_bot (S : Type) [CommRing S] [Algebra S ℂ] [FaithfulSMul S ℂ] [IsDomain S] :
    (specMapOfRingHom₂ (algebraMap S ℂ)) (⊥ : PrimeSpectrum ℂ) = (⊥ : PrimeSpectrum S) := by
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap S ℂ) ⊥ = ⊥
  exact (RingHom.ker_eq_bot_iff_eq_zero _).mpr fun x hx => FaithfulSMul.algebraMap_injective S ℂ (by simpa using hx)
end SpreadingOutAffineOpens
theorem generic_le_holds : GLe := by
  intro S _ _ _ _ _ Z ZC _ h _ hC eC hpb U W hUW
  have := SpreadingOutAffineOpens.noeth h
  have : LocallyOfFinitePresentation h := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  have : QuasiCompact h := ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have cU : IsCompact (X := Z) U := TopologicalSpace.NoetherianSpace.isCompact _
  have cW : IsCompact (X := Z) W := TopologicalSpace.NoetherianSpace.isCompact _
  have hT : IsConstructible ((U : Set Z) \ W) := (cU.isConstructible U.2).sdiff (cW.isConstructible W.2)
  have hI := h.isConstructible_image hT
  obtain ⟨s, hs, hsC⟩ := SpreadingOutAffineOpens.constr_gap (S := S) hI (by
    rintro ⟨z, ⟨hzU, hzW⟩, hz⟩
    obtain ⟨y, rfl, -⟩ := Scheme.exists_preimage_of_isPullback hpb z (⊥ : PrimeSpectrum ℂ)
      (hz.trans (SpreadingOutAffineOpens.specMap_algebraMap_bot S).symm)
    exact hzW (hUW hzU))
  refine ⟨s, hs, fun κ _ _ φ hφ Z' h' e hpe z' hz' => ?_⟩
  by_contra hz
  have h1 := hsC (h (e z')) ⟨_, ⟨hz', hz⟩, rfl⟩
  have h2 : h (e z') = specMapOfRingHom₂ φ (h' z') := by
    rw [← Scheme.Hom.comp_apply, hpe.w, Scheme.Hom.comp_apply]
  rw [h2] at h1
  have h3 : φ s ∈ (h' z' : PrimeSpectrum κ).asIdeal := h1
  have := (h' z' : PrimeSpectrum κ).isPrime
  rw [Ideal.eq_bot_of_prime (h' z' : PrimeSpectrum κ).asIdeal] at h3
  exact hφ (by simpa using h3)
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
noncomputable section
namespace UniformisedCompactification
namespace FormFamilyEquivalence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem isFormFamilyWithoutCommonZero_of_famR {Γ : Subgroup (GL RankFourIndex F)} {k M : ℕ} {f : Fin M → Frame₃ F → ℂ} (h : IsBoundedBelowFormFamily Γ k f) : IsFormFamilyWithoutCommonZero Γ k f :=
  ⟨h.mf, h.mod, h.bv, h.int, h.boundary₂, h.low⟩
theorem famR_of_isFormFamilyWithoutCommonZero {Γ : Subgroup (GL RankFourIndex F)} {k M : ℕ} {f : Fin M → Frame₃ F → ℂ} (h : IsFormFamilyWithoutCommonZero Γ k f) : IsBoundedBelowFormFamily Γ k f :=
  ⟨h.mf, h.mod, h.bv, h.int, h.boundary₂, h.low⟩
end FormFamilyEquivalence
open FormFamilyEquivalence
theorem eisensteinSeriesBoundaryValues_of_forall (hE : AllF EisensteinModerateGrowth₂) (hB : AllF SeriesBoundaryValues₂) : EisensteinSeriesBoundaryValues := by
  intro F _ _ _ hS Γ Λ n L k hA hL hk
  obtain ⟨h1, h2⟩ := hE F hS Γ Λ n hA L hL k hk
  obtain ⟨h3, h4⟩ := hB F Γ Λ n hA L hL k hk
  exact ⟨h1, h2, h3, h4⟩
theorem existsAdaptedSeries_of_forall (hN : AllF TNz) : ExistsAdaptedSeries := fun F _ _ _ => hN F
theorem standardSequenceProperties_of_forall (hT : AllF StandardSequencePropertiesOver) : StandardSequenceProperties := fun F _ _ _ => hT F
theorem seriesFamilyNoCommonZero_of_forall (hF : AllF ExistsSeriesProductFamily₂) : SeriesFamilyNoCommonZero := by
  intro F _ _ _ hS Γ Λ n hA K₀ hK
  obtain ⟨M, K, L, k, h0, h1, h2, h3⟩ := hF F hS Γ Λ n hA K₀ hK
  exact ⟨M, K, L, k, h0, h1, h2, isFormFamilyWithoutCommonZero_of_famR h3⟩
theorem cuspFormArcDecay_of_forall (hA : AllF TArc) : CuspFormArcDecay := by
  intro F _ _ _ hS
  obtain ⟨c₀, hc, H⟩ := hA F hS
  refine ⟨c₀, hc, ?_⟩
  intro Γ Γ' Λ n Λ' n' h1 h2 h3 g one T p N hg hT hp hN k e m M s f L hs hf hc' hb hi hL hr hw Z γ x ε B hZ hn hγ hm hx hxi hnl hε hε'
  exact H Γ Γ' Λ n Λ' n' h1 h2 h3 g one T p N hg hT hp hN k e m M s f L (famR_of_isFormFamilyWithoutCommonZero hs) hf hc' hb hi hL hr hw Z γ x ε B hZ hn hγ hm hx hxi hnl hε hε'
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.SectionRestrictionPullback
variable {A B C : SmallScheme₂}
theorem res_res {U V W : A.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (x : Γ(A, U)) :
    restrictSection₂ h₂ (restrictSection₂ h₁ x) = restrictSection₂ (h₂.trans h₁) x := by
  simp only [restrictSection₂, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl
theorem res_mul {U V : A.Opens} (h : V ≤ U) (x y : Γ(A, U)) : restrictSection₂ h (x * y) = restrictSection₂ h x * restrictSection₂ h y := map_mul _ _ _
theorem res_pow {U V : A.Opens} (h : V ≤ U) (x : Γ(A, U)) (n : ℕ) : restrictSection₂ h (x ^ n) = restrictSection₂ h x ^ n := map_pow _ _ _
theorem res_sub {U V : A.Opens} (h : V ≤ U) (x y : Γ(A, U)) : restrictSection₂ h (x - y) = restrictSection₂ h x - restrictSection₂ h y := map_sub _ _ _
theorem res_one {U V : A.Opens} (h : V ≤ U) : restrictSection₂ h (1 : Γ(A, U)) = 1 := map_one _
theorem res_self {U : A.Opens} (h : U ≤ U) (x : Γ(A, U)) : restrictSection₂ h x = x := by
  simp [restrictSection₂]
theorem appLE_restrictSection (f : A ⟶ B) {U U' : B.Opens} {V : A.Opens} (h : U' ≤ U) (e : V ≤ f ⁻¹ᵁ U') (x : Γ(B, U)) :
    f.appLE U' V e (restrictSection₂ h x) = f.appLE U V (e.trans (f.preimage_mono h)) x := by
  have := Scheme.Hom.map_appLE f e (homOfLE h).op
  simp only [restrictSection₂]
  rw [← CommRingCat.comp_apply, this]
theorem restrictSection_appLE (f : A ⟶ B) {U : B.Opens} {V V' : A.Opens} (e : V ≤ f ⁻¹ᵁ U) (h : V' ≤ V) (x : Γ(B, U)) :
    restrictSection₂ h (f.appLE U V e x) = f.appLE U V' (h.trans e) x := by
  have := Scheme.Hom.appLE_map f e (homOfLE h).op
  simp only [restrictSection₂]
  rw [← CommRingCat.comp_apply, this]
theorem appLE_appLE_apply₂ (f : A ⟶ B) (g : B ⟶ C) {U : C.Opens} {V : B.Opens} {W : A.Opens} (e₁ : V ≤ g ⁻¹ᵁ U)
    (e₂ : W ≤ f ⁻¹ᵁ V) (e₃ : W ≤ (f ≫ g) ⁻¹ᵁ U) (x : Γ(C, U)) :
    f.appLE V W e₂ (g.appLE U V e₁ x) = (f ≫ g).appLE U W e₃ x := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
theorem app_eq_appLE_apply (f : A ⟶ B) {U : B.Opens} (x : Γ(B, U)) : f.app U x = f.appLE U _ le_rfl x := by
  rw [Scheme.Hom.appLE_eq_app]
theorem appLE_apply_congr {f g : A ⟶ B} (e : f = g) {U : B.Opens} {V : A.Opens} (h₁ : V ≤ f ⁻¹ᵁ U) (h₂ : V ≤ g ⁻¹ᵁ U)
    (x : Γ(B, U)) : f.appLE U V h₁ x = g.appLE U V h₂ x := by
  subst e; rfl
theorem appLE_apply_mul (f : A ⟶ B) {U : B.Opens} {V : A.Opens} (e : V ≤ f ⁻¹ᵁ U) (x y : Γ(B, U)) :
    f.appLE U V e (x * y) = f.appLE U V e x * f.appLE U V e y := map_mul _ _ _
theorem appLE_apply_pow (f : A ⟶ B) {U : B.Opens} {V : A.Opens} (e : V ≤ f ⁻¹ᵁ U) (x : Γ(B, U)) (n : ℕ) :
    f.appLE U V e (x ^ n) = f.appLE U V e x ^ n := map_pow _ _ _
theorem basicOpen_restrictSection {U V : A.Opens} (h : V ≤ U) (x : Γ(A, U)) : A.basicOpen (restrictSection₂ h x) = V ⊓ A.basicOpen x :=
  Scheme.basicOpen_res _ _ _
theorem isUnit_appLE (f : A ⟶ B) {U : B.Opens} {V : A.Opens} (e : V ≤ f ⁻¹ᵁ U) {x : Γ(B, U)} (h : IsUnit x) :
    IsUnit (f.appLE U V e x) := h.map (f.appLE U V e).hom
theorem basicOpen_unit_pow_mul {U : A.Opens} {u x : Γ(A, U)} (hu : IsUnit u) (m : ℕ) : A.basicOpen (u ^ m * x) = A.basicOpen x := by
  rw [Scheme.basicOpen_mul, A.basicOpen_of_isUnit (hu.pow m)]
  exact inf_eq_right.2 (A.basicOpen_le x)
section sec
variable {X Y Z : SmallScheme₂} (ω : Coc X) (a : Z ⟶ X)
variable {ω a}
theorem appLE_section_eq_cocycle_pow_mul {m : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a m s) (q : Y ⟶ Z) (i j : ω.I) {T : Y.Opens}
    (h : T ≤ (q ≫ a) ⁻¹ᵁ (ω.U i ⊓ ω.U j)) (hi : T ≤ q ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (hj : T ≤ q ⁻¹ᵁ (a ⁻¹ᵁ ω.U j)) :
    q.appLE _ T hi (s i) = (q ≫ a).appLE _ T h (ω.c i j : Γ(X, ω.U i ⊓ ω.U j)) ^ m * q.appLE _ T hj (s j) := by
  have h' : T ≤ q ⁻¹ᵁ (a ⁻¹ᵁ (ω.U i ⊓ ω.U j)) := h
  have e := congrArg (q.appLE (a ⁻¹ᵁ (ω.U i ⊓ ω.U j)) T h') (hs i j)
  simp only [map_mul, map_pow] at e
  have e1 := appLE_restrictSection q (a.preimage_mono (inf_le_left : ω.U i ⊓ ω.U j ≤ _)) h' (s i)
  have e2 := appLE_restrictSection q (a.preimage_mono (inf_le_right : ω.U i ⊓ ω.U j ≤ _)) h' (s j)
  have e3 := appLE_appLE_apply₂ q a (le_refl (a ⁻¹ᵁ (ω.U i ⊓ ω.U j))) h' h (ω.c i j : Γ(X, ω.U i ⊓ ω.U j))
  simp only [restrictSection₂] at e1 e2
  rw [e1, e2, app_eq_appLE_apply, e3] at e
  exact e
theorem sec_res {m : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a m s) (i j : ω.I) {T : Z.Opens}
    (h : T ≤ a ⁻¹ᵁ (ω.U i ⊓ ω.U j)) (hi : T ≤ a ⁻¹ᵁ ω.U i) (hj : T ≤ a ⁻¹ᵁ ω.U j) :
    restrictSection₂ hi (s i) = a.appLE _ T h (ω.c i j : Γ(X, ω.U i ⊓ ω.U j)) ^ m * restrictSection₂ hj (s j) := by
  have e := congrArg (restrictSection₂ h) (hs i j)
  simp only [map_mul, map_pow] at e
  have e1 := res_res (a.preimage_mono (inf_le_left : ω.U i ⊓ ω.U j ≤ _)) h (s i)
  have e2 := res_res (a.preimage_mono (inf_le_right : ω.U i ⊓ ω.U j ≤ _)) h (s j)
  simp only [restrictSection₂] at e1 e2 e ⊢
  rw [e1, e2, app_eq_appLE_apply] at e
  have e3 := restrictSection_appLE a (le_refl (a ⁻¹ᵁ (ω.U i ⊓ ω.U j))) h (ω.c i j : Γ(X, ω.U i ⊓ ω.U j))
  simp only [restrictSection₂] at e3
  rw [e3] at e
  exact e
theorem unit_c (i j : ω.I) {Y : SmallScheme₂} (q : Y ⟶ X) {T : Y.Opens} (h : T ≤ q ⁻¹ᵁ (ω.U i ⊓ ω.U j)) :
    IsUnit (q.appLE _ T h (ω.c i j : Γ(X, ω.U i ⊓ ω.U j))) := isUnit_appLE q h (ω.c i j).isUnit
theorem inf_basicOpen_section_le {m : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a m s) (i j : ω.I) :
    a ⁻¹ᵁ ω.U i ⊓ Z.basicOpen (s j) ≤ Z.basicOpen (s i) := by
  have hT : a ⁻¹ᵁ ω.U i ⊓ a ⁻¹ᵁ ω.U j ≤ a ⁻¹ᵁ (ω.U i ⊓ ω.U j) := le_refl _
  have e := sec_res hs i j hT inf_le_left inf_le_right
  have e' := congrArg Z.basicOpen e
  rw [basicOpen_unit_pow_mul (unit_c i j a hT), basicOpen_restrictSection, basicOpen_restrictSection] at e'
  intro x hx
  have hx' : x ∈ (a ⁻¹ᵁ ω.U i ⊓ a ⁻¹ᵁ ω.U j) ⊓ Z.basicOpen (s j) := ⟨⟨hx.1, Z.basicOpen_le _ hx.2⟩, hx.2⟩
  rw [← e'] at hx'
  exact hx'.2
theorem inf_nz {m : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a m s) (i : ω.I) :
    a ⁻¹ᵁ ω.U i ⊓ ω.nz a s = Z.basicOpen (s i) := by
  apply le_antisymm
  · rw [Coc.nz, inf_iSup_eq]
    exact iSup_le fun j => inf_basicOpen_section_le hs i j
  · exact le_inf (Z.basicOpen_le _) (le_iSup (fun j => Z.basicOpen (s j)) i)
theorem exists_chart (ω : Coc X) (b : Y ⟶ X) (x : Y) : ∃ i, x ∈ b ⁻¹ᵁ ω.U i := by
  have : b x ∈ (⨆ i, ω.U i : X.Opens) := by rw [ω.cov]; trivial
  simpa using this
end sec
end UniformisedCompactification.SectionRestrictionPullback
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.SectionRestrictionPullback
theorem ring_one {R : Type*} [CommRing R] (c ti tj Si Sj Vi Vj : R) (k e : ℕ) (h1 : ti = c ^ (k * e) * tj)
    (h2 : Si = c ^ k * Sj) (h3 : Si * Vi = 1) (h4 : Sj * Vj = 1) : ti * Vi ^ e = tj * Vj ^ e := by
  have e1 : (Si * Vi) ^ e = 1 := by rw [h3, one_pow]
  have e2 : (Sj * Vj) ^ e = 1 := by rw [h4, one_pow]
  calc ti * Vi ^ e = ti * Vi ^ e * (Sj * Vj) ^ e := by rw [e2, mul_one]
    _ = tj * Vj ^ e * ((c ^ k * Sj) * Vi) ^ e := by rw [h1, pow_mul]; ring
    _ = tj * Vj ^ e := by rw [← h2, e1, mul_one]
theorem ring_two {R : Type*} [CommRing R] (C f g xi xj : R) (k N n d : ℕ) (h1 : f ^ n * (xi - C ^ (k * N) * xj) = 0)
    (h2 : f = C ^ k * g) (hd : n ≤ d) : xi * f ^ d = C ^ (k * (N + d)) * (xj * g ^ d) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
  have e : f ^ (n + d') * (xi - C ^ (k * N) * xj) = 0 := by rw [pow_add, mul_comm (f ^ n), mul_assoc, h1, mul_zero]
  have e' : xi * f ^ (n + d') = C ^ (k * N) * xj * f ^ (n + d') := by
    rw [← sub_eq_zero, ← sub_mul, mul_comm]; exact e
  rw [e', h2, mul_pow, ← pow_mul, mul_add k, pow_add]
  ring
variable {X Z : SmallScheme₂} {ω : Coc X} {a : Z ⟶ X}
theorem le_nz (s : LocalSectionFamily₂ ω a) (i : ω.I) : Z.basicOpen (s i) ≤ ω.nz a s := le_iSup (fun j => Z.basicOpen (s j)) i
theorem rat_of {k : ℕ} {s t : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) {e : ℕ} {r : Γ(Z, ω.nz a s)}
    (H : ∀ i, restrictSection₂ (Z.basicOpen_le (s i)) (t i) =
      restrictSection₂ (le_nz s i) r * restrictSection₂ (Z.basicOpen_le (s i)) (s i) ^ e) :
    IsRat ω a s t e r := by
  intro i
  have h : a ⁻¹ᵁ ω.U i ⊓ ω.nz a s ≤ Z.basicOpen (s i) := (inf_nz hs i).le
  have e1 := congrArg (restrictSection₂ h) (H i)
  simp only [res_mul, res_pow, res_res] at e1
  exact e1
theorem exists_inv (i : ω.I) (s : LocalSectionFamily₂ ω a) : ∃ v : Γ(Z, Z.basicOpen (s i)), restrictSection₂ (Z.basicOpen_le (s i)) (s i) * v = 1 := by
  obtain ⟨v, hv⟩ := (RingedSpace.isUnit_res_basicOpen Z.toRingedSpace (s i)).exists_right_inv
  exact ⟨v, hv⟩
theorem exists_rat {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) (e : ℕ) (t : LocalSectionFamily₂ ω a) (ht : ω.Sec a (k * e) t) :
    ∃ r, IsRat ω a s t e r := by
  choose v hv using fun i => exists_inv (a := a) (ω := ω) i s
  obtain ⟨r, hr⟩ := (Z.sheaf.existsUnique_gluing (fun i => Z.basicOpen (s i))
    (fun i => restrictSection₂ (Z.basicOpen_le (s i)) (t i) * v i ^ e) (by
      intro i j
      have hT : Z.basicOpen (s i) ⊓ Z.basicOpen (s j) ≤ a ⁻¹ᵁ (ω.U i ⊓ ω.U j) :=
        le_inf (inf_le_left.trans (Z.basicOpen_le _)) (inf_le_right.trans (Z.basicOpen_le _))
      have li : Z.basicOpen (s i) ⊓ Z.basicOpen (s j) ≤ a ⁻¹ᵁ ω.U i := inf_le_left.trans (Z.basicOpen_le _)
      have lj : Z.basicOpen (s i) ⊓ Z.basicOpen (s j) ≤ a ⁻¹ᵁ ω.U j := inf_le_right.trans (Z.basicOpen_le _)
      have hvi := congrArg (restrictSection₂ (inf_le_left : Z.basicOpen (s i) ⊓ Z.basicOpen (s j) ≤ _)) (hv i)
      have hvj := congrArg (restrictSection₂ (inf_le_right : Z.basicOpen (s i) ⊓ Z.basicOpen (s j) ≤ _)) (hv j)
      simp only [res_mul, res_one, res_res] at hvi hvj
      have := ring_one _ _ _ _ _ _ _ k e (sec_res ht i j hT li lj) (sec_res hs i j hT li lj) hvi hvj
      change restrictSection₂ inf_le_left (restrictSection₂ (Z.basicOpen_le (s i)) (t i) * v i ^ e) =
        restrictSection₂ inf_le_right (restrictSection₂ (Z.basicOpen_le (s j)) (t j) * v j ^ e)
      simp only [res_mul, res_pow, res_res]
      exact this)).exists
  refine ⟨r, rat_of hs fun i => ?_⟩
  have e1 : restrictSection₂ (le_nz s i) r = restrictSection₂ (Z.basicOpen_le (s i)) (t i) * v i ^ e := hr i
  rw [e1, mul_assoc, ← mul_pow, mul_comm (v i), hv i, one_pow, mul_one]
theorem compact_chart [IsAffineHom a] (i : ω.I) : IsCompact (a ⁻¹ᵁ ω.U i : Z.Opens).1 :=
  ((ω.aff i).preimage a).isCompact
theorem compact_inf [IsQuasiCompactSeparated Z] [IsAffineHom a] (i j : ω.I) : IsCompact (a ⁻¹ᵁ (ω.U i ⊓ ω.U j) : Z.Opens).1 :=
  QuasiSeparatedSpace.inter_isCompact _ _ (a ⁻¹ᵁ ω.U i).2 (compact_chart i) (a ⁻¹ᵁ ω.U j).2 (compact_chart j)
theorem exists_num [IsAffineHom a] (s : LocalSectionFamily₂ ω a) (r : Γ(Z, ω.nz a s)) : ∃ (N : ℕ) (x : LocalSectionFamily₂ ω a), ∀ i,
    restrictSection₂ (Z.basicOpen_le (s i)) (x i) =
      restrictSection₂ (Z.basicOpen_le (s i)) (s i) ^ N * restrictSection₂ (le_nz s i) r := by
  have h1 : ∀ i, ∃ (n : ℕ) (y : Γ(Z, a ⁻¹ᵁ ω.U i)), restrictSection₂ (Z.basicOpen_le (s i)) y =
      restrictSection₂ (Z.basicOpen_le (s i)) (s i) ^ n * restrictSection₂ (le_nz s i) r := fun i =>
    exists_eq_pow_mul_of_isAffineOpen Z _ ((ω.aff i).preimage a) (s i) _
  choose n y hy using h1
  refine ⟨∑ i, n i, fun i => y i * s i ^ (∑ i, n i - n i), fun i => ?_⟩
  have hle : n i ≤ ∑ i, n i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [res_mul, res_pow]
  rw [hy i, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hle]
theorem vanish {k N : ℕ} {s x : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) {r : Γ(Z, ω.nz a s)} (hx : ∀ i,
    restrictSection₂ (Z.basicOpen_le (s i)) (x i) =
      restrictSection₂ (Z.basicOpen_le (s i)) (s i) ^ N * restrictSection₂ (le_nz s i) r) (i j : ω.I) {T : Z.Opens}
    (hTW : T ≤ a ⁻¹ᵁ (ω.U i ⊓ ω.U j)) (hTi : T ≤ Z.basicOpen (s i)) :
    restrictSection₂ hTW (restrictSection₂ (a.preimage_mono (inf_le_left : ω.U i ⊓ ω.U j ≤ _)) (x i) -
        a.app _ (ω.c i j : Γ(X, ω.U i ⊓ ω.U j)) ^ (k * N) *
          restrictSection₂ (a.preimage_mono (inf_le_right : ω.U i ⊓ ω.U j ≤ _)) (x j)) = 0 := by
  have hTj : T ≤ Z.basicOpen (s j) :=
    (le_inf (hTW.trans (a.preimage_mono inf_le_right)) hTi).trans (inf_basicOpen_section_le hs j i)
  have li : T ≤ a ⁻¹ᵁ ω.U i := hTW.trans (a.preimage_mono inf_le_left)
  have lj : T ≤ a ⁻¹ᵁ ω.U j := hTW.trans (a.preimage_mono inf_le_right)
  have ei := congrArg (restrictSection₂ hTi) (hx i)
  have ej := congrArg (restrictSection₂ hTj) (hx j)
  simp only [res_mul, res_pow, res_res] at ei ej
  have es := sec_res hs i j hTW li lj
  simp only [res_sub, res_mul, res_pow, res_res, app_eq_appLE_apply, restrictSection_appLE]
  rw [ei, ej, es, mul_pow, ← pow_mul]
  ring
theorem exists_sec [IsQuasiCompactSeparated Z] [IsAffineHom a] {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) (r : Γ(Z, ω.nz a s)) :
    ∃ e₀, ∀ e, e₀ ≤ e → ∃ t, ω.Sec a (k * e) t ∧ IsRat ω a s t e r := by
  obtain ⟨N, x, hx⟩ := exists_num s r
  have h2 : ∀ i j, ∃ n : ℕ, (restrictSection₂ (a.preimage_mono (inf_le_left : ω.U i ⊓ ω.U j ≤ _)) (s i)) ^ n *
      (restrictSection₂ (a.preimage_mono (inf_le_left : ω.U i ⊓ ω.U j ≤ _)) (x i) -
        a.app _ (ω.c i j : Γ(X, ω.U i ⊓ ω.U j)) ^ (k * N) *
          restrictSection₂ (a.preimage_mono (inf_le_right : ω.U i ⊓ ω.U j ≤ _)) (x j)) = 0 := by
    intro i j
    refine exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Z (compact_inf i j) _ _ ?_
    exact vanish hs hx i j _ ((basicOpen_restrictSection _ _).le.trans inf_le_right)
  choose n hn using h2
  refine ⟨N + ∑ i, ∑ j, n i j, fun e he => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [add_assoc N]
  refine ⟨fun i => x i * s i ^ (∑ i, ∑ j, n i j + d), fun i j => ?_, rat_of hs fun i => ?_⟩
  · have hle : n i j ≤ ∑ i, ∑ j, n i j + d := le_trans
      ((Finset.single_le_sum (f := fun j => n i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, n i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
      (Nat.le_add_right _ _)
    have := ring_two _ _ _ _ _ k N _ _ (hn i j) (hs i j) hle
    change restrictSection₂ _ (x i * s i ^ _) = _ * restrictSection₂ _ (x j * s j ^ _)
    simp only [res_mul, res_pow]
    exact this
  · simp only [res_mul, res_pow]
    rw [hx i, pow_add]
    ring
end UniformisedCompactification.SectionRestrictionPullback
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.SectionRestrictionPullback
variable {X Y Z : SmallScheme₂} {ω : Coc X} {a : Z ⟶ X}
theorem top_le_iff_mem (y : Sp ℂ ⟶ Z) (U : Z.Opens) : ⊤ ≤ y ⁻¹ᵁ U ↔ y (IsLocalRing.closedPoint ℂ) ∈ U := by
  constructor
  · intro h
    exact h (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  · intro h x _
    have : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    rw [this]
    exact h
theorem top_le_preimage_basicOpen_iff₂ {U : Z.Opens} (φ : Γ(Z, U)) (y : Sp ℂ ⟶ Z) (h : ⊤ ≤ y ⁻¹ᵁ U) :
    ⊤ ≤ y ⁻¹ᵁ Z.basicOpen φ ↔ evalAt y U h φ ≠ 0 := by
  have e1 := Scheme.basicOpen_appLE y ⊤ U h φ
  rw [top_inf_eq] at e1
  rw [← e1]
  have hs : evalAt y U h φ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (y.appLE U ⊤ h φ) := rfl
  rw [hs]
  generalize y.appLE U ⊤ h φ = s
  constructor
  · intro h1 h0
    have : s = 0 := by
      have h2 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) s
      rw [h0, map_zero] at h2
      exact h2.symm
    rw [this, Scheme.basicOpen_zero] at h1
    exact h1 (Set.mem_univ (IsLocalRing.closedPoint ℂ))
  · intro h0
    have hu : IsUnit s := by
      have h2 := Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) s
      rw [← h2]
      exact (isUnit_iff_ne_zero.2 h0).map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
    rw [Scheme.basicOpen_of_isUnit _ hu]
theorem ev_res {T : Type} [CommRing T] (x : Sp T ⟶ Z) {U V : Z.Opens} (hV : V ≤ U) (h : ⊤ ≤ x ⁻¹ᵁ V) (h' : ⊤ ≤ x ⁻¹ᵁ U)
    (s : Γ(Z, U)) : evalAt x V h (restrictSection₂ hV s) = evalAt x U h' s := UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_res x hV h h' s
theorem val_clause {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) (y : Sp ℂ ⟶ Z) :
    (∃ i, ⊤ ≤ y ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) ∧ ∀ i (h : ⊤ ≤ y ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)),
    (⊤ ≤ y ⁻¹ᵁ ω.nz a s ↔ evalAt y _ h (s i) ≠ 0) ∧ ∀ t e r (h' : ⊤ ≤ y ⁻¹ᵁ ω.nz a s), IsRat ω a s t e r →
      evalAt y _ h (t i) = evalAt y _ h' r * evalAt y _ h (s i) ^ e := by
  refine ⟨?_, fun i h => ⟨?_, fun t e r h' hr => ?_⟩⟩
  · obtain ⟨i, hi⟩ := exists_chart ω a (y (IsLocalRing.closedPoint ℂ))
    exact ⟨i, (top_le_iff_mem y _).2 hi⟩
  · rw [← top_le_preimage_basicOpen_iff₂ (s i) y h]
    constructor
    · intro h'
      have hm : y (IsLocalRing.closedPoint ℂ) ∈ a ⁻¹ᵁ ω.U i ⊓ ω.nz a s :=
        ⟨(top_le_iff_mem y _).1 h, (top_le_iff_mem y _).1 h'⟩
      rw [inf_nz hs i] at hm
      exact (top_le_iff_mem y _).2 hm
    · intro h'
      exact h'.trans (y.preimage_mono (le_nz s i))
  · have hh : ⊤ ≤ y ⁻¹ᵁ (a ⁻¹ᵁ ω.U i ⊓ ω.nz a s) := le_inf h h'
    have e := congrArg (evalAt y _ hh) (hr i)
    rw [UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_pow, ev_res y _ hh h, ev_res y _ hh h, ev_res y _ hh h'] at e
    exact e
theorem mem_nz {s : LocalSectionFamily₂ ω a} {x : Z} : x ∈ ω.nz a s ↔ ∃ i, x ∈ Z.basicOpen (s i) := by
  simp [Coc.nz]
theorem pull_clause {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) (q : Y ⟶ Z) (a' : Y ⟶ X) (e : q ≫ a = a') :
    ∃ s' : LocalSectionFamily₂ ω a', ω.Sec a' k s' ∧ ω.nz a' s' = q ⁻¹ᵁ ω.nz a s ∧
    ∀ (y : Sp ℂ ⟶ Y) i (h : ⊤ ≤ y ⁻¹ᵁ (a' ⁻¹ᵁ ω.U i)) (h' : ⊤ ≤ (y ≫ q) ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)),
      evalAt y _ h (s' i) = evalAt (y ≫ q) _ h' (s i) := by
  subst e
  have hp : ∀ U : X.Opens, (q ≫ a) ⁻¹ᵁ U ≤ q ⁻¹ᵁ (a ⁻¹ᵁ U) := fun U => le_refl _
  refine ⟨fun i => q.appLE _ _ (hp _) (s i), fun i j => ?_, ?_, fun y i h h' => ?_⟩
  · change restrictSection₂ _ (q.appLE _ _ (hp _) (s i)) = _ * restrictSection₂ _ (q.appLE _ _ (hp _) (s j))
    rw [restrictSection_appLE, restrictSection_appLE, app_eq_appLE_apply]
    exact appLE_section_eq_cocycle_pow_mul hs q i j le_rfl _ _
  · have hb : ∀ i, Y.basicOpen (q.appLE _ _ (hp (ω.U i)) (s i)) = (q ≫ a) ⁻¹ᵁ ω.U i ⊓ q ⁻¹ᵁ Z.basicOpen (s i) :=
      fun i => Scheme.basicOpen_appLE _ _ _ _ _
    ext x
    simp only [SetLike.mem_coe]
    rw [mem_nz]
    change _ ↔ q x ∈ ω.nz a s
    rw [mem_nz]
    refine exists_congr fun i => ?_
    rw [hb]
    exact ⟨fun h => h.2, fun h => ⟨Z.basicOpen_le _ h, h⟩⟩
  · exact (UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp y q (hp _) h h' (s i)).symm
end UniformisedCompactification.SectionRestrictionPullback
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.SectionRestrictionPullback
variable {l : ℕ} {R : Type} [CommRing R] {X Z : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} {c : Cor l f ω} {ρ : R →+* ℂ}
  {h : Z ⟶ Sp ℂ} {a : Z ⟶ X} (y : CorrespondenceBaseChange₃ c ρ h a)
def WW (i i' : ω.I) : y.Y.Opens := y.b ⁻¹ᵁ (c.p₁ ⁻¹ᵁ ω.U i ⊓ c.p₂ ⁻¹ᵁ ω.U i')
theorem le_one (i i' : ω.I) : WW y i i' ≤ (y.b ≫ c.p₁) ⁻¹ᵁ ω.U i := fun _ hx => hx.1
theorem le_sec (i i' : ω.I) : WW y i i' ≤ (y.b ≫ c.p₂) ⁻¹ᵁ ω.U i' := fun _ hx => hx.2
theorem le_two (i i' : ω.I) : WW y i i' ≤ y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i') := by
  have e : y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i') = (y.b ≫ c.p₂) ⁻¹ᵁ ω.U i' := by rw [← y.q₂a]; rfl
  rw [e]; exact le_sec y i i'
def th (i i' : ω.I) {T : y.Y.Opens} (e : T ≤ WW y i i') : Γ(y.Y, T) :=
  y.b.appLE _ T e (c.θ i i' : Γ(c.Y, _))
theorem th_unit (i i' : ω.I) {T : y.Y.Opens} (e : T ≤ WW y i i') : IsUnit (th y i i' e) :=
  isUnit_appLE y.b e (c.θ i i').isUnit
theorem th_res (i i' : ω.I) {T T' : y.Y.Opens} (e : T ≤ WW y i i') (e' : T' ≤ T) :
    restrictSection₂ e' (th y i i' e) = th y i i' (e'.trans e) := restrictSection_appLE _ _ _ _
theorem th_one (i i₁ i' : ω.I) {T : y.Y.Opens} (e : T ≤ WW y i i') (e₁ : T ≤ WW y i₁ i')
    (hc : T ≤ (y.b ≫ c.p₁) ⁻¹ᵁ (ω.U i ⊓ ω.U i₁)) :
    th y i i' e = (y.b ≫ c.p₁).appLE _ T hc (ω.c i i₁ : Γ(X, ω.U i ⊓ ω.U i₁)) * th y i₁ i' e₁ := by
  have hle : T ≤ y.b ⁻¹ᵁ (c.p₁ ⁻¹ᵁ (ω.U i ⊓ ω.U i₁) ⊓ c.p₂ ⁻¹ᵁ ω.U i') := fun x hx => ⟨hc hx, (e hx).2⟩
  have e0 := congrArg (y.b.appLE _ T hle) (c.θ₁ i i₁ i')
  rw [appLE_apply_mul, appLE_restrictSection, appLE_restrictSection, appLE_restrictSection, app_eq_appLE_apply, appLE_appLE_apply₂ _ _ _ _ hc] at e0
  exact e0
theorem th_two (i i' i₂ : ω.I) {T : y.Y.Opens} (e : T ≤ WW y i i') (e₂ : T ≤ WW y i i₂)
    (hc : T ≤ (y.b ≫ c.p₂) ⁻¹ᵁ (ω.U i' ⊓ ω.U i₂)) :
    th y i i₂ e₂ = th y i i' e * (y.b ≫ c.p₂).appLE _ T hc (ω.c i' i₂ : Γ(X, ω.U i' ⊓ ω.U i₂)) := by
  have hle : T ≤ y.b ⁻¹ᵁ (c.p₁ ⁻¹ᵁ ω.U i ⊓ c.p₂ ⁻¹ᵁ (ω.U i' ⊓ ω.U i₂)) := fun x hx => ⟨(e hx).1, hc hx⟩
  have e0 := congrArg (y.b.appLE _ T hle) (c.θ₂ i i' i₂)
  rw [appLE_apply_mul, appLE_restrictSection, appLE_restrictSection, appLE_restrictSection, app_eq_appLE_apply, appLE_appLE_apply₂ _ _ _ _ hc] at e0
  exact e0
theorem preimage_le_iSup_commonChartOpen (i : ω.I) : (y.b ≫ c.p₁) ⁻¹ᵁ ω.U i ≤ ⨆ i', WW y i i' := by
  intro x hx
  obtain ⟨i', hi⟩ := exists_chart ω (y.b ≫ c.p₂) x
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨i', ⟨hx, hi⟩⟩
theorem exists_t {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) : ∃ t : LocalSectionFamily₂ ω (y.b ≫ c.p₁), ∀ i i' {T : y.Y.Opens}
    (e : T ≤ WW y i i'), restrictSection₂ (e.trans (le_one y i i')) (t i) =
      th y i i' e ^ k * y.q₂.appLE _ T (e.trans (le_two y i i')) (s i') := by
  have key : ∀ i, ∃ t : Γ(y.Y, (y.b ≫ c.p₁) ⁻¹ᵁ ω.U i), ∀ i', restrictSection₂ (le_one y i i') t =
      th y i i' le_rfl ^ k * y.q₂.appLE _ _ (le_two y i i') (s i') := by
    intro i
    refine (y.Y.sheaf.existsUnique_gluing' (fun i' => WW y i i') ((y.b ≫ c.p₁) ⁻¹ᵁ ω.U i)
      (fun i' => homOfLE (le_one y i i')) (preimage_le_iSup_commonChartOpen y i) _ ?_).exists
    intro i₁ i₂
    change restrictSection₂ inf_le_left (_ * _) = restrictSection₂ inf_le_right (_ * _)
    have hc : WW y i i₁ ⊓ WW y i i₂ ≤ (y.b ≫ c.p₂) ⁻¹ᵁ (ω.U i₁ ⊓ ω.U i₂) := fun x hx => ⟨hx.1.2, hx.2.2⟩
    have hc' : WW y i i₁ ⊓ WW y i i₂ ≤ (y.q₂ ≫ a) ⁻¹ᵁ (ω.U i₁ ⊓ ω.U i₂) := by rw [y.q₂a]; exact hc
    simp only [res_mul, res_pow, th_res, restrictSection_appLE]
    rw [th_two y i i₁ i₂ (inf_le_left.trans le_rfl) (inf_le_right.trans le_rfl) hc,
      appLE_section_eq_cocycle_pow_mul hs y.q₂ i₁ i₂ hc' _ (inf_le_right.trans (le_two y i i₂)), appLE_apply_congr y.q₂a hc' hc, mul_pow]
    ring
  choose t ht using key
  refine ⟨t, fun i i' T e => ?_⟩
  have e1 := congrArg (restrictSection₂ e) (ht i i')
  simp only [res_mul, res_pow, res_res, th_res, restrictSection_appLE] at e1
  exact e1
end UniformisedCompactification.SectionRestrictionPullback
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification.SectionRestrictionPullback
variable {l : ℕ} {R : Type} [CommRing R] {X Z : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} {c : Cor l f ω} {ρ : R →+* ℂ}
  {h : Z ⟶ Sp ℂ} {a : Z ⟶ X} (y : CorrespondenceBaseChange₃ c ρ h a)
theorem pre_two (U : X.Opens) : y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ U) = (y.b ≫ c.p₂) ⁻¹ᵁ U := by rw [← y.q₂a]; rfl
theorem evalAt_eq_cocycle_pow_mul_evalAt {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) :
    ∃ t : LocalSectionFamily₂ ω (y.b ≫ c.p₁), ω.Sec _ k t ∧ ω.nz _ t = y.q₂ ⁻¹ᵁ ω.nz a s ∧
      ∀ (p : Sp ℂ ⟶ y.Y) i i' (h₁ : ⊤ ≤ p ⁻¹ᵁ ((y.b ≫ c.p₁) ⁻¹ᵁ ω.U i)) (h₂ : ⊤ ≤ (p ≫ y.q₂) ⁻¹ᵁ (a ⁻¹ᵁ ω.U i'))
        (h₃ : ⊤ ≤ (p ≫ y.b) ⁻¹ᵁ (c.p₁ ⁻¹ᵁ ω.U i ⊓ c.p₂ ⁻¹ᵁ ω.U i')),
        evalAt p _ h₁ (t i) = evalAt _ _ h₃ (c.θ i i' : Γ(c.Y, _)) ^ k * evalAt _ _ h₂ (s i') := by
  obtain ⟨t, ht⟩ := exists_t y hs
  refine ⟨t, fun i i₁ => ?_, ?_, fun p i i' h₁ h₂ h₃ => ?_⟩
  · refine y.Y.sheaf.eq_of_locally_eq' (fun i' => (y.b ≫ c.p₁) ⁻¹ᵁ (ω.U i ⊓ ω.U i₁) ⊓ (y.b ≫ c.p₂) ⁻¹ᵁ ω.U i') _
      (fun i' => homOfLE inf_le_left) (fun x hx => ?_) _ _ fun i' => ?_
    · obtain ⟨i', hi⟩ := exists_chart ω (y.b ≫ c.p₂) x
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i', ⟨hx, hi⟩⟩
    · change restrictSection₂ inf_le_left (restrictSection₂ _ (t i)) = restrictSection₂ inf_le_left (_ * restrictSection₂ _ (t i₁))
      have e : (y.b ≫ c.p₁) ⁻¹ᵁ (ω.U i ⊓ ω.U i₁) ⊓ (y.b ≫ c.p₂) ⁻¹ᵁ ω.U i' ≤ WW y i i' :=
        fun x hx => ⟨hx.1.1, hx.2⟩
      have e₁ : (y.b ≫ c.p₁) ⁻¹ᵁ (ω.U i ⊓ ω.U i₁) ⊓ (y.b ≫ c.p₂) ⁻¹ᵁ ω.U i' ≤ WW y i₁ i' :=
        fun x hx => ⟨hx.1.2, hx.2⟩
      simp only [res_mul, res_pow, res_res, app_eq_appLE_apply, restrictSection_appLE]
      rw [ht i i' e, ht i₁ i' e₁, th_one y i i₁ i' e e₁ inf_le_left, mul_pow]
      ring
  · have key : ∀ i i' x, x ∈ WW y i i' → (x ∈ y.Y.basicOpen (t i) ↔ y.q₂ x ∈ Z.basicOpen (s i')) := by
      intro i i' x hx
      have e0 := congrArg y.Y.basicOpen (ht i i' le_rfl)
      rw [basicOpen_unit_pow_mul (th_unit y i i' le_rfl), basicOpen_restrictSection, Scheme.basicOpen_appLE] at e0
      have e1 := SetLike.ext_iff.1 e0 x
      exact ⟨fun hh => (e1.1 ⟨hx, hh⟩).2, fun hh => (e1.2 ⟨hx, hh⟩).2⟩
    ext x
    simp only [SetLike.mem_coe]
    rw [mem_nz]
    change _ ↔ y.q₂ x ∈ ω.nz a s
    rw [mem_nz]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨i', hi'⟩ := exists_chart ω (y.b ≫ c.p₂) x
      exact ⟨i', (key i i' x ⟨y.Y.basicOpen_le _ hi, hi'⟩).1 hi⟩
    · rintro ⟨i', hi'⟩
      obtain ⟨i, hi⟩ := exists_chart ω (y.b ≫ c.p₁) x
      have hm : x ∈ y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i') := Z.basicOpen_le _ hi'
      rw [pre_two] at hm
      exact ⟨i, (key i i' x ⟨hi, hm⟩).2 hi'⟩
  · have hT : ⊤ ≤ p ⁻¹ᵁ WW y i i' := h₃
    have e0 := congrArg (evalAt p _ hT) (ht i i' le_rfl)
    rw [ev_res p _ hT h₁, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_mul, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_pow] at e0
    rw [e0, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp p y.b le_rfl hT h₃, UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp p y.q₂ (le_two y i i') hT h₂]
    rfl
end UniformisedCompactification.SectionRestrictionPullback
namespace UniformisedCompactification
theorem tSec : SectionsOfCocyclePowers := by
  intro X Z _ _ ω a _ k s hs
  exact ⟨fun e t ht => SectionRestrictionPullback.exists_rat hs e t ht, fun r => SectionRestrictionPullback.exists_sec hs r, fun y => SectionRestrictionPullback.val_clause hs y,
    fun Y q a' e => SectionRestrictionPullback.pull_clause hs q a' e, fun l R _ f c ρ h y => SectionRestrictionPullback.evalAt_eq_cocycle_pow_mul_evalAt y hs⟩
end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ GPt IsQuasiCompactSeparated)
noncomputable section
namespace UniformisedCompactification
namespace SeparabilityIdempotentGalois

theorem fin_ring {A E : Type} [CommRing A] [CommRing E] (f : A →+* E) (hinj : Function.Injective f)
    (hN : IsNoetherianRing A) {ι : Type} [Finite ι] (T : ι → E → E) (hadd : ∀ j x y, T j (x + y) = T j x + T j y)
    (hmul : ∀ j a x, T j (f a * x) = f a * T j x) (hT : ∀ j c, ∃ a, f a = T j c)
    (hsep : ∀ b, (∀ j, T j b = 0) → b = 0) : f.Finite := by
  algebraize [f]
  choose τ hτ using hT
  let ψ : ι → E →ₗ[A] A := fun j =>
    { toFun := τ j
      map_add' := fun x y => hinj (by simp only [map_add, hτ, hadd])
      map_smul' := fun a x => hinj (by
        simp only [RingHom.id_apply, smul_eq_mul, map_mul, hτ, Algebra.smul_def, hadd, hmul]
        exact hmul j a x) }
  have hΨ : Function.Injective (LinearMap.pi ψ) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    refine hsep b fun j => ?_
    rw [← hτ j b]
    have : τ j b = 0 := congrFun hb j
    rw [this, map_zero]
  exact Module.Finite.of_injective (LinearMap.pi ψ) hΨ

theorem key_loc {Y : SmallScheme₂} {W : Y.Opens} (hc : IsCompact W.1) (hq : IsQuasiSeparated W.1) (r : Γ(Y, W)) (D : Y.Opens)
    (hD : D = Y.basicOpen r) (hle : D ≤ W) :
    (∀ y : Γ(Y, D), ∃ (N : ℕ) (w : Γ(Y, W)), restrictSection₂ hle w = y * restrictSection₂ hle r ^ N) ∧ IsUnit (restrictSection₂ hle r) := by
  subst hD
  have := isLocalization_basicOpen_of_qcqs hc hq r
  refine ⟨fun y => ?_, IsLocalization.Away.algebraMap_isUnit r⟩
  obtain ⟨N, w, h⟩ := IsLocalization.Away.surj r y
  exact ⟨N, w, h.symm⟩

theorem res_zero {X : SmallScheme₂} {U V : X.Opens} (h : V ≤ U) : restrictSection₂ h (0 : Γ(X, U)) = 0 := by simp [restrictSection₂]

theorem res_mul {X : SmallScheme₂} {U V : X.Opens} (h : V ≤ U) (x y : Γ(X, U)) : restrictSection₂ h (x * y) = restrictSection₂ h x * restrictSection₂ h y := by
  simp [restrictSection₂]

variable {Z Y : SmallScheme₂} {p : Y ⟶ Z} {Δ : Type} [Group Δ] {σ : Δ → (Y ⟶ Y)}

abbrev AffIn (U : Z.Opens) := {W : Z.Opens // IsAffineOpen W ∧ W ≤ U}

theorem cover (U : Z.Opens) : U ≤ ⨆ W : AffIn U, W.1 := fun x hx => by
  obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset hx
  exact Opens.mem_iSup.2 ⟨⟨W, hW, hWU⟩, hxW⟩

theorem cover' (U : Z.Opens) : p ⁻¹ᵁ U ≤ ⨆ W : AffIn U, p ⁻¹ᵁ W.1 := fun x hx => by
  obtain ⟨W, hW⟩ := Opens.mem_iSup.1 (cover U hx)
  exact Opens.mem_iSup.2 ⟨W, hW⟩

variable [IsFinite p] [Etale p] [Surjective p] [Finite Δ]

theorem inj_app (hσ : IsGal p σ) (U : Z.Opens) : Function.Injective (p.app U) := by
  classical
  intro x x' h
  refine Z.sheaf.eq_of_locally_eq' (fun W : AffIn U => W.1) U (fun W => homOfLE W.2.2) (cover U) x x' fun W => ?_
  apply (aff_dat hσ W.2.1).1
  have e1 := app_res (p := p) W.2.2 x
  have e2 := app_res (p := p) W.2.2 x'
  rw [h] at e1
  exact e1.trans e2.symm

theorem inv_app (hσ : IsGal p σ) (U : Z.Opens) (y : Γ(Y, p ⁻¹ᵁ U)) (hy : ∀ δ, galoisActionOnSections₂ hσ U δ y = y) :
    ∃ x, p.app U x = y := by
  classical
  have hl : ∀ W : AffIn U, ∃ x, p.app W.1 x = restrictSection₂ (p.preimage_mono W.2.2) y := fun W =>
    (aff_dat hσ W.2.1).2.1 _ fun δ => by rw [← act_res hσ W.2.2, hy]
  choose sf hsf using hl
  have hc : TopCat.Presheaf.IsCompatible Z.sheaf.1 (fun W : AffIn U => W.1) sf := fun W W' => by
    apply inj_app hσ
    have e1 := app_res (p := p) (inf_le_left : W.1 ⊓ W'.1 ≤ W.1) (sf W)
    have e2 := app_res (p := p) (inf_le_right : W.1 ⊓ W'.1 ≤ W'.1) (sf W')
    rw [hsf] at e1 e2
    refine e1.trans (Eq.trans ?_ e2.symm)
    simp only [restrictSection₂, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  obtain ⟨s, hs, -⟩ := Z.sheaf.existsUnique_gluing' (fun W : AffIn U => W.1) U (fun W => homOfLE W.2.2) (cover U) sf hc
  refine ⟨s, Y.sheaf.eq_of_locally_eq' (fun W : AffIn U => p ⁻¹ᵁ W.1) (p ⁻¹ᵁ U)
    (fun W => homOfLE (p.preimage_mono W.2.2)) (cover' U) _ _ fun W => ?_⟩
  have e1 := app_res (p := p) W.2.2 s
  have e2 : restrictSection₂ W.2.2 s = sf W := hs W
  rw [e2, hsf] at e1
  exact e1.symm

def trG [Fintype Δ] (hσ : IsGal p σ) (U : Z.Opens) (c : Γ(Y, p ⁻¹ᵁ U)) : Γ(Y, p ⁻¹ᵁ U) := ∑ δ, galoisActionOnSections₂ hσ U δ c

omit [IsFinite p] [Etale p] [Surjective p] [Finite Δ]
variable [Fintype Δ]

theorem tr_add (hσ : IsGal p σ) (U : Z.Opens) (x y : Γ(Y, p ⁻¹ᵁ U)) : trG hσ U (x + y) = trG hσ U x + trG hσ U y := by
  simp only [trG, map_add, Finset.sum_add_distrib]

theorem tr_inv_mul (hσ : IsGal p σ) (U : Z.Opens) {v : Γ(Y, p ⁻¹ᵁ U)} (hv : ∀ δ, galoisActionOnSections₂ hσ U δ v = v) (x : Γ(Y, p ⁻¹ᵁ U)) :
    trG hσ U (v * x) = v * trG hσ U x := by
  simp only [trG, map_mul, hv, Finset.mul_sum]

theorem tr_res (hσ : IsGal p σ) {U V : Z.Opens} (h : V ≤ U) (x : Γ(Y, p ⁻¹ᵁ U)) :
    restrictSection₂ (p.preimage_mono h) (trG hσ U x) = trG hσ V (restrictSection₂ (p.preimage_mono h) x) := by
  simp only [trG, map_sum, act_res hσ h]

theorem tr_inv (hσ : IsGal p σ) (U : Z.Opens) (c : Γ(Y, p ⁻¹ᵁ U)) (δ : Δ) : galoisActionOnSections₂ hσ U δ (trG hσ U c) = trG hσ U c := by
  simp only [trG, map_sum]
  refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun δ' => ?_
  rw [Equiv.coe_mulRight, act_mul]
  rfl

omit [Fintype Δ] in
theorem act_app (hσ : IsGal p σ) (U : Z.Opens) (δ : Δ) (x : Γ(Z, U)) : galoisActionOnSections₂ hσ U δ (p.app U x) = p.app U x :=
  DFunLike.congr_fun (act_fix hσ U δ) x

theorem tr_dual [DecidableEq Δ] (hσ : IsGal p σ) (U : Z.Opens) {S : Finset (Γ(Y, p ⁻¹ᵁ U) × Γ(Y, p ⁻¹ᵁ U))}
    (hS : ∀ δ, ∑ q ∈ S, q.1 * galoisActionOnSections₂ hσ U δ q.2 = if δ = 1 then 1 else 0) (c : Γ(Y, p ⁻¹ᵁ U)) :
    ∑ q ∈ S, q.1 * trG hσ U (q.2 * c) = c := by
  simp only [trG, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ δ, ∑ q ∈ S, q.1 * (galoisActionOnSections₂ hσ U δ q.2 * galoisActionOnSections₂ hσ U δ c) = (if δ = 1 then 1 else 0) * galoisActionOnSections₂ hσ U δ c := fun δ => by
    rw [← hS δ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
  simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, act_one, RingHom.id_apply]

variable [IsFinite p] [Etale p] [Surjective p]

theorem per_g [DecidableEq Δ] (hσ : IsGal p σ) {U : Z.Opens} (hc : IsCompact (p ⁻¹ᵁ U).1) (hq : IsQuasiSeparated (p ⁻¹ᵁ U).1)
    (g : Γ(Z, U)) (hg : IsAffineOpen (Z.basicOpen g)) :
    ∃ W : Finset Γ(Y, p ⁻¹ᵁ U), ∀ b, (∀ w ∈ W, trG hσ U (w * b) = 0) →
      restrictSection₂ (p.preimage_mono (Z.basicOpen_le g)) b = 0 := by
  classical
  obtain ⟨-, -, S, hS⟩ := aff_dat hσ hg
  have hle := Z.basicOpen_le g
  obtain ⟨key, hu⟩ := key_loc hc hq (p.app U g) _ (Scheme.preimage_basicOpen p g) (p.preimage_mono hle)
  have hinv : ∀ δ, galoisActionOnSections₂ hσ _ δ (restrictSection₂ (p.preimage_mono hle) (p.app U g)) = restrictSection₂ (p.preimage_mono hle) (p.app U g) := fun δ => by
    rw [← act_res hσ hle, act_app]
  choose N w hw using fun q : Γ(Y, p ⁻¹ᵁ Z.basicOpen g) × Γ(Y, p ⁻¹ᵁ Z.basicOpen g) => key q.2
  refine ⟨S.image w, fun b hb => ?_⟩
  have h2 : ∀ q ∈ S, trG hσ _ (q.2 * restrictSection₂ (p.preimage_mono hle) b) = 0 := fun q hqS => by
    have h3 := congrArg (restrictSection₂ (p.preimage_mono hle)) (hb (w q) (Finset.mem_image_of_mem w hqS))
    rw [tr_res hσ hle, res_zero, res_mul, hw, mul_comm q.2, mul_assoc, tr_inv_mul hσ _ (fun δ => by rw [map_pow, hinv])] at h3
    exact ((hu.pow (N q)).mul_right_eq_zero).1 h3
  rw [← tr_dual hσ _ hS (restrictSection₂ (p.preimage_mono hle) b)]
  exact Finset.sum_eq_zero fun q hqS => by rw [h2 q hqS, mul_zero]

omit [Fintype Δ]
variable [Finite Δ]

theorem fin_app [IsQuasiCompactSeparated Z] (hσ : IsGal p σ) (U : Z.Opens) (G : Finset Γ(Z, U)) (hG : IsAffineBasicOpenCover U G) (hN : IsNoetherianRing Γ(Z, U)) :
    (p.app U).hom.Finite := by
  classical
  have := Fintype.ofFinite Δ
  have hUc : IsCompact (U : Set Z) := by
    rw [← hG.2]
    simp only [Opens.coe_iSup]
    exact G.isCompact_biUnion fun g hg => (hG.1 g hg).isCompact
  have hc : IsCompact (p ⁻¹ᵁ U).1 := QuasiCompact.isCompact_preimage (f := p) _ U.isOpen hUc
  have : IsQuasiCompactSeparated Y := EtaleCohomologyTheory.isQuasiCompactSeparated_of_isAffineHom p
  have hq : IsQuasiSeparated (p ⁻¹ᵁ U).1 := IsQuasiSeparated.of_quasiSeparatedSpace _
  choose W hW using fun g : G => per_g hσ hc hq g.1 (hG.1 g.1 g.2)
  let all : Finset Γ(Y, p ⁻¹ᵁ U) := Finset.univ.biUnion W
  refine fin_ring (p.app U).hom (inj_app hσ U) hN (ι := all) (fun j c => trG hσ U (j.1 * c))
    (fun j x y => by rw [mul_add, tr_add]) (fun j a x => ?_) (fun j c => inv_app hσ U _ (tr_inv hσ U _)) fun b hb => ?_
  · rw [mul_left_comm]
    exact tr_inv_mul hσ U (act_app hσ U · a) _
  · have hcov : p ⁻¹ᵁ U ≤ ⨆ g : G, p ⁻¹ᵁ Z.basicOpen g.1 := fun x hx => by
      have : p x ∈ (⨆ g ∈ G, Z.basicOpen g : Z.Opens) := by rw [hG.2]; exact hx
      simp only [Opens.mem_iSup] at this
      obtain ⟨g, hg, h⟩ := this
      exact Opens.mem_iSup.2 ⟨⟨g, hg⟩, h⟩
    refine Y.sheaf.eq_of_locally_eq' (fun g : G => p ⁻¹ᵁ Z.basicOpen g.1) (p ⁻¹ᵁ U)
      (fun g => homOfLE (p.preimage_mono (Z.basicOpen_le g.1))) hcov _ _ fun g => ?_
    have h0 := hW g b fun w hw => hb ⟨w, Finset.mem_biUnion.2 ⟨g, Finset.mem_univ g, hw⟩⟩
    exact h0.trans (map_zero _).symm

end SeparabilityIdempotentGalois

theorem galois_cover_sections_invariants_finite : GaloisCoverSectionInvariants := by
  intro Z Y _ p _ _ _ Δ _ _ σ hσ U
  exact ⟨SeparabilityIdempotentGalois.inj_app hσ U, fun y hy => SeparabilityIdempotentGalois.inv_app hσ U y hy, fun G hG hN => SeparabilityIdempotentGalois.fin_app hσ U G hG hN⟩

end UniformisedCompactification
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace ModularityOverCMFields.GaloisOrbitInvariants
open UniformisedCompactification UniformisedCompactification.SectionRestrictionPullback
theorem mem_inv {Δ E : Type} [Group Δ] [CommRing E] {H : Subgroup Δ} {a : Δ → E →+* E} {c : E} :
    c ∈ invariantSubring₂ H a ↔ ∀ δ ∈ H, a δ c = c := by
  simp [invariantSubring₂, Subring.mem_iInf, RingHom.eqLocus]
theorem orbit_coeff {E κ Δ : Type} [CommRing E] [Field κ] [Group Δ] [Finite Δ] (H : Subgroup Δ)
    (a : Δ → E →+* E) (h1 : a 1 = RingHom.id E) (hm : ∀ δ ∈ H, ∀ δ' ∈ H, a (δ * δ') = (a δ').comp (a δ))
    (β : E) (χ : E →+* κ) (hχ : χ β ≠ 0) :
    ∃ c : E, c ∈ invariantSubring₂ H a ∧ c ∈ Ideal.span (Set.range fun δ : H => a δ β) ∧ χ c ≠ 0 := by
  classical
  have : Nontrivial E := χ.domain_nontrivial
  let _ : Fintype H := Fintype.ofFinite _
  set P : Polynomial E := ∏ δ : H, (Polynomial.X - Polynomial.C (a δ β)) with hP
  have hmon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun δ _ => Polynomial.monic_X_sub_C _
  have hdeg : P.natDegree = Fintype.card H := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun δ _ => Polynomial.monic_X_sub_C _]
    simp
  have hroot : P.eval β = 0 := by
    rw [hP, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : H)) (by simp [h1])
  have hinv : ∀ γ : H, P.map (a γ) = P := by
    intro γ
    simp only [hP, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Fintype.prod_equiv (Equiv.mulRight γ) _ _ fun δ => ?_
    have := hm δ δ.2 γ γ.2
    simp [this]
  set J := Ideal.span (Set.range fun δ : H => a δ β) with hJd
  have hJ : P.map (Ideal.Quotient.mk J) = Polynomial.X ^ Fintype.card H := by
    simp only [hP, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have : ∀ δ : H, Ideal.Quotient.mk J (a δ β) = 0 := fun δ =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨δ, rfl⟩)
    simp [this]
  have hex : ∃ j < Fintype.card H, χ (P.coeff j) ≠ 0 := by
    by_contra! hall
    have hX : P.map χ = Polynomial.X ^ Fintype.card H := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
      rcases lt_trichotomy j (Fintype.card H) with h | h | h
      · rw [hall j h, if_neg h.ne]
      · subst h
        rw [if_pos rfl, ← hdeg]
        have : P.coeff P.natDegree = 1 := hmon
        rw [hdeg] at this ⊢
        rw [this, map_one]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), if_neg h.ne', map_zero]
    have h0 : (P.map χ).eval (χ β) = 0 := by
      rw [Polynomial.eval_map, Polynomial.eval₂_hom, hroot, map_zero]
    rw [hX] at h0
    simp [hχ] at h0
  obtain ⟨j, hj, hc⟩ := hex
  refine ⟨P.coeff j, mem_inv.2 fun δ hδ => ?_, ?_, hc⟩
  · have := congrArg (fun Q => Polynomial.coeff Q j) (hinv ⟨δ, hδ⟩)
    simpa [Polynomial.coeff_map] using this
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := congrArg (fun Q => Polynomial.coeff Q j) hJ
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow, if_neg hj.ne] at this
    exact this
theorem basicOpen_le_iSup_of_mem_span {Y : SmallScheme₂} {W : Y.Opens} {ι : Type} (f : ι → Γ(Y, W)) (c : Γ(Y, W))
    (hc : c ∈ Ideal.span (Set.range f)) : Y.basicOpen c ≤ ⨆ i, Y.basicOpen (f i) := by
  intro x hx
  by_contra hn
  have hxW : x ∈ W := Y.basicOpen_le c hx
  let P : Ideal Γ(Y, W) := Ideal.comap (Y.presheaf.germ W x hxW).hom (IsLocalRing.maximalIdeal _)
  have hsub : Ideal.span (Set.range f) ≤ P := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    change _ ∈ IsLocalRing.maximalIdeal _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hn
    have : x ∈ Y.basicOpen (f i) := (Scheme.mem_basicOpen _ _ _ hxW).2 hu
    exact (le_iSup (fun i => Y.basicOpen (f i)) i) this
  have h1 : c ∈ P := hsub hc
  have h2 : IsUnit (Y.presheaf.germ W x hxW c) := (Scheme.mem_basicOpen _ _ _ hxW).1 hx
  exact (IsLocalRing.mem_maximalIdeal _).1 h1 h2
theorem basicOpen_appLE_eq_inf_preimage {A B : SmallScheme₂} (f : A ⟶ B) {U : B.Opens} {V : A.Opens} (e : V ≤ f ⁻¹ᵁ U) (s : Γ(B, U)) :
    A.basicOpen (f.appLE U V e s) = V ⊓ f ⁻¹ᵁ B.basicOpen s := by
  rw [← restrictSection_appLE f (le_refl _) e s, ← app_eq_appLE_apply, basicOpen_restrictSection, Scheme.preimage_basicOpen]
section act
variable {Y Z : SmallScheme₂} {q : Y ⟶ Z} {U : Z.Opens} {Δ : Type} {σ : Δ → (Y ⟶ Y)} {δ : Δ}
theorem le_act (h : σ δ ≫ q = q) : q ⁻¹ᵁ U ≤ σ δ ⁻¹ᵁ (q ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, h]
theorem actionOnPreimageSections_eq₂ (h : σ δ ≫ q = q) (x : Γ(Y, q ⁻¹ᵁ U)) :
    actionOnPreimageSections q U σ δ x = (σ δ).appLE _ _ (le_act h) x := by
  unfold actionOnPreimageSections
  rw [dif_pos (le_act h)]
theorem actionOnPreimageSections_one [Group Δ] (h1 : σ 1 = 𝟙 Y) : actionOnPreimageSections q U σ 1 = RingHom.id _ := by
  ext x
  have h : σ 1 ≫ q = q := by simp [h1]
  rw [actionOnPreimageSections_eq₂ h, appLE_apply_congr h1 (le_act h) (by simp)]
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
  exact res_self (le_refl _) x
theorem actionOnPreimageSections_mul [Group Δ] (hm : ∀ δ δ', σ (δ * δ') = σ δ' ≫ σ δ) {δ δ' : Δ} (h : σ δ ≫ q = q)
    (h' : σ δ' ≫ q = q) : actionOnPreimageSections q U σ (δ * δ') = (actionOnPreimageSections q U σ δ').comp (actionOnPreimageSections q U σ δ) := by
  ext x
  have h'' : σ (δ * δ') ≫ q = q := by rw [hm, Category.assoc, h, h']
  rw [RingHom.comp_apply, actionOnPreimageSections_eq₂ h'', actionOnPreimageSections_eq₂ h, actionOnPreimageSections_eq₂ h', appLE_appLE_apply₂ _ _ _ _ (by
    rw [← hm]; exact le_act h''), appLE_apply_congr (hm δ δ') (le_act h'') (by rw [← hm]; exact le_act h'')]
end act
section
variable {Y : SmallScheme₂} [IsQuasiCompactSeparated Y]
theorem isQuasiSeparated_opens (W : Y.Opens) : IsQuasiSeparated (W : Set Y) :=
  have : QuasiSeparatedSpace Y := (quasiSeparatedSpace_iff_quasiSeparated Y).2 inferInstance
  IsQuasiSeparated.of_quasiSeparatedSpace _
theorem ext_char {κ : Type} [Field κ] {V : Y.Opens} (hc : IsCompact (V : Set Y)) (χ : Γ(Y, V) →+* κ)
    (g : Γ(Y, V)) (hg : χ g ≠ 0) :
    ∃ χ' : Γ(Y, Y.basicOpen g) →+* κ, ∀ x, χ' (restrictSection₂ (Y.basicOpen_le g) x) = χ x := by
  have := isLocalization_basicOpen_of_qcqs hc (isQuasiSeparated_opens V) g
  exact ⟨IsLocalization.Away.lift g (isUnit_iff_ne_zero.2 hg), fun x => IsLocalization.Away.lift_eq g _ x⟩
theorem supp {κ : Type} [Field κ] {V : Y.Opens} (hc : IsCompact (V : Set Y)) (χ : Γ(Y, V) →+* κ)
    (g h : Γ(Y, V)) (le : Y.basicOpen g ≤ Y.basicOpen h) (hg : χ g ≠ 0) : χ h ≠ 0 := by
  obtain ⟨χ', e⟩ := ext_char hc χ g hg
  have hu : IsUnit (restrictSection₂ le (restrictSection₂ (Y.basicOpen_le h) h)) :=
    (RingedSpace.isUnit_res_basicOpen Y.toRingedSpace h).map (Y.presheaf.map (homOfLE le).op).hom
  rw [res_res] at hu
  have := hu.map χ'
  rw [e] at this
  exact this.ne_zero
end
section main
variable {Y Z : SmallScheme₂} {Δ : Type} [Group Δ] [Finite Δ]
theorem exists_b0 (q q' : Y ⟶ Z) (σ : Δ → (Y ⟶ Y)) (H : Subgroup Δ) (U : Z.Opens) {κ : Type} [Field κ]
    (V : Y.Opens) (β : Γ(Y, q ⁻¹ᵁ U)) (l : V ≤ q ⁻¹ᵁ U) (l' : V ≤ q' ⁻¹ᵁ U) (χ : Γ(Y, V) →+* κ)
    (h1 : σ 1 = 𝟙 Y) (hm : ∀ δ δ', σ (δ * δ') = σ δ' ≫ σ δ) (hq : ∀ δ ∈ H, σ δ ≫ q = q)
    (hq' : ∀ δ ∈ H, σ δ ≫ q' = q') (hV : Y.basicOpen β = V) :
    ∃ c : Γ(Y, q ⁻¹ᵁ U), c ∈ invariantSubring₂ H (actionOnPreimageSections q U σ) ∧ Y.basicOpen c ≤ q' ⁻¹ᵁ U ∧ χ (restrictSection₂ l c) ≠ 0 := by
  have hβ : (χ.comp (Y.presheaf.map (homOfLE l).op).hom) β ≠ 0 := by
    subst hV
    exact ((RingedSpace.isUnit_res_basicOpen Y.toRingedSpace β).map χ).ne_zero
  obtain ⟨c, hi, hJ, hc⟩ := orbit_coeff H (actionOnPreimageSections q U σ) (actionOnPreimageSections_one h1)
    (fun δ hδ δ' hδ' => actionOnPreimageSections_mul hm (hq δ hδ) (hq δ' hδ')) β _ hβ
  refine ⟨c, hi, (basicOpen_le_iSup_of_mem_span _ c hJ).trans (iSup_le fun δ => ?_), hc⟩
  have h' := hq' δ δ.2
  rw [actionOnPreimageSections_eq₂ (hq δ δ.2), basicOpen_appLE_eq_inf_preimage, hV]
  have h2 : σ δ.1 ⁻¹ᵁ V ≤ σ δ.1 ⁻¹ᵁ (q' ⁻¹ᵁ U) := (σ δ.1).preimage_mono l'
  rw [← Scheme.Hom.comp_preimage, h'] at h2
  exact le_trans inf_le_right h2
theorem exists_ext [IsQuasiCompactSeparated Y] (q q' : Y ⟶ Z) (σ : Δ → (Y ⟶ Y)) (H : Subgroup Δ) (U : Z.Opens)
    (hc : IsCompact (q ⁻¹ᵁ U : Set Y)) (b : Γ(Y, q ⁻¹ᵁ U)) (b' : Γ(Y, q' ⁻¹ᵁ U))
    (hb : b ∈ invariantSubring₂ H (actionOnPreimageSections q U σ)) (hb' : b' ∈ invariantSubring₂ H (actionOnPreimageSections q' U σ)) (le : Y.basicOpen b ≤ q' ⁻¹ᵁ U)
    (hq : ∀ δ ∈ H, σ δ ≫ q = q) (hq' : ∀ δ ∈ H, σ δ ≫ q' = q') :
    ∃ e : Γ(Y, q ⁻¹ᵁ U), e ∈ invariantSubring₂ H (actionOnPreimageSections q U σ) ∧ Y.basicOpen e = Y.basicOpen b ⊓ Y.basicOpen b' := by
  have bl := Y.basicOpen_le b
  obtain ⟨n, y, hy⟩ := exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated Y (q ⁻¹ᵁ U) hc (isQuasiSeparated_opens _) b (restrictSection₂ le b')
  replace hy : restrictSection₂ bl y = restrictSection₂ bl b ^ n * restrictSection₂ le b' := hy
  have hD : ∀ δ ∈ H, Y.basicOpen b ≤ σ δ ⁻¹ᵁ Y.basicOpen b := by
    intro δ hδ
    have := mem_inv.1 hb δ hδ
    rw [actionOnPreimageSections_eq₂ (hq δ hδ)] at this
    have e := basicOpen_appLE_eq_inf_preimage (σ δ) (le_act (hq δ hδ)) b
    rw [this] at e
    exact le_trans e.le inf_le_right
  have hZ : ∀ δ ∈ H, restrictSection₂ bl (actionOnPreimageSections q U σ δ y - y) = 0 := by
    intro δ hδ
    have e1 : ∀ t, restrictSection₂ bl (actionOnPreimageSections q U σ δ t) = (σ δ).appLE _ _ (hD δ hδ) (restrictSection₂ bl t) := fun t => by
      rw [actionOnPreimageSections_eq₂ (hq δ hδ), restrictSection_appLE, appLE_restrictSection]
    have e2 : ∀ t, restrictSection₂ le (actionOnPreimageSections q' U σ δ t) = (σ δ).appLE _ _ (hD δ hδ) (restrictSection₂ le t) := fun t => by
      rw [actionOnPreimageSections_eq₂ (hq' δ hδ), restrictSection_appLE, appLE_restrictSection]
    rw [res_sub, sub_eq_zero, e1, hy, map_mul, map_pow, ← e1, ← e2, mem_inv.1 hb δ hδ, mem_inv.1 hb' δ hδ]
  have hn : ∀ δ : Δ, ∃ n : ℕ, δ ∈ H → b ^ n * (actionOnPreimageSections q U σ δ y - y) = 0 := by
    intro δ
    by_cases hδ : δ ∈ H
    · obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact Y hc _ b (hZ δ hδ)
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => (hδ h).elim⟩
  choose f hf using hn
  obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
  have hN' : ∀ δ ∈ H, b ^ N * (actionOnPreimageSections q U σ δ y - y) = 0 := by
    intro δ hδ
    have hle : f δ ≤ N := hN ⟨δ, rfl⟩
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hf δ hδ, mul_zero]
  refine ⟨b ^ (N + 1) * y, mem_inv.2 fun δ hδ => ?_, ?_⟩
  · rw [map_mul, map_pow, mem_inv.1 hb δ hδ]
    have := hN' δ hδ
    rw [mul_sub, sub_eq_zero] at this
    rw [pow_succ', mul_assoc, mul_assoc, this]
  · rw [Scheme.basicOpen_mul, Scheme.basicOpen_pow _ _ (Nat.succ_pos N)]
    have e := congrArg Y.basicOpen hy
    have hu : IsUnit (restrictSection₂ bl b) := RingedSpace.isUnit_res_basicOpen Y.toRingedSpace b
    rw [basicOpen_unit_pow_mul hu n, basicOpen_restrictSection, basicOpen_restrictSection] at e
    exact e
end main
theorem sStab_holds : InvariantNeighbourhoodExists := by
  intro Z Y _ q₁ q₂ Δ _ _ σ H U κ _ V β₁ β₂ l₁ l₂ χ c₁ c₂ h1 hm hq₁ hq₂ hV₁ hV₂
  obtain ⟨b₁, i₁, L₁, n₁⟩ := exists_b0 q₁ q₂ σ H U V β₁ l₁ l₂ χ h1 hm (fun δ _ => hq₁ δ) hq₂ hV₁
  obtain ⟨b₂, i₂, L₂, n₂⟩ := exists_b0 q₂ q₁ σ H U V β₂ l₂ l₁ χ h1 hm hq₂ (fun δ _ => hq₁ δ) hV₂
  obtain ⟨e₁, j₁, E₁⟩ := exists_ext q₁ q₂ σ H U c₁ b₁ b₂ i₁ i₂ L₁ (fun δ _ => hq₁ δ) hq₂
  obtain ⟨e₂, j₂, E₂⟩ := exists_ext q₂ q₁ σ H U c₂ b₂ b₁ i₂ i₁ L₂ hq₂ (fun δ _ => hq₁ δ)
  have E₃ : Y.basicOpen e₂ = Y.basicOpen e₁ := by rw [E₁, E₂, inf_comm]
  have m₁ : Y.basicOpen e₁ ≤ q₁ ⁻¹ᵁ U := Y.basicOpen_le e₁
  have m₂ : Y.basicOpen e₁ ≤ q₂ ⁻¹ᵁ U := E₃ ▸ Y.basicOpen_le e₂
  have cV : IsCompact (V : Set Y) := hV₁ ▸ isCompact_basicOpen Y c₁ β₁
  have hne : χ (restrictSection₂ l₁ e₁) ≠ 0 := by
    refine supp cV χ (restrictSection₂ l₁ b₁ * restrictSection₂ l₂ b₂) _ ?_ (by rw [map_mul]; exact mul_ne_zero n₁ n₂)
    rw [Scheme.basicOpen_mul, basicOpen_restrictSection, basicOpen_restrictSection, basicOpen_restrictSection, E₁]
    exact le_inf (inf_le_left.trans inf_le_left) (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
  obtain ⟨χ', e⟩ := ext_char cV χ _ hne
  have hle : Y.basicOpen (restrictSection₂ l₁ e₁) ≤ Y.basicOpen e₁ := by rw [basicOpen_restrictSection]; exact inf_le_right
  have hV : Y.basicOpen (restrictSection₂ l₁ e₁) ≤ V := Y.basicOpen_le _
  have key : ∀ {W : Y.Opens} (m : Y.basicOpen e₁ ≤ W) (l : V ≤ W) (t : Γ(Y, W)),
      χ' (restrictSection₂ hle (restrictSection₂ m t)) = χ (restrictSection₂ l t) := fun m l t => by
    rw [← e, res_res, res_res]
  exact ⟨Y.basicOpen e₁, m₁, m₂, e₁, e₂, χ'.comp (Y.presheaf.map (homOfLE hle).op).hom, j₁, j₂, rfl, E₃,
    fun t => key m₁ l₁ t, fun t => key m₂ l₂ t⟩
end ModularityOverCMFields.GaloisOrbitInvariants
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace ModularityOverCMFields.GaloisOrbitInvariants
open UniformisedCompactification UniformisedCompactification.SectionRestrictionPullback
theorem isUnit_of_le_basicOpen₂ {Y : SmallScheme₂} {V : Y.Opens} (v : Γ(Y, V)) (h : V ≤ Y.basicOpen v) : IsUnit v := by
  obtain ⟨w, e⟩ : ∃ w : Γ(Y, Y.basicOpen v), restrictSection₂ (Y.basicOpen_le v) v * w = 1 :=
    (RingedSpace.isUnit_res_basicOpen Y.toRingedSpace v).exists_right_inv
  have e' := congrArg (restrictSection₂ h) e
  rw [res_mul, res_res, res_self, res_one] at e'
  exact IsUnit.of_mul_eq_one _ e'
theorem eq_aff {Y : SmallScheme₂} {T : Y.Opens} (x y : Γ(Y, T))
    (h : ∀ (T₀ : Y.Opens) (h₀ : T₀ ≤ T), IsAffineOpen T₀ → restrictSection₂ h₀ x = restrictSection₂ h₀ y) : x = y := by
  refine Y.sheaf.eq_of_locally_eq' (fun p : {T₀ : Y.Opens // T₀ ≤ T ∧ IsAffineOpen T₀} => p.1) T
    (fun p => homOfLE p.2.1) ?_ x y fun p => h p.1 p.2.1 p.2.2
  intro z hz
  obtain ⟨W, hW, hzW, hWT⟩ := exists_isAffineOpen_mem_and_subset hz
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨W, hWT, hW⟩, hzW⟩
theorem ring_glue {A : Type*} [CommRing A] (T1 T2 T3 C1 C2 Pi Pj Qi Qj wi wj : A) (k : ℕ) (h1 : T1 = C1 * T2)
    (h2 : T2 = T3 * C2) (h3 : Pi = C1 ^ k * Pj) (h4 : Qj = C2 ^ k * Qi) (h5 : Pi * wi = 1) (h6 : Pj * wj = 1) :
    T1 ^ k * Qi * wi = T3 ^ k * Qj * wj := by
  have e : wj = C1 ^ k * wi := by
    calc wj = wj * (Pi * wi) := by rw [h5, mul_one]
      _ = (Pj * wj) * (C1 ^ k * wi) := by rw [h3]; ring
      _ = _ := by rw [h6, one_mul]
  rw [h1, h2, h4, e, mul_pow, mul_pow]
  ring
theorem ring_fin {A : Type*} [CommRing A] (e₁ e₂ t₁ t₂ S₁ S₂ Θ w : A) (k m : ℕ) (h1 : t₁ = Θ ^ m * t₂)
    (h2 : t₁ ^ k = e₁ * S₁ ^ m) (h3 : t₂ ^ k = e₂ * S₂ ^ m) (h4 : S₁ * w = 1) :
    e₁ = (Θ ^ k * S₂ * w) ^ m * e₂ := by
  calc e₁ = e₁ * (S₁ * w) ^ m := by rw [h4]; simp
    _ = (e₁ * S₁ ^ m) * w ^ m := by rw [mul_pow]; ring
    _ = (Θ ^ m * t₂) ^ k * w ^ m := by rw [← h2, h1]
    _ = Θ ^ (m * k) * t₂ ^ k * w ^ m := by rw [mul_pow, pow_mul]
    _ = _ := by rw [h3, mul_pow, mul_pow, ← pow_mul, mul_comm k m]; ring
section
variable {X Y Z : SmallScheme₂} {ω : Coc X} {a : Z ⟶ X}
theorem appLE_eq_ratio_mul_pow {s t' : LocalSectionFamily₂ ω a} {e : ℕ} {η : Γ(Z, ω.nz a s)} (hr : IsRat ω a s t' e η) (q : Y ⟶ Z) (i : ω.I)
    {T : Y.Opens} (hi : T ≤ q ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (hn : T ≤ q ⁻¹ᵁ ω.nz a s) :
    q.appLE _ T hi (t' i) = q.appLE _ T hn η * q.appLE _ T hi (s i) ^ e := by
  have hE : T ≤ q ⁻¹ᵁ (a ⁻¹ᵁ ω.U i ⊓ ω.nz a s) := le_inf hi hn
  have := congrArg (q.appLE _ T hE) (hr i)
  rw [appLE_restrictSection, appLE_apply_mul, appLE_restrictSection, appLE_apply_pow, appLE_restrictSection] at this
  exact this
theorem unit_S {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) (q : Y ⟶ Z) (i : ω.I) {T : Y.Opens}
    (hi : T ≤ q ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (hn : T ≤ q ⁻¹ᵁ ω.nz a s) : IsUnit (q.appLE _ T hi (s i)) := by
  apply isUnit_of_le_basicOpen₂
  rw [basicOpen_appLE_eq_inf_preimage]
  refine le_inf le_rfl ?_
  rw [← inf_nz hs i]
  exact le_inf hi hn
end
section cor
variable {l : ℕ} {R κ : Type} [CommRing R] [Field κ] {X Z : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} {C : Cor l f ω}
  {ρ : R →+* κ} {h : Z ⟶ Sp κ} {a : Z ⟶ X}
theorem th1 {Y : SmallScheme₂} (b : Y ⟶ C.Y) (i i₁ i' : ω.I) {T : Y.Opens}
    (e₀ : T ≤ b ⁻¹ᵁ (C.p₁ ⁻¹ᵁ ω.U i ⊓ C.p₂ ⁻¹ᵁ ω.U i')) (e₁ : T ≤ b ⁻¹ᵁ (C.p₁ ⁻¹ᵁ ω.U i₁ ⊓ C.p₂ ⁻¹ᵁ ω.U i'))
    (e₂ : T ≤ (b ≫ C.p₁) ⁻¹ᵁ (ω.U i ⊓ ω.U i₁)) :
    b.appLE _ T e₀ (C.θ i i' : Γ(C.Y, _)) =
      (b ≫ C.p₁).appLE _ T e₂ (ω.c i i₁ : Γ(X, _)) * b.appLE _ T e₁ (C.θ i₁ i' : Γ(C.Y, _)) := by
  have hE : T ≤ b ⁻¹ᵁ (C.p₁ ⁻¹ᵁ (ω.U i ⊓ ω.U i₁) ⊓ C.p₂ ⁻¹ᵁ ω.U i') :=
    le_inf e₂ (le_trans e₀ (b.preimage_mono inf_le_right))
  have := congrArg (b.appLE _ T hE) (C.θ₁ i i₁ i')
  rw [appLE_restrictSection, appLE_apply_mul, appLE_restrictSection, appLE_restrictSection, app_eq_appLE_apply, appLE_appLE_apply₂ _ _ _ _ e₂] at this
  exact this
theorem th2 {Y : SmallScheme₂} (b : Y ⟶ C.Y) (i i' i₂ : ω.I) {T : Y.Opens}
    (e₀ : T ≤ b ⁻¹ᵁ (C.p₁ ⁻¹ᵁ ω.U i ⊓ C.p₂ ⁻¹ᵁ ω.U i₂)) (e₁ : T ≤ b ⁻¹ᵁ (C.p₁ ⁻¹ᵁ ω.U i ⊓ C.p₂ ⁻¹ᵁ ω.U i'))
    (e₂ : T ≤ (b ≫ C.p₂) ⁻¹ᵁ (ω.U i' ⊓ ω.U i₂)) :
    b.appLE _ T e₀ (C.θ i i₂ : Γ(C.Y, _)) =
      b.appLE _ T e₁ (C.θ i i' : Γ(C.Y, _)) * (b ≫ C.p₂).appLE _ T e₂ (ω.c i' i₂ : Γ(X, _)) := by
  have hE : T ≤ b ⁻¹ᵁ (C.p₁ ⁻¹ᵁ ω.U i ⊓ C.p₂ ⁻¹ᵁ (ω.U i' ⊓ ω.U i₂)) :=
    le_inf (le_trans e₀ (b.preimage_mono inf_le_left)) e₂
  have := congrArg (b.appLE _ T hE) (C.θ₂ i i' i₂)
  rw [appLE_restrictSection, appLE_apply_mul, appLE_restrictSection, appLE_restrictSection, app_eq_appLE_apply, appLE_appLE_apply₂ _ _ _ _ e₂] at this
  exact this
variable (y : CorrespondenceBaseChange₃ C ρ h a)
theorem eb {i i' : ω.I} {T : y.Y.Opens} (h₁ : T ≤ y.q₁ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (h₂ : T ≤ y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i')) :
    T ≤ y.b ⁻¹ᵁ (C.p₁ ⁻¹ᵁ ω.U i ⊓ C.p₂ ⁻¹ᵁ ω.U i') := by
  have e₁ : T ≤ (y.q₁ ≫ a) ⁻¹ᵁ ω.U i := h₁
  have e₂ : T ≤ (y.q₂ ≫ a) ⁻¹ᵁ ω.U i' := h₂
  rw [y.q₁a] at e₁
  rw [y.q₂a] at e₂
  exact le_inf e₁ e₂
def Th (i i' : ω.I) {T : y.Y.Opens} (h₁ : T ≤ y.q₁ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (h₂ : T ≤ y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i')) : Γ(y.Y, T) :=
  y.b.appLE _ T (eb y h₁ h₂) (C.θ i i' : Γ(C.Y, _))
theorem Th_res (i i' : ω.I) {T T' : y.Y.Opens} (h₁ : T ≤ y.q₁ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i))
    (h₂ : T ≤ y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i')) (e : T' ≤ T) :
    restrictSection₂ e (Th y i i' h₁ h₂) = Th y i i' (e.trans h₁) (e.trans h₂) := restrictSection_appLE _ _ _ _
theorem Th_unit (i i' : ω.I) {T : y.Y.Opens} (h₁ : T ≤ y.q₁ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i))
    (h₂ : T ≤ y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i')) : IsUnit (Th y i i' h₁ h₂) := isUnit_appLE _ _ (C.θ i i').isUnit
theorem appLE_eq_th_pow_mul_appLE {m : ℕ} {t : LocalSectionFamily₂ ω a} (hC : C.Compat h a m t) (i i' : ω.I) {T : y.Y.Opens}
    (h₁ : T ≤ y.q₁ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (h₂ : T ≤ y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i')) :
    y.q₁.appLE _ T h₁ (t i) = Th y i i' h₁ h₂ ^ m * y.q₂.appLE _ T h₂ (t i') := by
  refine eq_aff _ _ fun T₀ h₀ hA => ?_
  rw [res_mul, res_pow, restrictSection_appLE, restrictSection_appLE, Th_res]
  let ρ₀ : Γ(y.Y, T₀) →+* Γ(y.Y, T₀) := RingHom.id _
  let x := Spec.map (CommRingCat.ofHom ρ₀) ≫ hA.fromSpec
  have ht : ⊤ ≤ x ⁻¹ᵁ T₀ := UnitarySimilitudeShimura.RingValuedSectionValues.top_le_spec hA ρ₀
  have tl : ∀ {W : SmallScheme₂} (g : y.Y ⟶ W) {O : W.Opens}, T₀ ≤ g ⁻¹ᵁ O → ⊤ ≤ (x ≫ g) ⁻¹ᵁ O := fun g O e =>
    ht.trans (x.preimage_mono e)
  have ev : ∀ {W : SmallScheme₂} (g : y.Y ⟶ W) {O : W.Opens} (e : T₀ ≤ g ⁻¹ᵁ O) (u : Γ(W, O)),
      evalAt (x ≫ g) O (tl g e) u = g.appLE O T₀ e u := fun g O e u => by
    rw [UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_comp x g e ht]
    exact UnitarySimilitudeShimura.RingValuedSectionValues.evalAt_spec hA ρ₀ ht _
  have := hC Γ(y.Y, T₀) (x ≫ y.b) (x ≫ y.q₁) (x ≫ y.q₂) (by simp [y.q₁a]) (by simp [y.q₂a])
    (by simp [y.q₁h, y.q₂h]) i i' (tl _ (h₀.trans h₁)) (tl _ (h₀.trans h₂)) (tl _ (eb y (h₀.trans h₁) (h₀.trans h₂)))
  rw [ev, ev, ev] at this
  exact this
theorem loc_glue {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) (i i' j j' : ω.I) {T : y.Y.Opens}
    (h₁ : T ≤ y.q₁ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i)) (h₂ : T ≤ y.q₁ ⁻¹ᵁ (a ⁻¹ᵁ ω.U j)) (h₃ : T ≤ y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U i'))
    (h₄ : T ≤ y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U j')) (wi wj : Γ(y.Y, T)) (hi : y.q₁.appLE _ T h₁ (s i) * wi = 1)
    (hj : y.q₁.appLE _ T h₂ (s j) * wj = 1) :
    Th y i i' h₁ h₃ ^ k * y.q₂.appLE _ T h₃ (s i') * wi = Th y j j' h₂ h₄ ^ k * y.q₂.appLE _ T h₄ (s j') * wj := by
  have c₁ : T ≤ (y.q₁ ≫ a) ⁻¹ᵁ (ω.U i ⊓ ω.U j) := le_inf h₁ h₂
  have c₂ : T ≤ (y.q₂ ≫ a) ⁻¹ᵁ (ω.U j' ⊓ ω.U i') := le_inf h₄ h₃
  have d₁ : T ≤ (y.b ≫ C.p₁) ⁻¹ᵁ (ω.U i ⊓ ω.U j) := y.q₁a ▸ c₁
  have d₂ : T ≤ (y.b ≫ C.p₂) ⁻¹ᵁ (ω.U j' ⊓ ω.U i') := y.q₂a ▸ c₂
  have e₁ := th1 y.b i j i' (eb y h₁ h₃) (eb y h₂ h₃) d₁
  have e₂ := th2 y.b j j' i' (eb y h₂ h₃) (eb y h₂ h₄) d₂
  have e₃ := appLE_section_eq_cocycle_pow_mul hs y.q₁ i j c₁ h₁ h₂
  have e₄ := appLE_section_eq_cocycle_pow_mul hs y.q₂ j' i' c₂ h₄ h₃
  rw [appLE_apply_congr y.q₁a c₁ d₁] at e₃
  rw [appLE_apply_congr y.q₂a c₂ d₂] at e₄
  exact ring_glue _ _ _ _ _ _ _ _ _ _ _ k e₁ e₂ e₃ e₄ hi hj
end cor
end ModularityOverCMFields.GaloisOrbitInvariants
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace ModularityOverCMFields.GaloisOrbitInvariants
open UniformisedCompactification UniformisedCompactification.SectionRestrictionPullback
theorem glue {Y : SmallScheme₂} {ι : Type} (W : ι → Y.Opens) {V : Y.Opens} (w₀ : ∀ p, W p ≤ V) (hcov : V ≤ ⨆ p, W p)
    (v : ∀ p, Γ(Y, W p))
    (hc : ∀ p r, restrictSection₂ (inf_le_left : W p ⊓ W r ≤ W p) (v p) = restrictSection₂ (inf_le_right : W p ⊓ W r ≤ W r) (v r)) :
    ∃ g : Γ(Y, V), ∀ p, restrictSection₂ (w₀ p) g = v p :=
  (Y.sheaf.existsUnique_gluing' W V (fun p => homOfLE (w₀ p)) hcov v hc).exists
theorem eq_cover {Y : SmallScheme₂} {ι : Type} (W : ι → Y.Opens) {V : Y.Opens} (w₀ : ∀ p, W p ≤ V) (hcov : V ≤ ⨆ p, W p)
    (x x' : Γ(Y, V)) (h : ∀ p, restrictSection₂ (w₀ p) x = restrictSection₂ (w₀ p) x') : x = x' :=
  Y.sheaf.eq_of_locally_eq' W V (fun p => homOfLE (w₀ p)) hcov x x' h
theorem unit_cover {Y : SmallScheme₂} {ι : Type} (W : ι → Y.Opens) {V : Y.Opens} (w₀ : ∀ p, W p ≤ V) (hcov : V ≤ ⨆ p, W p)
    (g : Γ(Y, V)) (h : ∀ p, IsUnit (restrictSection₂ (w₀ p) g)) : IsUnit g := by
  refine isUnit_of_le_basicOpen₂ g fun z hz => ?_
  obtain ⟨p, hp⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcov hz)
  have e := Y.basicOpen_of_isUnit (h p)
  rw [basicOpen_restrictSection] at e
  have : z ∈ W p ⊓ Y.basicOpen g := by rw [e]; exact hp
  exact this.2
section cor
variable {l : ℕ} {R κ : Type} [CommRing R] [Field κ] {X Z : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} {C : Cor l f ω}
  {ρ : R →+* κ} {h : Z ⟶ Sp κ} {a : Z ⟶ X} (y : CorrespondenceBaseChange₃ C ρ h a)
def ChartPairPart (V : y.Y.Opens) (p : ω.I × ω.I) : y.Y.Opens :=
  V ⊓ (y.q₁ ⁻¹ᵁ (a ⁻¹ᵁ ω.U p.1) ⊓ y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U p.2))
theorem w₀ (V : y.Y.Opens) (p : ω.I × ω.I) : ChartPairPart y V p ≤ V := inf_le_left
theorem w₁ (V : y.Y.Opens) (p : ω.I × ω.I) : ChartPairPart y V p ≤ y.q₁ ⁻¹ᵁ (a ⁻¹ᵁ ω.U p.1) := inf_le_right.trans inf_le_left
theorem w₂ (V : y.Y.Opens) (p : ω.I × ω.I) : ChartPairPart y V p ≤ y.q₂ ⁻¹ᵁ (a ⁻¹ᵁ ω.U p.2) := inf_le_right.trans inf_le_right
theorem cov (V : y.Y.Opens) : V ≤ ⨆ p, ChartPairPart y V p := by
  intro z hz
  obtain ⟨i, hi⟩ := exists_chart ω (y.q₁ ≫ a) z
  obtain ⟨i', hi'⟩ := exists_chart ω (y.q₂ ≫ a) z
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨(i, i'), hz, hi, hi'⟩
def vv {V : y.Y.Opens} (k : ℕ) (s : LocalSectionFamily₂ ω a) (w : ∀ p, Γ(y.Y, ChartPairPart y V p)) (p : ω.I × ω.I) : Γ(y.Y, ChartPairPart y V p) :=
  Th y p.1 p.2 (w₁ y V p) (w₂ y V p) ^ k * y.q₂.appLE _ _ (w₂ y V p) (s p.2) * w p
theorem resS_vv_compatible {V : y.Y.Opens} {k : ℕ} {s : LocalSectionFamily₂ ω a} (hs : ω.Sec a k s) (w : ∀ p, Γ(y.Y, ChartPairPart y V p))
    (hw : ∀ p, y.q₁.appLE _ _ (w₁ y V p) (s p.1) * w p = 1) (p r : ω.I × ω.I) :
    restrictSection₂ (inf_le_left : ChartPairPart y V p ⊓ ChartPairPart y V r ≤ _) (vv y k s w p) =
      restrictSection₂ (inf_le_right : ChartPairPart y V p ⊓ ChartPairPart y V r ≤ _) (vv y k s w r) := by
  have a₁ : ChartPairPart y V p ⊓ ChartPairPart y V r ≤ ChartPairPart y V p := inf_le_left
  have a₂ : ChartPairPart y V p ⊓ ChartPairPart y V r ≤ ChartPairPart y V r := inf_le_right
  have hvi := congrArg (restrictSection₂ a₁) (hw p)
  have hvj := congrArg (restrictSection₂ a₂) (hw r)
  rw [res_mul, res_one, restrictSection_appLE] at hvi hvj
  rw [vv, vv, res_mul, res_mul, res_mul, res_mul, res_pow, res_pow, restrictSection_appLE, restrictSection_appLE, Th_res, Th_res]
  exact loc_glue y hs p.1 p.2 r.1 r.2 (a₁.trans (w₁ y V p)) (a₂.trans (w₁ y V r)) (a₁.trans (w₂ y V p))
    (a₂.trans (w₂ y V r)) _ _ hvi hvj
end cor
end ModularityOverCMFields.GaloisOrbitInvariants
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
open UnitaryShimuraModels (Coc evalAt)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
noncomputable section
namespace ModularityOverCMFields.GaloisOrbitInvariants
open UniformisedCompactification UniformisedCompactification.SectionRestrictionPullback
section cor
variable {l : ℕ} {R κ : Type} [CommRing R] [Field κ] {X Z : SmallScheme₂} {f : X ⟶ Sp R} {ω : Coc X} {C : Cor l f ω}
  {ρ : R →+* κ} {h : Z ⟶ Sp κ} {a : Z ⟶ X} (y : CorrespondenceBaseChange₃ C ρ h a)
theorem appLE_eq_vv_pow_mul_appLE {k m : ℕ} {s t : LocalSectionFamily₂ ω a} {η : Γ(Z, ω.nz a s)} {V : y.Y.Opens} (m₁ : V ≤ y.q₁ ⁻¹ᵁ ω.nz a s)
    (m₂ : V ≤ y.q₂ ⁻¹ᵁ ω.nz a s) (hC : C.Compat h a m t) (hr : IsRat ω a s (fun i => t i ^ k) m η)
    (w : ∀ p, Γ(y.Y, ChartPairPart y V p)) (hw : ∀ p, y.q₁.appLE _ _ (w₁ y V p) (s p.1) * w p = 1) (p : ω.I × ω.I) :
    y.q₁.appLE _ _ ((w₀ y V p).trans m₁) η = vv y k s w p ^ m * y.q₂.appLE _ _ ((w₀ y V p).trans m₂) η := by
  have r₁ := appLE_eq_ratio_mul_pow hr y.q₁ p.1 (w₁ y V p) ((w₀ y V p).trans m₁)
  have r₂ := appLE_eq_ratio_mul_pow hr y.q₂ p.2 (w₂ y V p) ((w₀ y V p).trans m₂)
  rw [appLE_apply_pow] at r₁ r₂
  exact ring_fin _ _ _ _ _ _ _ _ k m (appLE_eq_th_pow_mul_appLE y hC p.1 p.2 (w₁ y V p) (w₂ y V p)) r₁ r₂ (hw p)
theorem core {k m : ℕ} {s t : LocalSectionFamily₂ ω a} {η : Γ(Z, ω.nz a s)} {V : y.Y.Opens} (m₁ : V ≤ y.q₁ ⁻¹ᵁ ω.nz a s)
    (m₂ : V ≤ y.q₂ ⁻¹ᵁ ω.nz a s) (hs : ω.Sec a k s) (hC : C.Compat h a m t)
    (hr : IsRat ω a s (fun i => t i ^ k) m η) :
    ∃ u : Γ(y.Y, V), IsUnit u ∧ y.q₁.appLE _ V m₁ η = u * y.q₂.appLE _ V m₂ η := by
  have hu₁ : ∀ p, IsUnit (y.q₁.appLE _ _ (w₁ y V p) (s p.1)) := fun p =>
    unit_S hs y.q₁ p.1 (w₁ y V p) ((w₀ y V p).trans m₁)
  have hu₂ : ∀ p, IsUnit (y.q₂.appLE _ _ (w₂ y V p) (s p.2)) := fun p =>
    unit_S hs y.q₂ p.2 (w₂ y V p) ((w₀ y V p).trans m₂)
  choose w hw using fun p => (hu₁ p).exists_right_inv
  have hwu : ∀ p, IsUnit (w p) := fun p => IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hw p)
  obtain ⟨g, hg⟩ := glue (ChartPairPart y V) (w₀ y V) (cov y V) (vv y k s w) (resS_vv_compatible y hs w hw)
  have hgu : IsUnit g := unit_cover (ChartPairPart y V) (w₀ y V) (cov y V) g fun p => by
    rw [hg p]
    exact (((Th_unit y p.1 p.2 (w₁ y V p) (w₂ y V p)).pow k).mul (hu₂ p)).mul (hwu p)
  refine ⟨g ^ m, hgu.pow m, eq_cover (ChartPairPart y V) (w₀ y V) (cov y V) _ _ fun p => ?_⟩
  rw [res_mul, res_pow, hg p, restrictSection_appLE, restrictSection_appLE]
  exact appLE_eq_vv_pow_mul_appLE y m₁ m₂ hC hr w hw p
end cor
end ModularityOverCMFields.GaloisOrbitInvariants
namespace ModularityOverCMFields
theorem invariantNeighbourhoodExists_holds : UniformisedCompactification.InvariantNeighbourhoodExists := GaloisOrbitInvariants.sStab_holds
theorem galoisCover_auxStatement_holds : UniformisedCompactification.SAssoc := by
  intro l n R _ X _ f _ ω 𝒞 c x κ _ ρ Z h a y k m s t η V m₁ m₂ hP hs ht hC hr
  exact GaloisOrbitInvariants.core y m₁ m₂ hs hC hr
end ModularityOverCMFields
end
end
