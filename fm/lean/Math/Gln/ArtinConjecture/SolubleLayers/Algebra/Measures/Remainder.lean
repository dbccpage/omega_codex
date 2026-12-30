import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.Integral
import Gln.ArtinConjecture.SolubleLayers.Algebra.LinearAlgebra.RemainderComplexes
noncomputable section
namespace ArtinSoluble.Iwasawa.Remainder
open IsLocalRing TensorProduct Integral
variable {ι A B C G : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C] [CommGroup G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

scoped instance : Module.Free ℤ (LocallyConstant G ℤ) := LocallyConstant.freeOfProfinite (Profinite.of G)

variable (A) in
def form (x : Iwasawa B G) : A ⊗[ℤ] LocallyConstant G ℤ →ₗ[A] B := (integral x).toIntLinearMap.liftBaseChange A

@[simp] theorem form_tmul (x : Iwasawa B G) (a : A) (φ) : form A x (a ⊗ₜ φ) = a • integral x φ := rfl

variable (A) in
theorem form_bijective : Function.Bijective (form A : Iwasawa B G → _) :=
  ((LinearMap.liftBaseChangeEquiv A).bijective.comp (addMonoidHomLequivInt ℤ).bijective).comp integral_bijective

@[simp] theorem form_zero : form A (0 : Iwasawa B G) = 0 := by ext; simp

theorem form_eq_zero {x : Iwasawa B G} : form A x = 0 ↔ x = 0 := (form_bijective A).1.eq_iff' form_zero

theorem form_map (ℓ : B →ₗ[A] C) {x : Iwasawa B G} {y : Iwasawa C G}
    (h : ∀ U g, (proj U y).coeff g = ℓ ((proj U x).coeff g)) : form A y = ℓ ∘ₗ form A x := by
  ext φ; simpa using integral_map ℓ.toAddMonoidHom h φ

theorem exists_conv (θ : Iwasawa A G) : ∃ T : Module.End A (A ⊗[ℤ] LocallyConstant G ℤ),
    ∀ (B : Type) [CommRing B] [Algebra A B] (x : Iwasawa B G),
      form A x ∘ₗ T = form A (mapCoeff G (algebraMap A B) θ * x) := by
  let b := Module.Free.chooseBasis ℤ (LocallyConstant G ℤ)
  choose U hU using fun i => exists_inv (b i)
  refine ⟨(b.baseChange A).constr A fun i => ∑ g, (proj (U i) θ).coeff g ⊗ₜ shift (b i) g.out,
    fun B _ _ x => (b.baseChange A).ext fun i => ?_⟩
  rw [LinearMap.comp_apply, Module.Basis.constr_basis, Module.Basis.baseChange_apply, form_tmul, integral_mul (hU i)]
  simp [lev_apply, Algebra.smul_def, mul_comm]

def conv (θ : Iwasawa A G) : Module.End A (A ⊗[ℤ] LocallyConstant G ℤ) := (exists_conv θ).choose

theorem form_conv (θ : Iwasawa A G) (x : Iwasawa B G) :
    form A x ∘ₗ conv θ = form A (mapCoeff G (algebraMap A B) θ * x) := (exists_conv θ).choose_spec B x

theorem conv_comm (θ θ' : Iwasawa A G) (v) : conv θ (conv θ' v) = conv θ' (conv θ v) := by
  refine Module.eval_apply_injective A (LinearMap.ext fun f => ?_)
  obtain ⟨x, rfl⟩ := (form_bijective A).2 f
  change ((form A x ∘ₗ conv θ) ∘ₗ conv θ') v = ((form A x ∘ₗ conv θ') ∘ₗ conv θ) v
  simp only [form_conv, mul_left_comm]

theorem koszul_iff (θ θ' : Iwasawa A G) :
    (∀ f : _ →ₗ[A] B, f ∘ₗ (conv θ').prod (-conv θ) = 0 → ∃ g, f = g ∘ₗ (conv θ).coprod (conv θ')) ↔
    ∀ x y, mapCoeff G (algebraMap A B) θ' * x = mapCoeff G (algebraMap A B) θ * y →
      ∃ z, x = mapCoeff G (algebraMap A B) θ * z ∧ y = mapCoeff G (algebraMap A B) θ' * z := by
  rw [(LinearMap.coprodEquiv A).surjective.forall, Prod.forall]
  simp only [(form_bijective A).2.forall, (form_bijective A).2.exists, LinearMap.coprodEquiv_apply,
    LinearMap.coprod_comp_prod, LinearMap.comp_neg, add_neg_eq_zero, LinearMap.comp_coprod, form_conv,
    LinearMap.prod_ext_iff, LinearMap.coprod_inl, LinearMap.coprod_inr, (form_bijective A).1.eq_iff]

variable [IsLocalRing A] {θ : Iwasawa A G} (hθ : mapCoeff G (residue A) θ ∈ nonZeroDivisors _)
include hθ

theorem residual (f : _ →ₗ[A] A ⧸ maximalIdeal A) (h : f ∘ₗ conv θ = 0) : f = 0 := by
  obtain ⟨x, rfl⟩ := (form_bijective A).2 f
  rw [form_conv] at h
  exact form_eq_zero.2 (hθ.1 x (form_eq_zero.1 h))

variable (B) in
theorem mapCoeff_mem_nonZeroDivisors [IsHausdorff (maximalIdeal A) B] :
    mapCoeff G (algebraMap A B) θ ∈ nonZeroDivisors _ :=
  mem_nonZeroDivisors_iff_left.2 fun x h => (form_eq_zero (A := A)).1 <|
    RemainderLinear.injective (conv θ) (residual hθ) _ (by rw [form_conv, h, form_zero])

theorem mem_nonZeroDivisors [IsHausdorff (maximalIdeal A) A] : θ ∈ nonZeroDivisors _ := by
  simpa using mapCoeff_mem_nonZeroDivisors A hθ

theorem exists_quotient [IsAdicComplete (maximalIdeal A) B] (x : Iwasawa B G) :
    ∃ q, ∀ (C : Type) [CommRing C] [Algebra A C] [IsHausdorff (maximalIdeal A) C] (ℓ : B →ₗ[A] C) (y : Iwasawa C G),
      (∀ U g, (proj U y).coeff g = ℓ ((proj U x).coeff g)) → mapCoeff G (algebraMap A C) θ ∣ y →
      ∀ U g, ℓ ((proj U (x - mapCoeff G (algebraMap A B) θ * q)).coeff g) = 0 := by
  obtain ⟨q, hq⟩ := RemainderLinear.exists_quotient (conv θ) (residual hθ) (form A x)
  obtain ⟨q, rfl⟩ := (form_bijective A).2 q
  refine ⟨q, ?_⟩
  rintro C _ _ _ ℓ _ hy ⟨z, rfl⟩ U g
  have h1 : ℓ ∘ₗ form A x = form A z ∘ₗ conv θ := by rw [form_conv, form_map ℓ hy]
  rw [← hq C ℓ _ h1, LinearMap.comp_assoc, form_conv] at h1
  simpa [integral_ind, sub_eq_zero] using LinearMap.congr_fun h1 (1 ⊗ₜ ind U g)

theorem dvd_of_forall [IsAdicComplete (maximalIdeal A) B] {C : ι → Type} [∀ i, CommRing (C i)] [∀ i, Algebra A (C i)]
    [∀ i, IsHausdorff (maximalIdeal A) (C i)] (ℓ : ∀ i, B →ₗ[A] C i) (hℓ : ∀ b, (∀ i, ℓ i b = 0) → b = 0)
    {x : Iwasawa B G} (y : ∀ i, Iwasawa (C i) G) (hy : ∀ i U g, (proj U (y i)).coeff g = ℓ i ((proj U x).coeff g))
    (h : ∀ i, mapCoeff G (algebraMap A (C i)) θ ∣ y i) : mapCoeff G (algebraMap A B) θ ∣ x := by
  obtain ⟨q, hq⟩ := exists_quotient hθ x
  refine ⟨q, sub_eq_zero.1 (ext fun U => ?_)⟩
  ext g
  rw [hℓ _ fun i => hq (C i) (ℓ i) (y i) (hy i) (h i) U g]; simp

theorem dvd_of_dvd_mul [IsAdicComplete (maximalIdeal A) B] {θ' : Iwasawa A G}
    (h : ∀ x, mapCoeff G (residue A) θ ∣ mapCoeff G (residue A) θ' * x → mapCoeff G (residue A) θ ∣ x)
    {x : Iwasawa B G} (hx : mapCoeff G (algebraMap A B) θ ∣ mapCoeff G (algebraMap A B) θ' * x) :
    mapCoeff G (algebraMap A B) θ ∣ x := by
  obtain ⟨y, hy⟩ := hx
  have h' : ∀ x y, mapCoeff G (residue A) θ' * x = mapCoeff G (residue A) θ * y →
      ∃ z, x = mapCoeff G (residue A) θ * z ∧ y = mapCoeff G (residue A) θ' * z := by
    intro x y e
    obtain ⟨z, rfl⟩ := h x ⟨y, e⟩
    exact ⟨z, rfl, (mul_cancel_left_mem_nonZeroDivisors hθ).1 (by rw [← e]; ring)⟩
  obtain ⟨z, hz, -⟩ := (koszul_iff (B := B) θ θ').1 (RemainderLinear.exact (I := maximalIdeal A) _ _
    (fun v => by simp [conv_comm θ θ']) ((koszul_iff θ θ').2 h')) x y hy
  exact ⟨z, hz⟩

omit hθ in
theorem isHausdorff_of_radical [IsNoetherianRing A] (J : Ideal B) [IsHausdorff J B]
    (hf : ∀ a ∈ maximalIdeal A, algebraMap A B a ∈ J.radical) : IsHausdorff (maximalIdeal A) B := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (Ideal.map_le_iff_le_comap.2 hf)
    (Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal A)) (algebraMap A B))
  refine ⟨fun x hx => IsHausdorff.haus ‹IsHausdorff J B› x fun n => ?_⟩
  have := hx (k * n)
  rw [SModEq.zero, Ideal.smul_top_eq_map, Ideal.map_pow, pow_mul] at this
  simpa [SModEq.zero] using Ideal.pow_right_mono hk n this

theorem exists_remainder [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] (x : Iwasawa A G) :
    ∃ r, θ ∣ x - r ∧ ∀ (B : Type) [CommRing B] (f : A →+* B) (J : Ideal B) [IsHausdorff J B],
      (∀ a ∈ maximalIdeal A, f a ∈ J.radical) → mapCoeff G f θ ∣ mapCoeff G f x → mapCoeff G f r = 0 := by
  obtain ⟨q, hq⟩ := exists_quotient hθ x
  refine ⟨x - θ * q, by simp, fun B _ f J _ hf h => ext fun U => ?_⟩
  letI := f.toAlgebra
  have := isHausdorff_of_radical (A := A) J hf
  ext g
  simpa [RingHom.algebraMap_toAlgebra, -map_sub] using
    hq B (Algebra.linearMap A B) (mapCoeff G f x) (by simp [RingHom.algebraMap_toAlgebra]) h U g

end ArtinSoluble.Iwasawa.Remainder
