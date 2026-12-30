import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.AcyclicModules.LowDegreeChains

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.NakayamaRimLemma

open Finsupp
open scoped Classical

variable {F : Type} [Group F] [Fintype F] {A B : Type} [AddCommGroup A] [AddCommGroup B]

noncomputable def SubgroupNormMap (ρ : Representation ℤ F A) (H : Subgroup F) : A →ₗ[ℤ] A :=
  ∑ h : H, ρ (h : F)

def Aug (ρ : Representation ℤ F A) (H : Subgroup F) : Submodule ℤ A :=
  Submodule.span ℤ {y | ∃ g ∈ H, ∃ x, y = ρ g x - x}

theorem subgroupNorm_apply (ρ : Representation ℤ F A) (H : Subgroup F) (x : A) :
    SubgroupNormMap ρ H x = ∑ h : H, ρ (h : F) x := by
  simp [SubgroupNormMap]

theorem sub_mem_aug (ρ : Representation ℤ F A) {H : Subgroup F} {g : F} (hg : g ∈ H) (x : A) :
    ρ g x - x ∈ Aug ρ H :=
  Submodule.subset_span ⟨g, hg, x, rfl⟩

theorem aug_mono (ρ : Representation ℤ F A) {H H' : Subgroup F} (h : H ≤ H') :
    Aug ρ H ≤ Aug ρ H' :=
  Submodule.span_mono fun _ ⟨g, hg, x, hy⟩ => ⟨g, h hg, x, hy⟩

theorem nm_smul (ρ : Representation ℤ F A) {H : Subgroup F} {g : F} (hg : g ∈ H) (x : A) :
    SubgroupNormMap ρ H (ρ g x) = SubgroupNormMap ρ H x := by
  rw [subgroupNorm_apply, subgroupNorm_apply]
  refine Fintype.sum_equiv (Equiv.mulRight (⟨g, hg⟩ : H)) _ _ fun h => ?_
  simp [map_mul]

theorem rep_subgroupNorm_of_mem (ρ : Representation ℤ F A) {H : Subgroup F} {g : F} (hg : g ∈ H) (x : A) :
    ρ g (SubgroupNormMap ρ H x) = SubgroupNormMap ρ H x := by
  rw [subgroupNorm_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨g, hg⟩ : H)) _ _ fun h => ?_
  simp [map_mul]

theorem rep_subgroupNorm_of_normalises (ρ : Representation ℤ F A) {H : Subgroup F} {t : F}
    (ht : ∀ q, q ∈ H ↔ t * q * t⁻¹ ∈ H) (x : A) : ρ t (SubgroupNormMap ρ H x) = SubgroupNormMap ρ H (ρ t x) := by
  rw [subgroupNorm_apply, subgroupNorm_apply, map_sum]
  refine Fintype.sum_equiv ((MulAut.conj t).toEquiv.subtypeEquiv ht) _ _ fun h => ?_
  simp [map_mul]

theorem map_subgroupNorm {ρA : Representation ℤ F A} {ρB : Representation ℤ F B} (e : A →ₗ[ℤ] B)
    (he : ∀ g x, e (ρA g x) = ρB g (e x)) (H : Subgroup F) (x : A) :
    e (SubgroupNormMap ρA H x) = SubgroupNormMap ρB H (e x) := by
  simp [subgroupNorm_apply, he]

theorem augmentation_le_ker_subgroupNorm (ρ : Representation ℤ F A) (H : Subgroup F) :
    Aug ρ H ≤ LinearMap.ker (SubgroupNormMap ρ H) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, hg, x, rfl⟩
  simp [nm_smul ρ hg x]

theorem aug_le_range (ρ : Representation ℤ F A) (H : Subgroup F) :
    Aug ρ H ≤ LinearMap.range (D1 (ρ.comp H.subtype)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, hg, x, rfl⟩
  exact ⟨single (⟨g, hg⟩ : H)⁻¹ x, by simp [D1]⟩

def Tr (ρ : Representation ℤ F A) (H : Subgroup F) (σ : A →ₗ[ℤ] A) : Prop :=
  ∀ x, ∑ h : H, ρ (h : F) (σ (ρ (h : F)⁻¹ x)) = x

theorem mem_augmentation_of_subgroupNorm_eq_zero {ρ : Representation ℤ F A} {H : Subgroup F} {σ : A →ₗ[ℤ] A}
    (hσ : Tr ρ H σ) {x : A} (hx : SubgroupNormMap ρ H x = 0) : x ∈ Aug ρ H := by
  have h1 : ∑ h : H, σ (ρ (h : F)⁻¹ x) = 0 := by
    rw [← map_sum, ← map_zero σ, ← hx, subgroupNorm_apply]
    refine congrArg σ (Fintype.sum_equiv (Equiv.inv H) _ _ fun h => ?_)
    simp
  have h2 : x = ∑ h : H, (ρ (h : F) (σ (ρ (h : F)⁻¹ x)) - σ (ρ (h : F)⁻¹ x)) := by
    rw [Finset.sum_sub_distrib, h1, hσ x, sub_zero]
  rw [h2]
  exact Submodule.sum_mem _ fun h _ => sub_mem_aug ρ h.2 _

theorem subgroupNorm_eq_of_fixed {ρ : Representation ℤ F A} {H : Subgroup F} {σ : A →ₗ[ℤ] A}
    (hσ : Tr ρ H σ) {x : A} (hx : ∀ g ∈ H, ρ g x = x) : SubgroupNormMap ρ H (σ x) = x := by
  rw [subgroupNorm_apply]
  conv_rhs => rw [← hσ x]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hx _ (H.inv_mem h.2)]

theorem exactInDegreeOne_of_induced {ρ : Representation ℤ F A} {H : Subgroup F} {σ : A →ₗ[ℤ] A}
    (hσ : Tr ρ H σ) : ExactInDegreeOne (ρ.comp H.subtype) := by
  let h0 : A →ₗ[ℤ] (H →₀ A) := ∑ k : H, lsingle k⁻¹ ∘ₗ σ ∘ₗ ρ (k : F)⁻¹
  let h1 : (H →₀ A) →ₗ[ℤ] (H × H →₀ A) :=
    Finsupp.lsum ℕ fun g => ∑ k : H, lsingle (k⁻¹, g) ∘ₗ σ ∘ₗ ρ (k : F)⁻¹
  have key : D2 (ρ.comp H.subtype) ∘ₗ h1 + h0 ∘ₗ D1 (ρ.comp H.subtype) = LinearMap.id := by
    refine Finsupp.lhom_ext fun g a => ?_
    have hA : h0 (ρ (g : F)⁻¹ a) = ∑ k : H, single (k⁻¹ * g) (σ (ρ (k : F)⁻¹ a)) := by
      simp only [h0, LinearMap.sum_apply, LinearMap.comp_apply, lsingle_apply]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => ?_
      simp [map_mul, mul_assoc]
    have hB : D2 (ρ.comp H.subtype) (h1 (single g a)) = ∑ k : H,
        (single g (ρ (k : F) (σ (ρ (k : F)⁻¹ a))) - single (k⁻¹ * g) (σ (ρ (k : F)⁻¹ a))
          + single k⁻¹ (σ (ρ (k : F)⁻¹ a))) := by
      simp [h1, D2]
    have hC : D1 (ρ.comp H.subtype) (single g a) = ρ (g : F)⁻¹ a - a := by
      simp [D1]
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hB, hC, map_sub, hA,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finsupp.single_finsetSum, hσ a,
      LinearMap.id_apply]
    simp only [h0, LinearMap.sum_apply, LinearMap.comp_apply, lsingle_apply]
    abel
  intro c hc
  refine ⟨h1 c, ?_⟩
  simpa [hc] using LinearMap.congr_fun key c

noncomputable def cosetEquiv (H : Subgroup F) : (F ⧸ H) × H ≃ F :=
  Equiv.ofBijective (fun x => (x.2 : F) * x.1.out⁻¹) (by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
    · intro x y hxy
      have hq : ∀ z : (F ⧸ H) × H, QuotientGroup.mk ((z.2 : F) * z.1.out⁻¹)⁻¹ = z.1 := fun z => by
        rw [mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem _ (H.inv_mem z.2.2),
          QuotientGroup.out_eq']
      have h1 : x.1 = y.1 := by
        rw [← hq x, ← hq y]
        exact congrArg (fun g : F => (QuotientGroup.mk g⁻¹ : F ⧸ H)) hxy
      simp only [h1] at hxy
      exact Prod.ext h1 (Subtype.ext (mul_right_cancel hxy))
    · simpa [Nat.card_eq_fintype_card] using (Subgroup.card_eq_card_quotient_mul_card_subgroup H).symm)

theorem sum_eq_sum_cosets (H : Subgroup F) (f : F → A) :
    ∑ g : F, f g = ∑ q : F ⧸ H, ∑ h : H, f ((h : F) * q.out⁻¹) := by
  rw [← Fintype.sum_prod_type' (f := fun (q : F ⧸ H) (h : H) => f ((h : F) * q.out⁻¹))]
  exact ((cosetEquiv H).sum_comp f).symm

theorem tr_restrict {ρ : Representation ℤ F A} {σ : A →ₗ[ℤ] A}
    (hσ : ∀ x, ∑ g : F, ρ g (σ (ρ g⁻¹ x)) = x) (H : Subgroup F) :
    Tr ρ H (∑ q : F ⧸ H, ρ q.out⁻¹ ∘ₗ σ ∘ₗ ρ q.out) := by
  intro x
  conv_rhs => rw [← hσ x, sum_eq_sum_cosets H, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [map_mul, map_sum]

def ind (F A : Type) [Group F] [AddCommGroup A] : Representation ℤ F (F → A) where
  toFun g := LinearMap.funLeft ℤ A (g⁻¹ * ·)
  map_one' := by
    refine LinearMap.ext fun f => funext fun k => ?_
    simp [LinearMap.funLeft]
  map_mul' g g' := by
    refine LinearMap.ext fun f => funext fun k => ?_
    simp [LinearMap.funLeft, mul_assoc]

theorem ind_apply (g : F) (f : F → A) (k : F) : ind F A g f k = f (g⁻¹ * k) := rfl

noncomputable def eps (ρ : Representation ℤ F A) : (F → A) →ₗ[ℤ] A :=
  ∑ k : F, ρ k ∘ₗ LinearMap.proj k

theorem eps_ind (ρ : Representation ℤ F A) (g : F) (f : F → A) :
    eps ρ (ind F A g f) = ρ g (eps ρ f) := by
  simp only [eps, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun k => ?_
  simp [ind_apply, map_mul]

theorem eps_single (ρ : Representation ℤ F A) (a : A) :
    eps ρ (LinearMap.single ℤ (fun _ : F => A) 1 a) = a := by
  simp only [eps, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

theorem tr_ind (H : Subgroup F) : ∃ σ, Tr (ind F A) H σ := by
  refine ⟨_, tr_restrict
    (σ := LinearMap.single ℤ (fun _ : F => A) 1 ∘ₗ LinearMap.proj 1) (fun x => ?_) H⟩
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp [ind_apply]
  · intro g _ hg
    have : g⁻¹ * k ≠ 1 := fun h => hg (inv_mul_eq_one.1 h)
    simp [ind_apply, Pi.single_eq_of_ne this]
  · simp

end ArtinAllFieldsLemmas.NakayamaRimLemma
