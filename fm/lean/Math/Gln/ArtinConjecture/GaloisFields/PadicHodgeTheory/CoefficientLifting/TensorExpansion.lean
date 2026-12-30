import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.LevelMaps
set_option autoImplicit false
open ArtinSoluble.P PadicHodge ArtinGalois.BdRPlusMapByLevels
open scoped TensorProduct
namespace ArtinGaloisProofs.lim178
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem flat_of_units (hA : ∀ c : ℤ_[p], c ≠ 0 → IsUnit (algebraMap ℤ_[p] A c)) :
    Module.Flat ℤ_[p] A := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, Submodule.eq_bot_iff]
  intro m hm
  obtain ⟨⟨c, hc⟩, hcm⟩ := (Submodule.mem_torsion_iff m).1 hm
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have h1 : (algebraMap ℤ_[p] A c) * m = 0 := by rw [← Algebra.smul_def]; exact hcm
  exact (hA c hc0).mul_right_eq_zero.1 h1

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Phi (e : ι → Qp p) (m : ι → A) : Qp p ⊗[ℤ_[p]] A := ∑ i, e i ⊗ₜ m i

def iota (e : ι → Qp p) : (ι → ℤ_[p]) →ₗ[ℤ_[p]] Qp p where
  toFun c := ∑ i, c i • e i
  map_add' c c' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [Finset.smul_sum, smul_smul]

theorem iota_single (e : ι → Qp p) (i : ι) : iota e (Pi.single i 1) = e i := by
  simp [iota, Pi.single_apply]

theorem iota_inj (e : ι → Qp p) (he : LinearIndependent ℚ_[p] e) : Function.Injective (iota e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have h2 : ∑ i, (algebraMap ℤ_[p] ℚ_[p] (c i)) • e i = 0 := by
    simp only [algebraMap_smul]; exact hc
  funext i
  have h3 := Fintype.linearIndependent_iff.1 he _ h2 i
  exact IsFractionRing.injective ℤ_[p] ℚ_[p] (h3.trans (map_zero _).symm)

theorem Phi_eq (e : ι → Qp p) (m : ι → A) :
    Phi e m = LinearMap.rTensor A (iota e) (∑ i, Pi.single i (1 : ℤ_[p]) ⊗ₜ m i) := by
  simp [Phi, map_sum, LinearMap.rTensor_tmul, iota_single]

theorem Phi_zero (hA : ∀ c : ℤ_[p], c ≠ 0 → IsUnit (algebraMap ℤ_[p] A c)) (e : ι → Qp p)
    (he : LinearIndependent ℚ_[p] e) (m : ι → A) (h : Phi e m = 0) : m = 0 := by
  have := flat_of_units hA
  have hT : (∑ i, Pi.single i (1 : ℤ_[p]) ⊗ₜ[ℤ_[p]] m i) = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := A) _ (iota_inj e he)
    rw [← Phi_eq, h, map_zero]
  funext j
  have := congrArg ((TensorProduct.lid ℤ_[p] A).toLinearMap ∘ₗ
    LinearMap.rTensor A (LinearMap.proj (R := ℤ_[p]) (φ := fun _ : ι => ℤ_[p]) j)) hT
  simpa [map_sum, Pi.single_apply] using this

theorem Phi_inj (hA : ∀ c : ℤ_[p], c ≠ 0 → IsUnit (algebraMap ℤ_[p] A c)) (e : ι → Qp p)
    (he : LinearIndependent ℚ_[p] e) (m m' : ι → A) (h : Phi e m = Phi e m') : m = m' := by
  have : Phi e (m - m') = 0 := by
    simp only [Phi, Pi.sub_apply, TensorProduct.tmul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 h
  exact sub_eq_zero.1 (Phi_zero hA e he _ this)

end

section cov
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]
variable {ι : Type} [Fintype ι]

theorem smul_tmul_ex (hA : ∀ c : ℤ_[p], c ≠ 0 → IsUnit (algebraMap ℤ_[p] A c)) (q : ℚ_[p]) (v : Qp p)
    (m : A) : ∃ w : A, (q • v) ⊗ₜ[ℤ_[p]] m = v ⊗ₜ w := by
  obtain ⟨a, b, hb, hq⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) q
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbq : algebraMap ℤ_[p] ℚ_[p] b ≠ 0 := by
    intro h; exact hb0 (IsFractionRing.injective ℤ_[p] ℚ_[p] (h.trans (map_zero _).symm))
  obtain ⟨u, hu⟩ := hA b hb0
  refine ⟨a • ((↑u⁻¹ : A) * m), ?_⟩
  have e1 : a • v = b • (q • v) := by
    rw [← algebraMap_smul ℚ_[p] a v, ← algebraMap_smul ℚ_[p] b, smul_smul, ← hq, mul_div_cancel₀ _ hbq]
  refine (calc v ⊗ₜ[ℤ_[p]] (a • ((↑u⁻¹ : A) * m)) = (a • v) ⊗ₜ[ℤ_[p]] ((↑u⁻¹ : A) * m) :=
        (TensorProduct.smul_tmul a v _).symm
    _ = (b • (q • v)) ⊗ₜ[ℤ_[p]] ((↑u⁻¹ : A) * m) := by rw [e1]
    _ = (q • v) ⊗ₜ[ℤ_[p]] (b • ((↑u⁻¹ : A) * m)) := TensorProduct.smul_tmul _ _ _
    _ = (q • v) ⊗ₜ[ℤ_[p]] m := by
        rw [Algebra.smul_def b ((↑u⁻¹ : A) * m), ← hu, ← mul_assoc, Units.mul_inv, one_mul]).symm

theorem Phi_mem (E : IntermediateField ℚ_[p] (Qp p)) (e : ι → Qp p) (he : ∀ i, e i ∈ E) (m : ι → A) :
    Phi e m ∈ CoeffTensorSubmodule p E A :=
  Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨e i, he i, m i, rfl⟩

theorem coeffTensorSubmodule_cov (hA : ∀ c : ℤ_[p], c ≠ 0 → IsUnit (algebraMap ℤ_[p] A c))
    (E : IntermediateField ℚ_[p] (Qp p)) (bE : Module.Basis ι ℚ_[p] E) :
    ∀ x ∈ CoeffTensorSubmodule p E A, ∃ m : ι → A, x = Phi (fun i => (bE i : Qp p)) m := by
  intro x hx
  unfold CoeffTensorSubmodule at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, m, rfl⟩ := hx
    have hs : e = ∑ i, bE.repr ⟨e, he⟩ i • (bE i : Qp p) := by
      have h1 := congrArg (fun z : E => (z : Qp p)) (bE.sum_repr ⟨e, he⟩)
      push_cast at h1
      exact h1.symm
    have hw : ∀ i, ∃ w : A, (bE.repr ⟨e, he⟩ i • (bE i : Qp p)) ⊗ₜ[ℤ_[p]] m = (bE i : Qp p) ⊗ₜ w :=
      fun i => smul_tmul_ex hA _ _ m
    choose w hw using hw
    refine ⟨w, ?_⟩
    rw [hs, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun i _ => hw i
  | zero => exact ⟨0, by simp [Phi]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨m', rfl⟩ := hy
    exact ⟨m + m', by simp [Phi, TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨m, rfl⟩ := hx
    exact ⟨a • m, by simp [Phi, TensorProduct.tmul_smul, Finset.smul_sum]⟩

theorem coeffTensorSubmodule_mul (E : IntermediateField ℚ_[p] (Qp p)) (x y : Qp p ⊗[ℤ_[p]] A)
    (hx : x ∈ CoeffTensorSubmodule p E A) (hy : y ∈ CoeffTensorSubmodule p E A) : x * y ∈ CoeffTensorSubmodule p E A := by
  unfold CoeffTensorSubmodule at hx hy ⊢
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, m, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e', he', m', rfl⟩ := hy
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact Submodule.subset_span ⟨e * e', E.mul_mem he he', m * m', rfl⟩
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
    | smul a y _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h1
  | zero => simp
  | add x z _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
  | smul a x _ h1 => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h1

theorem one_mem_coeffTensorSubmodule (E : IntermediateField ℚ_[p] (Qp p)) : (1 : Qp p ⊗[ℤ_[p]] A) ∈ CoeffTensorSubmodule p E A :=
  Submodule.subset_span ⟨1, E.one_mem, 1, rfl⟩

theorem map_Phi {B : Type} [CommRing B] [Algebra ℤ_[p] B] (f : A →ₐ[ℤ_[p]] B) (e : ι → Qp p) (m : ι → A) :
    Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) f (Phi e m) = Phi e (fun i => f (m i)) := by
  simp [Phi, map_sum]

end cov
end ArtinGaloisProofs.lim178
