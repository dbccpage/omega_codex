import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.JacobianCriterion
import Gln.ForMathlib.Compatibility.Lemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open MvPowerSeries ArtinAllFields.EF ArtinAllFields.EF.Smo Module

variable {A D : Type} [CommRing A] [CommRing D] {a : ℕ}

variable [IsDomain D] in
def TangentVectorsKilling (ψ : PS a A →+* D) (K : Ideal (PS a A)) : Set (PS a A → D) :=
  {d | Der ψ d ∧ (∀ x, d (C x) = 0) ∧ ∀ x ∈ K, d x = 0}

variable [IsDomain D] in
def tanVecs (ψ : PS a A →+* D) (K : Ideal (PS a A)) : Set (Fin a → FractionRing D) :=
  (fun d i => algebraMap D (FractionRing D) (d (X i))) '' TangentVectorsKilling ψ K

def derOf (ψ : PS a A →+* D) (w : Fin a → D) (x : PS a A) : D := ∑ i, w i * ψ (CompatibilityTheory.MvPowerSeries.pderiv A i x)

theorem derOf_der (ψ : PS a A →+* D) (w : Fin a → D) : Der ψ (derOf ψ w) :=
  ⟨fun x y => by simp [derOf, mul_add, Finset.sum_add_distrib],
   fun x y => by
    simp only [derOf, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring⟩

theorem derOf_C (ψ : PS a A →+* D) (w : Fin a → D) (x : A) : derOf ψ w (C x) = 0 := by
  simp [derOf, pderiv_C]

theorem derOf_X (ψ : PS a A →+* D) (w : Fin a → D) (j : Fin a) : derOf ψ w (X j) = w j := by
  simp [derOf, pderiv_X, Pi.single_apply]

variable [IsDomain D] (ψ : PS a A →+* D) (K : Ideal (PS a A)) (hK : ∀ x ∈ K, ψ x = 0) {c : ℕ} (e : Fin c → PS a A)
  (he : ∀ j, e j ∈ K) (hs : ∀ x ∈ K, ∃ v, ψ v ≠ 0 ∧ v * x ∈ Ideal.span (Set.range e))
include hK he hs

theorem der_on_K {d : PS a A → D} (hd : Der ψ d) {l : PS a A → D} (hl : Fn ψ K l) (u : D)
    (h : ∀ j, d (e j) = u * l (e j)) (x : PS a A) (hx : x ∈ K) : d x = u * l x := by
  obtain ⟨v, hv, m⟩ := hs x hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_range_iff_exists_fun.1 m
  have h1 : d (v * x) = ψ v * d x := by rw [hd.mul, hK x hx, zero_mul, add_zero]
  have h2 : d (v * x) = u * (ψ v * l x) := by
    rw [← hl.mul v x hx, ← hy, hd.sum]
    have lsum : ∀ (s : Finset (Fin c)), l (∑ k ∈ s, y k * e k) = ∑ k ∈ s, ψ (y k) * l (e k) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hl.mul 0 0 K.zero_mem
      | insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk, hl.add _ (K.mul_mem_left _ (he k)) _
          (sum_mem fun j _ => K.mul_mem_left _ (he j)), hl.mul _ _ (he k), ih]
    rw [show (∑ k, y k * e k) = ∑ k ∈ Finset.univ, y k * e k from rfl, lsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hd.mul, h k, hK _ (he k), zero_mul, add_zero]; ring
  have := h1.symm.trans h2
  exact mul_left_cancel₀ hv (by rw [this]; ring)

theorem conormal (tan : finrank (FractionRing D) (Submodule.span (FractionRing D) (tanVecs ψ K)) + c ≤ a)
    (l : PS a A → D) (hl : Fn ψ K l) :
    ∃ u ≠ 0, ∃ d, Der ψ d ∧ (∀ x, d (C x) = 0) ∧ ∀ x, x ∈ K → d x = u * l x := by
  classical
  let jac : (Fin a → (FractionRing D)) →ₗ[(FractionRing D)] (Fin c → (FractionRing D)) :=
    { toFun := fun v k => ∑ i, v i * algebraMap D (FractionRing D) (ψ (CompatibilityTheory.MvPowerSeries.pderiv A i (e k)))
      map_add' := fun v w => funext fun k => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring }
  have clear (v : Fin a → (FractionRing D)) : ∃ s : D, s ≠ 0 ∧ ∃ w : Fin a → D, ∀ i, algebraMap D (FractionRing D) (w i) = algebraMap D (FractionRing D) s * v i := by
    obtain ⟨⟨s, hs⟩, hw⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors D) (Finset.univ.image v)
    choose w hw using fun i => hw (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
    exact ⟨s, nonZeroDivisors.ne_zero hs, w, fun i => by rw [hw i, Algebra.smul_def]⟩
  have jac_der (s : D) (w : Fin a → D) (v : Fin a → (FractionRing D)) (hw : ∀ i, algebraMap D (FractionRing D) (w i) = algebraMap D (FractionRing D) s * v i) (k) :
      algebraMap D (FractionRing D) (derOf ψ w (e k)) = algebraMap D (FractionRing D) s * jac v k := by
    simp only [derOf, map_sum, map_mul, hw, jac, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have inj := IsFractionRing.injective D (FractionRing D)
  have kle : LinearMap.ker jac ≤ Submodule.span (FractionRing D) (tanVecs ψ K) := by
    intro v hv
    obtain ⟨s, hs0, w, hw⟩ := clear v
    have dmem : derOf ψ w ∈ TangentVectorsKilling ψ K := by
      refine ⟨derOf_der ψ w, derOf_C ψ w, fun x hx => ?_⟩
      have := der_on_K ψ K hK e he hs (derOf_der ψ w) (l := fun _ => 0) ⟨by simp, by simp, hK⟩ 0 (fun j => by
        apply inj; rw [jac_der s w v hw, show jac v = 0 from hv]; simp) x hx
      simpa using this
    have hvec : (fun i => algebraMap D (FractionRing D) (derOf ψ w (X i))) = algebraMap D (FractionRing D) s • v := by
      funext i; rw [derOf_X, hw]; rfl
    have m : algebraMap D (FractionRing D) s • v ∈ Submodule.span (FractionRing D) (tanVecs ψ K) := Submodule.subset_span ⟨_, dmem, hvec⟩
    have hs' : algebraMap D (FractionRing D) s ≠ 0 := by
      intro h; exact hs0 (inj (by rw [h, map_zero]))
    have := Submodule.smul_mem _ (algebraMap D (FractionRing D) s)⁻¹ m
    rwa [smul_smul, inv_mul_cancel₀ hs', one_smul] at this
  have rn := LinearMap.finrank_range_add_finrank_ker jac
  have kb : finrank (FractionRing D) (LinearMap.ker jac) ≤ finrank (FractionRing D) (Submodule.span (FractionRing D) (tanVecs ψ K)) :=
    Submodule.finrank_mono kle
  simp only [finrank_fin_fun] at rn
  have top : LinearMap.range jac = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_le (LinearMap.range jac)
    simp only [finrank_fin_fun] at this ⊢
    omega
  obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 top (fun k => algebraMap D (FractionRing D) (l (e k)))
  obtain ⟨s, hs0, w, hw⟩ := clear v
  refine ⟨s, hs0, derOf ψ w, derOf_der ψ w, derOf_C ψ w, fun x hx => ?_⟩
  refine der_on_K ψ K hK e he hs (derOf_der ψ w) hl s (fun j => inj ?_) x hx
  rw [jac_der s w v hw, hv, map_mul]

omit hK he hs in
theorem span_clear {u : Fin a → FractionRing D} (hu : u ∈ Submodule.span (FractionRing D) (tanVecs ψ K)) :
    ∃ s : D, s ≠ 0 ∧ ∃ d ∈ TangentVectorsKilling ψ K, ∀ i, algebraMap D (FractionRing D) (d (X i)) = algebraMap D (FractionRing D) s * u i := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    exact ⟨1, one_ne_zero, d, hd, fun i => by simp⟩
  | zero => exact ⟨1, one_ne_zero, fun _ => 0, ⟨Der.zero, fun _ => rfl, fun _ _ => rfl⟩, fun i => by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨s1, hs1, d1, hd1, e1⟩ := ihx
    obtain ⟨s2, hs2, d2, hd2, e2⟩ := ihy
    refine ⟨s1 * s2, mul_ne_zero hs1 hs2, fun z => s2 * d1 z + s1 * d2 z,
      ⟨hd1.1.lin hd2.1 s2 s1, fun z => by simp [hd1.2.1 z, hd2.2.1 z], fun z hz => by simp [hd1.2.2 z hz, hd2.2.2 z hz]⟩,
      fun i => ?_⟩
    simp only [map_add, map_mul, e1, e2, Pi.add_apply]; ring
  | smul c x _ ih =>
    obtain ⟨s, hs, d, hd, e⟩ := ih
    obtain ⟨a', b', hb, rfl⟩ := IsFractionRing.div_surjective (A := D) c
    have hb0 : b' ≠ 0 := nonZeroDivisors.ne_zero hb
    have hb0' : algebraMap D (FractionRing D) b' ≠ 0 :=
      fun h => hb0 (IsFractionRing.injective D (FractionRing D) (by rw [h, map_zero]))
    refine ⟨b' * s, mul_ne_zero hb0 hs, fun z => a' * d z + 0 * d z,
      ⟨hd.1.lin hd.1 a' 0, fun z => by simp [hd.2.1 z], fun z hz => by simp [hd.2.2 z hz]⟩, fun i => ?_⟩
    simp only [map_add, map_mul, map_zero, zero_mul, add_zero, e, Pi.smul_apply, smul_eq_mul]
    field_simp

end ArtinAllFieldsProofs.ErasingExistenceDerivation
