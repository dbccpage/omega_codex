import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
open Topology UniformSpace
open scoped TensorProduct
variable {C A V U B W : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A]

variable (C) in
structure UltrametricBanachRing where
  X : Type
  [i₁ : NormedCommRing X] [i₂ : NormedAlgebra C X] [i₃ : CompleteSpace X] [i₄ : IsUltrametricDist X]
attribute [instance] UltrametricBanachRing.i₁ UltrametricBanachRing.i₂ UltrametricBanachRing.i₃ UltrametricBanachRing.i₄

omit [IsUltrametricDist C] in
theorem complete [SeminormedCommRing V] [NormedAlgebra C V] (na : IsNonarchimedean (norm : V → ℝ)) (r : V →ₐ[C] A) (ct : Continuous r) {a : V} {K : NNReal}
    (h : ∀ y, ‖y‖ ≤ K * ‖a * y‖) : ∃ (X : UltrametricBanachRing C) (j : V →ₐ[C] X.X) (s : X.X →A[C] A), (∀ y, ‖j y‖ = ‖y‖ ∧ s (j y) = r y) ∧ IsClosedEmbedding (j a * ·) := by
  have : IsUltrametricDist (Completion V) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop)) fun x y => by simpa only [← Completion.coe_add, Completion.norm_coe] using na x y
  have e := Completion.extensionHom_coe r.toRingHom ct
  refine ⟨⟨Completion V⟩, ⟨Completion.coeRingHom, fun _ => rfl⟩, ⟨⟨Completion.extensionHom r.toRingHom ct, fun c => (e _).trans (r.commutes c)⟩,
    Completion.continuous_extension⟩, fun y => ⟨Completion.norm_coe y, e y⟩, ?_⟩
  let L := ContinuousLinearMap.mul C (Completion V) a
  refine (L.antilipschitz_of_bound (K := K) fun y => ?_).isClosedEmbedding L.uniformContinuous
  exact Completion.induction_on y (isClosed_le (by fun_prop) (by fun_prop)) fun y => by simpa [L, ← Completion.coe_mul] using h y

variable [CommRing V] [CommRing U] [CommRing B] [CommRing W]

omit [IsUltrametricDist C] in
theorem of_ball [Algebra C V] (L : Subring V) (sc : ∀ c : C, ‖c‖ ≤ 1 → algebraMap C V c ∈ L) (ab : ∀ y : V, ∃ c ≠ (0 : C), c • y ∈ L) (r : V →ₐ[C] A) {M : ℝ}
    (bd : ∀ y ∈ L, ‖r y‖ ≤ M) {a : V} {d : C} (ne : d ≠ 0) (h : ∀ y, a * y ∈ L → d • y ∈ L) :
    ∃ (X : UltrametricBanachRing C) (j : V →ₐ[C] X.X) (s : X.X →A[C] A), (∀ y ∈ L, ‖j y‖ ≤ 1) ∧ (∀ y, s (j y) = r y) ∧ IsClosedEmbedding (j a * ·) := by
  obtain ⟨ν, le, ge⟩ : ∃ ν : V → ℝ, (∀ y, ∀ c ≠ (0 : C), c⁻¹ • y ∈ L → ν y ≤ ‖c‖) ∧
      ∀ y t k, 0 ≤ k → (∀ c ≠ (0 : C), c⁻¹ • y ∈ L → t ≤ k * ‖c‖) → t ≤ k * ν y := by
    refine ⟨fun y => ⨅ c : {c : C // c ≠ 0 ∧ c⁻¹ • y ∈ L}, ‖c.1‖, fun y c n m => ciInf_le_of_le ⟨0, ?_⟩ ⟨c, n, m⟩ le_rfl, fun y t k p H => ?_⟩
    · rintro _ ⟨c, rfl⟩; exact norm_nonneg _
    obtain ⟨c, hc⟩ := ab y
    have : Nonempty {c : C // c ≠ 0 ∧ c⁻¹ • y ∈ L} := ⟨c⁻¹, by simpa using hc⟩
    rw [Real.mul_iInf_of_nonneg p]; exact le_ciInf fun c => H c c.2.1 c.2.2
  have ge1 y t := ge y t 1 zero_le_one
  simp only [one_mul] at ge1
  have pos y : 0 ≤ ν y := ge1 _ _ fun _ _ _ => norm_nonneg _
  have zero : ν 0 = 0 := (pos 0).antisymm' <| not_lt.1 fun l => by
    obtain ⟨c, p, q⟩ := NormedField.exists_norm_lt C l
    exact q.not_ge (le 0 c (norm_pos_iff.1 p) (by simp))
  have sm (c : C) y : ν (c • y) ≤ ‖c‖ * ν y := by
    by_cases z : c = 0
    · simp [z, zero]
    exact ge _ _ _ (norm_nonneg _) fun b n m => (le _ (c * b) (mul_ne_zero z n) (by simpa [mul_smul, z] using m)).trans (norm_mul_le ..)
  have up {y : V} {b c : C} (n : b ≠ 0) (m : b⁻¹ • y ∈ L) (l : ‖b‖ ≤ ‖c‖) : c⁻¹ • y ∈ L := by
    have := mul_mem (sc (c⁻¹ * b) (by rw [norm_mul, norm_inv]; exact inv_mul_le_one_of_le₀ l (norm_nonneg _))) m
    rwa [← Algebra.smul_def, mul_smul, smul_inv_smul₀ n] at this
  have na : IsNonarchimedean ν := fun x y => by
    refine le_max_iff.2 (Or.imp (ge1 _ _) (ge1 _ _) ?_)
    by_contra! ⟨⟨b, n, m, l⟩, c, n', m', l'⟩
    rcases le_total ‖b‖ ‖c‖ with k | k
    · exact l'.not_ge (le _ _ n' (by rw [smul_add]; exact add_mem (up n m k) m'))
    · exact l.not_ge (le _ _ n (by rw [smul_add]; exact add_mem m (up n' m' k)))
  let f : RingSeminorm V :=
    { toFun := ν, map_zero' := zero, add_le' x y := (na x y).trans (max_le_add_of_nonneg (pos _) (pos _))
      neg' y := le_antisymm (by simpa using sm (-1) y) (by simpa using sm (-1) (-y))
      mul_le' x y := ge _ _ _ (pos _) fun c n m => (ge x _ _ (norm_nonneg c) fun b n' m' => (le _ (c * b) (mul_ne_zero n n')
        (by rw [mul_inv_rev, ← smul_mul_smul_comm]; exact mul_mem m' m)).trans (norm_mul_le ..)).trans (mul_comm ..).le }
  let _ : SeminormedCommRing V := { f.toSeminormedRing with mul_comm := mul_comm }
  let _ : NormedAlgebra C V := { ‹Algebra C V› with norm_smul_le := sm }
  obtain ⟨X, j, s, e, cl⟩ := complete (V := V) na r (AddMonoidHomClass.continuous_of_bound r M fun y => ge _ _ _ ((norm_nonneg _).trans (bd 0 L.zero_mem)) fun c n m => by
      have := bd _ m
      rwa [map_smul, norm_smul, norm_inv, inv_mul_le_iff₀' (norm_pos_iff.2 n)] at this) (a := a) (K := ‖d⁻¹‖₊)
    fun y => ge _ _ _ (norm_nonneg d⁻¹) fun c n m => (le _ (d⁻¹ * c) (by simp [ne, n])
      (by rw [mul_inv, inv_inv, mul_smul]; exact h _ (by rwa [mul_smul_comm]))).trans (norm_mul_le ..)
  exact ⟨X, j, s, fun y m => (e y).1.trans_le ((le y 1 one_ne_zero (by simpa using m)).trans norm_one.le), fun y => (e y).2, cl⟩

def ArtinReesBound (π a : B) : Prop := ∃ e : ℕ, ∀ n y, π ^ (n + e) ∣ a * y → π ^ n ∣ y

theorem ar [IsNoetherianRing U] (π : U) {a : U} (reg : IsLeftRegular a) : ArtinReesBound π a := by
  obtain ⟨e, h⟩ := (Ideal.span {π}).exists_pow_inf_eq_pow_smul (Ideal.span {a})
  refine ⟨e, fun n y d => ?_⟩
  have := ((h (n + e) (by omega)).le.trans (smul_mono_right _ inf_le_right)) (x := a * y) (by simp [Ideal.span_singleton_pow, Ideal.mem_span_singleton, d])
  rw [Nat.add_sub_cancel, smul_eq_mul, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton, mul_comm] at this
  exact reg.dvd_cancel_left.1 this

theorem ArtinReesBound.flat [Algebra U B] [Module.Flat U B] {π a : U} (h : ArtinReesBound π a) : ArtinReesBound (algebraMap U B π) (algebraMap U B a) := h.imp fun e h n y ⟨z, q⟩ => by
  obtain ⟨k, c, v, s, t⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := ![a, -π ^ (n + e)]) (x := ![y, z]) (by simp [Algebra.smul_def, q])
  rw [show y = _ from s 0]
  refine Finset.dvd_sum fun j _ => ?_
  rw [Algebra.smul_def, ← map_pow]
  exact (map_dvd _ (h n _ ⟨c 1 j, by simpa [add_neg_eq_zero] using t j⟩)).mul_right _

variable (C) in
def valuationIntegers₂ : Subring C := (NormedField.valuation (K := C)).integer
theorem mem_integers_iff_norm_le_one₂₅ {c : C} : c ∈ valuationIntegers₂ C ↔ ‖c‖ ≤ 1 := .rfl

theorem of_model (i : valuationIntegers₂ C →+* B) (r : B →+* A) (ri : ∀ c, r (i c) = algebraMap C A c) {M : ℝ} (bd : ∀ y, ‖r y‖ ≤ M) {π : valuationIntegers₂ C} (ne : π.1 ≠ 0) (lt : ‖π.1‖ < 1)
    {a : B} (h : ArtinReesBound (i π) a) : ∃ (X : UltrametricBanachRing C) (j : B →+* X.X) (s : X.X →A[C] A), (∀ c, j (i c) = algebraMap C _ c) ∧ (∀ y, ‖j y‖ ≤ 1) ∧ (∀ y, s (j y) = r y) ∧
      IsClosedEmbedding (j a * ·) := by
  have : IsLocalization.Away π C := IsLocalization.Away.mk π ne.isUnit (fun c => by
    obtain ⟨n, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).const_mul c).norm.eventually_le_const (u := 1) (by simp)).exists
    exact ⟨n, ⟨_, mem_integers_iff_norm_le_one₂₅.2 l⟩, rfl⟩) fun a b e => ⟨0, congrArg _ (Subtype.ext e)⟩
  obtain ⟨V, _, _, _⟩ : ∃ (V : Type) (_ : CommRing V) (_ : Algebra B V), IsLocalization.Away (i π) V := ⟨Localization.Away (i π), inferInstance, inferInstance, inferInstance⟩
  have un := IsLocalization.Away.algebraMap_isUnit (S := V) (i π)
  obtain ⟨_, al⟩ : ∃ _ : Algebra C V, ∀ c : valuationIntegers₂ C, algebraMap C V c = algebraMap B V (i c) :=
    ⟨(IsLocalization.Away.lift π (g := (algebraMap B V).comp i) un).toAlgebra, IsLocalization.Away.lift_eq (S := C) π (g := (algebraMap B V).comp i) un⟩
  obtain ⟨t, ht⟩ : ∃ t : V →+* A, ∀ y, t (algebraMap B V y) = r y := ⟨_, IsLocalization.Away.lift_eq (i π) (by rw [ri]; exact ne.isUnit.map _)⟩
  have tc : t.comp (algebraMap C V) = algebraMap C A := IsLocalization.ringHom_ext (.powers π) (RingHom.ext fun c => ((congrArg t (al c)).trans (ht _)).trans (ri c))
  obtain ⟨e, h⟩ := h
  obtain ⟨X, j, s, le, eq, cl⟩ := of_ball (algebraMap B V).range (fun c l => ⟨_, (al ⟨c, l⟩).symm⟩) (fun y => by
      obtain ⟨n, b, q⟩ := IsLocalization.Away.surj (i π) y
      exact ⟨_, pow_ne_zero n ne, b, by rw [← q, Algebra.smul_def, map_pow, al, mul_comm]⟩) ⟨t, RingHom.congr_fun tc⟩ (M := M)
    (by rintro _ ⟨y, rfl⟩; exact (congrArg norm (ht y)).trans_le (bd y)) (a := algebraMap B V a) (pow_ne_zero e ne) fun y ⟨z, hz⟩ => by
      obtain ⟨n, b, q⟩ := IsLocalization.Away.surj (i π) y
      obtain ⟨m, k⟩ := IsLocalization.Away.exists_of_eq (S := V) (i π) (a := a * b) (b := z * i π ^ n) (by simp [hz, ← q, mul_assoc])
      obtain ⟨w, hw⟩ := h (m + n) (i π ^ (m + e) * b) ⟨z, by linear_combination i π ^ e * k⟩
      refine ⟨w, (un.pow (m + n)).mul_left_cancel ?_⟩
      rw [← map_pow, ← map_mul, ← hw]
      simp only [Algebra.smul_def, map_mul, map_pow, al, ← q]; ring
  exact ⟨X, j.toRingHom.comp (algebraMap B V), s, fun c => by simp [← al], fun y => le _ ⟨y, rfl⟩, fun y => (eq _).trans (ht y), cl⟩

variable [IsUltrametricDist A] [IsDomain W] [IsPrincipalIdealRing W] [IsNoetherianRing U]
  (e : W →+* C) (inj : Function.Injective e) (le : ∀ w, ‖e w‖ ≤ 1) {π : W} (ne : e π ≠ 0) (lt : ‖e π‖ < 1)
  (i : W →+* U) (r : U →+* A) (ri : ∀ w, r (i w) = algebraMap C A (e w)) {M : ℝ} (bd : ∀ y, ‖r y‖ ≤ M) {a : U} (reg : a ∈ nonZeroDivisors U)
include inj le ne lt ri bd reg

theorem of_ring : ∃ (X : UltrametricBanachRing C) (j : U →+* X.X) (s : X.X →A[C] A), (∀ w, j (i w) = algebraMap C _ (e w)) ∧ (∀ y, ‖j y‖ ≤ 1) ∧ (∀ y, s (j y) = r y) ∧
    IsClosedEmbedding (j a * ·) := by
  let _ := i.toAlgebra
  let _ := (r.comp i).toAlgebra
  let _ := (e.codRestrict (valuationIntegers₂ C) le).toAlgebra
  have : FaithfulSMul W (valuationIntegers₂ C) := (faithfulSMul_iff_algebraMap_injective ..).2 fun a b h => inj (congrArg Subtype.val h)
  have : Module.Flat W (valuationIntegers₂ C) := inferInstance
  let t : U ⊗[W] valuationIntegers₂ C →ₐ[W] A := Algebra.TensorProduct.productMap ⟨r, fun _ => rfl⟩ ⟨(algebraMap C A).comp (valuationIntegers₂ C).subtype, fun w => (ri w).symm⟩
  have ht u c : t (u ⊗ₜ c) = c.1 • r u := (mul_comm ..).trans (Algebra.smul_def c.1 (r u)).symm
  let k : valuationIntegers₂ C →ₐ[W] U ⊗[W] valuationIntegers₂ C := Algebra.TensorProduct.includeRight
  have hk w : k.toRingHom (algebraMap W _ w) = algebraMap U _ (i w) := k.commutes w
  obtain ⟨X, j, s, sc, b, eq, cl⟩ := of_model k.toRingHom t.toRingHom (fun c => (ht 1 c).trans (by simp [Algebra.smul_def])) (M := M) (fun y => by
      change ‖t y‖ ≤ M
      induction y with
      | zero => simpa using bd 0
      | tmul u c => rw [ht, norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) c.2).trans (bd u)
      | add x y p q => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le p q)) (π := algebraMap W _ π) ne lt (a := algebraMap U _ a)
    (by rw [hk]; exact (ar _ (isRegular_iff_mem_nonZeroDivisors.2 reg).1).flat)
  exact ⟨X, j.comp (algebraMap U _), s, fun w => (congrArg j (hk w)).symm.trans (sc _), fun _ => b _, fun y => (eq _).trans ((ht y 1).trans (one_smul ..)), cl⟩

theorem exists_nbhd (I : Ideal U) (sm : ∀ y ∈ I, ‖r y‖ ≤ ‖e π‖) : ∃ (X : UltrametricBanachRing C) (j : U →+* X.X) (s : X.X →A[C] A), (∀ w, j (i w) = algebraMap C _ (e w)) ∧
    (∀ n : ℕ, ∀ y ∈ I ^ n, ‖j y‖ ≤ ‖e π‖ ^ n) ∧ (∀ y, s (j y) = r y) ∧ IsClosedEmbedding (j a * ·) := by
  classical
  obtain ⟨V, _, _, _⟩ : ∃ (V : Type) (_ : CommRing V) (_ : Algebra U V), IsLocalization.Away (i π) V := ⟨Localization.Away (i π), inferInstance, inferInstance, inferInstance⟩
  choose d hd using fun y => (IsLocalization.Away.algebraMap_isUnit (S := V) (i π)).dvd (a := algebraMap U V y)
  obtain ⟨t, ht⟩ : ∃ t : V →+* A, ∀ y, t (algebraMap U V y) = r y := ⟨_, IsLocalization.Away.lift_eq (i π) (by rw [ri]; exact ne.isUnit.map _)⟩
  obtain ⟨G, hG⟩ : I.FG := IsNoetherian.noetherian I
  let L := Algebra.adjoin U (G.image d : Set V)
  have : IsNoetherianRing L := isNoetherianRing_of_fg ⟨_, rfl⟩
  have key y (m : y ∈ L.toSubmodule) : ∀ u, ‖t y * r u‖ ≤ M := by
    rw [Algebra.adjoin_eq_span] at m
    induction m using Submodule.span_induction with intro u
    | zero => simpa using bd 0
    | add x y _ _ p q => rw [map_add, add_mul]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (p u) (q u))
    | smul c y _ p => convert p (c * u) using 2; simp [Algebra.smul_def, ht]; ring
    | mem y m =>
      induction m using Submonoid.closure_induction_left with
      | one => simpa using bd u
      | mul_left x m y _ p =>
        obtain ⟨x, mG, rfl⟩ := Finset.mem_image.1 m
        have := sm x (hG ▸ Ideal.subset_span mG)
        rw [← ht, hd, map_mul, ht, ri, ← Algebra.smul_def, norm_smul, mul_le_iff_le_one_right (norm_pos_iff.2 ne)] at this
        simpa [mul_assoc] using norm_mul_le_of_le this p
  obtain ⟨X, j, s, sc, b, eq, cl⟩ := of_ring e inj le ne lt ((algebraMap U L).comp i) (t.comp L.val.toRingHom) (fun w => (ht _).trans (ri w)) (M := M)
    (fun y => by simpa using key y y.2 1) (a := algebraMap U L a) (mem_nonZeroDivisors_of_injective (f := L.val) Subtype.val_injective
      (IsLocalization.nonZeroDivisors_le_comap (.powers (i π)) V reg))
  refine ⟨X, j.comp (algebraMap U L), s, sc, fun n y m => ?_, fun y => (eq _).trans (ht y), cl⟩
  have l : I ≤ (Ideal.span {(algebraMap U L).comp i π}).comap (algebraMap U L) := hG ▸ Ideal.span_le.2 fun x m =>
    Ideal.mem_span_singleton.2 ⟨⟨d x, Algebra.subset_adjoin (Finset.mem_image_of_mem d m)⟩, Subtype.ext (hd x)⟩
  have := Ideal.le_comap_pow _ n (Ideal.pow_right_mono l n m)
  rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  obtain ⟨z, q⟩ := this
  rw [RingHom.comp_apply, q, map_mul, map_pow, sc, ← map_pow, ← Algebra.smul_def, norm_smul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (b z)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
