import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.InducedAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram

noncomputable section
namespace ProPGrothendieck.IR
open Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
theorem mu_single_inr₂ {R : Type} [CommRing R] {h : ℕ} (ξ : Fin h ⊕ Fin h → R) (o : Fin h) (c : R) : mu ξ (Pi.single (.inr o) c) = ξ (.inl o) * c := by
  simp [mu, Pi.single_apply]
variable {F : Type} [Field F] {h : ℕ} {ξ : Fin h ⊕ Fin h → F} {o : Fin h} (n : ξ (.inl o) ≠ 0)
include n
theorem mu_sub_smul_single_eq_zero (w : Fin h ⊕ Fin h → F) : mu ξ (w - mu ξ w • Pi.single (.inr o) (ξ (.inl o))⁻¹) = 0 := by
  rw [← koszulMap_eq_mu, map_sub, map_smul, koszulMap_eq_mu, koszulMap_eq_mu, mu_single_inr₂, mul_inv_cancel₀ n, smul_eq_mul, mul_one, sub_self]
theorem trace_eq_add_of_zero_on_orthogonal_quotient {N : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F} {s ν : F} (h1 : ∀ u, mu ξ u = 0 → ∃ a : F, N *ᵥ u = a • ξ) (h2 : N *ᵥ ξ = s • ξ) (h3 : ∀ w, mu ξ (N *ᵥ w) = ν * mu ξ w) : N.trace = s + ν := by
  let e : Fin h ⊕ Fin h → F := Pi.single (.inr o) (ξ (.inl o))⁻¹
  let f : (Fin h ⊕ Fin h → F) →ₗ[F] F := (ξ (.inl o))⁻¹ • (LinearMap.proj (.inl o) ∘ₗ toLin' N ∘ₗ (LinearMap.id - (kaPhi ξ).smulRight e))
  have hf : ∀ w, f w = (ξ (.inl o))⁻¹ * (N *ᵥ (w - mu ξ w • e)) (.inl o) := fun _ => rfl
  have : toLin' N = f.smulRight ξ + (kaPhi ξ).smulRight (N *ᵥ e) := LinearMap.ext fun w => by
    obtain ⟨a, k⟩ := h1 _ (mu_sub_smul_single_eq_zero n w)
    show N *ᵥ w = f w • ξ + mu ξ w • N *ᵥ e
    rw [hf, k, Pi.smul_apply, smul_eq_mul, mul_comm a, inv_mul_cancel_left₀ n, ← k, mulVec_sub, mulVec_smul, sub_add_cancel]
  rw [← trace_toLin'_eq, this, map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight, hf, mu_self_eq_zero, zero_smul, sub_zero, h2, koszulMap_eq_mu, h3, mu_single_inr₂, mul_inv_cancel₀ n, mul_one,
    Pi.smul_apply, smul_eq_mul, mul_comm s, inv_mul_cancel_left₀ n]
omit n in
def y1D (ξ ξ' : Fin h ⊕ Fin h → F) {N : Type} (J J' : N → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F) : Prop := ∃ Z : Module.End F (Fin h ⊕ Fin h → F), (∀ u, mu ξ u = 0 → mu ξ (Z u) + mu ξ' u = 0) ∧
  (∃ a : F, Z ξ - ξ' = a • ξ) ∧ ∀ k, ∃ c : F, ∀ u, mu ξ u = 0 → ∃ a : F, J' k *ᵥ u + J k *ᵥ Z u - Z (J k *ᵥ u) - c • J k *ᵥ u = a • ξ
theorem y1_tr {ξ' : Fin h ⊕ Fin h → F} {N : Type} {J J' : N → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F} (H : y1D ξ ξ' J J') (k : N) {m m' : F} (a1 : J k *ᵥ ξ = ξ) (a2 : J' k *ᵥ ξ + J k *ᵥ ξ' = ξ')
    (a3 : ∀ w, mu ξ (J k *ᵥ w) = m * mu ξ w) (a4 : ∀ w, mu ξ (J' k *ᵥ w) + mu ξ' (J k *ᵥ w) = m * mu ξ' w + m' * mu ξ w) (d : (J k).det ≠ 0) (m0 : m ≠ 0) :
    ∃ c : F, (J' k).trace - m' = c * ((J k).trace - 1 - m) ∧ m * ((J k)⁻¹ * J' k).trace = m * c * (2 * h - 2) + m' := by
  obtain ⟨Z, z1, ⟨z, z2⟩, z3⟩ := H
  obtain ⟨c, z3⟩ := z3 k
  obtain ⟨Z, rfl⟩ := toLin'.surjective Z
  simp only [toLin'_apply] at z1 z2 z3
  have hN : ∀ u, (J' k + J k * Z - Z * J k - c • J k) *ᵥ u = J' k *ᵥ u + J k *ᵥ Z *ᵥ u - Z *ᵥ J k *ᵥ u - c • J k *ᵥ u := fun u => by simp only [sub_mulVec, add_mulVec, smul_mulVec, mulVec_mulVec]
  have i := nonsing_inv_mul _ (Ne.isUnit d)
  have i' := mul_nonsing_inv _ (Ne.isUnit d)
  have b1 : (J k)⁻¹ *ᵥ ξ = ξ := by rw [← a1, mulVec_mulVec, i, one_mulVec, a1]
  have b3 : ∀ w, mu ξ ((J k)⁻¹ *ᵥ w) = m⁻¹ * mu ξ w := fun w => by rw [eq_inv_mul_iff_mul_eq₀ m0, ← a3, mulVec_mulVec, i', one_mulVec]
  have n1 : (J' k + J k * Z - Z * J k - c • J k) *ᵥ ξ = -c • ξ := by
    rw [hN, a1, sub_eq_iff_eq_add.1 z2, mulVec_add, mulVec_smul, a1, neg_smul]
    linear_combination (exp := 1) a2
  obtain ⟨y, l⟩ : ∃ y, ∀ w, mu ξ (Z *ᵥ w) + mu ξ' w = y * mu ξ w := ⟨mu ξ (Z *ᵥ Pi.single (.inr o) (ξ (.inl o))⁻¹) + mu ξ' (Pi.single (.inr o) (ξ (.inl o))⁻¹), fun w => by
    have := z1 _ (mu_sub_smul_single_eq_zero n w)
    simp only [← koszulMap_eq_mu, mulVec_sub, mulVec_smul, map_sub, map_smul, smul_eq_mul] at this ⊢
    linear_combination this⟩
  have n2 : ∀ w, mu ξ ((J' k + J k * Z - Z * J k - c • J k) *ᵥ w) = (m' - c * m) * mu ξ w := fun w => by
    rw [hN, ← koszulMap_eq_mu, map_sub, map_sub, map_add, map_smul]
    simp only [koszulMap_eq_mu, smul_eq_mul]
    linear_combination a4 w + a3 (Z *ᵥ w) + m * l w - l (J k *ᵥ w) - (c + y) * a3 w
  have t1 := trace_eq_add_of_zero_on_orthogonal_quotient n (fun u p => hN u ▸ z3 u p) n1 n2
  have t2 := trace_eq_add_of_zero_on_orthogonal_quotient n (N := (J k)⁻¹ * (J' k + J k * Z - Z * J k - c • J k)) (s := -c) (ν := m⁻¹ * (m' - c * m)) (fun u p => by
    obtain ⟨a, e⟩ := z3 u p
    exact ⟨a, by rw [← mulVec_mulVec, hN, e, mulVec_smul, b1]⟩) (by rw [← mulVec_mulVec, n1, mulVec_smul, b1]) fun w => by rw [← mulVec_mulVec, b3, n2, mul_assoc]
  rw [mul_sub, mul_sub, mul_add, ← mul_assoc, i, one_mul, Matrix.mul_smul, i, trace_sub, trace_sub, trace_add, trace_mul_comm _ (Z * _), mul_assoc, i', mul_one, trace_smul, trace_one] at t2
  rw [trace_sub, trace_sub, trace_add, trace_mul_comm Z, trace_smul] at t1
  simp only [smul_eq_mul, Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at t1 t2
  exact ⟨c, by linear_combination t1, by linear_combination m * t2 + (m' - c * m) * mul_inv_cancel₀ m0⟩
omit n in
open TrivSqZeroExt in
theorem y1_def {A : Type} [CommRing A] (Θ : A →+* DualNumber F) {Y : Fin h ⊕ Fin h → A} (n : (Θ (Y (.inl o))).fst ≠ 0) {N : Type} {J : N → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) A}
    (H : y1D (fun i => (Θ (Y i)).fst) (fun i => (Θ (Y i)).snd) (fun k => (J k).map fun a => (Θ a).fst) fun k => (J k).map fun a => (Θ a).snd) (h2 : 2 ≤ h) (k : N) {m δ γ : A}
    (a1 : J k *ᵥ Y = Y) (a3 : ∀ w, mu Y (J k *ᵥ w) = m * mu Y w) (a5 : m * δ = (J k).det) (a6 : γ * δ = ((J k).trace - 1 - m) ^ (2 * h - 2)) (d : IsUnit (J k).det) : (Θ γ).snd = 0 := by
  let ι := (fstHom F F F).toRingHom.comp Θ
  have d' : ((J k).map ι).det = (Θ m).fst * (Θ δ).fst := by rw [← fst_mul, ← map_mul, a5]; exact (ι.map_det _).symm
  have d0 : ((J k).map ι).det ≠ 0 := fun z => (d.map ι).ne_zero ((ι.map_det _).trans z)
  have e1 := fun i => congrArg Θ (congrFun a1 i)
  have e3 := fun w : _ → F => mu_map_mulVec Θ Y (J k) m a3 (inl ∘ w)
  obtain ⟨c, t1, t2⟩ := y1_tr (o := o) n H k (m := (Θ m).fst) (m' := (Θ m).snd) (funext fun i => by simpa [mulVec, dotProduct, fst_sum, -Fintype.sum_sum_type] using congrArg fst (e1 i))
    (funext fun i => by simpa [mulVec, dotProduct, snd_sum, Finset.sum_add_distrib, mul_comm, add_comm, -Fintype.sum_sum_type] using congrArg snd (e1 i)) (mu_map_mulVec ι Y (J k) m a3)
    (fun w => by
      have := congrArg snd (e3 w)
      simp [mu, mulVec, dotProduct, snd_sum, fst_sum, Finset.sum_add_distrib, mul_comm, -Fintype.sum_sum_type] at this ⊢
      linear_combination this) d0 (left_ne_zero_of_mul (d' ▸ d0))
  let j := inlHom F F
  have jc : (J k).map Θ = ((J k).map ι).map j * (1 + (DualNumber.eps : DualNumber F) • (((J k).map ι)⁻¹ * (J k).map fun a => (Θ a).snd).map j) := by
    rw [mul_add, mul_one, Matrix.mul_smul, ← Matrix.map_mul, ← mul_assoc, mul_nonsing_inv _ d0.isUnit, one_mul]
    ext <;> simp [j, ι]
  have jd := congrArg snd ((congrArg Θ a5).trans ((Θ.map_det _).trans (congrArg det jc)))
  rw [det_mul, det_one_add_smul, DualNumber.eps_pow_two, mul_zero, add_zero, ← AddMonoidHom.map_trace j, show (((J k).map ι).map j).det = j _ from (j.map_det _).symm, d'] at jd
  obtain ⟨r, hr⟩ : ∃ r, 2 * h - 2 = r + 1 := ⟨2 * h - 3, by omega⟩
  have hr' : (2 * h - 2 : F) = r + 1 := by simpa [Nat.cast_sub (show 2 ≤ 2 * h by omega)] using congrArg (Nat.cast : ℕ → F) hr
  have s0 : (Θ ((J k).trace - 1 - m)).fst = ((J k).map fun a => (Θ a).fst).trace - 1 - (Θ m).fst := by simp [trace, fst_sum, -Fintype.sum_sum_type]
  have s1 : (Θ ((J k).trace - 1 - m)).snd = ((J k).map fun a => (Θ a).snd).trace - (Θ m).snd := by simp [trace, snd_sum, -Fintype.sum_sum_type]
  rw [← s0, ← s1] at t1
  have g := congrArg Θ a6
  rw [map_mul, map_pow, hr] at g
  have g0 := congrArg fst g
  have g1 := congrArg snd g
  generalize Θ ((J k).trace - 1 - m) = t at *
  simp [j, snd_pow] at jd g0 g1
  change _ * (((J k).map ι)⁻¹ * _).trace = _ at t2
  rw [d'] at d0
  refine mul_left_cancel₀ d0 ?_
  rw [hr'] at t2
  linear_combination (Θ m).fst * g1 - (Θ γ).fst * jd - (Θ γ).fst * (Θ δ).fst * t2 - (Θ m).fst * c * (r + 1) * g0 + (Θ m).fst * (r + 1) * t.fst ^ r * t1
omit n in
theorem exists_scalar_of_commute_mod_line {N : Type} {J : N → Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) F} (sp : Submodule.span F {A | ∃ k, isInducedOnOrthogonalQuotient ξ (J k) A} = ⊤) (M : Module.End F (Fin h ⊕ Fin h → F)) (m1 : ∀ u, mu ξ u = 0 → mu ξ (M u) = 0)
    (m2 : ∃ a : F, M ξ = a • ξ) (m3 : ∀ k u, mu ξ u = 0 → ∃ a : F, J k *ᵥ M u - M (J k *ᵥ u) = a • ξ) : ∃ l : F, ∀ u, mu ξ u = 0 → ∃ a : F, M u = l • u + a • ξ := by
  let M1 := M.restrict (p := SymplecticOrthogonal ξ) (q := SymplecticOrthogonal ξ) fun u m => (mem_symplecticOrthogonal_iff _ _).2 (m1 u ((mem_symplecticOrthogonal_iff _ _).1 m))
  have q : ∀ u v : SymplecticOrthogonal ξ, (Submodule.Quotient.mk u : OrthogonalModSpan ξ) = Submodule.Quotient.mk v ↔ ∃ a : F, a • ξ = u.1 - v.1 := fun u v => (Submodule.Quotient.eq _).trans Submodule.mem_span_singleton
  let M2 : Module.End F (OrthogonalModSpan ξ) := Submodule.mapQ _ _ M1 fun u m => by
    obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 m
    obtain ⟨b, f⟩ := m2
    exact Submodule.mem_span_singleton.2 ⟨a * b, by rw [mul_smul, ← f, ← map_smul, e]; rfl⟩
  have c : ∀ A, A * M2 = M2 * A := fun A => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight F M2 - LinearMap.mulLeft F M2))).2 (by
    rintro A ⟨k, a⟩
    refine sub_eq_zero.2 (LinearMap.ext ((Submodule.Quotient.mk_surjective _).forall.2 fun u => ?_))
    obtain ⟨v, e, f⟩ := a u
    obtain ⟨v', e', f'⟩ := a (M1 u)
    obtain ⟨b, g⟩ := m3 k u ((mem_symplecticOrthogonal_iff _ _).1 u.2)
    exact f'.trans (((q v' (M1 v)).2 ⟨b, by rw [← g, e', ← e]; rfl⟩).trans (congrArg M2 f).symm)) (sp.ge trivial))
  obtain ⟨l, e⟩ : ∃ l : F, ∀ u, M2 u = l • u := by
    by_cases z : ∃ v : OrthogonalModSpan ξ, v ≠ 0
    · obtain ⟨v, z⟩ := z
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F z
      exact ⟨f (M2 v), fun u => by simpa [hf] using (LinearMap.congr_fun (c (f.smulRight u)) v).symm⟩
    · exact ⟨0, fun u => by push Not at z; rw [z (M2 u), zero_smul]⟩
  refine ⟨l, fun u p => ?_⟩
  obtain ⟨a, f⟩ := (q (M1 ⟨u, (mem_symplecticOrthogonal_iff _ _).2 p⟩) (l • (⟨u, (mem_symplecticOrthogonal_iff _ _).2 p⟩ : SymplecticOrthogonal ξ))).1 (e (Submodule.Quotient.mk ⟨u, (mem_symplecticOrthogonal_iff _ _).2 p⟩))
  exact ⟨a, by rw [f]; exact (add_sub_cancel _ _).symm⟩
end ProPGrothendieck.IR
