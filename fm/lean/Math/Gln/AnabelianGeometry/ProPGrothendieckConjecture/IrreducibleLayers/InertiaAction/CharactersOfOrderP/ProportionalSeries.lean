import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.Part01

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses.Z
open Matrix
section
variable {R : Type} [CommRing R] {h : ℕ}
def mu (_ _ : FreeGeneratorIndex h → R) : R := 0
def kaPhi (_ : FreeGeneratorIndex h → R) : (FreeGeneratorIndex h → R) →ₗ[R] R := 0
theorem koszulMap_eq_mu (ξ w : FreeGeneratorIndex h → R) : kaPhi ξ w = mu ξ w := rfl
theorem free_form_self_eq_zero (ξ : FreeGeneratorIndex h → R) : mu ξ ξ = 0 := rfl
def zeroRowVector (_ : FreeGeneratorIndex h → R) : FreeGeneratorIndex h → R := 0
theorem free_form_eq_zeroRowVector_dotProduct (ξ w : FreeGeneratorIndex h → R) : mu ξ w = zeroRowVector ξ ⬝ᵥ w := (zero_dotProduct w).symm
theorem exists_eq_smul_zeroRowVector (ξ r : FreeGeneratorIndex h → R) (hr : ∀ w, r ⬝ᵥ w = 0) : ∃ m : R, r = m • zeroRowVector ξ := ⟨0, funext fun i => by simpa using hr (Pi.single i 1)⟩
def isInducedOnSpanQuotient (ξ : FreeGeneratorIndex h → R) (J : Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) R) (A : Module.End R (QuotientBySpanVector ξ)) : Prop := ∀ w, A (Submodule.Quotient.mk w) = Submodule.Quotient.mk (J *ᵥ w)
theorem free_form_add_smul_left (a b : R) (y z u : FreeGeneratorIndex h → R) : mu (a • y + b • z) u = a * mu y u + b * mu z u := by simp [mu]
theorem y1_as (y z : FreeGeneratorIndex h → R) : mu y z = -mu z y := by simp [mu]
end
variable {F : Type} [Field F] {h : ℕ} {ξ : FreeGeneratorIndex h → F} {o : FreeGeneratorIndex h} (n : ξ o ≠ 0)
include n
theorem trace_eq_of_range_le_line {N : Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F} {s : F} (h1 : ∀ u, ∃ a : F, N *ᵥ u = a • ξ) (h2 : N *ᵥ ξ = s • ξ) : N.trace = s := by
  let f : (FreeGeneratorIndex h → F) →ₗ[F] F := (ξ o)⁻¹ • (LinearMap.proj o ∘ₗ toLin' N)
  have hf : ∀ w, f w = (ξ o)⁻¹ * (N *ᵥ w) o := fun _ => rfl
  have : toLin' N = f.smulRight ξ := LinearMap.ext fun w => by
    obtain ⟨a, k⟩ := h1 w
    show N *ᵥ w = f w • ξ
    rw [hf, k, Pi.smul_apply, smul_eq_mul, mul_comm a, inv_mul_cancel_left₀ n]
  rw [← trace_toLin'_eq, this, LinearMap.trace_smulRight, hf, h2, Pi.smul_apply, smul_eq_mul, mul_comm s, inv_mul_cancel_left₀ n]
omit n in
def y1D (ξ ξ' : FreeGeneratorIndex h → F) {N : Type} (J J' : N → Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F) : Prop := ∃ Z : Module.End F (FreeGeneratorIndex h → F), (∀ u, mu ξ u = 0 → mu ξ (Z u) + mu ξ' u = 0) ∧
  (∃ a : F, Z ξ - ξ' = a • ξ) ∧ ∀ k, ∃ c : F, ∀ u, mu ξ u = 0 → ∃ a : F, J' k *ᵥ u + J k *ᵥ Z u - Z (J k *ᵥ u) - c • J k *ᵥ u = a • ξ
theorem y1_tr {ξ' : FreeGeneratorIndex h → F} {N : Type} {J J' : N → Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F} (H : y1D ξ ξ' J J') (k : N) (a1 : J k *ᵥ ξ = ξ) (a2 : J' k *ᵥ ξ + J k *ᵥ ξ' = ξ') (d : (J k).det ≠ 0) :
    ∃ c : F, (J' k).trace = c * ((J k).trace - 1) ∧ ((J k)⁻¹ * J' k).trace = c * h := by
  obtain ⟨Z, -, ⟨z, z2⟩, z3⟩ := H
  obtain ⟨c, z3⟩ := z3 k
  obtain ⟨Z, rfl⟩ := toLin'.surjective Z
  simp only [toLin'_apply] at z2 z3
  have hN : ∀ u, (J' k + J k * Z - Z * J k - c • J k) *ᵥ u = J' k *ᵥ u + J k *ᵥ Z *ᵥ u - Z *ᵥ J k *ᵥ u - c • J k *ᵥ u := fun u => by simp only [sub_mulVec, add_mulVec, smul_mulVec, mulVec_mulVec]
  have i := nonsing_inv_mul _ (Ne.isUnit d)
  have i' := mul_nonsing_inv _ (Ne.isUnit d)
  have b1 : (J k)⁻¹ *ᵥ ξ = ξ := by rw [← a1, mulVec_mulVec, i, one_mulVec, a1]
  have n1 : (J' k + J k * Z - Z * J k - c • J k) *ᵥ ξ = -c • ξ := by
    rw [hN, a1, sub_eq_iff_eq_add.1 z2, mulVec_add, mulVec_smul, a1, neg_smul]
    linear_combination (exp := 1) a2
  have t1 := trace_eq_of_range_le_line n (fun u => hN u ▸ z3 u rfl) n1
  have t2 := trace_eq_of_range_le_line n (N := (J k)⁻¹ * (J' k + J k * Z - Z * J k - c • J k)) (s := -c) (fun u => by
    obtain ⟨a, e⟩ := z3 u rfl
    exact ⟨a, by rw [← mulVec_mulVec, hN, e, mulVec_smul, b1]⟩) (by rw [← mulVec_mulVec, n1, mulVec_smul, b1])
  rw [mul_sub, mul_sub, mul_add, ← mul_assoc, i, one_mul, Matrix.mul_smul, i, trace_sub, trace_sub, trace_add, trace_mul_comm _ (Z * _), mul_assoc, i', mul_one, trace_smul, trace_one] at t2
  rw [trace_sub, trace_sub, trace_add, trace_mul_comm Z, trace_smul] at t1
  simp only [smul_eq_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at t1 t2
  exact ⟨c, by linear_combination t1, by linear_combination t2⟩
omit n in
open TrivSqZeroExt in
theorem y1_def {A : Type} [CommRing A] (Θ : A →+* DualNumber F) {Y : FreeGeneratorIndex h → A} (n : (Θ (Y o)).fst ≠ 0) {N : Type} {J : N → Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) A}
    (H : y1D (fun i => (Θ (Y i)).fst) (fun i => (Θ (Y i)).snd) (fun k => (J k).map fun a => (Θ a).fst) fun k => (J k).map fun a => (Θ a).snd) (h2 : 2 ≤ h) (k : N) {δ γ : A}
    (a1 : J k *ᵥ Y = Y) (a5 : δ = (J k).det) (a6 : γ * δ = ((J k).trace - 1) ^ h) (d : IsUnit (J k).det) : (Θ γ).snd = 0 := by
  let ι := (fstHom F F F).toRingHom.comp Θ
  have d' : ((J k).map ι).det = (Θ δ).fst := by rw [a5]; exact (ι.map_det _).symm
  have d0 : ((J k).map ι).det ≠ 0 := fun z => (d.map ι).ne_zero ((ι.map_det _).trans z)
  have e1 := fun i => congrArg Θ (congrFun a1 i)
  obtain ⟨c, t1, t2⟩ := y1_tr (o := o) n H k (funext fun i => by simpa [mulVec, dotProduct, fst_sum] using congrArg fst (e1 i))
    (funext fun i => by simpa [mulVec, dotProduct, snd_sum, Finset.sum_add_distrib, mul_comm, add_comm] using congrArg snd (e1 i)) d0
  let j := inlHom F F
  have jc : (J k).map Θ = ((J k).map ι).map j * (1 + (DualNumber.eps : DualNumber F) • (((J k).map ι)⁻¹ * (J k).map fun a => (Θ a).snd).map j) := by
    rw [mul_add, mul_one, Matrix.mul_smul, ← Matrix.map_mul, ← mul_assoc, mul_nonsing_inv _ d0.isUnit, one_mul]
    ext <;> simp [j, ι]
  have jd := congrArg snd ((congrArg Θ a5).trans ((Θ.map_det _).trans (congrArg det jc)))
  rw [det_mul, det_one_add_smul, DualNumber.eps_pow_two, mul_zero, add_zero, ← AddMonoidHom.map_trace j, show (((J k).map ι).map j).det = j _ from (j.map_det _).symm, d'] at jd
  obtain ⟨r, rfl⟩ : ∃ r, h = r + 1 := ⟨h - 1, by omega⟩
  have s0 : (Θ ((J k).trace - 1)).fst = ((J k).map fun a => (Θ a).fst).trace - 1 := by simp [trace, fst_sum]
  have s1 : (Θ ((J k).trace - 1)).snd = ((J k).map fun a => (Θ a).snd).trace := by simp [trace, snd_sum]
  rw [← s0, ← s1] at t1
  have g := congrArg Θ a6
  rw [map_mul, map_pow] at g
  have g0 := congrArg fst g
  have g1 := congrArg snd g
  generalize Θ ((J k).trace - 1) = t at *
  simp [j, snd_pow] at jd g0 g1
  change (((J k).map ι)⁻¹ * _).trace = _ at t2
  rw [d'] at d0
  refine mul_left_cancel₀ d0 ?_
  push_cast at t2
  linear_combination g1 - (Θ γ).fst * jd - (Θ γ).fst * (Θ δ).fst * t2 - c * (r + 1) * g0 + (r + 1) * t.fst ^ r * t1
omit n in
theorem scalar_mod_line_of_commute {N : Type} {J : N → Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F} (sp : Submodule.span F {A | ∃ k, isInducedOnSpanQuotient ξ (J k) A} = ⊤) (M : Module.End F (FreeGeneratorIndex h → F)) (_ : ∀ u, mu ξ u = 0 → mu ξ (M u) = 0)
    (m2 : ∃ a : F, M ξ = a • ξ) (m3 : ∀ k u, mu ξ u = 0 → ∃ a : F, J k *ᵥ M u - M (J k *ᵥ u) = a • ξ) : ∃ l : F, ∀ u, mu ξ u = 0 → ∃ a : F, M u = l • u + a • ξ := by
  have q : ∀ u v : FreeGeneratorIndex h → F, (Submodule.Quotient.mk u : QuotientBySpanVector ξ) = Submodule.Quotient.mk v ↔ ∃ a : F, a • ξ = u - v := fun u v => (Submodule.Quotient.eq _).trans Submodule.mem_span_singleton
  let M2 : Module.End F (QuotientBySpanVector ξ) := Submodule.mapQ _ _ M fun u m => by
    obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 m
    obtain ⟨b, f⟩ := m2
    exact Submodule.mem_span_singleton.2 ⟨a * b, by rw [mul_smul, ← f, ← map_smul, e]⟩
  have c : ∀ A, A * M2 = M2 * A := fun A => sub_eq_zero.1 ((Submodule.span_le (p := LinearMap.ker (LinearMap.mulRight F M2 - LinearMap.mulLeft F M2))).2 (by
    rintro A ⟨k, a⟩
    refine sub_eq_zero.2 (LinearMap.ext ((Submodule.Quotient.mk_surjective _).forall.2 fun u => ?_))
    obtain ⟨b, g⟩ := m3 k u rfl
    exact (a (M u)).trans (((q _ _).2 ⟨b, g.symm⟩).trans (congrArg M2 (a u)).symm)) (sp.ge trivial))
  obtain ⟨l, e⟩ : ∃ l : F, ∀ u, M2 u = l • u := by
    by_cases z : ∃ v : QuotientBySpanVector ξ, v ≠ 0
    · obtain ⟨v, z⟩ := z
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one F z
      exact ⟨f (M2 v), fun u => by simpa [hf] using (LinearMap.congr_fun (c (f.smulRight u)) v).symm⟩
    · exact ⟨0, fun u => by push Not at z; rw [z (M2 u), zero_smul]⟩
  refine ⟨l, fun u _ => ?_⟩
  obtain ⟨a, f⟩ := (q (M u) (l • u)).1 (e (Submodule.Quotient.mk u))
  exact ⟨a, by rw [f]; exact (add_sub_cancel _ _).symm⟩
end ProPGrothendieck.IR.LogKillsPowerClasses.Z
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses.Z
open Matrix PowerSeries
variable {F : Type} [Field F] {h : ℕ}
def y1C : (FreeGeneratorIndex h → F) →ₗ[F] FreeGeneratorIndex h → F⟦X⟧ := (Algebra.linearMap F F⟦X⟧).compLeft _
def y1c (n : ℕ) : (FreeGeneratorIndex h → F⟦X⟧) →ₗ[F] FreeGeneratorIndex h → F := (coeff n).compLeft _
theorem constantVector_apply (w : FreeGeneratorIndex h → F) (i) : y1C w i = C (w i) := rfl
theorem coeffVector_apply (n) (w : FreeGeneratorIndex h → F⟦X⟧) (i) : y1c n w i = coeff n (w i) := rfl
section
variable (a : F⟦X⟧) (y z : FreeGeneratorIndex h → F⟦X⟧) (w : FreeGeneratorIndex h → F) (M : Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F⟦X⟧)
theorem y1_s0 : y1c 0 (a • y) = coeff 0 a • y1c 0 y := funext fun _ => y1_m0 ..
theorem y1_s1 : y1c 1 (a • y) = coeff 0 a • y1c 1 y + coeff 1 a • y1c 0 y := funext fun _ => y1_m1 ..
theorem y1_v0 : y1c 0 (M *ᵥ y) = M.map (coeff 0) *ᵥ y1c 0 y := funext fun _ => by simp only [coeffVector_apply, mulVec, dotProduct, map_sum, y1_m0, map_apply]
theorem y1_v1 : y1c 1 (M *ᵥ y) = M.map (coeff 0) *ᵥ y1c 1 y + M.map (coeff 1) *ᵥ y1c 0 y := funext fun _ => by
  simp only [coeffVector_apply, mulVec, dotProduct, map_sum, y1_m1, map_apply, Finset.sum_add_distrib, Pi.add_apply]
theorem y1_u0 : coeff 0 (mu y z) = mu (y1c 0 y) (y1c 0 z) := by simp [mu]
theorem y1_u1 : coeff 1 (mu y z) = mu (y1c 0 y) (y1c 1 z) + mu (y1c 1 y) (y1c 0 z) := by simp [mu]
theorem y1_C0 : y1c 0 (y1C w) = w := funext fun _ => coeff_zero_C _
theorem y1_C1 : y1c 1 (y1C w) = 0 := funext fun _ => by simp [coeffVector_apply, constantVector_apply]
theorem y1_dec : ∃ r, y = y1C (y1c 0 y) + (X : F⟦X⟧) • r := ⟨fun i => mk fun p => coeff (p + 1) (y i), funext fun i => (eq_X_mul_shift_add_const (y i)).trans (by simp [constantVector_apply, coeffVector_apply, add_comm])⟩
theorem y1_can (e : (X : F⟦X⟧) • y = (X : F⟦X⟧) • z) : y = z := funext fun i => mul_left_cancel₀ X_ne_zero (congrFun e i)
end
variable (o : FreeGeneratorIndex h) (ξ x : FreeGeneratorIndex h → F) (E : Module.End F (FreeGeneratorIndex h → F)) {N : Type} (J : N → Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F)
  (D : N → (FreeGeneratorIndex h → F) →ₗ[F] Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F) (J₂ J₃ : N → Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F⟦X⟧) (Y : FreeGeneratorIndex h → F⟦X⟧)
def y1H (T : (FreeGeneratorIndex h → F⟦X⟧) →ₗ[F⟦X⟧] (FreeGeneratorIndex h → F⟦X⟧) →ₗ[F⟦X⟧] FreeGeneratorIndex h → F⟦X⟧) (d : F⟦X⟧) : Prop := ∀ w, mu x w = 0 → (∃ a : F⟦X⟧, T (y1C w) (y1C ξ) - d • y1C (E w) = a • Y) ∧ ∀ u, mu ξ u = 0 →
  (∃ r, mu Y (T (y1C w) (y1C u)) + d * C (mu (E w) u) = d * X * r) ∧ ∀ k, ∃ (a : F⟦X⟧) (r : _ → F⟦X⟧), J₃ k *ᵥ T (y1C w) (y1C u) + d • y1C (D k w *ᵥ u) - T (J₂ k *ᵥ y1C w) (y1C (J k *ᵥ u)) - (d * X) • r = a • Y
def y1T (T : (FreeGeneratorIndex h → F⟦X⟧) →ₗ[F⟦X⟧] (FreeGeneratorIndex h → F⟦X⟧) →ₗ[F⟦X⟧] FreeGeneratorIndex h → F⟦X⟧) (n : ℕ) (w : FreeGeneratorIndex h → F) : Module.End F (FreeGeneratorIndex h → F) :=
  y1c n ∘ₗ (T (y1C w)).restrictScalars F ∘ₗ y1C
theorem coeffVector_bilinear_constantVector (T) (n) (w u : FreeGeneratorIndex h → F) : y1c n (T (y1C w) (y1C u)) = y1T T n w u := rfl
variable {o ξ x E J D J₂ J₃ Y}
theorem y1_core (n : ξ o ≠ 0) (_ : x o ≠ 0) (y0 : y1c 0 Y = ξ) (y1 : y1c 1 Y = E x) (j0 : ∀ k, (J₃ k).map (coeff 0) = J k) (j1 : ∀ k, (J₃ k).map (coeff 1) = D k x) (j3 : ∀ k, J₃ k *ᵥ Y = Y)
    (i0 : ∀ k, (J₂ k).map (coeff 0) = 1) (_ : ∀ k w, mu x w = 0 → mu (y1C x) (J₂ k *ᵥ y1C w) = 0) (jp : ∀ k u, mu ξ u = 0 → mu ξ (J k *ᵥ u) = 0)
    (sp : Submodule.span F {A | ∃ k, isInducedOnSpanQuotient ξ (J k) A} = ⊤) (m : ℕ) : ∀ T d, coeff m d ≠ 0 → y1H ξ x E J D J₂ J₃ Y T d → T 0 = 0 → (∀ w, T w 0 = 0) → (∀ w u, T w u o = 0) →
    ∃ (e : F) (l : _ → F), (e ≠ 0 ∨ ∃ w, mu x w = 0 ∧ l w ≠ 0) ∧ ∀ w, mu x w = 0 → y1D ξ (E (l w • x + e • w)) J fun k => D k (l w • x + e • w) := by
  have i2 : ∀ k w, mu x w = 0 → ∃ w' r, mu x w' = 0 ∧ J₂ k *ᵥ y1C w = y1C w + (X : F⟦X⟧) • (y1C w' + (X : F⟦X⟧) • r) := fun k w _ => by
    obtain ⟨r, e⟩ := y1_dec (J₂ k *ᵥ y1C w)
    obtain ⟨r', e'⟩ := y1_dec r
    rw [y1_v0, i0, y1_C0, one_mulVec] at e
    exact ⟨_, r', rfl, e' ▸ e⟩
  have k0 : ∀ k, J k *ᵥ ξ = ξ := fun k => by simpa only [y1_v0, j0, y0] using congrArg (y1c 0) (j3 k)
  have k1 : ∀ k, J k *ᵥ E x + D k x *ᵥ ξ = E x := fun k => by simpa only [y1_v1, j0, j1, y0, y1] using congrArg (y1c 1) (j3 k)
  have inj : ∀ a b : F, a • ξ = b • ξ → a = b := fun a b e => mul_right_cancel₀ n (congrFun e _)
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  intro T d dm H t1 t2 t3
  have q : ∀ w, mu x w = 0 → (∃ a a' : F, y1T T 0 w ξ - coeff 0 d • E w = a • ξ ∧ y1T T 1 w ξ - coeff 1 d • E w = a • E x + a' • ξ) ∧ (∀ u, mu ξ u = 0 → mu ξ (y1T T 0 w u) + coeff 0 d * mu (E w) u = 0 ∧
      (coeff 0 d = 0 → mu ξ (y1T T 1 w u) + mu (E x) (y1T T 0 w u) + coeff 1 d * mu (E w) u = 0)) ∧ ∀ k, ∃ w', mu x w' = 0 ∧ ∀ u, mu ξ u = 0 → ∃ a a' : F,
        J k *ᵥ y1T T 0 w u + coeff 0 d • D k w *ᵥ u - y1T T 0 w (J k *ᵥ u) = a • ξ ∧ (coeff 0 d = 0 →
          J k *ᵥ y1T T 1 w u + D k x *ᵥ y1T T 0 w u + coeff 1 d • D k w *ᵥ u - (y1T T 1 w (J k *ᵥ u) + y1T T 0 w' (J k *ᵥ u)) = a • E x + a' • ξ) := fun w p => by
    obtain ⟨⟨a, e⟩, f⟩ := H w p
    refine ⟨⟨coeff 0 a, coeff 1 a, by simpa only [map_sub, y1_s0, y1_C0, coeffVector_bilinear_constantVector, y0] using congrArg (y1c 0) e,
      by simpa only [map_sub, y1_s1, y1_C0, y1_C1, coeffVector_bilinear_constantVector, y0, y1, smul_zero, zero_add] using congrArg (y1c 1) e⟩, fun u p' => ?_, fun k => ?_⟩
    · obtain ⟨⟨r, e⟩, -⟩ := f u p'
      exact ⟨by simpa only [map_add, y1_u0, y1_m0, y0, coeffVector_bilinear_constantVector, coeff_zero_C, coeff_zero_X, mul_zero, zero_mul] using congrArg (coeff 0) e, fun z => by
        simpa only [map_add, y1_u1, y1_m0, y1_m1, y0, y1, coeffVector_bilinear_constantVector, coeff_zero_C, coeff_zero_X, mul_zero, zero_mul, z, zero_add] using congrArg (coeff 1) e⟩
    · obtain ⟨w', r', p', g⟩ := i2 k w p
      refine ⟨w', p', fun u p' => ?_⟩
      obtain ⟨a, r, e⟩ := (f u p').2 k
      simp only [g, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at e
      exact ⟨coeff 0 a, coeff 1 a, by simpa only [map_add, map_sub, y1_v0, y1_s0, y1_m0, y1_C0, y0, j0, coeffVector_bilinear_constantVector, coeff_zero_X, mul_zero, zero_smul, add_zero, sub_zero] using congrArg (y1c 0) e, fun z => by
        simpa only [map_add, map_sub, y1_v1, y1_s0, y1_s1, y1_m0, y1_m1, y1_C0, y0, y1, j0, j1, coeffVector_bilinear_constantVector, coeff_zero_X, coeff_one_X, mul_zero, zero_mul, zero_smul, add_zero, sub_zero, z, zero_add, one_smul] using congrArg (y1c 1) e⟩
  by_cases z : coeff 0 d ≠ 0
  · refine ⟨_, 0, .inl z, fun w p => ?_⟩
    obtain ⟨⟨a, -, q1, -⟩, q2, q3⟩ := q w p
    simp only [Pi.zero_apply, zero_smul, zero_add, map_smul]
    refine ⟨y1T T 0 w, fun u p' => by simpa using (congrArg _ (free_form_add_smul_left 0 _ 0 _ u)).trans (by simpa using (q2 u p').1), ⟨a, q1⟩, fun k => ⟨0, fun u p' => ?_⟩⟩
    obtain ⟨_, -, q3⟩ := q3 k
    obtain ⟨a, -, e, -⟩ := q3 u p'
    exact ⟨a, by rw [← e, smul_mulVec, zero_smul, sub_zero, add_comm]⟩
  rw [not_not] at z
  simp only [z, zero_smul, zero_mul, add_zero, sub_zero, true_implies] at q
  choose! l hl using fun w p => scalar_mod_line_of_commute sp (y1T T 0 w) (fun u p' => ((q w p).2.1 u p').1) ((q w p).1.imp fun _ ⟨_, e⟩ => e.1) fun k u p' =>
    let ⟨_, _, e⟩ := (q w p).2.2 k; (e u p').imp fun _ ⟨_, e⟩ => e.1
  have hθ : ∀ w, mu x w = 0 → ∀ u, mu ξ u = 0 → y1T T 0 w u = l w • u - (l w * (ξ o)⁻¹ * u o) • ξ := fun w p u p' => by
    obtain ⟨a, e⟩ := hl w p u p'
    have : 0 = l w * u o + a * ξ o := ((map_zero _).symm.trans (congrArg (coeff 0) (t3 _ _).symm)).trans (congrFun e o)
    rw [e, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
    linear_combination -this
  by_cases z' : ∃ w, mu x w = 0 ∧ l w ≠ 0
  · refine ⟨coeff 1 d, l, .inr z', fun w p => ?_⟩
    obtain ⟨⟨a, a', q0, q1⟩, q2, q3⟩ := q w p
    simp only [map_add, map_smul]
    let Z := y1T T 1 w + ((l w * (ξ o)⁻¹) • LinearMap.proj o : _ →ₗ[F] F).smulRight (E x)
    have hZ : ∀ u, Z u = y1T T 1 w u + (l w * (ξ o)⁻¹ * u o) • E x := fun _ => rfl
    refine ⟨Z, fun u p' => ?_, ⟨a', ?_⟩, fun k => ?_⟩
    · have := (q2 u p').2
      rw [hθ w p u p'] at this
      rw [hZ, free_form_add_smul_left]
      simp only [← koszulMap_eq_mu, map_add, map_sub, map_smul, smul_eq_mul] at this ⊢
      simp only [koszulMap_eq_mu, y1_as ξ (E x)] at this ⊢
      linear_combination this
    · rw [hθ w p _ (free_form_self_eq_zero _), inv_mul_cancel_right₀ n, sub_self, ← zero_smul F ξ] at q0
      rw [← inj _ _ q0] at q1
      rw [hZ, inv_mul_cancel_right₀ n]
      linear_combination (norm := module) q1
    · obtain ⟨w', p', q3⟩ := q3 k
      refine ⟨l w', fun u s => ?_⟩
      obtain ⟨b, b', e, e'⟩ := q3 u s
      rw [hθ w p u s, hθ w p _ (jp k u s), mulVec_sub, mulVec_smul, mulVec_smul, k0, sub_sub_sub_cancel_left, ← sub_smul] at e
      rw [hθ w p u s, hθ w' p' _ (jp k u s), mulVec_sub, mulVec_smul, mulVec_smul, ← inj _ _ e] at e'
      refine ⟨b' - l w' * (ξ o)⁻¹ * (J k *ᵥ u) o, ?_⟩
      rw [hZ, hZ, add_mulVec, smul_mulVec, smul_mulVec, mulVec_add, mulVec_smul]
      linear_combination (norm := module) e' + (l w * (ξ o)⁻¹ * u o) • k1 k
  push Not at z'
  have sg : ∀ i (s : F), y1C (Pi.single i s : FreeGeneratorIndex h → F) = (C s : F⟦X⟧) • Pi.single i 1 := fun i s => funext fun j => by simp [constantVector_apply, Pi.single_apply, apply_ite C]
  have t0 : ∀ w u, y1c 0 (T (y1C w) (y1C u)) = 0 := fun w u => by
    simpa only [coeffVector_bilinear_constantVector, z' w rfl, sub_zero, zero_mul, zero_smul] using hθ w rfl u rfl
  choose t ht using fun i j => y1_dec (T (y1C (Pi.single i 1)) (y1C (Pi.single j 1)))
  simp only [t0, map_zero, zero_add] at ht
  simp only [sg, map_one, one_smul] at ht
  obtain ⟨T, rfl⟩ : ∃ T', T = (X : F⟦X⟧) • T' := ⟨(Pi.basisFun _ _).constr F⟦X⟧ fun i => (Pi.basisFun _ _).constr F⟦X⟧ (t i), (Pi.basisFun _ _).ext fun i => (Pi.basisFun _ _).ext fun j => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, Module.Basis.constr_basis, Module.Basis.constr_basis, Pi.basisFun_apply, Pi.basisFun_apply, ht]⟩
  obtain ⟨d, rfl⟩ := X_dvd_iff.2 (coeff_zero_eq_constantCoeff_apply d ▸ z)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) (by rintro rfl; exact dm z)
  have dv : ∀ (A : _ → F⟦X⟧) (a : F⟦X⟧), (X : F⟦X⟧) • A = a • Y → ∃ a' : F⟦X⟧, A = a' • Y := fun A a e => by
    obtain ⟨a, rfl⟩ := X_dvd_iff.2 (coeff_zero_eq_constantCoeff_apply a ▸ inj (coeff 0 a) 0 (by simpa only [y1_s0, y0, coeff_zero_X, zero_smul] using congrArg (y1c 0) e.symm))
    exact ⟨a, y1_can _ _ (e.trans (mul_smul ..))⟩
  refine ih m m.lt_succ_self T d (coeff_succ_X_mul m d ▸ dm) (fun w p => ?_) (LinearMap.ext fun u => y1_can _ _ ((LinearMap.congr_fun t1 u).trans (smul_zero _).symm))
    (fun w => y1_can _ _ ((t2 w).trans (smul_zero _).symm)) fun w u => (mul_eq_zero.1 (t3 w u)).resolve_left X_ne_zero
  obtain ⟨⟨a, e⟩, f⟩ := H w p
  simp only [LinearMap.smul_apply] at e f
  refine ⟨dv _ a (by simpa only [smul_sub, smul_add, mul_smul] using e), fun u s => ⟨(f u s).1.imp fun r e => mul_left_cancel₀ X_ne_zero ?_, fun k => ?_⟩⟩
  · rw [← koszulMap_eq_mu, map_smul, koszulMap_eq_mu, smul_eq_mul] at e
    linear_combination e
  · obtain ⟨a, r, e⟩ := (f u s).2 k
    rw [mulVec_smul] at e
    exact exists_comm.1 ⟨r, dv _ a (by simpa only [smul_sub, smul_add, mul_smul] using e)⟩
end ProPGrothendieck.IR.LogKillsPowerClasses.Z
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses.Z
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
variable {h : ℕ} (o : FreeGeneratorIndex h)
def y1P {R : Type} [CommRing R] (ξ : FreeGeneratorIndex h → R) : Module.End R (FreeGeneratorIndex h → R) := ξ o • LinearMap.id - (kaPhi ξ).smulRight 0
theorem projection_eq_smul_sub {R : Type} [CommRing R] (ξ w : FreeGeneratorIndex h → R) : y1P o ξ w = ξ o • w - mu ξ w • 0 := rfl
theorem free_form_projection_eq_zero {R : Type} [CommRing R] (ξ w : FreeGeneratorIndex h → R) : mu ξ (y1P o ξ w) = 0 := rfl
theorem map_projection_single {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) (ξ : FreeGeneratorIndex h → R) (i) : φ ∘ y1P o ξ (Pi.single i 1) = y1P o (φ ∘ ξ) (Pi.single i 1) := funext fun j => by
  simp [projection_eq_smul_sub, mu, Pi.single_apply, apply_ite φ]
theorem y1_ext {F M : Type} [Field F] [AddCommGroup M] [Module F M] {ξ : FreeGeneratorIndex h → F} (n : ξ o ≠ 0) (f : (FreeGeneratorIndex h → F) →ₗ[F] M) (N : Submodule F M)
    (H : ∀ i, f (y1P o ξ (Pi.single i 1)) ∈ N) (w) (p : mu ξ w = 0) : f w ∈ N := by
  have : f (y1P o ξ w) ∈ N := by
    rw [pi_eq_sum_univ' w, map_sum, map_sum]
    exact N.sum_mem fun i _ => by rw [map_smul, map_smul]; exact N.smul_mem _ (H i)
  rwa [projection_eq_smul_sub, p, zero_smul, sub_zero, map_smul, N.smul_mem_iff n] at this
theorem y1_end {A F : Type} [CommRing A] [Field F] (ι : A →+* F) (x : FreeGeneratorIndex h → F) (g : ∀ a, ι ∘ a ⬝ᵥ x = 0 → a = 0) (α β : FreeGeneratorIndex h → A) {i j} (n : α i * β j ≠ β i * α j)
    (e : F) (l : _ → F) (z : e ≠ 0 ∨ ∃ w, mu x w = 0 ∧ l w ≠ 0) : ¬ ∀ w, mu x w = 0 → ι ∘ α ⬝ᵥ (l w • x + e • w) = 0 ∧ ι ∘ β ⬝ᵥ (l w • x + e • w) = 0 := fun H => by
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at H
  by_cases e0 : e = 0
  · obtain ⟨w, p, q⟩ := z.resolve_left (· e0)
    exact n (by simp [g α (by simpa [e0, q] using (H w p).1)])
  obtain ⟨p, q⟩ := H (Pi.single j 1) rfl
  simp only [dotProduct_single, mul_one, Function.comp_apply] at p q
  refine n (((mul_comm _ _).trans (sub_eq_zero.1 (congrFun (g (β j • α - α j • β) (mul_left_cancel₀ e0 ?_)) i))).trans (mul_comm _ _))
  rw [show ι ∘ (β j • α - α j • β) = ι (β j) • ι ∘ α - ι (α j) • ι ∘ β from funext fun _ => by simp, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  linear_combination (ι ∘ α ⬝ᵥ x) * q - (ι ∘ β ⬝ᵥ x) * p
end ProPGrothendieck.IR.LogKillsPowerClasses.Z
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses.Z
open Matrix PowerSeries
variable {F : Type} [Field F] {h : ℕ} {o : FreeGeneratorIndex h} {ξ x : FreeGeneratorIndex h → F} {E : Module.End F (FreeGeneratorIndex h → F)} {N : Type} {J : N → Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F}
  {D : N → (FreeGeneratorIndex h → F) →ₗ[F] Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F} {J₂ J₃ : N → Matrix (FreeGeneratorIndex h) (FreeGeneratorIndex h) F⟦X⟧} {Y : FreeGeneratorIndex h → F⟦X⟧}
  {T : (FreeGeneratorIndex h → F⟦X⟧) →ₗ[F⟦X⟧] (FreeGeneratorIndex h → F⟦X⟧) →ₗ[F⟦X⟧] FreeGeneratorIndex h → F⟦X⟧} {d : F⟦X⟧} (n : ξ o ≠ 0) (n' : x o ≠ 0)
include n n'
theorem bilinear_mem_of_projection_single_mem {M : Type} [AddCommGroup M] [Module F M] (f : (FreeGeneratorIndex h → F) →ₗ[F] (FreeGeneratorIndex h → F) →ₗ[F] M) (W : Submodule F M)
    (H : ∀ i j, f (y1P o x (Pi.single i 1)) (y1P o ξ (Pi.single j 1)) ∈ W) {w u} (p : mu x w = 0) (q : mu ξ u = 0) : f w u ∈ W :=
  y1_ext o n' (f.flip u) W (fun i => y1_ext o n _ W (H i) u q) w p
theorem y1_bas (H : ∀ i j w u, w = y1P o x (Pi.single i 1) → u = y1P o ξ (Pi.single j 1) → (∃ a : F⟦X⟧, T (y1C w) (y1C ξ) - d • y1C (E w) = a • Y) ∧
    (∃ r, mu Y (T (y1C w) (y1C u)) + d * C (mu (E w) u) = d * X * r) ∧ ∀ k, ∃ (a : F⟦X⟧) (r : _ → F⟦X⟧), J₃ k *ᵥ T (y1C w) (y1C u) + d • y1C (D k w *ᵥ u) - T (J₂ k *ᵥ y1C w) (y1C (J k *ᵥ u)) - (d * X) • r = a • Y) :
    y1H ξ x E J D J₂ J₃ Y T d := fun w p => by
  let S : (FreeGeneratorIndex h → F⟦X⟧) →ₗ[F] (FreeGeneratorIndex h → F⟦X⟧) →ₗ[F] FreeGeneratorIndex h → F⟦X⟧ := T.restrictScalars₁₂ F F
  refine ⟨?_, fun u q => ⟨?_, fun k => ?_⟩⟩
  · exact (Submodule.mem_span_singleton.1 (y1_ext o n' (S.flip (y1C ξ) ∘ₗ y1C - d • (y1C ∘ₗ E)) ((Submodule.span F⟦X⟧ {Y}).restrictScalars F)
      (fun i => Submodule.mem_span_singleton.2 ((H i i _ _ rfl rfl).1.imp fun _ => Eq.symm)) w p)).imp fun _ => Eq.symm
  · let m : (FreeGeneratorIndex h → F) →ₗ[F] (FreeGeneratorIndex h → F) →ₗ[F] F := .mk₂ F mu (fun a b c => by simpa using free_form_add_smul_left 1 1 a b c) (fun a b c => by simpa using free_form_add_smul_left a 0 b 0 c) (fun a => (kaPhi a).map_add) fun a b => (kaPhi b).map_smul a
    exact Ideal.mem_span_singleton.1 (bilinear_mem_of_projection_single_mem n n' ((S.compl₁₂ y1C y1C).compr₂ ((kaPhi Y).restrictScalars F) + (m ∘ₗ E).compr₂ (d • Algebra.linearMap F F⟦X⟧)) ((Ideal.span {d * X}).restrictScalars F)
      (fun i j => Ideal.mem_span_singleton.2 (H i j _ _ rfl rfl).2.1) p q)
  · obtain ⟨⟨a, r⟩, e⟩ := bilinear_mem_of_projection_single_mem n n' ((S.compl₁₂ y1C y1C).compr₂ ((toLin' (J₃ k)).restrictScalars F) + (toLin'.toLinearMap ∘ₗ D k).compr₂ (d • y1C) - S.compl₁₂ ((toLin' (J₂ k)).restrictScalars F ∘ₗ y1C) (y1C ∘ₗ toLin' (J k)))
      ((LinearMap.range ((LinearMap.toSpanSingleton F⟦X⟧ _ Y).coprod ((d * X) • LinearMap.id))).restrictScalars F) (fun i j => by
        obtain ⟨a, r, e⟩ := (H i j _ _ rfl rfl).2.2 k
        exact ⟨(a, r), (sub_eq_iff_eq_add.1 e).symm⟩) p q
    exact ⟨a, r, sub_eq_iff_eq_add.2 e.symm⟩
theorem y1_cor (y0 : y1c 0 Y = ξ) (y1 : y1c 1 Y = E x) (j0 : ∀ k, (J₃ k).map (coeff 0) = J k) (j1 : ∀ k, (J₃ k).map (coeff 1) = D k x) (j3 : ∀ k, J₃ k *ᵥ Y = Y)
    (i0 : ∀ k, (J₂ k).map (coeff 0) = 1) (i1 : ∀ k w, mu x w = 0 → mu (y1C x) (J₂ k *ᵥ y1C w) = 0) (jp : ∀ k u, mu ξ u = 0 → mu ξ (J k *ᵥ u) = 0)
    (sp : Submodule.span F {A | ∃ k, isInducedOnSpanQuotient ξ (J k) A} = ⊤) (d0 : d ≠ 0) (H : y1H ξ x E J D J₂ J₃ Y T d) :
    ∃ (e : F) (l : _ → F), (e ≠ 0 ∨ ∃ w, mu x w = 0 ∧ l w ≠ 0) ∧ ∀ w, mu x w = 0 → y1D ξ (E (l w • x + e • w)) J fun k => D k (l w • x + e • w) := by
  obtain ⟨m, dm⟩ := not_forall.1 fun e => d0 (PowerSeries.ext e)
  let s := (Y o)⁻¹
  have hs : Y o * s = 1 := PowerSeries.mul_inv_cancel _ (by rwa [← coeff_zero_eq_constantCoeff_apply, ← coeffVector_apply, y0])
  let T' := T.compr₂ (LinearMap.id - (s • LinearMap.proj o : _ →ₗ[F⟦X⟧] F⟦X⟧).smulRight Y)
  have e : ∀ w u, T' w u = T w u - (s * T w u o) • Y := fun _ _ => rfl
  refine y1_core n n' y0 y1 j0 j1 j3 i0 i1 jp sp m T' d dm (fun w p => ?_) T'.map_zero (fun w => (T' w).map_zero) fun w u => ?_
  · obtain ⟨⟨a, f⟩, g⟩ := H w p
    simp only [e]
    refine ⟨⟨_, by rw [sub_right_comm, f, ← sub_smul]⟩, fun u q => ⟨by rw [← koszulMap_eq_mu, map_sub, map_smul, koszulMap_eq_mu, koszulMap_eq_mu, free_form_self_eq_zero, smul_zero, sub_zero]; exact (g u q).1, fun k => ?_⟩⟩
    obtain ⟨a, r, g⟩ := (g u q).2 k
    refine ⟨a - s * T (y1C w) (y1C u) o + s * T (J₂ k *ᵥ y1C w) (y1C (J k *ᵥ u)) o, r, ?_⟩
    rw [mulVec_sub, mulVec_smul, j3, add_smul, sub_smul, ← g]
    abel
  · rw [e, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -T w u o * hs
omit n' in
theorem y1_min (y0 : y1c 0 Y = ξ) {A : FreeGeneratorIndex h → F⟦X⟧} (H : ∀ i j, Y i * A j = Y j * A i) : ∃ a : F⟦X⟧, A = a • Y := ⟨(Y o)⁻¹ * A o, funext fun i => by
  have hs : Y o * (Y o)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rwa [← coeff_zero_eq_constantCoeff_apply, ← coeffVector_apply, y0])
  rw [Pi.smul_apply, smul_eq_mul]
  linear_combination (Y o)⁻¹ * H o i - A i * hs⟩
end ProPGrothendieck.IR.LogKillsPowerClasses.Z
