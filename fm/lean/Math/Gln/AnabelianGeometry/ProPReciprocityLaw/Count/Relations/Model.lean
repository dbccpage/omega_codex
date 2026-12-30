import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Fields
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Relations.Linear

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Relations
open Matrix Family

variable {g r n i : ℕ} {S : Set ℂ} {Ω : Mat g ℂ} {K K' : Subfield ℂ}

theorem exists_form (K : Subfield ℂ) {c : ℂ} (hc : c ≠ 0) : ∃ ρ : ℂ →ₗ[K] K, ρ c = 1 :=
  Module.Projective.exists_dual_eq_one K hc

theorem form_mul (ρ : ℂ →ₗ[K] K) {a : ℂ} (ha : a ∈ K) (c : ℂ) : (ρ (a * c) : ℂ) = a * ρ c :=
  congrArg Subtype.val (ρ.map_smul ⟨a, ha⟩ c)

theorem isOver_idempotent {τ : ℂ ≃+* ℂ} {f : ℕ → Mat (g + g) ℂ} (hf : AreFrames S Ω τ n f) (hi : i ≤ n)
    (R : Summand Ω r) : IsOver (hull S) (f i * (R.incl * R.proj) * (f i)⁻¹) := by
  obtain ⟨ρ, hρ⟩ := exists_form (hull S) one_ne_zero
  have mem {c : ℂ} (h : IsAlgebraic ℚ c) : c ∈ hull S := mem_hull_of_isAlgebraic h (by simp)
  have algebraic : IsOver (hull S) (R.incl * R.proj) :=
    .mul (fun a b => mem (R.isAlgebraic_incl a b)) fun a b => mem (R.isAlgebraic_proj a b)
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℂ).1 R.mem_span
  have combination : R.incl * R.proj = ∑ φ : t, (ρ (c φ) : ℂ) • φ.1.map (Int.cast : ℤ → ℂ) := by
    ext a b
    have fixed := form_mul ρ (algebraic a b) 1
    rw [hρ, OneMemClass.coe_one, mul_one] at fixed
    rw [← fixed, ← hc]
    simp only [Matrix.sum_apply, map_sum, AddSubmonoidClass.coe_finsetSum, Matrix.smul_apply, map_apply,
      smul_eq_mul, ← Int.cast_comm, form_mul ρ (intCast_mem _ _)]
  intro a b
  simp only [combination, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply]
  refine sum_mem fun φ _ => (hull S).mul_mem (ρ _).2 ?_
  obtain ⟨L, hL⟩ := ht φ.2
  exact mem_hull.2 (((hf i hi).2 φ L hL).1 a b)

structure IsModel (K : Subfield ℂ) (R : Summand Ω r) (f : Mat (g + g) ℂ) (m : Mat r ℂ) : Prop where
  isUnit : IsUnit m.det
  incl : IsOver K (f * R.incl * m⁻¹)
  proj : IsOver K (m * (R.proj * f⁻¹))

theorem exists_isModel {τ : ℂ ≃+* ℂ} {f : ℕ → Mat (g + g) ℂ} (hf : AreFrames S Ω τ n f) (hi : i ≤ n)
    (R : Summand Ω r) : ∃ m, IsModel (hull S) R (f i) m := by
  obtain ⟨P, hP⟩ := (isOver_idempotent hf hi R).exists_map
  rw [← Matrix.mul_assoc, Matrix.mul_assoc] at hP
  have one : R.proj * (f i)⁻¹ * (f i * R.incl) = 1 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (hf i hi).1),
      R.proj_mul_incl]
  generalize hA : f i * R.incl = A, hB : R.proj * (f i)⁻¹ = B at hP one
  set j := algebraMap (hull S) ℂ
  have idem : P * P = P := Matrix.map_injective j.injective <| by
    simp only [Matrix.map_mul, hP, Matrix.mul_assoc, ← Matrix.mul_assoc B, one, Matrix.one_mul]
  obtain ⟨β, β', rfl, h⟩ := exists_splitting (r := r) idem <| by
    have traces := congr(trace $hP)
    rw [← AddMonoidHom.map_trace, trace_eq_rank idem, trace_mul_comm, one] at traces
    simpa using traces
  rw [Matrix.map_mul] at hP
  have one' : β'.map j * β.map j = 1 := by
    rw [← Matrix.map_mul, h]
    simp
  have left : A * (B * β.map j) = β.map j := by
    rw [← Matrix.mul_assoc, ← hP, Matrix.mul_assoc, one', Matrix.mul_one]
  have inverse : β'.map j * A * (B * β.map j) = 1 := by rw [Matrix.mul_assoc, left, one']
  refine ⟨β'.map j * A, isUnit_det_of_right_inverse inverse, ?_, ?_⟩
  · rw [inv_eq_right_inv inverse, hA, left]
    exact isOver_map β
  · rw [hB, Matrix.mul_assoc, ← hP, ← Matrix.mul_assoc, one', Matrix.one_mul]
    exact isOver_map β'

open MvPolynomial in
theorem exists_parameters_of_relation {m Z : Mat r ℂ} (hm : IsUnit m.det) (defined : IsOver (hull S) Z)
    (hZ : ∀ c : ℂ, Z ≠ c • 1) {ξ η : Fin r → ℂ} (mξ : ∀ a, ξ a ∈ hull S) (mη : ∀ a, η a ∈ hull S)
    (hξ : ξ ≠ 0) (hη : η ≠ 0) (h : ξ ⬝ᵥ η = 0) (relation : ξ ⬝ᵥ (m * Z * m⁻¹) *ᵥ η = 0) :
    ∃ T : Finset ℂ, T.card + 2 ≤ r ^ 2 ∧ IsProjOver (hull (S ∪ T)) m := by
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (Fin r × Fin r) (hull S), ∀ M : Mat r ℂ,
      aeval (fun x : Fin r × Fin r => M x.1 x.2) Q = ξ ⬝ᵥ (M * Z * M.adjugate) *ᵥ η := by
    let X := mvPolynomialX (Fin r) (Fin r) (hull S)
    refine ⟨(fun a => C ⟨ξ a, mξ a⟩) ⬝ᵥ (X * of (fun a b => C ⟨Z a b, defined a b⟩) * X.adjugate) *ᵥ
      fun a => C ⟨η a, mη a⟩, fun M => ?_⟩
    conv_rhs => rw [← mvPolynomialX_mapMatrix_aeval (hull S) M, ← AlgHom.map_adjugate]
    simp only [dotProduct, mulVec, Matrix.mul_apply, map_sum, map_mul, of_apply, aeval_C]
    rfl
  have value (M : Mat r ℂ) :
      ξ ⬝ᵥ (M * Z * M⁻¹) *ᵥ η = M.det⁻¹ * aeval (fun x : Fin r × Fin r => M x.1 x.2) Q := by
    simp [hQ, inv_def, smul_mulVec]
  obtain ⟨M, hM⟩ := exists_conjugate_ne_zero hZ hξ hη h
  have : Nonempty (Fin r) := (Function.ne_iff.1 hξ).nonempty
  have cone (z : ℂ) (y : Fin r × Fin r → ℂ) (hy : aeval y Q = 0) : aeval (z • y) Q = 0 := by
    refine (hQ (z • of y.curry)).trans ?_
    simp only [adjugate_smul, Matrix.smul_mul, Matrix.mul_smul, smul_mulVec, dotProduct_smul,
      (hQ (of y.curry)).symm.trans hy, smul_zero]
  obtain ⟨T, card, z, hz, hT⟩ := exists_card_add_two_le (fun h => hM (by simp [value, h])) cone
    (x := fun x => m x.1 x.2)
    (fun h => ((isUnit_iff_isUnit_det m).2 hm).ne_zero (Matrix.ext fun a b => congrFun h (a, b)))
    (by simpa [value, hm.ne_zero] using relation)
  exact ⟨T, by simpa [sq] using card, z, hz, fun a b => hT (a, b)⟩

namespace IsModel
variable {R : Summand Ω r} {f f' : Mat (g + g) ℂ} {m m' : Mat r ℂ} (h : IsModel K R f m)
include h

theorem mono (le : K ≤ K') : IsModel K' R f m := ⟨h.isUnit, h.incl.mono le, h.proj.mono le⟩

theorem exists_filtration : ∃ H : Matrix (Fin g) (Fin r) ℂ, IsOver K H ∧ firstKind f * R.incl = H * m :=
  ⟨firstKind f * R.incl * m⁻¹, fun a => h.incl (Fin.castAdd g a),
    (nonsing_inv_mul_cancel_right _ _ h.isUnit).symm⟩

theorem isProjOver_edge (h' : IsModel K R f' m') (ratio : IsProjOver K (m * m'⁻¹)) :
    IsProjOver K (f * (R.incl * R.proj) * f'⁻¹) := by
  simpa only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h.isUnit,
    nonsing_inv_mul_cancel_left _ _ h'.isUnit] using (h.incl.isProjOver.mul ratio).mul h'.proj.isProjOver

theorem exists_keeps (hr : 2 ≤ r) (hm : IsProjOver K m) :
    ∃ X, IsOver K X ∧ R.Keeps f X ∧ ∀ c : ℂ, X ≠ c • 1 := by
  have := Fin.nontrivial_iff_two_le.2 hr
  obtain ⟨ξ, b, mem, hb, kills⟩ : ∃ (ξ : Fin r → ℂ) (b : Fin r), (∀ a, ξ a ∈ K) ∧ ξ b ≠ 0 ∧
      R.Keeps f (of fun _ => ξ) := by
    obtain ⟨H, hH, e⟩ := h.exists_filtration
    obtain ⟨z, hz, defined⟩ := hH.isProjOver.mul hm
    simp only [Summand.Keeps, e]
    generalize H * m = F at defined
    by_cases! zero : ∀ a b, F a b = 0
    · obtain rfl : F = 0 := Matrix.ext zero
      exact ⟨1, ⟨0, by omega⟩, by simp⟩
    obtain ⟨a, b, hb⟩ := zero
    refine ⟨z • F a, b, defined a, mul_ne_zero hz hb, fun v hv => ?_⟩
    have : (of fun _ : Fin r => z • F a) *ᵥ v = 0 :=
      funext fun _ => (smul_dotProduct z (F a) v).trans (smul_eq_zero_of_right z (congrFun hv a))
    rw [← mulVec_mulVec, this, mulVec_zero]
  obtain ⟨a, ha⟩ := exists_ne b
  exact ⟨of fun _ => ξ, fun _ => mem, kills, fun c e => hb (by simpa [ha] using congr($e a b))⟩

theorem exists_keeps_image (hr : 2 ≤ r) (hm : IsProjOver K m) (u : Mat r ℂ ≃ₗ[ℂ] Mat r ℂ) :
    ∃ X, IsOver K X ∧ R.Keeps f X ∧ ∀ c : ℂ, u X ≠ c • 1 := by
  have := Fin.nontrivial_iff_two_le.2 hr
  by_cases! scalar : ∀ c : ℂ, u 1 ≠ c • 1
  · exact ⟨1, isOver_one, by simp [Summand.Keeps], scalar⟩
  obtain ⟨c, hc⟩ := scalar
  have ne : c ≠ 0 := fun e => by simp [e] at hc
  obtain ⟨X, defined, keeps, hX⟩ := h.exists_keeps hr hm
  exact ⟨X, defined, keeps, fun d hd => hX (d / c) (u.injective (by simp [hd, hc, smul_smul, ne]))⟩

omit h in
theorem exists_parameters (h : IsModel (hull S) R f m) (proper : ∃ X, ¬R.Keeps f X) {Z : Mat r ℂ}
    (defined : IsOver (hull S) Z) (keeps : R.Keeps f Z) (hZ : ∀ c : ℂ, Z ≠ c • 1) :
    ∃ T : Finset ℂ, T.card + 2 ≤ r ^ 2 ∧ IsProjOver (hull (S ∪ T)) m := by
  obtain ⟨H, hH, e⟩ := h.exists_filtration
  simp only [Summand.Keeps, e, not_forall] at proper keeps
  obtain ⟨X, v, hv, hX⟩ := proper
  obtain ⟨a, ha⟩ : ∃ a, H a ≠ 0 := by
    contrapose! hX
    simp [show H = 0 from funext hX]
  obtain ⟨b, hb⟩ : ∃ b, (m *ᵥ v) b ≠ 0 := by
    contrapose! hX
    simp [eq_zero_of_mulVec_eq_zero h.isUnit.ne_zero (funext hX)]
  obtain ⟨ρ, hρ⟩ := exists_form (hull S) hb
  rw [← mulVec_mulVec] at hv
  generalize m *ᵥ v = w at hv hρ
  let η : Fin r → ℂ := fun b => ρ (w b)
  have kernel : H *ᵥ η = 0 := funext fun a => by
    simpa [mulVec, dotProduct, form_mul ρ (hH a _)] using congr((ρ ($hv a) : ℂ))
  have kept : H *ᵥ (m * Z * m⁻¹) *ᵥ η = 0 := by
    simpa [Matrix.mul_assoc] using keeps (m⁻¹ *ᵥ η) (by
      rw [mulVec_mulVec, mul_nonsing_inv_cancel_right _ _ h.isUnit, kernel])
  exact exists_parameters_of_relation (η := η) h.isUnit defined hZ (hH a) (fun _ => (ρ _).2) ha
    (Function.ne_iff.2 ⟨b, by simp [η, hρ]⟩) (congrFun kernel a) (congrFun kept a)

end IsModel

end MainClauses.AnabelianReciprocity.ProP.Count.Relations
