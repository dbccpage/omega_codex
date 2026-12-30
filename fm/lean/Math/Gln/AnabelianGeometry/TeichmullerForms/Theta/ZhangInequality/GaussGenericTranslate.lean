import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Main
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.Transcendence
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
open Filter Module Nil Theta.Cube Transfer MomentField

section
variable {K : Type} [Field K] [Algebra Qbar K] {z : Point K} {f g : K} {a b : Qbar}

structure IsUnitValue (z : Point K) (f : K) (a : Qbar) : Prop where
  eq : z f = a
  ne_zero : a ≠ 0

theorem IsUnitValue.mem (h : IsUnitValue z f a) : f ∈ z.ring := z.mem_of_value_ne_zero (h.1 ▸ h.2)

theorem IsUnitValue.mul (h : IsUnitValue z f a) (k : IsUnitValue z g b) : IsUnitValue z (f * g) (a * b) :=
  ⟨by rw [z.value_mul h.mem k.mem, h.1, k.1], mul_ne_zero h.2 k.2⟩

theorem IsUnitValue.inv (h : IsUnitValue z f a) : IsUnitValue z f⁻¹ a⁻¹ := ⟨by simp [h.1], inv_ne_zero h.2⟩

theorem IsUnitValue.div (h : IsUnitValue z f a) (k : IsUnitValue z g b) : IsUnitValue z (f / g) (a / b) := by
  simpa only [div_eq_mul_inv] using h.mul k.inv

end

variable {p : ℕ} [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [FiniteDimensional ℚ_[p] U]
  {Λ : Embedding → Submodule ℚ (Dual ℚ_[p] U)} {ω : Embedding → Curvature p U} {F G : MomentField p U}
  (z : Point (MomentField p U)) {N : U → MomentField p U}

theorem exists_leading_of_linear (hN : IsLinearFamily ⊤ (flat Λ) N) (h0 : ∃ y, N y ≠ 0) :
    ∃ c ≠ 0, ∃ h, HasCurvature Λ 0 h ∧ ∀ᶠ y in conull U, IsUnitValue z (N y / c) (h y) := by
  obtain ⟨ι, _, α, β, -, hβ, hi, rfl⟩ := hN
  obtain ⟨k, hk⟩ : ∃ k, α k ≠ 0 := by contrapose! h0; simp [h0]
  have : Nonempty ι := ⟨k⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun i => z.ring.valuation (α i)
  have hj0 : α j ≠ 0 := fun h => hk (by simpa [h] using hj k)
  have hm (i) : α i / α j ∈ z.ring :=
    z.ring.mem_of_valuation_le_one _ ((map_div₀ ..).trans_le (div_le_one_of_le₀ (hj i) zero_le))
  have h : (fun y => ∑ i, z (α i / α j) * β i y) ∈ flat Λ := fun_sum_mem fun i => fun_mul_mem (const_mem ..) (hβ i)
  refine ⟨_, hj0, _, h, (h.1.eq_zero_or_ne_zero.resolve_left fun h => ?_).mono fun y hy => ⟨?_, hy⟩⟩
  · simpa [hj0] using congrFun (hi _ h) j
  · simp only [Finset.sum_div, smul_div_assoc]
    rw [z.value_sum _ fun i _ => z.smul_mem _ (hm i)]
    simp [mul_comm]

theorem exists_leading {f : U × U → Qbar} (hf : HasCurvature (p := p) ⊤ 0 f)
    (hΛ : ∀ a, HasCurvature Λ 0 fun y => f (a, y)) (hN : ∀ y, IsGerm (N y) fun x => f (x, y))
    (h0 : ∀ᶠ y in conull U, N y ≠ 0) :
    ∃ c ≠ 0, ∃ h, HasCurvature Λ 0 h ∧ ∀ᶠ y in conull U, IsUnitValue z (N y / c) (h y) := by
  obtain ⟨A, B, hA, hB, e⟩ := hf.exists_linearFamily (B := flat Λ) (fun _ h => h.1)
    (fun a b => mem_functions_top ((isFraction_slice hf.1 b).translate a)) fun a => (hΛ a).translate
  replace e := e.mono fun y => (hN y).unique
  obtain ⟨y, h₁, h₂⟩ := (e.and h0).exists
  rw [h₁, div_ne_zero_iff] at h₂
  obtain ⟨c, hc, h, hh, hA⟩ := exists_leading_of_linear z hA ⟨y, h₂.1⟩
  obtain ⟨d, hd, k, hk, hB⟩ := exists_leading_of_linear z hB ⟨y, h₂.2⟩
  refine ⟨c / d, div_ne_zero hc hd, _, (hh.div hk).of_eq (by simp), ?_⟩
  filter_upwards [e, hA, hB] with y e hA hB
  rw [e, div_div_div_comm]
  exact hA.div hB

theorem exists_leading_translate (hG : HasCurvature Λ 0 G) (h0 : G ≠ 0) :
    ∃ c ≠ 0, ∃ h, HasCurvature Λ 0 h ∧ ∀ᶠ y in conull U, IsUnitValue z (G.translate y / c) (h y) :=
  exists_leading z ((hG.comp_top (.coprod .id .id) (·, 0)).of_eq (by simp))
    (fun a => by simpa [add_comm] using hG.translate a) (IsGerm.self G).translate (by simpa)

theorem exists_value_cocycle (hF : HasCurvature Λ ω F) (h0 : F ≠ 0) (a : U) :
    ∃ h, HasCurvature Λ 0 h ∧ ∀ᶠ y in conull U, IsUnitValue z ((F.cocycle a).translate y) (h y) := by
  obtain ⟨c, hc, h, hh, e⟩ := exists_leading_translate z (hF.cocycleField_le (F.cocycle_mem a)) (cocycle_ne_zero h0 a)
  have (n : ℕ) : ∀ᶠ y in conull U, ∃ v, IsUnitValue z ((F.cocycle (n • a)).translate y / c ^ n) v := by
    induction n with
    | zero => exact .of_forall fun y => ⟨1, by simp [cocycle, h0], one_ne_zero⟩
    | succ n ih =>
      filter_upwards [ih, (tendsto_add_conull (n • a)).eventually e] with y ⟨v, hv⟩ e
      use v * h (y + n • a)
      convert hv.mul e using 1
      simp only [translate_cocycle, succ_nsmul, add_assoc, pow_succ]
      field_simp [cocycle_ne_zero h0]
  obtain ⟨n, hn⟩ := F.exists_translate_nsmul a
  obtain ⟨y, _, rfl, hy⟩ := (this (n + 1)).exists
  have hz : IsUnitValue z c (z c) := ⟨rfl, by simpa [cocycle, hn, h0] using hy⟩
  exact ⟨_, (hh.mul (.const (z c))).of_eq (by simp), e.mono fun y e => by simpa [hc] using e.mul hz⟩

variable (Λ F)

def graph : Subalgebra Qbar (F.cocycleField × MomentField p U) where
  carrier := {q | q.2 ∈ flatField Λ ∧ ∀ᶠ y in conull U, q.1.1.translate y ∈ z.ring ∧ z (q.1.1.translate y) = q.2 y}
  add_mem' {q r} h k := ⟨add_mem h.1 k.1, by
    filter_upwards [h.2, k.2, q.2.coe_add r.2] with y h k e using by simp [h, k, e, z.value_add, add_mem]⟩
  mul_mem' {q r} h k := ⟨mul_mem h.1 k.1, by
    filter_upwards [h.2, k.2, q.2.coe_mul r.2] with y h k e using by simp [h, k, e, z.value_mul, mul_mem]⟩
  algebraMap_mem' c := ⟨(flatField Λ).algebraMap_mem c,
    (coe_algebraMap p U c).mono fun y e => by simp [e, z.algebraMap_mem]⟩

def residueField : IntermediateField Qbar (MomentField p U) :=
  ((graph Λ F z).map (.snd ..)).toIntermediateField <| by
    rintro _ ⟨⟨G, H⟩, h, rfl⟩
    obtain rfl | h0 := eq_or_ne H 0
    · exact ⟨_, h, inv_zero.symm⟩
    refine ⟨(G⁻¹, H⁻¹), ⟨inv_mem h.1, ?_⟩, rfl⟩
    filter_upwards [h.2, MomentField.ne_zero_iff.1 h0, H.coe_inv] with y h h0 e
    simpa [e, h.2] using z.inv_mem (h.2.trans_ne h0)

variable {Λ F z}

theorem trdeg_residueField (hF : HasCurvature Λ ω F) (hG : G ∈ F.cocycleField)
    (h : ¬∀ᶠ y in conull U, G.translate y ∈ z.ring) :
    Algebra.trdeg Qbar (residueField Λ F z) + 1 ≤ Algebra.trdeg Qbar F.cocycleField := by
  have h0 : G ≠ 0 := by rintro rfl; simp at h
  obtain ⟨c, hc, v, -, e⟩ := exists_leading_translate z (hF.cocycleField_le hG) h0
  have hz : c ∉ z.ring := fun hz => h (e.mono fun y e => by simpa [hc] using mul_mem e.mem hz)
  have hz' := (z.ring.mem_or_inv_mem c).resolve_left hz
  have hm : (⟨G⁻¹, inv_mem hG⟩, 0) ∈ graph Λ F z := ⟨zero_mem _, by
    filter_upwards [e, coe_zero p U] with y e h
    rw [show G⁻¹.translate y = (G.translate y / c)⁻¹ * c⁻¹ by rw [← mul_inv, div_mul_cancel₀ _ hc, map_inv₀],
      z.value_mul e.inv.mem hz']
    exact ⟨mul_mem e.inv.mem hz', by simp [h, z.value_of_notMem hz]⟩⟩
  let i := (AlgHom.fst ..).comp (graph Λ F z).val
  have hi : Function.Injective i := fun q r (h : q.1.1 = r.1.1) => Subtype.ext <| Prod.ext h <|
    MomentField.ext ((q.2.2.and r.2.2).mono fun y k => by rw [← k.1.2, h, k.2.2])
  have := hi.isDomain
  exact (trdeg_add_one_le (B := residueField Λ F z) ((AlgHom.snd ..).subalgebraMap (graph Λ F z))
    (AlgHom.subalgebraMap_surjective _ _) (a := ⟨_, hm⟩) (fun h => inv_ne_zero h0 (congrArg (·.1.1.1) h)) rfl).trans
    (trdeg_le_of_injective i hi)

theorem translate_mem_functions {h : U → Qbar} (hG : G ∈ F.cocycleField) (hh : HasCurvature Λ 0 h)
    (e : ∀ᶠ y in conull U, IsUnitValue z (G.translate y) (h y)) (a : U) :
    (fun y => h (y + a)) ∈ functions (residueField Λ F z) := by
  obtain ⟨hf, H, -, hH⟩ := mem_functions_top (hh.1.translate a)
  refine ⟨hf, H, ⟨(⟨_, translate_mem_cocycleField hG a⟩, H), ⟨hH.hasCurvature (hh.translate a), ?_⟩, rfl⟩, hH⟩
  filter_upwards [hH.eq, (tendsto_add_conull a).eventually e] with y hH e using by simp [hH, e.1, e.mem]

theorem double_mem_functions {h : U → Qbar} {L : IntermediateField Qbar (MomentField p U)} (hh : HasCurvature Λ 0 h)
    (hL : ∀ a, (fun y => h (y + a)) ∈ functions L) : (fun y => h (y + y)) ∈ functions L :=
  let ⟨_, hN, _, hD, e⟩ := comp_add_mem_ratios (S := functions L) hh.1 hh.hasAdditionTheorem .id .id
    (fun y => ⟨(1 / 2 : ℚ_[p]) • y, by simp; module⟩) hL hL
  mem_functions_congr (div_mem_functions hN hD) (hh.1.comp (.id + .id)) (e.mono fun _ h => h.2)

variable (z) in
theorem exists_leading_double (hF : HasCurvature Λ ω F) (h0 : F ≠ 0) : ∃ c ≠ 0, ∃ P, HasCurvature Λ (ω + ω) P ∧
    ∀ᶠ y in conull U, IsUnitValue z ((F.cocycle y).cocycle y / c) (P y) := by
  let x := LinearMap.fst ℚ_[p] U U
  let y := LinearMap.snd ℚ_[p] U U
  have hx (φ h) := hF.comp_top φ (·, (0 : U)) h
  have hxy := hx (x + y) add_zero
  have hy := hF.comp_top y (0, ·) fun _ => rfl
  have hf : HasCurvature (p := p) ⊤ 0 fun q : U × U =>
      F (q.1 + q.2 + q.2) / F (q.1 + q.2) / (F (q.1 + q.2) / F q.1) * (F q.2 * F q.2)⁻¹ :=
    ((((hx (x + y + y) (by simp [x, y])).div hxy).div (hxy.div (hx x fun _ => rfl))).mul (hy.mul hy).inv).of_eq fun σ => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Nil.pull, cross_add_left, cross_add_right]
      abel
  have hF0 := MomentField.ne_zero_iff.1 h0
  obtain ⟨c, hc, h, hh, e⟩ := exists_leading (Λ := Λ) z hf (fun a => by
      have ha := hF.translate a
      simp only [add_assoc a]
      simp only [add_comm a]
      refine ((((ha.comp (.id + .id) (fun y => ⟨(1 / 2 : ℚ_[p]) • y, by simp; module⟩) fun σ ξ h => by
        simpa [LinearMap.comp_add] using add_mem h h).div ha).div (ha.div (.const _))).mul (hF.mul hF).inv).of_eq ?_
      simp [Nil.pull, cross_add_left, cross_add_right, cross_id, ← add_assoc])
    (fun y => (((IsGerm.self F).cocycle y).cocycle y).smul (F y * F y)⁻¹)
    (hF0.mono fun y h => smul_ne_zero (by simpa) (cocycle_ne_zero (cocycle_ne_zero h0 y) y))
  refine ⟨c, hc, _, ((hF.mul hF).mul hh).of_eq (by simp), (e.and hF0).mono fun y ⟨e, h⟩ => ⟨?_, by simp [h, e.2]⟩⟩
  rw [← e.1, smul_div_assoc, z.value_smul, mul_inv_cancel_left₀ (mul_ne_zero h h)]

variable (z) in
theorem exists_mem_residueField (hF : HasCurvature Λ ω F) (h0 : F ≠ 0) : ∃ P, HasCurvature Λ (ω + ω) P ∧
    (∀ᶠ y in conull U, P y ≠ 0) ∧ ∀ a, (fun y => P (y + a) / P y) ∈ functions (residueField Λ F z) := by
  obtain ⟨c, hc, P, hP, e⟩ := exists_leading_double z hF h0
  choose h hh hv using exists_value_cocycle z hF h0
  have hL (a) := translate_mem_functions (F.cocycle_mem a) (hh a) (hv a)
  refine ⟨P, hP, e.mono fun _ e => e.2, fun a => mem_functions_congr (div_mem_functions
    (double_mem_functions (hh _) (hL (a + a))) (fun_mul_mem (hL a 0) (hL a 0))) ((hP.1.translate a).div hP.1) ?_⟩
  filter_upwards [e, (tendsto_add_conull a).eventually e, hv a, (tendsto_conull (fun y : U => y + y)
    (fun y => ⟨(1 / 2 : ℚ_[p]) • y, by module⟩) fun _ _ => add_add_add_comm ..).eventually (hv (a + a))] with y e e' h₁ h₂
  rw [add_zero, ← (e'.div e).1, ← (h₂.div (h₁.mul h₁)).1]
  refine congrArg z ?_
  simp only [cocycle_cocycle, translate_cocycle, add_add_add_comm y a]
  field_simp [cocycle_ne_zero h0]

end MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
