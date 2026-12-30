import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Curvature
import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Field
import Gln.AnabelianGeometry.TeichmullerForms.Theta.ZhangInequality.Height

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
open Filter MeasureTheory Nil Topology Theta.Cube Matrix

variable {p : ℕ} [Fact p.Prime] {U V : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [FiniteDimensional ℚ_[p] U] [FiniteDimensional ℚ_[p] V]

variable (Δ : U →ₗ[ℚ_[p]] V)

omit [FiniteDimensional ℚ_[p] U] in
theorem exists_periodic_prod {e : V → Qbar} (he : IsFraction p e) {X : Set U} (hX : X.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → U),
      ∀ x ∈ X, ∀ v, ∏ i, e (v + Δ (a i) + Δ x) = ∏ i, e (v + Δ (a i)) := by
  induction X, hX using Set.Finite.induction_on with
  | empty => exact ⟨Unit, inferInstance, inferInstance, 0, by simp⟩
  | @insert x X _ _ ih =>
    obtain ⟨ι, _, _, a, h⟩ := ih
    obtain ⟨n, hn⟩ := he.exists_periodic_nsmul (Δ x)
    refine ⟨ι × Fin (n + 1), inferInstance, inferInstance, fun i => a i.1 + i.2.1 • x,
      Set.forall_mem_insert.2 ⟨fun v => ?_, fun y hy v => ?_⟩⟩
    · simp only [Fintype.prod_prod_type, map_add, map_nsmul, ← add_assoc v, add_assoc (v + _), ← succ_nsmul]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ, Fin.val_last, hn, mul_comm]
      simp
    · simp only [Fintype.prod_prod_type_right, add_comm (a _), map_add, ← add_assoc, h y hy]

def regular : Subalgebra Qbar (V × U → Qbar) where
  carrier := {f | ∃ d e m, IsMoment p d ∧ IsMoment p e ∧ IsMoment p m ∧ (∀ᶠ x in conull U, d x ≠ 0) ∧
    (∀ᶠ v in conull V, e v ≠ 0) ∧ ∀ᶠ z in conull _, d z.2 * f z * (e z.1 * e (z.1 + Δ z.2)) = m z}
  add_mem' := by
    rintro f g ⟨d, e, m, hd, he, hm, h₁, h₂, h⟩ ⟨d', e', m', hd', he', hm', k₁, k₂, k⟩
    have H {d : U → Qbar} {e : V → Qbar} (hd : IsMoment p d) (he : IsMoment p e) :
        IsMoment p fun z : V × U => d z.2 * (e z.1 * e (z.1 + Δ z.2)) :=
      (hd.comp (.snd _ V U)).mul ((he.comp (.fst _ V U)).mul (he.comp (.coprod .id Δ)))
    exact ⟨_, _, _, hd.mul hd', he.mul he', (hm.mul (H hd' he')).add (hm'.mul (H hd he)), by simp [h₁, k₁],
      by simp [h₂, k₂], (h.and k).mono fun z h => by simp only [← h.1, ← h.2, Pi.add_apply]; ring⟩
  mul_mem' := by
    rintro f g ⟨d, e, m, hd, he, hm, h₁, h₂, h⟩ ⟨d', e', m', hd', he', hm', k₁, k₂, k⟩
    exact ⟨_, _, _, hd.mul hd', he.mul he', hm.mul hm', by simp [h₁, k₁],
      by simp [h₂, k₂], (h.and k).mono fun z h => by simp only [← h.1, ← h.2, Pi.mul_apply]; ring⟩
  algebraMap_mem' c := ⟨_, _, _, isMoment_const p 1, isMoment_const p 1, isMoment_const p c, by simp⟩

theorem snd_mem_regular {f : U → Qbar} (hf : IsFraction p f) : (fun z => f z.2) ∈ regular Δ := by
  obtain ⟨N, D, hN, hD, h⟩ := hf.exists_eq_div
  exact ⟨_, _, _, hD, isMoment_const p 1, hN.comp (.snd _ V U), h.mono fun _ h => h.1, by simp,
    (tendsto_snd_conull.eventually h).mono fun z h => by simp [h, mul_div_cancel₀]⟩

theorem fst_mem_regular {f : V → Qbar} (hf : IsFraction p f) : (fun z => f z.1) ∈ regular Δ := by
  obtain ⟨N, D, hN, hD, h⟩ := hf.exists_eq_div
  exact ⟨_, _, _, isMoment_const p 1, hD, (hN.comp (.fst _ V U)).mul (hD.comp (.coprod .id Δ)), by simp,
    h.mono fun _ h => h.1, (tendsto_fst_conull.eventually h).mono fun z h => by simp [h, ← mul_assoc]⟩

theorem add_mem_regular {f : V → Qbar} (hf : IsFraction p f) : (fun z => f (z.1 + Δ z.2)) ∈ regular Δ := by
  obtain ⟨N, D, hN, hD, h⟩ := hf.exists_eq_div
  exact ⟨_, _, _, isMoment_const p 1, hD, (hD.comp (.fst _ V U)).mul (hN.comp (.coprod .id Δ)), by simp,
    h.mono fun _ h => h.1, ((tendsto_conull (fun z : V × U => z.1 + Δ z.2) fun v => ⟨(v, 0), by simp⟩).eventually
      h).mono fun z h => by simp [h, mul_left_comm _ (D z.1)]⟩

variable {Δ}

theorem mem_regular_congr {f g : V × U → Qbar} (hf : f ∈ regular Δ) (h : ∀ᶠ z in conull _, g z = f z) :
    g ∈ regular Δ :=
  let ⟨d, e, m, hd, he, hm, h₁, h₂, k⟩ := hf
  ⟨d, e, m, hd, he, hm, h₁, h₂, (h.and k).mono fun _ h => h.1 ▸ h.2⟩

variable (p) in
def HasBoundedSlices (s : U × U → Qbar) : Prop :=
  ∃ d, IsFraction p d ∧ (∀ᶠ x in conull U, d x ≠ 0) ∧ ∃ C, ∃ Z ∈ conull U, ∀ X ⊆ Z, X.Finite →
    ∀ᶠ y in conull U, HeightLE ((fun x => d x * s (y, x)) '' X) C

theorem hasBoundedSlices_of_regular {s : U × U → Qbar} (hs : IsFraction p s) (π : V →ₗ[ℚ_[p]] U)
    (hπ : Function.Surjective π) (hΔ : ∀ x, π (Δ x) = 0) (h : (fun z => s (π z.1, z.2)) ∈ regular Δ) :
    HasBoundedSlices p s := by
  obtain ⟨d, e, m, hd, he, hm, h₁, h₂, h⟩ := h
  obtain ⟨c, hc, hw⟩ := hm.height
  have hC : HeightLE (Set.range m) _ := ⟨c, hc, le_rfl, by simpa only [Set.forall_mem_range] using hw⟩
  refine ⟨d, hd.isFraction, h₁, ∫ w, c w, _, slices_eq (by
    exact ((hd.comp (.snd _ V U)).isFraction.mul (hs.comp (π.prodMap .id))).mul
      ((he.comp (.fst _ V U)).mul (he.comp (.coprod .id Δ))).isFraction) hm.isFraction h, fun X hXZ hX => ?_⟩
  obtain ⟨ι, _, _, a, ha⟩ := exists_periodic_prod Δ he.isFraction hX
  rw [← map_conull π.toAddMonoidHom hπ, eventually_map]
  filter_upwards [eventually_all.2 fun i => (tendsto_add_conull (Δ (a i))).eventually
    (h₂.and (hX.eventually_all.2 hXZ))] with v hv
  have h0 : ∏ i, e (v + Δ (a i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (hv i).1
  exact hC.of_prod (mul_ne_zero h0 h0) <| Set.forall_mem_image.2 fun x hx =>
    ⟨fun i => e (v + Δ (a i)) * e (v + Δ (a i) + Δ x), by rw [Finset.prod_mul_distrib, ha x hx],
      fun i => ⟨_, ((hv i).2 x hx).symm.trans (by simp [hΔ])⟩⟩

theorem isFraction_inv_apply {ι : Type} [Fintype ι] [DecidableEq ι] {B : U → Matrix ι ι Qbar}
    (h : ∀ i j, IsFraction p (B · i j)) (i j : ι) : IsFraction p fun y => (B y)⁻¹ i j := by
  simp only [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  exact (IsFraction.det h).inv.mul (.det fun k l => by by_cases hk : k = j <;> simp [hk, h, isFraction_const])

theorem mem_regular_of_sum {ι : Type} [Fintype ι] {β : ι → U → Qbar} (hβ : ∀ i, IsFraction p (β i))
    (hi : ∀ q : ι → Qbar, (∀ᶠ y in conull U, ∑ i, q i * β i y = 0) → q = 0) (b : V →ₗ[ℚ_[p]] ι → U)
    (hb : Function.Surjective b) (s : V × U → ι → Qbar) (h : ∀ j, (fun z => ∑ i, s z i * β i (b z.1 j)) ∈ regular Δ)
    (i : ι) : (s · i) ∈ regular Δ := by
  classical
  let B (b : ι → U) := of fun i j => β i (b j)
  have hB : ∀ᶠ b in conull _, (B b).det ≠ 0 := not_frequently.1 fun h =>
    let ⟨q, h₁, h₂⟩ := IsFraction.exists_relation_of_det hβ h; h₁ (hi q h₂)
  have k := isFraction_inv_apply (p := p) (B := B) fun i j => (hβ i).comp (V := ι → U) (.proj j)
  have k (j) := fun_mul_mem (h j) (fst_mem_regular Δ ((k j i).comp b))
  refine mem_regular_congr (fun_sum_mem k) ?_
  filter_upwards [tendsto_fst_conull.eventually ((tendsto_conull b hb).eventually hB)] with z hz
  change _ = (s z ᵥ* B (b z.1) ᵥ* (B (b z.1))⁻¹) i
  rw [vecMul_vecMul, mul_nonsing_inv _ hz.isUnit, vecMul_one]

variable {P : U → Qbar} {A : Subalgebra Qbar (U → Qbar)} (hf : ∀ f ∈ A, IsFraction p f)
include hf

theorem mul_numerator_mem_regular (hP : IsFraction p P) {D} (hD : D ∈ tensor (tensor A A) A) (y b : V →ₗ[ℚ_[p]] U)
    (hy : ∀ x, y (Δ x) = 0) (hb : ∀ x, b (Δ x) = x) {g : V × U → Qbar}
    (h : ∀ᶠ z in conull (V × U), cube P (y z.1) z.2 (b z.1) ≠ 0 ∧
      g z = P (y z.1 + z.2) * (cube P (y z.1) z.2 (b z.1) * D ((y z.1, z.2), b z.1))) : g ∈ regular Δ := by
  have k (y : V →ₗ[ℚ_[p]] U) (f) (h : f ∈ A) := fst_mem_regular Δ ((hf f h).comp y)
  have k' (n) (hn : n ∈ tensor A A) := comp_mem_of_mem_tensor (S := regular Δ) hn (fun z => y z.1) Prod.snd (k y)
    fun f h => snd_mem_regular Δ (hf f h)
  have hD := comp_mem_of_mem_tensor (S := regular Δ) hD (fun z => (y z.1, z.2)) (fun z => b z.1) k' (k b)
  have hq := (hP.comp (y + b)).div (hP.comp b)
  have := fun_mul_mem (fun_mul_mem (fun_mul_mem (add_mem_regular Δ hq) (fst_mem_regular Δ ((hP.comp y).div hq)))
    (snd_mem_regular Δ hP)) hD
  refine mem_regular_congr this (h.mono fun z ⟨h₁, h₂⟩ => ?_)
  have := left_ne_zero_of_mul (left_ne_zero_of_mul (div_ne_zero_iff.1 h₁).2)
  simp only [h₂, cube, LinearMap.add_apply, y.map_add, b.map_add, hy, hb, add_zero, add_comm (b z.1), ← add_assoc]
  field_simp

theorem exists_hasBoundedSlices {Λ ω} (hP : HasCurvature (p := p) Λ ω P) (h0 : ∀ᶠ y in conull U, P y ≠ 0)
    (hA : ∀ a b c, (fun x => cube P (x + c) a b) ∈ A) :
    ∃ n ∈ tensor A A, (∀ᶠ z in conull _, n z ≠ 0) ∧ HasBoundedSlices p fun z => P (z.1 + z.2) * n z := by
  obtain ⟨N, hN, D, hD, h⟩ := hP.cube_mem_ratios hA
  obtain ⟨ι, _, n, β, hn, hβ, hi, hN⟩ := exists_independent hN (conull U)
  have hn' (i) := isFraction_of_mem_tensor hf hf _ (hn i)
  have key : ∀ᶠ z in conull ((U × U) × U), cube P z.1.1 z.1.2 z.2 * D z ≠ 0 ∧
      ∑ i, n i z.1 * β i z.2 = cube P z.1.1 z.1.2 z.2 * D z := by
    filter_upwards [h, tendsto_snd_conull.eventually hN, eventually_cube_ne_zero h0] with z h hN h0
    exact ⟨mul_ne_zero h0 h.1, (hN z.1).symm.trans ((eq_div_iff h.1).1 h.2).symm⟩
  obtain ⟨i, hi0⟩ : ∃ i, ∀ᶠ z in conull _, n i z ≠ 0 := by
    by_contra H
    obtain ⟨z, h, k⟩ := (key.and (tendsto_fst_conull.eventually (eventually_all.2 fun i =>
      (hn' i).eq_zero_or_ne_zero.resolve_right fun h => H ⟨i, h⟩))).exists
    exact h.1 (by simp [← h.2, k])
  let Δ : U →ₗ[ℚ_[p]] (ι → U) × U := .prod (.pi fun _ => .id) 0
  refine ⟨n i, hn i, hi0, hasBoundedSlices_of_regular (Δ := Δ) ((hP.1.comp (.coprod .id .id)).mul (hn' i))
    (.snd _ (ι → U) U) Prod.snd_surjective (fun _ => rfl) ?_⟩
  refine mem_regular_of_sum (Δ := Δ) (β := β) (fun i => hf _ (hβ i)) hi (.fst _ (ι → U) U) Prod.fst_surjective
    (fun z i => P (z.1.2 + z.2) * n i (z.1.2, z.2)) (fun j => ?_) i
  refine mul_numerator_mem_regular (Δ := Δ) hf hP.1 hD (.snd _ (ι → U) U) (LinearMap.proj j ∘ₗ .fst _ (ι → U) U)
    (fun _ => rfl) (fun _ => rfl) ?_
  filter_upwards [(tendsto_conull (fun z : ((ι → U) × U) × U => ((z.1.2, z.2), z.1.1 j))
    fun z => ⟨((fun _ => z.2, z.1.1), z.1.2), rfl⟩).eventually key] with z ⟨h₁, h₂⟩
  exact ⟨left_ne_zero_of_mul h₁, by simp [mul_assoc, ← Finset.mul_sum, h₂]⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Zhang
