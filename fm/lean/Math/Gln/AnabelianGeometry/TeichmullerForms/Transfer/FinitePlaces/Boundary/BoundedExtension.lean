import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Boundary.Matrices
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.PointwiseBrianconSkoda
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Duality
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Extension
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.MeanValue

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
open Filter
open scoped Pointwise

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}
variable {Ω : Type} [Field Ω] [Algebra Qbar Ω] [Algebra W Ω] [IsScalarTower Qbar W Ω] [IsAlgClosure W Ω]
  [Algebra.EssFiniteType Qbar W]
variable (C : Coordinates W d)

omit [Algebra.EssFiniteType Qbar W] in
theorem gauss_smul {x : Fin d → W} {w : AbsoluteValue W ℝ} (hw : IsGauss v x w) (c : Qbar) (b : W) :
    w (c • b) = v c * w b := by
  have h : ∀ α, v ((MvPolynomial.C c : MvPolynomial (Fin d) Qbar).coeff α) ≤ v c := fun α => by
    rw [MvPolynomial.coeff_C]; split_ifs <;> simp
  rw [Algebra.smul_def, map_mul, ← MvPolynomial.aeval_C x, hw.apply_aeval]
  exact congrArg (· * _) (le_antisymm (ciSup_le h) (le_ciSup_of_le ⟨_, Set.forall_mem_range.2 h⟩ 0 (by simp)))

omit [IsAlgClosure W Ω] [Algebra.EssFiniteType Qbar W] in
theorem coe_mem_integers {x : Fin d → W} {b : W} (hb : b ∈ integers v x) :
    algebraMap W Ω b ∈ integers v (algebraMap W Ω ∘ x) := by
  have hle : polynomials v x ≤ (polynomials v (algebraMap W Ω ∘ x)).comap (algebraMap W Ω) := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    exacts [Subring.subset_closure (.inl ⟨c, hc, IsScalarTower.algebraMap_apply _ _ _ _⟩),
      Subring.subset_closure (.inr ⟨i, rfl⟩)]
  exact IsIntegral.map_of_comp_eq (R := polynomials v x) (T := polynomials v (algebraMap W Ω ∘ x))
    ((algebraMap W Ω).restrict _ _ fun _ h => hle h) (algebraMap W Ω) rfl hb

theorem eventually_gaussLE {R : ℝ} (hR : TraceBound v C.x Ω R) {β : Ω}
    (hβ : β ∈ integers v (algebraMap W Ω ∘ C.x)) : ∀ᶠ ρ in traces v C.x Ω 0, GaussLE v C.x R (ρ β) := by
  obtain ⟨C', hC', -⟩ := exists_coordinates_extend C Ω
  obtain ⟨m, hm⟩ := (mem_regular_iff C').1 (hC' ▸ mem_regular_of_mem_integers hβ)
  simpa using (tendsto_comp_mulLeft C hβ (hC' ▸ hm) 0).eventually (hR _)

variable (v) in
abbrev kaehlerForms : Submodule (integers v C.x) W :=
  .span _ (C.jacobian '' {y | ∀ i, y i ∈ integers v C.x})

variable (hsm : Algebra.Smooth Qbar (regular C.x))
include hsm

theorem mul_mem_dual {b δ : W} (hb : b ∈ regular C.x) (hδ : δ ∈ traceDual C.x) : b * δ ∈ traceDual C.x := by
  rw [mem_traceDual_iff_mem_span C hsm] at hδ ⊢
  exact Submodule.smul_mem _ (⟨b, hb⟩ : regular C.x) hδ

theorem mem_dual_of_mem_kaehlerForms {κ : W} (hκ : κ ∈ kaehlerForms v C) : κ ∈ traceDual C.x := by
  induction hκ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y, hy, rfl⟩ := h
    exact (mem_traceDual_iff_mem_span C hsm).2
      (Submodule.subset_span ⟨y, fun i => mem_regular_of_mem_integers (hy i), rfl⟩)
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul b _ _ h => exact mul_mem_dual C hsm (mem_regular_of_mem_integers b.2) h

variable (hv : IsAbove v ℓ) {z : Point W} (hz : ∀ i, C.x i ∈ z.ring ∧ z (C.x i) = 0) {N : Submodule Qbar W}
  (hN : ∀ i, ∀ δ ∈ traceDual C.x, C.x i * δ ∈ N)
include hv hz hN

theorem frequently_sub_mem {κ : W} (hκ : κ ∈ kaehlerForms v C) :
    ∃ᶠ ρ in traces v C.x Ω 0, ∀ b ∈ regular C.x, b * (ρ 1 - ℓ * κ) ∈ N := by
  have hℓ : v ℓ < 1 := hv.apply_eq ▸ inv_lt_one_of_one_lt₀ (mod_cast hv.prime.one_lt)
  refine (frequently_kaehler (Ω := Ω) C hv (z := z) (fun i => ⟨(hz i).1, by simp [(hz i).2]⟩) hκ hℓ).mp ?_
  filter_upwards [(eventually_mem_traceDual (Ω := Ω) C hv (one_mem _)).filter_mono inf_le_left]
    with ρ hρ h b hb
  obtain ⟨η, hη, e⟩ := exists_eq_sum_of_residue_eq_zero C hsm hz
    (sub_mem hρ (Submodule.smul_mem _ _ (mem_dual_of_mem_kaehlerForms C hsm hκ))) h
  rw [Algebra.smul_def, map_natCast] at e
  rw [e, Finset.mul_sum]
  exact sum_mem fun i _ => by rw [mul_left_comm]; exact hN i _ (mul_mem_dual C hsm hb (hη i))

variable {h : W} (hh : h ∈ regular C.x) {σ : Ω} (hσ : σ ∈ integers v (algebraMap W Ω ∘ C.x)) {n : ℕ}
  {m : Fin n → W} (hm : ∀ k, ∀ δ ∈ traceDual C.x, m k * δ ∈ N) {q : Fin n → Ω}
  (hq : ∀ k, q k ∈ regular (algebraMap W Ω ∘ C.x)) (he : algebraMap W Ω h = σ + ∑ k, m k • q k)
include hh hσ hm hq he

theorem exists_kaehlerForm {ι : Type} [Fintype ι] {R : ℝ} (hR : TraceBound v C.x Ω R) {ν g : W}
    (hν : ∀ δ ∈ traceDual C.x, GaussLE v C.x R δ → ν * δ ∈ integers v C.x) (hg : g ∈ integers v C.x)
    {η : ι → W} (hη : ∀ i, η i ∈ kaehlerForms v C) {b : ι → Ω}
    (hb : ∀ i, b i ∈ integers v (algebraMap W Ω ∘ C.x)) (e : algebraMap W Ω g = ∑ i, (ν * η i) • b i)
    (i₀ : ι) {c : W} (hc : c ∈ regular C.x) (hi₀ : ν * (c * η i₀) ∈ integers v C.x) :
    ∃ κ ∈ kaehlerForms v C, (ℓ * g) ^ Fintype.card ι * (g * h * (c * η i₀)) - κ ∈ N := by
  have hreg : ∀ {f : W}, f ∈ integers v C.x → f ∈ regular C.x := mem_regular_of_mem_integers
  let N' : Submodule (integers v C.x) W :=
    { carrier := {f | ∀ a ∈ regular C.x, a * f ∈ N}
      zero_mem' := by simp
      add_mem' := fun hf hf' a ha => by rw [mul_add]; exact add_mem (hf a ha) (hf' a ha)
      smul_mem' := fun r f hf a ha => by
        rw [Subring.smul_def, smul_eq_mul, ← mul_assoc]; exact hf _ (mul_mem ha (hreg r.2)) }
  have hN' : ∀ {a f}, a ∈ regular C.x → f ∈ N' → a * f ∈ N' := fun ha hf a' ha' => by
    rw [← mul_assoc]; exact hf _ (mul_mem ha' ha)
  have hdual : ∀ {β : Ω}, β ∈ regular (algebraMap W Ω ∘ C.x) →
      ∀ᶠ ρ in traces v C.x Ω 0, ρ β ∈ traceDual C.x :=
    fun hβ => (eventually_mem_traceDual C hv hβ).filter_mono inf_le_left
  have hint : ∀ {β : Ω}, β ∈ integers v (algebraMap W Ω ∘ C.x) →
      ∀ᶠ ρ in traces v C.x Ω 0, ν * ρ β ∈ integers v C.x := fun hβ =>
    ((hdual (mem_regular_of_mem_integers hβ)).and (eventually_gaussLE C hR hβ)).mono fun _ h => hν _ h.1 h.2
  choose ρ hρ hρ' using fun i => ((frequently_sub_mem (Ω := Ω) C hsm hv hz hN (hη i)).and_eventually
    (eventually_all.2 fun k => (hint (hb k)).and
      ((eventually_all.2 fun l => hint (mul_mem (hb l) (mul_mem hσ (hb k)))).and
        (eventually_all.2 fun l => hdual (mul_mem (hq l) (mem_regular_of_mem_integers (hb k))))))).exists
  have key : ∀ i β, g * ρ i β = ∑ l, ν * ρ i (b l * β) * η l := fun i β => by
    rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, e, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul]; ring
  obtain ⟨D, hD, hDN⟩ := exists_pow_sub_smul_mem N'
    ((kaehlerForms v C ⊔ N').comap (LinearMap.toSpanSingleton _ _ (g * h * (c * η i₀)))) η
    ⟨ℓ * g, mul_mem (natCast_mem _ _) hg⟩ (fun i k => ⟨_, (hρ' i k).1⟩) (fun i k => by
      have e₁ : h * ρ i (b k) = ρ i (σ * b k) + ∑ l, m l * ρ i (q l * b k) := by
        rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, he]
        simp [add_mul, Finset.sum_mul]
      have h₁ : g * (h * ρ i (b k)) ∈ kaehlerForms v C ⊔ N' := by
        rw [e₁, mul_add, key]
        refine Submodule.add_mem_sup (sum_mem fun l _ => ?_) (hN' (hreg hg) (sum_mem fun l _ a ha => ?_))
        · exact Submodule.smul_mem _ (⟨_, (hρ' i k).2.1 l⟩ : integers v C.x) (hη l)
        · rw [mul_left_comm]; exact hm l _ (mul_mem_dual C hsm ha ((hρ' i k).2.2 l))
      rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
      convert Submodule.smul_mem _ (⟨_, hi₀⟩ : integers v C.x) h₁ using 1
      simp only [Subring.smul_def, smul_eq_mul]
      ring) fun i => by
      have e₁ := key i 1
      simp only [mul_one] at e₁
      convert neg_mem (hN' (hreg hg) (hρ i)) using 1
      simp only [Subring.smul_def, smul_eq_mul, ← e₁]
      ring
  obtain ⟨κ, hκ, f, hf, e₁⟩ := Submodule.mem_sup.1 hD
  refine ⟨κ, hκ, ?_⟩
  convert add_mem (hf 1 (one_mem _)) (hDN i₀ _ (mul_mem (mul_mem (hreg hg) hh) hc)) using 1
  simp only [LinearMap.toSpanSingleton_apply, Subring.smul_def, smul_eq_mul] at e₁ ⊢
  push_cast at e₁
  linear_combination -e₁

theorem exists_extension {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hrad : ∀ w, IsGauss v C.x w → ∀ b, HasRadius C w r b) {c : Qbar} (hc : c ≠ 0) (hcr : v c < r ^ d) {ν g : W}
    (hν : ∀ δ ∈ traceDual C.x, ν * δ ∈ regular C.x) (hν₁ : GaussLE v C.x 1 ν) (hg : g ∈ integers v C.x)
    {y : ι → Fin d → W} (hy : ∀ i k, y i k ∈ integers v C.x)
    (hle : ∀ z : Point W, InPolydisc v C.x 1 z → z g ≠ 0 →
      ∃ i, v (z g) ≤ v (z (c • ν * C.jacobian (y i))))
    {θ : W} (hθ : θ ∈ kaehlerForms v C) (hνθ : ν * θ ∈ integers v C.x) :
    ∃ δ ∈ traceDual C.x, PoleLE C.x 1 δ ∧ GaussLE v C.x 1 δ ∧
      (ℓ * ((ℓ * g) ^ (Fintype.card ι + 1) * (ν * θ))) ^ (Fintype.card ι + 2) * h * θ - δ ∈ N := by
  have hvc := v.pos hc
  have hR := traceBound_of_radius (Ω := Ω) C hv hr hr₁ hrad (R := (v c)⁻¹) ((one_lt_inv_mul₀ hvc).2 hcr)
  have exists_pow_mul_mem₂ : ∀ δ, GaussLE v C.x (v c)⁻¹ δ → GaussLE v C.x 1 (c • δ) := fun δ hδ w hw => by
    rw [gauss_smul hw, ← le_div_iff₀' hvc, one_div]; exact hδ w hw
  have hν' : ∀ δ ∈ traceDual C.x, GaussLE v C.x (v c)⁻¹ δ → c • ν * δ ∈ integers v C.x := fun δ hδ h₁ => by
    rw [smul_mul_assoc, ← mul_smul_comm, mem_integers_iff C hv]
    exact ⟨hν _ (Submodule.smul_mem _ _ hδ), fun w hw => by
      rw [map_mul]; exact mul_le_one₀ (hν₁ w hw) (w.nonneg _) (exists_pow_mul_mem₂ δ h₁ w hw)⟩
  have hJ : ∀ i, C.jacobian (y i) ∈ kaehlerForms v C := fun i => Submodule.subset_span ⟨y i, hy i, rfl⟩
  obtain ⟨b, b₀, hb, hb₀, e⟩ := corona C Ω hv (fun i => hν' _ (mem_dual_of_mem_kaehlerForms C hsm (hJ i))
    fun w hw => by
      refine (abv_det_le hw.isNonarchimedean (c := r⁻¹) (by positivity) fun k l => ?_).trans
        (by rw [inv_pow]; gcongr)
      have h₁ := (HasRadius.le C hw.isNonarchimedean hr (hrad w hw (y i l)) (hrad w hw _) (.single k 1)).trans
        (((mem_integers_iff C hv).1 (hy i l)).2 w hw)
      rw [← one_div, le_div_iff₀ hr]
      simpa [taylorCoeff_single] using h₁) hg hle hc
  have hc' : algebraMap Qbar W c ≠ 0 := (map_ne_zero _).2 hc
  have hνθ' : algebraMap W Ω (ν * θ) ∈ integers v (algebraMap W Ω ∘ C.x) := coe_mem_integers hνθ
  obtain ⟨κ, hκ, h₁⟩ := exists_kaehlerForm C hsm hv hz hN hh hσ hm hq he (ι := Option ι) hR hν'
    (mul_mem (pow_mem (mul_mem (natCast_mem _ ℓ) hg) (Fintype.card ι + 1)) hνθ)
    (η := fun i => i.elim θ fun i => C.jacobian (y i)) (fun i => i.rec hθ hJ)
    (b := fun i => i.elim b₀ fun i => b i * algebraMap W Ω (ν * θ))
    (fun i => i.rec hb₀ fun i => mul_mem (hb i) hνθ') (by
      rw [map_mul, e, Fintype.sum_option, add_mul, add_comm, Finset.sum_mul]
      congr 1
      · simp only [Option.elim, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]; ring
      · exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _) none (algebraMap_mem _ c⁻¹) (by
      convert hνθ using 1
      simp only [Option.elim, Algebra.smul_def, map_inv₀]
      field_simp)
  obtain ⟨ρ, hρ, h₂, h₃, h₄⟩ := ((frequently_sub_mem (Ω := Ω) C hsm hv hz hN hκ).and_eventually
    (((eventually_mem_traceDual C hv (one_mem _)).filter_mono inf_le_left).and
      (((eventually_poleLE C 0).filter_mono inf_le_right).and (hR 0)))).exists
  refine ⟨c • ρ 1, Submodule.smul_mem _ _ h₂, fun k a ha => ?_, exists_pow_mul_mem₂ _ h₄, ?_⟩
  · rw [mul_smul_comm, ← smul_mul_assoc]; exact h₃ k _ (Submodule.smul_mem _ _ ha)
  · convert sub_mem (N.smul_mem (c * ℓ) h₁) (hρ _ (algebraMap_mem _ c)) using 1
    simp only [Option.elim, Algebra.smul_def, map_inv₀, map_mul, map_natCast, Fintype.card_option]
    rw [pow_succ _ (Fintype.card ι + 1)]
    generalize (ℓ * g) ^ (Fintype.card ι + 1) * (ν * θ) = G
    generalize (ℓ * G) ^ (Fintype.card ι + 1) = G'
    field_simp
    ring

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Boundary
