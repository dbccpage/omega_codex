import Gln.ForMathlib.NumberTheory.NumberField.Ideals

noncomputable section
namespace AlgebraicNumberTheory
open Complex NumberField
open scoped nonZeroDivisors Classical

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K]

def IsClassRepresentatives (m : Ideal (𝓞 K)) (rep : ClassGroup (𝓞 K) → Ideal (𝓞 K)) : Prop :=
  ∀ c, IsCoprime (rep c) m ∧ ∃ h : rep c ∈ (Ideal (𝓞 K))⁰, ClassGroup.mk0 ⟨rep c, h⟩ = c

theorem exists_isClassRepresentatives (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ∃ rep, IsClassRepresentatives m rep := by
  have key : ∀ c : ClassGroup (𝓞 K), ∃ J : Ideal (𝓞 K),
      IsCoprime J m ∧ ∃ h : J ∈ (Ideal (𝓞 K))⁰, ClassGroup.mk0 ⟨J, h⟩ = c := by
    intro c
    obtain ⟨⟨I, hI⟩, hc⟩ := ClassGroup.mk0_surjective c⁻¹
    obtain ⟨a, J, ha, e, hJ⟩ := exists_span_eq_mul_isCoprime (nonZeroDivisors.ne_zero hI) hm
    have hJ0 : J ≠ ⊥ := by rintro rfl; simp [ha] at e
    have hJm : J ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.2 hJ0
    refine ⟨J, hJ, hJm, ?_⟩
    have : ClassGroup.mk0 ⟨J, hJm⟩ = (ClassGroup.mk0 ⟨I, hI⟩)⁻¹ :=
      ClassGroup.mk0_eq_mk0_inv_iff.2 ⟨a, ha, by rw [e]; exact mul_comm J I⟩
    rw [this, hc, inv_inv]
  choose f hf using key
  exact ⟨f, hf⟩

section
variable {m : Ideal (𝓞 K)} {rep : ClassGroup (𝓞 K) → Ideal (𝓞 K)}

theorem IsClassRepresentatives.ne_bot (hrep : IsClassRepresentatives m rep) (c : ClassGroup (𝓞 K)) : rep c ≠ ⊥ :=
  mem_nonZeroDivisors_iff_ne_zero.1 (hrep c).2.1

def inverseClass (I : Ideal (𝓞 K)) : ClassGroup (𝓞 K) :=
  if hI : I = ⊥ then 1 else (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI⟩)⁻¹

lemma IsClassRepresentatives.isPrincipal_mul_iff (hrep : IsClassRepresentatives m rep) (c : ClassGroup (𝓞 K)) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (rep c * I).IsPrincipal ↔ inverseClass I = c := by
  obtain ⟨hc, hcls⟩ := (hrep c).2
  rw [← ClassGroup.mk0_eq_one_iff (mul_mem hc (mem_nonZeroDivisors_iff_ne_zero.2 hI)), inverseClass,
    dif_neg hI, inv_eq_iff_mul_eq_one, mul_comm (ClassGroup.mk0 _) c,
    ← congrArg (· * ClassGroup.mk0 ⟨I, _⟩) hcls, ← map_mul]
  rfl

lemma IsClassRepresentatives.sum_indicator_isPrincipal_mul (hrep : IsClassRepresentatives m rep)
    {f : Ideal (𝓞 K) → ℂ} (h0 : f ⊥ = 0) (I : Ideal (𝓞 K)) :
    ∑ c, Set.indicator {I' | I' ≠ ⊥ ∧ (rep c * I').IsPrincipal} f I = f I := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · simp [h0]
  · simp [Set.indicator, hI, hrep.isPrincipal_mul_iff _ hI]

theorem apply_eq_of_classGroup_mk0_eq {ψ : Ideal (𝓞 K) →*₀ ℂ} (hp : ∀ a : 𝓞 K, a ≠ 0 → ψ (Ideal.span {a}) = 1)
    (I J : (Ideal (𝓞 K))⁰) (h : ClassGroup.mk0 I = ClassGroup.mk0 J) : ψ I = ψ J := by
  obtain ⟨x, y, hx, hy, e⟩ := ClassGroup.mk0_eq_mk0_iff.1 h
  simpa [hp x hx, hp y hy] using congrArg ψ e

theorem IsClassRepresentatives.sum_inv_apply_eq_zero (hrep : IsClassRepresentatives m rep)
    {ψ : Ideal (𝓞 K) →*₀ ℂ} (hp : ∀ a : 𝓞 K, a ≠ 0 → ψ (Ideal.span {a}) = 1)
    (hn : ¬ ∀ J, J ≠ ⊥ → ψ J = 1) : ∑ c, (ψ (rep c))⁻¹ = 0 := by
  push Not at hn
  obtain ⟨J', hJ', h1⟩ := hn
  set d := ClassGroup.mk0 (R := 𝓞 K) ⟨J', mem_nonZeroDivisors_iff_ne_zero.2 hJ'⟩
  have hd : ∀ c, ψ (rep (c * d)) = ψ (rep c) * ψ J' := by
    intro c
    obtain ⟨hc, hcc⟩ := (hrep c).2
    obtain ⟨hcd, hccd⟩ := (hrep (c * d)).2
    rw [← map_mul]
    refine apply_eq_of_classGroup_mk0_eq hp ⟨_, hcd⟩ ⟨_, mul_mem hc (mem_nonZeroDivisors_iff_ne_zero.2 hJ')⟩ ?_
    rw [hccd]
    exact (congrArg (· * d) hcc.symm).trans (map_mul ClassGroup.mk0 _ _).symm
  have e : ∑ c, (ψ (rep (c * d)))⁻¹ = ∑ c, (ψ (rep c))⁻¹ :=
    Equiv.sum_comp (Equiv.mulRight d) fun c => (ψ (rep c))⁻¹
  simp_rw [hd, mul_inv, ← Finset.sum_mul] at e
  by_contra hS
  exact h1 (by simpa [mul_eq_left₀ hS] using e)

abbrev PrincipalCofactor (J : Ideal (𝓞 K)) : Type := {I : Ideal (𝓞 K) // I ≠ ⊥ ∧ (J * I).IsPrincipal}

lemma PrincipalCofactor.mem_range_val {J I : Ideal (𝓞 K)} :
    I ∈ Set.range (Subtype.val : PrincipalCofactor J → Ideal (𝓞 K)) ↔ I ≠ ⊥ ∧ (J * I).IsPrincipal := by
  rw [Subtype.range_coe_subtype]; rfl

def PrincipalCofactor.gen {J : Ideal (𝓞 K)} (I : PrincipalCofactor J) : 𝓞 K := I.2.2.principal.choose

lemma PrincipalCofactor.span_gen {J : Ideal (𝓞 K)} (I : PrincipalCofactor J) : Ideal.span {PrincipalCofactor.gen I} = J * I.1 :=
  I.2.2.principal.choose_spec.symm

lemma PrincipalCofactor.gen_ne_zero {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (I : PrincipalCofactor J) : PrincipalCofactor.gen I ≠ 0 := fun e =>
  mul_ne_zero hJ I.2.1 (by rw [← span_gen I, e]; simp)

end

end AlgebraicNumberTheory
