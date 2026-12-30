import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodRing.KernelPrincipal
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.HilbertFormsHodgeTate
open PadicSections.G.SectionDatumSenTheory

section S9
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R] (D : BmaxPeriodRing O sh k ϖ q R)

theorem norm_le_one_iff_mem_closure_subring_closure (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O) (ht : sh t = ϖ) (X : R)
    (hX : D.al ϖ * X = D.al ϖ - te t) (hXn : ∀ y : R, ‖X * y‖ = ‖y‖) :
    ∀ y : R, ‖y‖ ≤ 1 ↔ y ∈ closure (Subring.closure (insert X (D.A : Set R)) : Set R) := by
  have := D.uf.2.2.2
  have hv := norm_uniformizer_pos_and_lt_one D
  have hϖ0 : ϖ ≠ 0 := D.uf.1.1
  set S := Subring.closure (insert X (D.A : Set R)) with hS
  have hXS : X ∈ S := Subring.subset_closure (Set.mem_insert _ _)
  have hAS : ∀ a : D.A, (a : R) ∈ S := fun a => Subring.subset_closure (Set.mem_insert_of_mem _ a.2)
  let U : Subring R :=
    { carrier := {y | ‖y‖ ≤ 1}
      mul_mem' := fun {a b} ha hb => (norm_mul_le a b).trans (mul_le_one₀ ha (norm_nonneg _) hb)
      one_mem' := by
        show ‖(1 : R)‖ ≤ 1
        simpa using periodRing_norm_coe_le_one D 1
      add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
      zero_mem' := by show ‖(0 : R)‖ ≤ 1; simp
      neg_mem' := fun {a} ha => by show ‖-a‖ ≤ 1; rw [norm_neg]; exact ha }
  have hU : ∀ y, y ∈ U ↔ ‖y‖ ≤ 1 := fun y => Iff.rfl
  have hUcl : IsClosed (U : Set R) := isClosed_le continuous_norm continuous_const
  have hSU : S ≤ U := by
    rw [hS, Subring.closure_le]
    intro y hy
    rcases hy with rfl | hy
    · show ‖y‖ ≤ 1
      have := hXn 1; rw [mul_one] at this; rw [this]; simpa using periodRing_norm_coe_le_one D 1
    · exact periodRing_norm_coe_le_one D ⟨y, hy⟩
  intro y
  constructor
  swap
  · intro hy
    exact (closure_minimal (fun z hz => hSU hz) hUcl) hy
  intro hy
  set J : Ideal D.A := Ideal.span {PeriodRingUniformizer D, PeriodRingUniformizer D - te t} with hJ
  have hinv1 : D.al ϖ⁻¹ * D.al ϖ = 1 := by rw [← map_mul, inv_mul_cancel₀ hϖ0, map_one]
  have gen : ∀ x ∈ J, D.al ϖ⁻¹ * (x : R) ∈ S := by
    intro x hx
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 hx
    have : D.al ϖ⁻¹ * (x : R) = u + v * X := by
      rw [← huv]
      simp only [AddMemClass.coe_add, MulMemClass.coe_mul, AddSubgroupClass.coe_sub, PeriodRingUniformizer]
      rw [← hX]
      linear_combination ((u : R) + (v : R) * X) * hinv1
    rw [this]; exact S.add_mem (hAS u) (S.mul_mem (hAS v) hXS)
  have P : ∀ m : ℕ, ∀ x ∈ J ^ m, D.al ϖ⁻¹ ^ m * (x : R) ∈ S := by
    intro m
    induction m with
    | zero => intro x _; simpa using hAS x
    | succ m ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · have : D.al ϖ⁻¹ ^ (m + 1) * ((a * b : D.A) : R) = (D.al ϖ⁻¹ ^ m * a) * (D.al ϖ⁻¹ * b) := by
          rw [MulMemClass.coe_mul]; ring
        rw [this]; exact S.mul_mem (ih a ha) (gen b hb)
      · rw [AddMemClass.coe_add, mul_add]; exact S.add_mem ha hb
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨a, ha, c, hac⟩ := (D.nr y).2.2 (min (ε / 2) 1) (by positivity)
  refine ⟨D.al c * a, ?_, ?_⟩
  · have hw1 : ‖D.al c * a‖ ≤ 1 := by
      have e : D.al c * a = y + -(y - D.al c * a) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy ?_)
      rw [norm_neg]; exact hac.trans (min_le_right _ _)
    obtain ⟨m, hm⟩ := exists_norm_mul_norm_uniformizer_pow_le_one D c
    have hcm : ‖((c * ϖ ^ m : k.1) : ℂ_[l])‖ ≤ 1 := by simpa using hm
    obtain ⟨hA2, -⟩ := D.cst _ hcm
    let a' : D.A := ⟨D.al (c * ϖ ^ m), hA2⟩ * ⟨a, ha⟩
    have ha' : (a' : R) = D.al (ϖ ^ m) * (D.al c * a) := by
      simp only [a', MulMemClass.coe_mul, map_mul]; ring
    have hn' : ‖(a' : R)‖ ≤ ‖(ϖ : ℂ_[l])‖ ^ m := by
      rw [ha', norm_scalar_mul_periodRing]
      have : ‖((ϖ ^ m : k.1) : ℂ_[l])‖ = ‖(ϖ : ℂ_[l])‖ ^ m := by simp
      rw [this]; exact mul_le_of_le_one_right (pow_nonneg hv.1.le _) hw1
    have hmem := (D.idl a' m).1 hn'
    rw [span_eq_span_pair_uniformizer_sub_teichmuller D te θ hB t ht] at hmem
    have := P m a' hmem
    rw [ha', ← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hϖ0, one_pow, map_one, one_mul] at this
    exact this
  · rw [dist_eq_norm]
    linarith [hac.trans (min_le_left _ _)]

theorem exists_eq_uniformizer_mul_pow_mul_of_pow_dvd (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ) (t : O) (ht : sh t = ϖ) (X : R)
    (hX : D.al ϖ * X = D.al ϖ - te t) (hXn : ∀ y : R, ‖X * y‖ = ‖y‖) :
    ∀ (i : ℕ), ∀ a ∈ D.A, X ^ i ∣ a → ∃ b ∈ D.A, a = (D.al ϖ * X) ^ i * b := by
  have hv := norm_uniformizer_pos_and_lt_one D
  have hϖ0 : (ϖ : ℂ_[l]) ≠ 0 := norm_pos_iff.1 hv.1
  have hXi : ∀ (i : ℕ) (u : R), ‖X ^ i * u‖ = ‖u‖ := by
    intro i
    induction i with
    | zero => intro u; simp
    | succ i ih => intro u; rw [pow_succ', mul_assoc, hXn, ih]
  have hker := theta_eq_zero_iff_generator_dvd D te θ hB t ht X hX hXn
  intro i
  induction i with
  | zero => intro a ha _; exact ⟨a, ha, by simp⟩
  | succ i ih =>
    intro a ha hdiv
    obtain ⟨b, hb, hab⟩ := ih a ha (dvd_trans (pow_dvd_pow X (Nat.le_succ i)) hdiv)
    obtain ⟨z, hz⟩ := hdiv
    have e := hab.symm.trans hz
    have h0 : X ^ i * (D.al ϖ ^ i * b - X * z) = 0 := by linear_combination e
    have h1 : D.al ϖ ^ i * b - X * z = 0 := by
      have := hXi i (D.al ϖ ^ i * b - X * z)
      rw [h0, norm_zero] at this
      exact norm_eq_zero.1 this.symm
    have h2 : θ (D.al ϖ ^ i * b) = 0 := (hker _).2 ⟨z, by linear_combination h1⟩
    rw [map_mul, map_pow, hB.2.1] at h2
    have hθb : θ b = 0 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hϖ0)
    obtain ⟨s, hs⟩ := exists_eq_uniformizer_sub_teichmuller_mul D te θ hB t ht ⟨b, hb⟩ hθb
    have hbR : b = D.al ϖ * X * s := by
      have := congrArg Subtype.val hs
      rw [MulMemClass.coe_mul, AddSubgroupClass.coe_sub] at this
      rw [hX]; exact this
    refine ⟨s, s.2, ?_⟩
    rw [hab, hbR]; ring

end S9
end PadicSections.G.HilbertFormsHodgeTate
