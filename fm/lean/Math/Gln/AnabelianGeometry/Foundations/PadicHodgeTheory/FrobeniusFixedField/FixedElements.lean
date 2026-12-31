import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusFixedField.PadicClosedRange
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
namespace FrobeniusFixedElements
open PadicSections.G.SectionDatumSenTheory LtL_P2_A LtL_P4_T LtL_P4_R TeichmullerExpansionApprox ScalarTeichmullerLimits PadicTeichmullerRoots
variable {l : ℕ} [Fact l.Prime] {B : Type} [Field B] {O : ValuationSubring B} {sh : B →*₀ ℂ_[l]} {k : FinitePadicSubfield l} {ϖ : k.1}
  {q : ℕ} {R : Type} [NormedCommRing R]

structure Env (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l])
    (φ₃ : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure) (e g : ℕ) : Prop where
  hB : D.IsTeichmullerThetaPair te θ
  hφc : Continuous φ₃
  phi_te_eq_pow : ∀ b (h : (te b : R) ∈ (S0 D te).topologicalClosure), (φ₃ ⟨_, h⟩ : R) = te b ^ l
  he : ‖(ϖ : ℂ_[l])‖ ^ e = (l : ℝ)⁻¹
  hfree : ∀ y : Fin e → (S0 D te).topologicalClosure, ∑ i : Fin e, D.al ϖ ^ (i : ℕ) * (y i : R) = 0 → y = 0
  isClosedSubfield : IsClosed (k.1 : Set ℂ_[l])
  hg : 0 < g
  hT : ∀ c ∈ k.1, ‖c‖ ≤ 1 → ∃ t ∈ k.1, t ^ (l ^ g) = t ∧ ‖c - t‖ ≤ ‖(ϖ : ℂ_[l])‖

theorem e_pos {D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R} {te : O →* D.A} {θ : R →+* ℂ_[l]}
    {φ₃ : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure} {e g : ℕ} (E : Env D te θ φ₃ e g) : 0 < e := by
  rcases Nat.eq_zero_or_pos e with h | h
  · have := E.he; rw [h, pow_zero] at this
    have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
    have : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
    linarith
  · exact h

theorem scale (c : ℂ_[l]) : ∃ M : ℕ, ‖(l : ℂ_[l]) ^ M * c‖ ≤ 1 := by
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ‖c‖ hl
  refine ⟨M, ?_⟩
  rw [norm_mul, norm_pow, nl, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
  exact hM.le

theorem eq_of_al_mk_eq (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) (te : O →* D.A) (θ : R →+* ℂ_[l]) (hB : D.IsTeichmullerThetaPair te θ)
    (a b : ℂ_[l]) (ha : a ∈ k.1) (hb : b ∈ k.1) (h : D.al ⟨a, ha⟩ = D.al ⟨b, hb⟩) : a = b := by
  have := congrArg θ h
  rwa [hB.2.1, hB.2.1] at this

theorem exists_teichmuller_expansion {D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R} {te : O →* D.A} {θ : R →+* ℂ_[l]}
    {φ₃ : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure} {e g : ℕ} (E : Env D te θ φ₃ e g)
    (c : ℂ_[l]) (hc : c ∈ k.1) (hc1 : ‖c‖ ≤ 1) (hR : D.al ⟨c, hc⟩ ∈ (S0 D te).topologicalClosure) :
    ∃ d : ℕ → ℂ_[l], (∀ n, d n ∈ k.1 ∧ d n ^ (l ^ g) = d n) ∧ HasSum (fun n => (l : ℂ_[l]) ^ n * d n) c := by
  obtain ⟨d, hd, cm, hcm, hceq⟩ := comp k ϖ D.uf.1 g E.hg E.hT e E.he E.isClosedSubfield c hc hc1
  have hmem : ∀ m, D.al ⟨cm m, (hcm m).1⟩ ∈ (S0 D te).topologicalClosure := fun m =>
    (alS D te θ E.hB φ₃ E.hφc E.phi_te_eq_pow E.isClosedSubfield g E.hg (fun n => d n m) (fun n => hd n m) (cm m) (hcm m).1 (hcm m).2).1
  have he0 := e_pos E
  let y : Fin e → (S0 D te).topologicalClosure := fun m =>
    ⟨_, hmem m⟩ - if (m : ℕ) = 0 then ⟨_, hR⟩ else 0
  have hy : ∑ i : Fin e, D.al ϖ ^ (i : ℕ) * (y i : R) = 0 := by
    simp only [y, AddSubgroupClass.coe_sub, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ i : Fin e, D.al ϖ ^ (i : ℕ) * D.al ⟨cm i, (hcm i).1⟩ = D.al ⟨c, hc⟩ := by
      have : (⟨c, hc⟩ : k.1) = ∑ i ∈ Finset.range e, ⟨cm i, (hcm i).1⟩ * ϖ ^ i := Subtype.ext (by
        show c = _
        rw [hceq]; push_cast; rfl)
      rw [this, map_sum, Fin.sum_univ_eq_sum_range (fun i => D.al ϖ ^ i * D.al ⟨cm i, (hcm i).1⟩)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, mul_comm]
    have e2 : ∑ i : Fin e, D.al ϖ ^ (i : ℕ) * (((if (i : ℕ) = 0 then ⟨_, hR⟩ else 0 : (S0 D te).topologicalClosure)) : R) =
        D.al ⟨c, hc⟩ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => D.al ϖ ^ i * (((if i = 0 then ⟨_, hR⟩ else 0 : (S0 D te).topologicalClosure)) : R)),
        Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.mpr he0) h
    rw [e1, e2, sub_self]
  have h0 := congrFun (E.hfree y hy) ⟨0, he0⟩
  simp only [y, if_true, Pi.zero_apply, sub_eq_zero] at h0
  have hc0 : cm 0 = c := eq_of_al_mk_eq D te θ E.hB _ _ (hcm 0).1 hc (congrArg Subtype.val h0)
  exact ⟨fun n => d n 0, fun n => hd n 0, hc0 ▸ (hcm 0).2⟩

theorem linv (D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R) : D.al (l : k.1)⁻¹ * (l : R) = 1 := by
  rw [show (l : R) = D.al (l : k.1) by simp, ← map_mul, inv_mul_cancel₀ (l_ne k), map_one]

theorem sig {D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R} {te : O →* D.A} {θ : R →+* ℂ_[l]}
    {φ₃ : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure} {e g : ℕ} (E : Env D te θ φ₃ e g)
    (c : ℂ_[l]) (hc : c ∈ k.1) (hR : D.al ⟨c, hc⟩ ∈ (S0 D te).topologicalClosure) :
    ∃ c' : ℂ_[l], ∃ hc' : c' ∈ k.1, (φ₃ ⟨_, hR⟩ : R) = D.al ⟨c', hc'⟩ := by
  obtain ⟨M, hM⟩ := scale c
  have hc1 : (l : ℂ_[l]) ^ M * c ∈ k.1 := mul_mem (pow_mem (natCast_mem _ l) M) hc
  have hal1 : D.al ⟨_, hc1⟩ = (l : R) ^ M * D.al ⟨c, hc⟩ := by
    have : (⟨_, hc1⟩ : k.1) = (l : k.1) ^ M * ⟨c, hc⟩ := Subtype.ext (by push_cast; rfl)
    rw [this, map_mul, map_pow, map_natCast]
  have hR1 : D.al ⟨_, hc1⟩ ∈ (S0 D te).topologicalClosure := by
    rw [hal1]; exact Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ l) M) hR
  obtain ⟨d, hd, hsum⟩ := exists_teichmuller_expansion E _ hc1 hM hR1
  obtain ⟨h, x', hx', hφ, -⟩ := alS D te θ E.hB φ₃ E.hφc E.phi_te_eq_pow E.isClosedSubfield g E.hg d hd _ hc1 hsum
  have hsub : (⟨_, h⟩ : (S0 D te).topologicalClosure) = (l : (S0 D te).topologicalClosure) ^ M * ⟨_, hR⟩ :=
    Subtype.ext (by show D.al ⟨_, hc1⟩ = _; rw [hal1]; push_cast; rfl)
  rw [hsub, map_mul, map_pow, map_natCast] at hφ
  push_cast at hφ
  have hx'' : (l : ℂ_[l])⁻¹ ^ M * x' ∈ k.1 := mul_mem (pow_mem (inv_mem (natCast_mem _ l)) M) hx'
  refine ⟨_, hx'', ?_⟩
  have : (⟨_, hx''⟩ : k.1) = (l : k.1)⁻¹ ^ M * ⟨x', hx'⟩ := Subtype.ext (by push_cast; rfl)
  rw [this, map_mul, map_pow, ← hφ, ← mul_assoc, ← mul_pow, linv, one_pow, one_mul]

theorem fix1 {D : HilbertFormsHodgeTate.BmaxPeriodRing O sh k ϖ q R} {te : O →* D.A} {θ : R →+* ℂ_[l]}
    {φ₃ : (S0 D te).topologicalClosure →+* (S0 D te).topologicalClosure} {e g : ℕ} (E : Env D te θ φ₃ e g)
    (c : ℂ_[l]) (hc : c ∈ k.1) (hR : D.al ⟨c, hc⟩ ∈ (S0 D te).topologicalClosure)
    (hfix : (φ₃ ⟨_, hR⟩ : R) = D.al ⟨c, hc⟩) : ∃ a : ℚ_[l], c = algebraMap ℚ_[l] ℂ_[l] a := by
  obtain ⟨M, hM⟩ := scale c
  have hc1 : (l : ℂ_[l]) ^ M * c ∈ k.1 := mul_mem (pow_mem (natCast_mem _ l) M) hc
  have hal1 : D.al ⟨_, hc1⟩ = (l : R) ^ M * D.al ⟨c, hc⟩ := by
    have : (⟨_, hc1⟩ : k.1) = (l : k.1) ^ M * ⟨c, hc⟩ := Subtype.ext (by push_cast; rfl)
    rw [this, map_mul, map_pow, map_natCast]
  have hR1 : D.al ⟨_, hc1⟩ ∈ (S0 D te).topologicalClosure := by
    rw [hal1]; exact Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ l) M) hR
  obtain ⟨d, hd, hsum⟩ := exists_teichmuller_expansion E _ hc1 hM hR1
  obtain ⟨h, x', hx', hφ, hsum'⟩ := alS D te θ E.hB φ₃ E.hφc E.phi_te_eq_pow E.isClosedSubfield g E.hg d hd _ hc1 hsum
  have hsub : (⟨_, h⟩ : (S0 D te).topologicalClosure) = (l : (S0 D te).topologicalClosure) ^ M * ⟨_, hR⟩ :=
    Subtype.ext (by show D.al ⟨_, hc1⟩ = _; rw [hal1]; push_cast; rfl)
  have hφ' := hφ
  rw [hsub, map_mul, map_pow, map_natCast] at hφ'
  push_cast at hφ'
  rw [hfix, ← hal1] at hφ'
  have hx'c : x' = (l : ℂ_[l]) ^ M * c := eq_of_al_mk_eq D te θ E.hB _ _ hx' hc1 hφ'.symm
  have hdd : ∀ n, d n = d n ^ l := teichmuller_expansion_unique g E.hg d (fun n => d n ^ l) (fun n => (hd n).2)
    (fun n => by rw [← pow_mul, mul_comm, pow_mul, (hd n).2]) _ hsum (hx'c ▸ hsum')
  have hQ : ∀ n, ∃ a : ℚ_[l], d n = algebraMap ℚ_[l] ℂ_[l] a := fun n => mem_range_padic_of_pow_prime_eq_self (d n) (hdd n).symm
  choose a ha using hQ
  have hmem : (l : ℂ_[l]) ^ M * c ∈ Set.range (algebraMap ℚ_[l] ℂ_[l]) :=
    (isClosed_range_algebraMap_padic l).mem_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall fun N =>
      ⟨∑ n ∈ Finset.range N, (l : ℚ_[l]) ^ n * a n, by simp [ha]⟩)
  obtain ⟨b, hb⟩ := hmem
  refine ⟨(l : ℚ_[l])⁻¹ ^ M * b, ?_⟩
  have hl0 : (l : ℂ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  rw [map_mul, map_pow, map_inv₀, map_natCast, hb, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hl0, one_pow, one_mul]
end FrobeniusFixedElements
end PadicSections.G.LocalCurveModels
