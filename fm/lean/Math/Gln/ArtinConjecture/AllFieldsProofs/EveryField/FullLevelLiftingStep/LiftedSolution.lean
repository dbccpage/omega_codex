import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.DualSelmerVanishing
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Congruences
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem localConditionSubmodule_of_mem {K : Subgroup (𝔾 p)} {M : Type} [AddCommGroup M] [Module R M] (ρ : Representation R K M)
    (N : Submodule R M) {w : Place p} (τ : K) (h : w ∈ pPlaces p) : localConditionSubmodule ρ N w τ = B1 ρ w.D := by
  rw [localConditionSubmodule, if_pos h]

theorem localConditionSubmodule_of_not_mem {K : Subgroup (𝔾 p)} {M : Type} [AddCommGroup M] [Module R M] (ρ : Representation R K M)
    (N : Submodule R M) {w : Place p} (τ : K) (h : w ∉ pPlaces p) :
    localConditionSubmodule ρ N w τ = Z1 ρ w.D ⊓ N.comap (LinearMap.proj τ) := by
  rw [localConditionSubmodule, if_neg h]

theorem conj_k {g : 𝔾 p} (hg : g ∈ D.k) : complexConjugation p * g * complexConjugation p ∈ D.k := by
  have hF : complexConjugation p ∈ D.F := by simpa using D.real 1
  have hE : complexConjugation p ∉ D.E.E := by simpa using D.E.complex 1
  have hg' : g ∈ D.F ∧ g ∈ D.E.E := hg
  have h2 : (D.E.E : Subgroup (𝔾 p)).index = 2 := D.E.index_eq
  refine ⟨mul_mem (mul_mem hF hg'.1) hF, ?_⟩
  change complexConjugation p * g * complexConjugation p ∈ (D.E.E : Subgroup (𝔾 p))
  rw [Subgroup.mul_mem_iff_of_index_two h2, Subgroup.mul_mem_iff_of_index_two h2]
  have : complexConjugation p ∉ (D.E.E : Subgroup (𝔾 p)) := hE
  have hg2 : g ∈ (D.E.E : Subgroup (𝔾 p)) := hg'.2
  tauto

theorem mem3 {I : Ideal R} {a b d : Mat n R} (ha : a ∈ I • 𝒜.toSubmodule) (hb : b ∈ I • 𝒜.toSubmodule)
    (hd : d ∈ I • 𝒜.toSubmodule) : (1 + a) * (1 + b) * (1 + d) - 1 ∈ I • 𝒜.toSubmodule := by
  have e : (1 + a) * (1 + b) * (1 + d) - 1 = a + b + d + a * b + a * d + b * d + a * b * d := by noncomm_ring
  rw [e]
  have hb' := mem_A_of_smul hb
  have hd' := mem_A_of_smul hd
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem ha hb) hd) (mul_mem_smul_left ha hb'))
    (mul_mem_smul_left ha hd')) (mul_mem_smul_left hb hd')) (mul_mem_smul_left (mul_mem_smul_left ha hb') hd')

theorem mk_eq_zero_iff {m : IdealSmulOrder 𝒜 𝔟} :
    (Submodule.Quotient.mk m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) = 0 ↔
      (m : Mat n R) ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule := by
  rw [Submodule.Quotient.mk_eq_zero]; rfl

theorem mul_self_le_maximalIdeal_mul (hb : 𝔟 ≤ IsLocalRing.maximalIdeal R) : 𝔟 * 𝔟 ≤ IsLocalRing.maximalIdeal R * 𝔟 :=
  Ideal.mul_mono_left hb

section Glue
variable [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e)
  {u : D.k.toSubgroup → Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)}
include H

omit H in
theorem cochainLiftedSolution_of_mem {g : 𝔾 p} (hg : g ∈ D.k) : cochainLiftedSolution D x u g = (1 + sec (u ⟨g, hg⟩)) * x g := by
  rw [cochainLiftedSolution, dif_pos hg]

omit H in
theorem cochainLiftedSolution_coe (g : D.k.toSubgroup) : cochainLiftedSolution D x u g = (1 + sec (u g)) * x g := cochainLiftedSolution_of_mem g.2

theorem Hyp.section_mem_maximalIdeal_smul (m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) :
    sec m ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := Submodule.smul_mono_left H.b_le (sec_mem m)

theorem Hyp.one_add_sec (m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) : 1 + sec m ∈ 𝒜 :=
  add_mem (one_mem 𝒜) (mem_A_of_smul (sec_mem m))

theorem Hyp.nrm_sec (m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) : Nrm 𝒜 (1 + sec m) :=
  nrm_one_add le_rfl (H.section_mem_maximalIdeal_smul m)

theorem Hyp.lift_cong : ∀ g ∈ D.k, Cong (𝔟 • 𝒜.toSubmodule) (cochainLiftedSolution D x u g) (x g) := fun g hg =>
  ⟨_, sec_mem _, cochainLiftedSolution_of_mem hg⟩

theorem Hyp.lift_res : ∀ g ∈ D.k, IsResiduallyTrivial (cochainLiftedSolution D x u g) := by
  intro g hg i k
  rw [cochainLiftedSolution_of_mem hg]
  have hx := H.hx.res g hg i k
  have e1 : (1 + sec (u ⟨g, hg⟩)) * x g - 1 = (x g - 1) + sec (u ⟨g, hg⟩) * x g := by noncomm_ring
  rw [e1, Matrix.add_apply, Matrix.mul_apply]
  refine (IsLocalRing.mem_maximalIdeal _).1 (add_mem ((IsLocalRing.mem_maximalIdeal _).2 hx)
    (Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (H.b_le (entry_mem (sec_mem _) i l))))

theorem Hyp.lift_nrm : ∀ g ∈ D.k, Nrm 𝒜 (cochainLiftedSolution D x u g) := fun g hg => by
  rw [cochainLiftedSolution_of_mem hg]; exact (H.nrm_sec _).mul (H.nrm_x hg)

theorem Hyp.lift_mem : ∀ g ∈ D.k, cochainLiftedSolution D x u g * c g⁻¹ ∈ 𝒜 := fun g hg => by
  rw [cochainLiftedSolution_of_mem hg, mul_assoc]; exact 𝒜.mul_mem (H.one_add_sec _) (H.hx.mem g hg)

theorem Hyp.lift_memΓ : ∀ g ∈ D.Γ, cochainLiftedSolution D x u g ∈ 𝒜 := fun g hg => by
  rw [cochainLiftedSolution_of_mem (H.Γ_le hg)]; exact 𝒜.mul_mem (H.one_add_sec _) (H.hx.memΓ g hg)

theorem Hyp.lift_span :
    Submodule.span R (cochainLiftedSolution D x u '' D.Γ) ⊔ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule = 𝒜.toSubmodule := by
  apply le_antisymm
  · exact sup_le (Submodule.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact H.lift_memΓ g hg)) Submodule.smul_le_right
  · conv_lhs => rw [← H.hx.span]
    refine sup_le (Submodule.span_le.2 ?_) le_sup_right
    rintro _ ⟨g, hg, rfl⟩
    have hgk := H.Γ_le hg
    have key : x g = cochainLiftedSolution D x u g - sec (u ⟨g, hgk⟩) * x g := by rw [cochainLiftedSolution_of_mem hgk]; noncomm_ring
    change x g ∈ _
    rw [key]
    exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨g, hg, rfl⟩))
      (Submodule.mem_sup_right (mul_mem_smul_left (H.section_mem_maximalIdeal_smul _) (H.hx.memΓ g hg)))

theorem Hyp.lift_pol : ∀ g ∈ D.k,
    Cong (𝔟 • 𝒜.toSubmodule) (cochainLiftedSolution D x u (complexConjugation p * g * complexConjugation p) * (cochainLiftedSolution D x u g).transpose) 1 := by
  intro g hg
  have hck := conj_k hg
  rw [cochainLiftedSolution_of_mem hck, cochainLiftedSolution_of_mem hg]
  obtain ⟨f, hf, polarization_condition⟩ := H.hx.pol g hg
  refine ⟨(1 + sec (u ⟨_, hck⟩)) * (1 + f) * (1 + (sec (u ⟨g, hg⟩)).transpose) - 1,
    mem3 (sec_mem _) hf (cg_transpose_mem_smul H.htr (sec_mem _)), ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one]
  calc (1 + sec (u ⟨_, hck⟩)) * x (complexConjugation p * g * complexConjugation p) * ((x g).transpose * (1 + (sec (u ⟨g, hg⟩)).transpose))
      = (1 + sec (u ⟨_, hck⟩)) * (x (complexConjugation p * g * complexConjugation p) * (x g).transpose) *
          (1 + (sec (u ⟨g, hg⟩)).transpose) := by noncomm_ring
    _ = _ := by rw [polarization_condition]; noncomm_ring

end Glue

theorem pow_sub_mem' {I : Ideal R} {y₁ y₂ : Mat n R} (hy₁ : y₁ ∈ 𝒜) (hy₂ : y₂ ∈ 𝒜)
    (h : y₁ - y₂ ∈ I • 𝒜.toSubmodule) (k : ℕ) : y₁ ^ k - y₂ ^ k ∈ I • 𝒜.toSubmodule := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : y₁ ^ (k + 1) - y₂ ^ (k + 1) = y₁ * (y₁ ^ k - y₂ ^ k) + (y₁ - y₂) * y₂ ^ k := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    exact add_mem (mul_mem_smul_right hy₁ ih) (mul_mem_smul_left h (pow_mem hy₂ k))

theorem aeval_sub_mem' {I : Ideal R} {y₁ y₂ : Mat n R} (hy₁ : y₁ ∈ 𝒜) (hy₂ : y₂ ∈ 𝒜)
    (h : y₁ - y₂ ∈ I • 𝒜.toSubmodule) (P : Polynomial R) :
    Polynomial.aeval y₁ P - Polynomial.aeval y₂ P ∈ I • 𝒜.toSubmodule := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hP hQ
  | monomial k r =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← mul_sub, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
    exact Submodule.smul_mem _ r (pow_sub_mem' hy₁ hy₂ h k)

theorem adjoin_le_A {y : Mat n R} (hy : y ∈ 𝒜) : (Algebra.adjoin R {y}).toSubmodule ≤ 𝒜.toSubmodule := by
  intro a ha
  exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 hy)) ha

theorem transfer' {I 𝔡 : Ideal R} {y₁ y₂ : Mat n R} (hy₁ : y₁ ∈ 𝒜) (hy₂ : y₂ ∈ 𝒜)
    (h : y₁ - y₂ ∈ I • 𝒜.toSubmodule) {E : Mat n R} (hE : E ∈ 𝔡 • (Algebra.adjoin R {y₁}).toSubmodule) :
    ∃ E' ∈ 𝔡 • (Algebra.adjoin R {y₂}).toSubmodule, E - E' ∈ (𝔡 * I) • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on hE (fun r hr q hq => ?_) (fun a b ha hb => ?_)
  · rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval] at hq
    obtain ⟨P, rfl⟩ := hq
    refine ⟨r • Polynomial.aeval y₂ P, Submodule.smul_mem_smul hr ?_, ?_⟩
    · rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨P, rfl⟩
    · rw [← smul_sub, ← smul_smul_le]
      exact Submodule.smul_mem_smul hr (aeval_sub_mem' hy₁ hy₂ h P)
  · obtain ⟨a', ha', ha⟩ := ha
    obtain ⟨b', hb', hb⟩ := hb
    exact ⟨a' + b', add_mem ha' hb', by rw [add_sub_add_comm]; exact add_mem ha hb⟩

section Glue2
variable [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e)
  {u : D.k.toSubgroup → Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)}
include H

theorem Hyp.lift_cont (hu : SmoothOn ⊤ u) : IsCont R fun g : D.k.toSubgroup => cochainLiftedSolution D x u g := by
  have hfin : Finite (Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) := H.isFin.finite
  have hf : IsCont R fun g : D.k.toSubgroup => 1 + sec (u g) := by
    refine ⟨Submodule.span R (Set.range fun g : D.k.toSubgroup => 1 + sec (u g)), Submodule.fg_span ?_,
      fun g => Submodule.subset_span ⟨g, rfl⟩, fun k t => ?_⟩
    · exact (Set.finite_univ.image fun m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) => 1 + sec m).subset
        (by rintro _ ⟨g, rfl⟩; exact ⟨u g, trivial, rfl⟩)
    · obtain ⟨U, hU⟩ := hu
      let V : Set D.k.toSubgroup := {t' | ((t⁻¹ * t' : D.k.toSubgroup) : 𝔾 p) ∈ (U : Set (𝔾 p))}
      have hV : IsOpen V :=
        U.toOpenSubgroup.isOpen.preimage (continuous_subtype_val.comp (continuous_const.mul continuous_id))
      have htV : t ∈ V := by simp [V]
      refine Filter.mem_of_superset (hV.mem_nhds htV) fun t' ht' => ?_
      have : u t' = u t := by
        have := hU t (t⁻¹ * t') trivial trivial ht'
        rwa [mul_inv_cancel_left] at this
      simp [this]
  have e : (fun g : D.k.toSubgroup => cochainLiftedSolution D x u g) = fun g => (1 + sec (u g)) * x g := funext cochainLiftedSolution_coe
  rw [e]
  exact IsCont.mul hf H.hx.cont

theorem Hyp.lift_mul (hu : ∀ a b, 1 • H.dft a b = H.rep a (u b) - u (a * b) + u a) :
    ∀ g ∈ D.k, ∀ h ∈ D.k, Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (cochainLiftedSolution D x u (g * h))
      (cochainLiftedSolution D x u g * cochainLiftedSolution D x u h) := by
  intro g hg h hh
  have hgh : g * h ∈ D.k := mul_mem hg hh
  rw [cochainLiftedSolution_of_mem hgh, cochainLiftedSolution_of_mem hg, cochainLiftedSolution_of_mem hh]
  obtain ⟨d, hd, hm⟩ := H.hx.mul g hg h hh
  have hN := H.nrm_x hg
  set Sa := sec (u ⟨g, hg⟩) with hSa
  set Sb := sec (u ⟨h, hh⟩) with hSb
  set Sab := sec (u ⟨g * h, hgh⟩) with hSab
  have hXinv : (x g)⁻¹ * x g = 1 := Matrix.nonsing_inv_mul _ hN.1
  have e1 : (1 + Sa) * x g * ((1 + Sb) * x h) = ((1 + Sa) * (1 + x g * Sb * (x g)⁻¹)) * (x g * x h) := by
    calc (1 + Sa) * x g * ((1 + Sb) * x h) = (1 + Sa) * (x g + x g * Sb * ((x g)⁻¹ * x g)) * x h := by
          rw [hXinv]; noncomm_ring
      _ = _ := by noncomm_ring
  have e2 : (1 + Sab) * x (g * h) = ((1 + Sab) * (1 + d)) * (x g * x h) := by rw [hm]; noncomm_ring
  rw [e1, e2]
  have hSbc : x g * Sb * (x g)⁻¹ ∈ 𝔟 • 𝒜.toSubmodule := conj_mem_smul hN (sec_mem _)
  have hA : (1 + Sa) * (1 + x g * Sb * (x g)⁻¹) ∈ 𝒜 :=
    𝒜.mul_mem (H.one_add_sec _) (add_mem (one_mem 𝒜) (mem_A_of_smul hSbc))
  have hAu : IsUnit ((1 + Sa) * (1 + x g * Sb * (x g)⁻¹)).det := by
    rw [Matrix.det_mul]
    exact (det_unit (res1_one_add H.b_le (sec_mem _))).mul (det_unit (res1_one_add H.b_le hSbc))
  refine Cong.mul_right' (cong_of_sub hA hAu ?_) _
  have hrel := hu ⟨g, hg⟩ ⟨h, hh⟩
  rw [one_smul] at hrel
  have hub : u ⟨h, hh⟩ = Submodule.Quotient.mk ⟨Sb, sec_mem _⟩ := (mk_sec _).symm
  have hua : u ⟨g, hg⟩ = Submodule.Quotient.mk ⟨Sa, sec_mem _⟩ := (mk_sec _).symm
  have huab : u (⟨g, hg⟩ * ⟨h, hh⟩) = Submodule.Quotient.mk ⟨Sab, sec_mem _⟩ := (mk_sec _).symm
  rw [hub, hua, huab, H.rep_apply] at hrel
  have hdd : x (g * h) * (x g * x h)⁻¹ - 1 = d := by
    have hu2 : IsUnit (x g * x h).det := by rw [Matrix.det_mul]; exact (H.det_x hg).mul (H.det_x hh)
    rw [hm, mul_assoc, Matrix.mul_nonsing_inv _ hu2, mul_one, add_sub_cancel_left]
  have hz : (Submodule.Quotient.mk (⟨d, hd⟩ - ⟨x g * Sb * (x g)⁻¹, hSbc⟩ + ⟨Sab, sec_mem _⟩ - ⟨Sa, sec_mem _⟩ : IdealSmulOrder 𝒜 𝔟) :
      Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) = 0 := by
    simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub]
    have : (Submodule.Quotient.mk ⟨d, hd⟩ : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) = H.dft ⟨g, hg⟩ ⟨h, hh⟩ := by
      simp only [Hyp.dft]; congr 2; exact hdd.symm
    rw [this, hrel]; abel
  rw [mk_eq_zero_iff] at hz
  simp only [Submodule.coe_add, Submodule.coe_sub] at hz
  have e3 : (1 + Sab) * (1 + d) - (1 + Sa) * (1 + x g * Sb * (x g)⁻¹) =
      (d - x g * Sb * (x g)⁻¹ + Sab - Sa) + (Sab * d - Sa * (x g * Sb * (x g)⁻¹)) := by noncomm_ring
  rw [e3]
  refine add_mem hz (sub_mem ?_ ?_)
  · exact Submodule.smul_mono_left (mul_self_le_maximalIdeal_mul H.b_le) (mul_mem_smul_smul (sec_mem _) hd)
  · exact Submodule.smul_mono_left (mul_self_le_maximalIdeal_mul H.b_le) (mul_mem_smul_smul (sec_mem _) hSbc)

theorem Hyp.lift_unr (hU : Unr D Z ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) x)
    (hu : ∀ a b, 1 • H.dft a b = H.rep a (u b) - u (a * b) + u a)
    (hi : ∀ w ∉ Z, ∀ a j : D.k.toSubgroup, (j : 𝔾 p) ∈ w.I → u (a * j) = u a) :
    ∀ w ∉ Z, ∀ g ∈ w.I, g ∈ D.k → Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (cochainLiftedSolution D x u g) 1 := by
  intro w hw g hgI hgk
  rw [cochainLiftedSolution_of_mem hgk]
  have hj : u ⟨g, hgk⟩ = u 1 := by
    have := hi w hw 1 ⟨g, hgk⟩ hgI
    rwa [one_mul] at this
  have h11 := hu 1 1
  rw [one_smul, map_one, Module.End.one_apply, mul_one, sub_self, zero_add] at h11
  obtain ⟨f, hf, hxg⟩ := hU w hw 1 (one_mem _) g hgI hgk
  rw [one_mul] at hxg
  have h1Γ : (1 : 𝔾 p) ∈ D.Γ := one_mem _
  have hx1 : x 1 ∈ 𝒜 := H.hx.memΓ 1 h1Γ
  have hx1u : IsUnit (x 1).det := H.det_x (one_mem _)
  have hx1i : (x 1)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 hx1 hx1u
  rw [hj, hxg]
  set S := sec (u 1)
  have hd1 : x ((1 : D.k.toSubgroup) * 1) * (x ((1 : D.k.toSubgroup) : 𝔾 p) * x ((1 : D.k.toSubgroup) : 𝔾 p))⁻¹ - 1
      = (x 1)⁻¹ - 1 := by
    simp only [mul_one, OneMemClass.coe_one]
    rw [Matrix.mul_inv_rev, ← mul_assoc, Matrix.mul_nonsing_inv _ hx1u, one_mul]
  have hmem : (x 1)⁻¹ - 1 ∈ IdealSmulOrder 𝒜 𝔟 := hd1 ▸ H.dft_mem 1 1
  have hz : (Submodule.Quotient.mk (⟨S, sec_mem _⟩ - ⟨(x 1)⁻¹ - 1, hmem⟩ : IdealSmulOrder 𝒜 𝔟) :
      Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) = 0 := by
    rw [Submodule.Quotient.mk_sub, mk_sec, ← h11, sub_eq_zero]
    simp only [Hyp.dft]
    congr 2
  rw [mk_eq_zero_iff] at hz
  simp only [Submodule.coe_sub] at hz
  refine cong_of_sub (one_mem 𝒜) (by simp) ?_
  have e1 : (1 + S) * ((1 + f) * x 1) - 1 = (S - ((x 1)⁻¹ - 1)) * x 1 + (1 + S) * f * x 1 := by
    have : (x 1)⁻¹ * x 1 = 1 := Matrix.nonsing_inv_mul _ hx1u
    calc (1 + S) * ((1 + f) * x 1) - 1 = (1 + S) * ((1 + f) * x 1) - (x 1)⁻¹ * x 1 := by rw [this]
      _ = _ := by noncomm_ring
  rw [e1]
  exact add_mem (mul_mem_smul_left hz hx1) (mul_mem_smul_left (mul_mem_smul_right (H.one_add_sec _) hf) hx1)

theorem Hyp.lift_frame {u' : Place p} {P : Mat n R} (hP : P ∈ 𝒜) (hPu : IsUnit P.det)
    {t : D.k.toSubgroup → Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)} {m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)}
    (ht : ∀ g : D.k.toSubgroup, ↑g ∈ u'.D →
      Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) ((1 + sec (t g)) * x g * P) (P * c g))
    (hm : ∀ g : D.k.toSubgroup, ↑g ∈ u'.D → (1 • t - u) g = H.rep g m - m) :
    ∀ g ∈ u'.D, g ∈ D.k →
      Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (cochainLiftedSolution D x u g * ((1 + sec m) * P))
        (((1 + sec m) * P) * c g) := by
  intro g hg hgk
  set a : D.k.toSubgroup := ⟨g, hgk⟩
  rw [cochainLiftedSolution_of_mem hgk]
  have hN := H.nrm_x hgk
  set S := sec (u a)
  set T := sec (t a)
  set M := sec m
  have hMc : x g * M * (x g)⁻¹ ∈ 𝔟 • 𝒜.toSubmodule := conj_mem_smul hN (sec_mem m)
  have hrel := hm a hg
  simp only [Pi.sub_apply, Pi.smul_apply, one_smul] at hrel
  have ht' : t a = Submodule.Quotient.mk ⟨T, sec_mem _⟩ := (mk_sec _).symm
  have hu' : u a = Submodule.Quotient.mk ⟨S, sec_mem _⟩ := (mk_sec _).symm
  have hm' : m = Submodule.Quotient.mk ⟨M, sec_mem _⟩ := (mk_sec _).symm
  rw [ht', hu', hm', H.rep_apply] at hrel
  have hz : (Submodule.Quotient.mk (⟨T, sec_mem _⟩ - ⟨S, sec_mem _⟩ - ⟨x g * M * (x g)⁻¹, hMc⟩ + ⟨M, sec_mem _⟩ : IdealSmulOrder 𝒜 𝔟) :
      Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) = 0 := by
    simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub]
    rw [hrel]; abel
  rw [mk_eq_zero_iff] at hz
  simp only [Submodule.coe_add, Submodule.coe_sub] at hz
  have hXinv : (x g)⁻¹ * x g = 1 := Matrix.nonsing_inv_mul _ hN.1
  have e1 : (1 + S) * x g * ((1 + M) * P) = ((1 + S) * (1 + x g * M * (x g)⁻¹)) * (x g * P) := by
    calc (1 + S) * x g * ((1 + M) * P) = (1 + S) * (x g + x g * M * ((x g)⁻¹ * x g)) * P := by
          rw [hXinv]; noncomm_ring
      _ = _ := by noncomm_ring
  rw [e1]
  have hA : (1 + M) * (1 + T) ∈ 𝒜 := 𝒜.mul_mem (H.one_add_sec _) (H.one_add_sec _)
  have hAu : IsUnit ((1 + M) * (1 + T)).det := by
    rw [Matrix.det_mul]
    exact (det_unit (res1_one_add H.b_le (sec_mem _))).mul (det_unit (res1_one_add H.b_le (sec_mem _)))
  have c1 : Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) ((1 + S) * (1 + x g * M * (x g)⁻¹))
      ((1 + M) * (1 + T)) := by
    refine cong_of_sub hA hAu ?_
    have e3 : (1 + S) * (1 + x g * M * (x g)⁻¹) - (1 + M) * (1 + T) =
        -(T - S - x g * M * (x g)⁻¹ + M) + (S * (x g * M * (x g)⁻¹) - M * T) := by noncomm_ring
    rw [e3]
    refine add_mem (neg_mem hz) (sub_mem ?_ ?_)
    · exact Submodule.smul_mono_left (mul_self_le_maximalIdeal_mul H.b_le) (mul_mem_smul_smul (sec_mem _) hMc)
    · exact Submodule.smul_mono_left (mul_self_le_maximalIdeal_mul H.b_le) (mul_mem_smul_smul (sec_mem _) (sec_mem _))
  have c2 := Cong.mul_left' (ht a hg) (H.nrm_sec m)
  have c3 := Cong.mul_right' c1 (x g * P)
  refine Cong.trans' c3 ?_
  have e4 : (1 + M) * (1 + T) * (x g * P) = (1 + M) * ((1 + T) * x g * P) := by noncomm_ring
  have e5 : (1 + M) * P * c g = (1 + M) * (P * c g) := by noncomm_ring
  rw [e4, e5]
  exact c2

theorem Hyp.lift_chart {w : Place p} {τ φ : D.k.toSubgroup} (hφ : (φ : 𝔾 p) ∈ D.Γ)
    {t : D.k.toSubgroup → Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)} {E : Mat n R}
    (hE : E ∈ 𝔠 w • (Algebra.adjoin R {x φ}).toSubmodule)
    (ht : Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) ((1 + sec (t τ)) * x τ) (1 + E))
    (hN : (1 • t - u) τ ∈ PolyImageInKernel 𝒜 𝔟 (IsLocalRing.maximalIdeal R) (x φ)) :
    ∃ E' ∈ 𝔠 w • (Algebra.adjoin R {cochainLiftedSolution D x u φ}).toSubmodule,
      Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (cochainLiftedSolution D x u τ) (1 + E') := by
  have hτk := τ.2
  rw [cochainLiftedSolution_coe τ, cochainLiftedSolution_coe φ]
  set S := sec (u τ)
  set T := sec (t τ)
  set Sφ := sec (u φ)
  simp only [Pi.sub_apply, Pi.smul_apply, one_smul] at hN
  obtain ⟨ñ, hñ, hñe⟩ := hN
  have hñ' : (ñ : Mat n R) ∈ 𝔟 • (Algebra.adjoin R {x φ}).toSubmodule := hñ
  have hxφ : x φ ∈ 𝒜 := H.hx.memΓ φ hφ
  have hAφ := adjoin_le_A hxφ
  have hñA : (ñ : Mat n R) ∈ 𝔟 • 𝒜.toSubmodule := Submodule.smul_mono le_rfl hAφ hñ'
  have ht' : t τ = Submodule.Quotient.mk ⟨T, sec_mem _⟩ := (mk_sec _).symm
  have hu' : u τ = Submodule.Quotient.mk ⟨S, sec_mem _⟩ := (mk_sec _).symm
  rw [ht', hu'] at hñe
  have hz : (Submodule.Quotient.mk (⟨T, sec_mem _⟩ - ⟨S, sec_mem _⟩ - ñ : IdealSmulOrder 𝒜 𝔟) :
      Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) = 0 := by
    simp only [Submodule.Quotient.mk_sub]
    rw [← hñe]; simp
  rw [mk_eq_zero_iff] at hz
  simp only [Submodule.coe_sub] at hz
  have hñm : -(ñ : Mat n R) ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule :=
    neg_mem (Submodule.smul_mono_left H.b_le hñA)
  have hA1 : (1 + -(ñ : Mat n R)) * (1 + T) ∈ 𝒜 :=
    𝒜.mul_mem (add_mem (one_mem 𝒜) (mem_A_of_smul hñm)) (H.one_add_sec _)
  have hA1u : IsUnit ((1 + -(ñ : Mat n R)) * (1 + T)).det := by
    rw [Matrix.det_mul]
    exact (det_unit (res1_one_add le_rfl hñm)).mul (det_unit (res1_one_add H.b_le (sec_mem _)))
  have c1 : Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) ((1 + S) * x τ)
      ((1 + -(ñ : Mat n R)) * ((1 + T) * x τ)) := by
    rw [← mul_assoc]
    refine Cong.mul_right' (cong_of_sub hA1 hA1u ?_) _
    have e3 : (1 + S) - (1 + -(ñ : Mat n R)) * (1 + T) = -(T - S - ñ) + ñ * T := by noncomm_ring
    rw [e3]
    exact add_mem (neg_mem hz) (Submodule.smul_mono_left (mul_self_le_maximalIdeal_mul H.b_le) (mul_mem_smul_smul hñA (sec_mem _)))
  have c2 := Cong.mul_left' ht (nrm_one_add le_rfl hñm)
  set E₀ := E - (ñ : Mat n R) - ñ * E with hE₀
  have hbc : 𝔟 ≤ 𝔠 w := (H.h𝔠 w).1
  have hEA : E ∈ (Algebra.adjoin R {x φ}).toSubmodule := Submodule.smul_le_right hE
  have hE₀m : E₀ ∈ 𝔠 w • (Algebra.adjoin R {x φ}).toSubmodule :=
    sub_mem (sub_mem hE (Submodule.smul_mono_left hbc hñ'))
      (Submodule.smul_mono_left hbc (mul_mem_smul_left hñ' hEA))
  have hy₂ : (1 + Sφ) * x φ ∈ 𝒜 := 𝒜.mul_mem (H.one_add_sec _) hxφ
  have hd : x φ - (1 + Sφ) * x φ ∈ 𝔟 • 𝒜.toSubmodule := by
    have : x φ - (1 + Sφ) * x φ = -(Sφ * x φ) := by noncomm_ring
    rw [this]; exact neg_mem (mul_mem_smul_left (sec_mem _) hxφ)
  obtain ⟨E', hE', hEE⟩ := transfer' hxφ hy₂ hd hE₀m
  refine ⟨E', hE', Cong.trans' c1 (Cong.trans' c2 ?_)⟩
  have hE'm : E' ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule :=
    Submodule.smul_mono (H.c_le w) (adjoin_le_A hy₂) hE'
  refine cong_of_sub (add_mem (one_mem 𝒜) (mem_A_of_smul hE'm)) (det_unit (res1_one_add le_rfl hE'm)) ?_
  have e4 : (1 + -(ñ : Mat n R)) * (1 + E) - (1 + E') = E₀ - E' := by rw [hE₀]; noncomm_ring
  rw [e4]
  exact Submodule.smul_mono_left (Ideal.mul_mono_left (H.c_le w)) hEE

theorem Hyp.frame_e (j : σ) (m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) :
    (1 + sec m) * (1 + e j) - 1 - e j ∈ 𝔟 • 𝒜.toSubmodule := by
  have e1 : (1 + sec m) * (1 + e j) - 1 - e j = sec m * (1 + e j) := by noncomm_ring
  rw [e1]
  exact mul_mem_smul_left (sec_mem m) (add_mem (one_mem 𝒜) (mem_A_of_smul (H.he j)))

theorem Hyp.frame_f (j : σ) (m m' : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) :
    (1 + ((1 + sec m') * ((1 + e j).transpose)⁻¹ - 1)).transpose * (1 + ((1 + sec m) * (1 + e j) - 1)) - 1
      ∈ 𝔟 • 𝒜.toSubmodule ∧ (1 + sec m') * ((1 + e j).transpose)⁻¹ - 1 ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
  have hd : IsUnit (1 + e j).det := det_unit (res1_one_add le_rfl (H.he j))
  have hA : 1 + e j ∈ 𝒜 := add_mem (one_mem 𝒜) (mem_A_of_smul (H.he j))
  have hi : (1 + e j)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 hA hd
  have hdt : IsUnit (1 + e j).transpose.det := by rw [Matrix.det_transpose]; exact hd
  have htA : (1 + e j).transpose ∈ 𝒜 := H.htr _ hA
  have hti : ((1 + e j).transpose)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 htA hdt
  have hT : (((1 + e j).transpose)⁻¹).transpose = (1 + e j)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
  have hinv : (1 + e j)⁻¹ * (1 + e j) = 1 := Matrix.nonsing_inv_mul _ hd
  have hinvt : ((1 + e j).transpose)⁻¹ * (1 + e j).transpose = 1 := Matrix.nonsing_inv_mul _ hdt
  constructor
  · have e1 : (1 + ((1 + sec m') * ((1 + e j).transpose)⁻¹ - 1)).transpose * (1 + ((1 + sec m) * (1 + e j) - 1)) - 1
        = (1 + e j)⁻¹ * ((sec m').transpose + sec m + (sec m').transpose * sec m) * (1 + e j) := by
      rw [add_sub_cancel, add_sub_cancel, Matrix.transpose_mul, hT, Matrix.transpose_add, Matrix.transpose_one]
      calc (1 + e j)⁻¹ * (1 + (sec m').transpose) * ((1 + sec m) * (1 + e j)) - 1
          = (1 + e j)⁻¹ * (1 + (sec m').transpose) * ((1 + sec m) * (1 + e j)) - (1 + e j)⁻¹ * (1 + e j) := by
            rw [hinv]
        _ = _ := by noncomm_ring
    rw [e1]
    have hs' := cg_transpose_mem_smul H.htr (sec_mem m')
    refine mul_mem_smul_left (mul_mem_smul_right hi (add_mem (add_mem hs' (sec_mem m))
      (mul_mem_smul_left hs' (mem_A_of_smul (sec_mem m))))) hA
  · have e2 : (1 + sec m') * ((1 + e j).transpose)⁻¹ - 1 =
        sec m' * ((1 + e j).transpose)⁻¹ - ((1 + e j).transpose)⁻¹ * (e j).transpose := by
      have : ((1 + e j).transpose)⁻¹ * (1 + (e j).transpose) = 1 := by
        rw [← Matrix.transpose_one, ← Matrix.transpose_add, Matrix.transpose_one]; exact hinvt
      calc (1 + sec m') * ((1 + e j).transpose)⁻¹ - 1
          = (1 + sec m') * ((1 + e j).transpose)⁻¹ - ((1 + e j).transpose)⁻¹ * (1 + (e j).transpose) := by rw [this]
        _ = _ := by noncomm_ring
    rw [e2]
    exact sub_mem (mul_mem_smul_left (H.section_mem_maximalIdeal_smul m') hti) (mul_mem_smul_right hti (cg_transpose_mem_smul H.htr (H.he j)))

end Glue2

end ArtinAllFieldsProofs.OrderLiftingStep
