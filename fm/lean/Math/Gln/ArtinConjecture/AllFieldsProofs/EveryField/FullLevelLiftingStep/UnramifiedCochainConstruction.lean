import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.UnramifiedCochainContinuity
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

section Rep
variable {p : ℕ} (K : Subgroup (𝔾 p)) (U : OpenNormalSubgroup (𝔾 p))

def joinCosetRepresentative (g : 𝔾 p) : 𝔾 p := (QuotientGroup.mk g : 𝔾 p ⧸ ((U : Subgroup (𝔾 p)) ⊔ K)).out

theorem crep_eq_of_inv_mul_mem_sup {g g' : 𝔾 p} (h : g⁻¹ * g' ∈ (U : Subgroup (𝔾 p)) ⊔ K) : joinCosetRepresentative K U g' = joinCosetRepresentative K U g := by
  unfold joinCosetRepresentative; congr 1; exact (QuotientGroup.eq.2 h).symm

theorem inv_mul_crep_mem_sup (g : 𝔾 p) : g⁻¹ * joinCosetRepresentative K U g ∈ (U : Subgroup (𝔾 p)) ⊔ K := by
  unfold joinCosetRepresentative
  exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm

theorem exists_mk_eq_and_inv_crep_mul_mem (g : 𝔾 p) : ∃ h : 𝔾 p, (QuotientGroup.mk h : 𝔾 p ⧸ K) = QuotientGroup.mk g ∧
    (joinCosetRepresentative K U h)⁻¹ * h ∈ U := by
  have h1 : (joinCosetRepresentative K U g)⁻¹ * g ∈ (U : Subgroup (𝔾 p)) ⊔ K := by
    have := inv_mem (inv_mul_crep_mem_sup K U g); rwa [mul_inv_rev, inv_inv] at this
  have : (U : Subgroup (𝔾 p)).Normal := U.isNormal'
  rw [← SetLike.mem_coe, Subgroup.normal_mul] at h1
  obtain ⟨u, hu, a, ha, hua⟩ := Set.mem_mul.1 h1
  refine ⟨g * a⁻¹, QuotientGroup.eq.2 (by simpa using ha), ?_⟩
  have hc : joinCosetRepresentative K U (g * a⁻¹) = joinCosetRepresentative K U g :=
    crep_eq_of_inv_mul_mem_sup K U (by simpa using Subgroup.mem_sup_right (S := (U : Subgroup (𝔾 p))) (inv_mem ha))
  rw [hc, ← mul_assoc, ← hua, mul_inv_cancel_right]; exact hu

def adaptedCosetRepresentative (g : 𝔾 p) : 𝔾 p := @Classical.epsilon _ ⟨1⟩ fun h : 𝔾 p =>
  (QuotientGroup.mk h : 𝔾 p ⧸ K) = QuotientGroup.mk g ∧ (joinCosetRepresentative K U h)⁻¹ * h ∈ U

theorem mk_trep_eq_and_inv_crep_mul_mem (g : 𝔾 p) : (QuotientGroup.mk (adaptedCosetRepresentative K U g) : 𝔾 p ⧸ K) = QuotientGroup.mk g ∧
    (joinCosetRepresentative K U (adaptedCosetRepresentative K U g))⁻¹ * adaptedCosetRepresentative K U g ∈ U :=
  Classical.epsilon_spec (exists_mk_eq_and_inv_crep_mul_mem K U g)

theorem trep_eq_of_mk_eq {g g' : 𝔾 p} (h : (QuotientGroup.mk g : 𝔾 p ⧸ K) = QuotientGroup.mk g') :
    adaptedCosetRepresentative K U g = adaptedCosetRepresentative K U g' := by
  unfold adaptedCosetRepresentative; rw [h]

theorem inv_mul_trep_mem (g : 𝔾 p) : g⁻¹ * adaptedCosetRepresentative K U g ∈ K := QuotientGroup.eq.1 (mk_trep_eq_and_inv_crep_mul_mem K U g).1.symm

theorem inv_trep_mul_trep_mul_mem {g u : 𝔾 p} (hu : u ∈ U) : (adaptedCosetRepresentative K U g)⁻¹ * adaptedCosetRepresentative K U (g * u) ∈ U := by
  set t := adaptedCosetRepresentative K U g
  set t' := adaptedCosetRepresentative K U (g * u)
  have h1 : joinCosetRepresentative K U t = joinCosetRepresentative K U g := crep_eq_of_inv_mul_mem_sup K U (Subgroup.mem_sup_right (inv_mul_trep_mem K U g))
  have h2 : joinCosetRepresentative K U t' = joinCosetRepresentative K U (g * u) := crep_eq_of_inv_mul_mem_sup K U (Subgroup.mem_sup_right (inv_mul_trep_mem K U (g * u)))
  have h3 : joinCosetRepresentative K U (g * u) = joinCosetRepresentative K U g :=
    crep_eq_of_inv_mul_mem_sup K U (by simpa using Subgroup.mem_sup_left (T := K) (show u ∈ (U : Subgroup (𝔾 p)) from hu))
  have ha := (mk_trep_eq_and_inv_crep_mul_mem K U g).2
  have ha' := (mk_trep_eq_and_inv_crep_mul_mem K U (g * u)).2
  rw [h2, h3, ← h1] at ha'
  have e : t⁻¹ * t' = ((joinCosetRepresentative K U t)⁻¹ * t)⁻¹ * ((joinCosetRepresentative K U t)⁻¹ * t') := by group
  rw [e]
  exact mul_mem (inv_mem ha) ha'

end Rep

section Y
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

def Hyp.s (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (U : OpenNormalSubgroup (𝔾 p)) (g : D.k.toSubgroup) :
    Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) :=
  H.F (g, ⟨(g : 𝔾 p)⁻¹ * adaptedCosetRepresentative H.K1 U g, inv_mul_trep_mem H.K1 U g⟩)

open Classical in
def Hyp.y (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (U : OpenNormalSubgroup (𝔾 p)) (g : 𝔾 p) : Mat n R :=
  if hg : g ∈ D.k then (1 + sec (H.s U ⟨g, hg⟩)) * x g else x g

theorem Hyp.y_cong (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (U : OpenNormalSubgroup (𝔾 p)) (g : 𝔾 p) :
    Cong (𝔟 • 𝒜.toSubmodule) (H.y U g) (x g) := by
  rw [Hyp.y]
  split_ifs with hg
  · exact ⟨_, sec_mem _, rfl⟩
  · exact ⟨0, zero_mem _, by rw [add_zero, one_mul]⟩

theorem Hyp.y_cong_t (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (U : OpenNormalSubgroup (𝔾 p)) {g : 𝔾 p} (hg : g ∈ D.k) :
    Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (H.y U g) (x (adaptedCosetRepresentative H.K1 U g)) := by
  have hm := inv_mul_trep_mem H.K1 U g
  have ht : g * (g⁻¹ * adaptedCosetRepresentative H.K1 U g) = adaptedCosetRepresentative H.K1 U g := mul_inv_cancel_left g _
  set t := adaptedCosetRepresentative H.K1 U g
  have hxt0 : Cong (𝔟 • 𝒜.toSubmodule) (x t) (x g) := by rw [← ht]; exact hm.2 g hg
  set E : Mat n R := x t * (x g)⁻¹ - 1 with hE
  have hEJ : E ∈ 𝔟 • 𝒜.toSubmodule := (cong_iff (H.det_x hg)).1 hxt0
  have hxt : x t = (1 + E) * x g := by
    rw [hE, add_sub_cancel, mul_assoc, Matrix.nonsing_inv_mul _ (H.det_x hg), mul_one]
  have h2 : H.s U ⟨g, hg⟩ = Submodule.Quotient.mk (⟨E, hEJ⟩ : IdealSmulOrder 𝒜 𝔟) := by
    show Submodule.Quotient.mk _ = _
    congr 1
    exact Subtype.ext (by show x (g * (g⁻¹ * t)) * (x g)⁻¹ - 1 = E; rw [ht])
  have hs : sec (H.s U ⟨g, hg⟩) - E ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule :=
    (Submodule.Quotient.eq (BA₀ 𝒜 𝔟 (IsLocalRing.maximalIdeal R))).1 ((mk_sec _).trans h2)
  have hu : IsUnit (1 + E).det := det_unit (res1_one_add H.b_le hEJ)
  have h4 : Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (1 + sec (H.s U ⟨g, hg⟩)) (1 + E) :=
    cong_one_add (mem_A_of_smul hEJ) hu (by rw [← neg_sub]; exact neg_mem hs)
  have h5 := cong_mul_right h4 (x g)
  rw [← hxt] at h5
  rw [Hyp.y, dif_pos hg]
  exact h5

theorem Hyp.y_unr (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (U : OpenNormalSubgroup (𝔾 p)) :
    Unr D Z ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (H.y U) := by
  intro w hw g hg j hjI hj
  have hJ : IsLocalRing.maximalIdeal R * 𝔟 ≤ IsLocalRing.maximalIdeal R := Ideal.mul_le_left
  have htj : adaptedCosetRepresentative H.K1 U (g * j) = adaptedCosetRepresentative H.K1 U g :=
    trep_eq_of_mk_eq H.K1 U (QuotientGroup.eq.2 (by simpa using H.mem_K1 hw hjI hj))
  have h1 := H.y_cong_t U (mul_mem hg hj)
  rw [htj] at h1
  exact cong_trans Ideal.mul_le_left h1 (cong_symm hJ (H.y_cong_t U hg))

theorem Hyp.s_mul (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {U : OpenNormalSubgroup (𝔾 p)}
    (hU : ∀ (a u : D.k.toSubgroup) (m u' : H.K1), (u : 𝔾 p) ∈ U → (u' : 𝔾 p) ∈ U →
      H.F (a * u, m * u') = H.F (a, m))
    (g u : D.k.toSubgroup) (hu : (u : 𝔾 p) ∈ U) : H.s U (g * u) = H.s U g := by
  have hN : (U : Subgroup (𝔾 p)).Normal := U.isNormal'
  have hm := inv_mul_trep_mem H.K1 U g
  have hm' := inv_mul_trep_mem H.K1 U ((g : 𝔾 p) * u)
  have hu2 := inv_trep_mul_trep_mul_mem H.K1 U (g := (g : 𝔾 p)) hu
  set t := adaptedCosetRepresentative H.K1 U g
  set t' := adaptedCosetRepresentative H.K1 U ((g : 𝔾 p) * u)
  have hc : ((g : 𝔾 p)⁻¹ * t)⁻¹ * (u : 𝔾 p)⁻¹ * ((g : 𝔾 p)⁻¹ * t) ∈ U := by
    have := hN.conj_mem _ (inv_mem hu) ((g : 𝔾 p)⁻¹ * t)⁻¹
    rwa [inv_inv] at this
  have hu3 : ((g : 𝔾 p)⁻¹ * t)⁻¹ * (((g : 𝔾 p) * u)⁻¹ * t') ∈ U := by
    have e : ((g : 𝔾 p)⁻¹ * t)⁻¹ * (((g : 𝔾 p) * u)⁻¹ * t') =
        (((g : 𝔾 p)⁻¹ * t)⁻¹ * (u : 𝔾 p)⁻¹ * ((g : 𝔾 p)⁻¹ * t)) * (t⁻¹ * t') := by group
    rw [e]; exact mul_mem hc hu2
  have key : (⟨((g : 𝔾 p) * u)⁻¹ * t', hm'⟩ : H.K1) =
      ⟨(g : 𝔾 p)⁻¹ * t, hm⟩ * ⟨((g : 𝔾 p)⁻¹ * t)⁻¹ * (((g : 𝔾 p) * u)⁻¹ * t'), mul_mem (inv_mem hm) hm'⟩ :=
    Subtype.ext (mul_inv_cancel_left _ _).symm
  exact (congrArg (fun z => H.F (g * u, z)) key).trans (hU g u _ _ hu hu3)

theorem Hyp.isLocallyConstant_s (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {U : OpenNormalSubgroup (𝔾 p)}
    (hU : ∀ (a u : D.k.toSubgroup) (m u' : H.K1), (u : 𝔾 p) ∈ U → (u' : 𝔾 p) ∈ U →
      H.F (a * u, m * u') = H.F (a, m)) : IsLocallyConstant (H.s U) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨{g' | ((g⁻¹ * g' : D.k.toSubgroup) : 𝔾 p) ∈ U},
    U.toOpenSubgroup.isOpen.preimage (continuous_subtype_val.comp (continuous_const_mul _)), ?_, fun g' hg' => ?_⟩
  · show ((g⁻¹ * g : D.k.toSubgroup) : 𝔾 p) ∈ U
    rw [inv_mul_cancel]; exact one_mem _
  · have := H.s_mul hU g (g⁻¹ * g') hg'
    rwa [mul_inv_cancel_left] at this

theorem Hyp.y_cont (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {U : OpenNormalSubgroup (𝔾 p)}
    (hU : ∀ (a u : D.k.toSubgroup) (m u' : H.K1), (u : 𝔾 p) ∈ U → (u' : 𝔾 p) ∈ U →
      H.F (a * u, m * u') = H.F (a, m)) : IsCont R fun g : D.k.toSubgroup => H.y U g := by
  have h1 : IsCont R fun g : D.k.toSubgroup => (1 + sec (H.s U g) : Mat n R) :=
    IsCont.of_isLocallyConstant ((H.isLocallyConstant_s hU).comp fun m => 1 + sec m)
  refine (h1.mul H.hx.cont).congr fun g => ?_
  rw [Hyp.y, dif_pos (show (g : 𝔾 p) ∈ D.k from g.2)]

end Y

end ArtinAllFieldsProofs.OrderLiftingStep
