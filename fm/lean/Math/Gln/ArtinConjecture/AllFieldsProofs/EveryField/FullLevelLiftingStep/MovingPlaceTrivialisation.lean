import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.MovingPlaceInertia
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.CommutatorIdentity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.KernelFinite
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Defect
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.LocalTrivialisation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.exists_triv_moving [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {q : Marked p}
    (hq : q.IsDeep D.k.toSubgroup) (hwZ : q.w ∈ Z) (hD : q.w.D ≤ D.Γ) {τ φ : D.k.toSubgroup} (hτ : (τ : 𝔾 p) = q.τ)
    (hφ : (φ : 𝔾 p) = q.φ) :
    ∃ t : D.k.toSubgroup → Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R), SmoothOn q.w.D t ∧
      (∀ a b : D.k.toSubgroup, ↑a ∈ q.w.D → ↑b ∈ q.w.D → H.dft a b = H.rep a (t b) - t (a * b) + t a) ∧
      ∃ E ∈ 𝔠 q.w • (Algebra.adjoin R {x φ}).toSubmodule,
        Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) ((1 + sec (t τ)) * x τ) (1 + E) := by
  classical
  have hK : D.Γ ≤ D.k.toSubgroup := fun g hg => ⟨D.galois.le hg.1, D.L₀_le_E hg.1⟩
  have hover := hq.toIsOver
  obtain ⟨E, hE, f, hf, hxτ⟩ := H.hx.chart q hwZ hover
  rw [← hφ] at hE
  rw [← hτ] at hxτ
  set m : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) := Submodule.Quotient.mk ⟨-f, neg_mem hf⟩ with hm
  have hτD : (τ : 𝔾 p) ∈ q.w.D ⊓ (D.k : Subgroup (𝔾 p)) :=
    ⟨hτ ▸ Place.I_le_D q.w hover.isTau.1.1, τ.2⟩
  have hφD : (φ : 𝔾 p) ∈ q.w.D ⊓ (D.k : Subgroup (𝔾 p)) := ⟨hφ ▸ hover.isFrob.mem_D, φ.2⟩
  have hcomm : (φ : 𝔾 p) * τ = τ * φ := (Place.IsDeep.commute hq.deep hφD hτD).eq
  have hEc : Commute (1 + E) (x φ) := (Commute.one_left _).add_left (trivMoving_commute hE)
  have hdE : IsUnit (1 + E).det := det_unit (res1_one_add (H.c_le q.w) hE)
  have he : H.dft τ φ - H.dft φ τ = m - H.rep φ m := by
    obtain ⟨d, hd, hY⟩ := H.hx.mul τ τ.2 φ φ.2
    rw [hm, H.rep_apply, Hyp.dft, Hyp.dft, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.eq, Submodule.mem_comap]
    simp only [Submodule.subtype_apply, Submodule.coe_sub]
    rw [hcomm]
    exact trivMoving_comm_defect H.b_le (H.nrm_x φ.2) hf hd hY hxτ hEc hdE
  have hc : H.dft ∈ Z2 H.rep q.w.D := Z2_anti le_top H.dft_cocycle
  obtain ⟨t, hts, ht1, ht2⟩ := exists_triv_place (K := D.k) H.isFin hq (hD.trans hK)
    (H.trivialOn_moving hwZ hover.moving) hτ hφ hc he
  refine ⟨t, hts, ht2, E, hE, ?_⟩
  rw [ht1]
  have hs : sec m ∈ 𝔟 • 𝒜.toSubmodule := sec_mem m
  have hsf : sec m + f ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule := by
    have h1 := mk_sec m
    rw [hm, Submodule.Quotient.eq, Submodule.mem_comap] at h1
    simpa only [Submodule.subtype_apply, Submodule.coe_sub, sub_neg_eq_add] using h1
  refine ⟨sec m + f + sec m * f, add_mem hsf
    (Submodule.smul_mono_left (Ideal.mul_mono_left H.b_le) (mul_mem_smul_smul hs hf)), ?_⟩
  rw [hxτ]
  noncomm_ring

end ArtinAllFieldsProofs.OrderLiftingStep
