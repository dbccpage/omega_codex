import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.UnramifiedCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

namespace ChartAll
variable {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ} {𝒜 : Subalgebra R (Mat n R)} {I : Ideal R}

theorem cong_symm (hI : I ≤ IsLocalRing.maximalIdeal R) {a b : Mat n R} (h : Cong (I • 𝒜.toSubmodule) a b) :
    Cong (I • 𝒜.toSubmodule) b a := by
  obtain ⟨e, he, rfl⟩ := h
  have hd : IsUnit (1 + e).det := det_unit (res1_one_add hI he)
  have hi : (1 + e)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 (add_mem (one_mem _) (mem_A_of_smul he)) hd
  refine ⟨-((1 + e)⁻¹ * e), neg_mem (mul_mem_smul_right hi he), ?_⟩
  have h1 : 1 + -((1 + e)⁻¹ * e) = (1 + e)⁻¹ := by
    have := Matrix.nonsing_inv_mul _ hd
    rw [mul_add, mul_one] at this
    nth_rw 1 [← this]
    abel
  rw [h1, ← mul_assoc, Matrix.nonsing_inv_mul _ hd, one_mul]

omit [IsLocalRing R] in
theorem cong_mul_right {a b : Mat n R} (h : Cong (I • 𝒜.toSubmodule) a b) (d : Mat n R) :
    Cong (I • 𝒜.toSubmodule) (a * d) (b * d) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, he, mul_assoc _ _ _⟩

omit [IsLocalRing R] in
theorem cong_mul_left {a b u : Mat n R} (hu : Nrm 𝒜 u) (h : Cong (I • 𝒜.toSubmodule) a b) :
    Cong (I • 𝒜.toSubmodule) (u * a) (u * b) := by
  obtain ⟨e, he, rfl⟩ := h
  refine ⟨u * e * u⁻¹, conj_mem_smul hu he, ?_⟩
  have h1 : u⁻¹ * (u * b) = b := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu.1, one_mul]
  rw [add_mul, add_mul, one_mul, one_mul, mul_assoc _ u⁻¹, h1, mul_assoc, mul_add]

omit [IsLocalRing R] in
theorem cong_of_sub {a b : Mat n R} (hb : b ∈ 𝒜) (hd : IsUnit b.det) (h : a - b ∈ I • 𝒜.toSubmodule) :
    Cong (I • 𝒜.toSubmodule) a b := by
  refine ⟨(a - b) * b⁻¹, mul_mem_smul_left h (matInv_mem 𝒜 hb hd), ?_⟩
  rw [add_mul, one_mul, mul_assoc, Matrix.nonsing_inv_mul _ hd, mul_one, add_sub_cancel]

omit [IsLocalRing R] in
theorem adjoin_conj {u y y' : Mat n R} (hu : Nrm 𝒜 u) (hy : y ∈ 𝒜) (hy' : y' ∈ 𝒜)
    (hd : u * y * u⁻¹ - y' ∈ I • 𝒜.toSubmodule) {a : Mat n R} (ha : a ∈ Algebra.adjoin R {y}) :
    a ∈ 𝒜 ∧ ∃ b ∈ Algebra.adjoin R {y'}, u * a * u⁻¹ - b ∈ I • 𝒜.toSubmodule := by
  have hle : Algebra.adjoin R {y'} ≤ 𝒜 := Algebra.adjoin_le (Set.singleton_subset_iff.2 hy')
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨hy, y', Algebra.self_mem_adjoin_singleton R y', hd⟩
  | algebraMap r =>
    refine ⟨𝒜.algebraMap_mem r, algebraMap R _ r, Subalgebra.algebraMap_mem _ r, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, Matrix.mul_nonsing_inv _ hu.1, sub_self]
    exact zero_mem _
  | add a b _ _ iha ihb =>
    obtain ⟨ha, a', ha', da⟩ := iha
    obtain ⟨hb, b', hb', db⟩ := ihb
    refine ⟨add_mem ha hb, a' + b', add_mem ha' hb', ?_⟩
    rw [mul_add, add_mul, add_sub_add_comm]
    exact add_mem da db
  | mul a b _ _ iha ihb =>
    obtain ⟨ha, a', ha', da⟩ := iha
    obtain ⟨hb, b', hb', db⟩ := ihb
    refine ⟨mul_mem ha hb, a' * b', mul_mem ha' hb', ?_⟩
    have h1 : u * (a * b) * u⁻¹ = u * a * u⁻¹ * (u * b * u⁻¹) := by
      simp only [mul_assoc]
      rw [← mul_assoc u⁻¹ u, Matrix.nonsing_inv_mul _ hu.1, one_mul]
    have h2 : u * (a * b) * u⁻¹ - a' * b' = (u * a * u⁻¹ - a') * (u * b * u⁻¹) + a' * (u * b * u⁻¹ - b') := by
      rw [h1]; noncomm_ring
    rw [h2]
    exact add_mem (mul_mem_smul_left da (hu.2 b hb)) (mul_mem_smul_right (hle ha') db)

omit [IsLocalRing R] in
theorem smul_adjoin_conj {𝔞 : Ideal R} {u y y' : Mat n R} (hu : Nrm 𝒜 u) (hy : y ∈ 𝒜) (hy' : y' ∈ 𝒜)
    (hd : u * y * u⁻¹ - y' ∈ I • 𝒜.toSubmodule) {E : Mat n R} (hE : E ∈ 𝔞 • (Algebra.adjoin R {y}).toSubmodule) :
    ∃ E' ∈ 𝔞 • (Algebra.adjoin R {y'}).toSubmodule, u * E * u⁻¹ - E' ∈ I • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on hE (fun r hr a ha => ?_) (fun a b ha hb => ?_)
  · obtain ⟨-, b, hb, db⟩ := adjoin_conj hu hy hy' hd ha
    refine ⟨r • b, Submodule.smul_mem_smul hr hb, ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ r db
  · obtain ⟨a', ha', da⟩ := ha
    obtain ⟨b', hb', db⟩ := hb
    refine ⟨a' + b', add_mem ha' hb', ?_⟩
    rw [mul_add, add_mul, add_sub_add_comm]
    exact add_mem da db

theorem chart_conj {𝔞 : Ideal R} (h𝔞 : 𝔞 ≤ IsLocalRing.maximalIdeal R)
    {u t t' y y' : Mat n R} (hu : Nrm 𝒜 u) (hy : y ∈ 𝒜) (ht : Cong (I • 𝒜.toSubmodule) t' (u * t * u⁻¹))
    (hyy : Cong (I • 𝒜.toSubmodule) y' (u * y * u⁻¹))
    (h : ∃ E ∈ 𝔞 • (Algebra.adjoin R {y}).toSubmodule, Cong (I • 𝒜.toSubmodule) t (1 + E)) :
    ∃ E ∈ 𝔞 • (Algebra.adjoin R {y'}).toSubmodule, Cong (I • 𝒜.toSubmodule) t' (1 + E) := by
  obtain ⟨E, hE, hc⟩ := h
  obtain ⟨f, hf, rfl⟩ := hyy
  have hy' : (1 + f) * (u * y * u⁻¹) ∈ 𝒜 := mul_mem (add_mem (one_mem _) (mem_A_of_smul hf)) (hu.2 y hy)
  have hd : u * y * u⁻¹ - (1 + f) * (u * y * u⁻¹) ∈ I • 𝒜.toSubmodule := by
    have := neg_mem (mul_mem_smul_left hf (hu.2 y hy))
    rw [add_mul, one_mul, sub_add_cancel_left]
    exact this
  obtain ⟨E', hE', hd'⟩ := smul_adjoin_conj hu hy hy' hd hE
  have hE'A : E' ∈ 𝔞 • 𝒜.toSubmodule :=
    Submodule.smul_mono (le_refl 𝔞) (fun z hz => Algebra.adjoin_le (Set.singleton_subset_iff.2 hy') hz) hE'
  refine ⟨E', hE', ?_⟩
  have hII : I * I ≤ I := Ideal.mul_le_left
  have c1 := cong_mul_right (cong_mul_left hu hc) u⁻¹
  rw [mul_add, add_mul, mul_one, Matrix.mul_nonsing_inv _ hu.1] at c1
  have c2 : Cong (I • 𝒜.toSubmodule) (1 + u * E * u⁻¹) (1 + E') := by
    refine cong_of_sub (add_mem (one_mem _) (mem_A_of_smul hE'A)) (det_unit (res1_one_add h𝔞 hE'A)) ?_
    rw [add_sub_add_left_eq_sub]
    exact hd'
  exact cong_trans hII ht (cong_trans hII c1 c2)

end ChartAll

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.chart_all_of_finite [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {ι₀ : Type}
    {w₀ : ι₀ → Place p} {τ φ : ι₀ → D.k.toSubgroup} (hR : DeepRepresentatives D Z v w₀ τ φ) (x₁ : 𝔾 p → Mat n R)
    (hcont : IsCont R fun g : D.k.toSubgroup => x₁ g) (hres : ∀ g ∈ D.k, IsResiduallyTrivial (x₁ g))
    (hmul : ∀ g ∈ D.k, ∀ h ∈ D.k,
      Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x₁ (g * h)) (x₁ g * x₁ h))
    (hΓ : ∀ g ∈ D.Γ, x₁ g ∈ 𝒜) (hnrm : ∀ g ∈ D.k, Nrm 𝒜 (x₁ g))
    (hch : ∀ i, ∃ E ∈ 𝔠 (w₀ i) • (Algebra.adjoin R {x₁ (φ i)}).toSubmodule,
      Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x₁ (τ i)) (1 + E)) :
    ∀ q : Marked p, q.w ∈ Z → q.IsOver D.k →
      ∃ E ∈ 𝔠 q.w • (Algebra.adjoin R {x₁ q.φ}).toSubmodule,
        Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x₁ q.τ) (1 + E) := by
  intro q hqZ hq
  have hI : IsLocalRing.maximalIdeal R * 𝔟 ≤ IsLocalRing.maximalIdeal R := Ideal.mul_le_left
  have hII := Ideal.mul_le_left (I := IsLocalRing.maximalIdeal R * 𝔟) (J := IsLocalRing.maximalIdeal R * 𝔟)
  have hnp : q.w ∉ pPlaces p := hq.moving.not_mem_pPlaces
  obtain ⟨j, γ, hγ, hw⟩ := hR.reps.surj q.w hqZ
  rcases j with j | j | i
  · exact absurd (hw ▸ Place.smul_mem_pPlaces.2 (H.hv.mem j)) hnp
  · exact absurd (hw ▸ Place.smul_mem_pPlaces.2 (Place.smul_mem_pPlaces.2 (H.hv.mem j))) hnp
  change γ • w₀ i = q.w at hw
  have hγk : γ ∈ D.k := hγ
  have hγ' : γ⁻¹ ∈ D.k := inv_mem hγk
  have hq'w : (γ⁻¹ • q).w = w₀ i := by rw [Marked.smul_w, ← hw, inv_smul_smul]
  have ho : (γ⁻¹ • q).IsOver D.k := Cheb.isOver_conj hq fun z =>
    ⟨fun hz => by simpa [mul_assoc] using mul_mem (mul_mem hγk hz) hγ',
      fun hz => mul_mem (mul_mem hγ' hz) (inv_mem hγ')⟩
  have hmov : (w₀ i).IsMoving := hq'w ▸ ho.moving
  have key := chart_of_marking 𝒜 (IsLocalRing.maximalIdeal R * 𝔟) (𝔠 (w₀ i)) hI (H.c_le _) x₁ hcont hres hmul hΓ
    hmov (hR.split i) ⟨w₀ i, τ i, φ i⟩ rfl (hR.deep i).toIsOver (hch i) (γ⁻¹ • q) hq'w ho
  have hyA : x₁ (γ⁻¹ • q).φ ∈ 𝒜 := hΓ _ (hR.split i (hq'w ▸ ho.isFrob.mem_D))
  have hconj : ∀ g ∈ D.k, Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) (x₁ g)
      (x₁ γ * x₁ (γ⁻¹ * g * γ⁻¹⁻¹) * (x₁ γ)⁻¹) := fun g hg => by
    have hh : γ⁻¹ * g * γ⁻¹⁻¹ ∈ D.k := mul_mem (mul_mem hγ' hg) (inv_mem hγ')
    have h1 := hmul γ hγk _ hh
    have h2 := hmul g hg γ hγk
    rw [show γ * (γ⁻¹ * g * γ⁻¹⁻¹) = g * γ by simp [mul_assoc]] at h1
    have h3 := ChartAll.cong_mul_right (cong_trans hII (ChartAll.cong_symm hI h2) h1) (x₁ γ)⁻¹
    rwa [mul_assoc (x₁ g), Matrix.mul_nonsing_inv _ (hnrm γ hγk).1, mul_one] at h3
  have hcγ : 𝔠 q.w = 𝔠 (w₀ i) := hw ▸ (H.h𝔠 (w₀ i)).2.2 γ (inf_le_left (a := D.F) hγk)
  rw [hcγ]
  exact ChartAll.chart_conj (H.c_le _) (hnrm γ hγk) hyA (hconj q.τ hq.isTau.1.2) (hconj q.φ hq.isFrob.mem) key

end ArtinAllFieldsProofs.OrderLiftingStep
