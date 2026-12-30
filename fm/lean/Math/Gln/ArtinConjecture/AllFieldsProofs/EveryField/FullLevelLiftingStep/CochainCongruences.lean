import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

section Alg
variable {R : Type} [CommRing R] {n : ℕ} {𝒜 : Subalgebra R (Mat n R)}

theorem one_add_mul_one_add_mem {I : Ideal R} (hI : I * I ≤ I) {a b : Mat n R} (ha : a ∈ I • 𝒜.toSubmodule)
    (hb : b ∈ I • 𝒜.toSubmodule) : (1 + a) * (1 + b) - 1 ∈ I • 𝒜.toSubmodule := by
  have e : (1 + a) * (1 + b) - 1 = a + b + a * b := by noncomm_ring
  rw [e]
  exact add_mem (add_mem ha hb) (Submodule.smul_mono_left hI (mul_mem_smul_smul ha hb))

theorem cong_mul_right {J : Submodule R (Mat n R)} {a b : Mat n R} (h : Cong J a b) (m : Mat n R) :
    Cong J (a * m) (b * m) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, he, mul_assoc _ _ _⟩

theorem cong_iff {J : Submodule R (Mat n R)} {a b : Mat n R} (hb : IsUnit b.det) :
    Cong J a b ↔ a * b⁻¹ - 1 ∈ J := by
  constructor
  · rintro ⟨e, he, rfl⟩
    rwa [mul_assoc, Matrix.mul_nonsing_inv _ hb, mul_one, add_sub_cancel_left]
  · intro h
    refine ⟨_, h, ?_⟩
    rw [add_sub_cancel, mul_assoc, Matrix.nonsing_inv_mul _ hb, mul_one]

theorem conj_mul_self {u f : Mat n R} (hu : IsUnit u.det) : (1 + u * f * u⁻¹) * u = u * (1 + f) := by
  rw [add_mul, one_mul, mul_assoc (u * f), Matrix.nonsing_inv_mul _ hu, mul_one, mul_add, mul_one]

theorem transpose_mem_smul {I : Ideal R} (htr : ∀ a ∈ 𝒜, a.transpose ∈ 𝒜) {b : Mat n R}
    (hb : b ∈ I • 𝒜.toSubmodule) : b.transpose ∈ I • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on hb (fun r hr a ha => ?_) (fun y z hy hz => ?_)
  · rw [Matrix.transpose_smul]; exact Submodule.smul_mem_smul hr (htr a ha)
  · rw [Matrix.transpose_add]; exact add_mem hy hz

theorem cong_one_add {I : Ideal R} {E E' : Mat n R} (hE' : E' ∈ 𝒜) (hu : IsUnit (1 + E').det)
    (h : E' - E ∈ I • 𝒜.toSubmodule) : Cong (I • 𝒜.toSubmodule) (1 + E) (1 + E') := by
  have hi : (1 + E')⁻¹ ∈ 𝒜 := matInv_mem 𝒜 (add_mem (one_mem 𝒜) hE') hu
  refine ⟨(E - E') * (1 + E')⁻¹, mul_mem_smul_left (by rw [← neg_sub]; exact neg_mem h) hi, ?_⟩
  rw [add_mul, one_mul, mul_assoc (E - E'), Matrix.nonsing_inv_mul _ hu, mul_one]
  abel

theorem pow_sub_mem_smul {I : Ideal R} {X Y : Mat n R} (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜)
    (hYX : Y - X ∈ I • 𝒜.toSubmodule) (k : ℕ) : Y ^ k - X ^ k ∈ I • 𝒜.toSubmodule := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Y ^ (k + 1) - X ^ (k + 1) = Y * (Y ^ k - X ^ k) + (Y - X) * X ^ k := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [e]
    exact add_mem (mul_mem_smul_right hY ih) (mul_mem_smul_left hYX (pow_mem hX k))

theorem aeval_sub_mem_smul {I : Ideal R} {X Y : Mat n R} (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜)
    (hYX : Y - X ∈ I • 𝒜.toSubmodule) (P : Polynomial R) :
    Polynomial.aeval Y P - Polynomial.aeval X P ∈ I • 𝒜.toSubmodule := by
  refine Polynomial.induction_on' P (fun P Q hP hQ => ?_) (fun k a => ?_)
  · rw [map_add, map_add, add_sub_add_comm]; exact add_mem hP hQ
  · rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← mul_sub, ← Algebra.smul_def]
    exact Submodule.smul_mem _ a (pow_sub_mem_smul hX hY hYX k)

theorem exists_adjoin_transfer {I 𝔞 : Ideal R} {X Y : Mat n R} (hX : X ∈ 𝒜) (hY : Y ∈ 𝒜)
    (hYX : Y - X ∈ I • 𝒜.toSubmodule) {E : Mat n R} (hE : E ∈ 𝔞 • (Algebra.adjoin R {X}).toSubmodule) :
    ∃ E' ∈ 𝔞 • (Algebra.adjoin R {Y}).toSubmodule, E' - E ∈ I • 𝒜.toSubmodule := by
  refine Submodule.smul_induction_on hE (fun r hr m hm => ?_) (fun a b ha hb => ?_)
  · have hm' : m ∈ Algebra.adjoin R {X} := hm
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hm'
    obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hm'
    have hPY : Polynomial.aeval Y P ∈ Algebra.adjoin R {Y} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨P, rfl⟩
    refine ⟨r • Polynomial.aeval Y P, Submodule.smul_mem_smul hr hPY, ?_⟩
    rw [← smul_sub]
    exact Submodule.smul_mem _ r (aeval_sub_mem_smul hX hY hYX P)
  · obtain ⟨a', ha', ea⟩ := ha
    obtain ⟨b', hb', eb⟩ := hb
    exact ⟨a' + b', add_mem ha' hb', by rw [add_sub_add_comm]; exact add_mem ea eb⟩

variable [IsLocalRing R]

theorem cong_symm {I : Ideal R} (hI : I ≤ IsLocalRing.maximalIdeal R) {a b : Mat n R}
    (h : Cong (I • 𝒜.toSubmodule) a b) : Cong (I • 𝒜.toSubmodule) b a := by
  obtain ⟨e, he, rfl⟩ := h
  have hd : IsUnit (1 + e).det := det_unit (res1_one_add hI he)
  have hA : 1 + e ∈ 𝒜 := add_mem (one_mem 𝒜) (mem_A_of_smul he)
  have h1 : (1 + e)⁻¹ * (1 + e) = 1 := Matrix.nonsing_inv_mul _ hd
  have h2 : (1 + e)⁻¹ - 1 = -((1 + e)⁻¹ * e) := by
    have h3 : (1 + e)⁻¹ * (1 + e) = (1 + e)⁻¹ + (1 + e)⁻¹ * e := by rw [mul_add, mul_one]
    rw [h1] at h3
    rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, ← h3, sub_self]
  refine ⟨(1 + e)⁻¹ - 1, ?_, ?_⟩
  · rw [h2]; exact neg_mem (mul_mem_smul_right (matInv_mem 𝒜 hA hd) he)
  · rw [add_sub_cancel, ← mul_assoc, h1, one_mul]

theorem res1_of_cong {I : Ideal R} (hI : I ≤ IsLocalRing.maximalIdeal R) {a b : Mat n R}
    (h : Cong (I • 𝒜.toSubmodule) a b) (hb : IsResiduallyTrivial b) : IsResiduallyTrivial a := by
  obtain ⟨e, he, rfl⟩ := h
  intro i k
  have e1 : (1 + e) * b - 1 = (b - 1) + e * b := by noncomm_ring
  have h2 : (e * b) i k ∈ IsLocalRing.maximalIdeal R := by
    rw [Matrix.mul_apply]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hI (entry_mem he i l))
  rw [e1, Matrix.add_apply]
  exact (IsLocalRing.mem_maximalIdeal _).1 (add_mem ((IsLocalRing.mem_maximalIdeal _).2 (hb i k)) h2)

end Alg

section Hyp
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.of_cong (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {y : 𝔾 p → Mat n R}
    (hcont : IsCont R fun g : D.k.toSubgroup => y g) (hyx : ∀ g, Cong (𝔟 • 𝒜.toSubmodule) (y g) (x g)) :
    Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c y v e := by
  have hbb : 𝔟 * 𝔟 ≤ 𝔟 := Ideal.mul_le_left
  have hyA : ∀ g, x g ∈ 𝒜 → y g ∈ 𝒜 := fun g hg => by
    obtain ⟨b, hb, eb⟩ := hyx g
    rw [eb]; exact 𝒜.mul_mem (add_mem (one_mem 𝒜) (mem_A_of_smul hb)) hg
  refine { H with hx := ?_ }
  refine ⟨hcont, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun g hg => res1_of_cong H.b_le (hyx g) (H.hx.res g hg)
  · intro g hg h hh
    have hprod : Cong (𝔟 • 𝒜.toSubmodule) (y g * y h) (x g * x h) := by
      obtain ⟨a, ha, ea⟩ := hyx g
      obtain ⟨b, hb, eb⟩ := hyx h
      have hN := H.nrm_x hg
      refine ⟨(1 + a) * (1 + x g * b * (x g)⁻¹) - 1,
        one_add_mul_one_add_mem hbb ha (conj_mem_smul hN hb), ?_⟩
      rw [ea, eb, add_sub_cancel, mul_assoc (1 + a) (1 + x g * b * (x g)⁻¹),
        ← mul_assoc (1 + x g * b * (x g)⁻¹), conj_mul_self hN.1]
      simp only [mul_assoc]
    exact cong_trans hbb (hyx (g * h)) (cong_trans hbb (H.hx.mul g hg h hh) (cong_symm H.b_le hprod))
  · intro g hg
    obtain ⟨a, ha, ea⟩ := hyx (complexConjugation p * g * complexConjugation p)
    obtain ⟨b, hb, eb⟩ := hyx g
    obtain ⟨f, hf, ef⟩ := H.hx.pol g hg
    rw [mul_one] at ef
    refine ⟨(1 + ((1 + a) * (1 + f) - 1)) * (1 + b.transpose) - 1,
      one_add_mul_one_add_mem hbb (one_add_mul_one_add_mem hbb ha hf) (transpose_mem_smul H.htr hb), ?_⟩
    rw [ea, eb, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, add_sub_cancel, add_sub_cancel,
      mul_one, ← ef]
    simp only [mul_assoc]
  · exact fun w hw g hgI hgk => cong_trans hbb (hyx g) (H.hx.unr w hw g hgI hgk)
  · intro q hq o
    obtain ⟨E, hE, hτ⟩ := H.hx.chart q hq o
    have hφ : q.φ ∈ D.Γ := by
      rcases H.hZA q.w hq with h | h
      · exact absurd h o.moving.not_mem_pPlaces
      · exact h.2 o.isFrob.mem_D
    have hX : x q.φ ∈ 𝒜 := H.hx.memΓ _ hφ
    have hY : y q.φ ∈ 𝒜 := hyA _ hX
    have hYX : y q.φ - x q.φ ∈ 𝔟 • 𝒜.toSubmodule := by
      obtain ⟨b, hb, eb⟩ := hyx q.φ
      rw [eb, add_mul, one_mul, add_sub_cancel_left]; exact mul_mem_smul_left hb hX
    obtain ⟨E', hE', hd⟩ := exists_adjoin_transfer hX hY hYX hE
    have hE'A : E' ∈ 𝒜 := Algebra.adjoin_le (Set.singleton_subset_iff.2 hY) (Submodule.smul_le_right hE')
    have hu : IsUnit (1 + E').det := det_unit (res1_one_add (H.c_le q.w) hE')
    exact ⟨E', hE', cong_trans hbb (hyx _) (cong_trans hbb hτ (cong_one_add hE'A hu hd))⟩
  · intro g hg
    obtain ⟨b, hb, eb⟩ := hyx g
    rw [eb, mul_assoc]
    exact 𝒜.mul_mem (add_mem (one_mem 𝒜) (mem_A_of_smul hb)) (H.hx.mem g hg)
  · exact fun g hg => hyA g (H.hx.memΓ g hg)
  · apply le_antisymm
    · exact sup_le (Submodule.span_le.2 (by rintro _ ⟨g, hg, rfl⟩; exact hyA g (H.hx.memΓ g hg)))
        (smul_le_A _)
    · refine le_trans H.hx.span.ge (sup_le (Submodule.span_le.2 ?_) le_sup_right)
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨b, hb, eb⟩ := hyx g
      have e1 : x g = y g + -(b * x g) := by rw [eb]; noncomm_ring
      rw [SetLike.mem_coe, e1]
      exact add_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨g, hg, rfl⟩))
        (Submodule.mem_sup_right (Submodule.smul_mono_left H.b_le
          (neg_mem (mul_mem_smul_left hb (H.hx.memΓ g hg)))))
  · exact fun i g hg hk => cong_trans hbb (cong_mul_right (hyx g) _) (H.hx.frame i g hg hk)
  · exact fun i g hg hk => cong_trans hbb (cong_mul_right (hyx g) _) (H.hx.frame' i g hg hk)

end Hyp

end ArtinAllFieldsProofs.OrderLiftingStep
