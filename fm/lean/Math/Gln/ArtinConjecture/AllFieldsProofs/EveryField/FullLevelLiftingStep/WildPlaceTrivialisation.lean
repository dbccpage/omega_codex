import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

private def ConjugatedCochainQuotient (c x : 𝔾 p → Mat n R) (P : Mat n R) (g : 𝔾 p) : Mat n R := P * c g * P⁻¹ * (x g)⁻¹

omit [CA.IsCNL R] in
private theorem mul_top {I : Ideal R} {m : Mat n R} (hm : m ∈ I • (⊤ : Submodule R (Mat n R))) (a b : Mat n R) :
    a * m * b ∈ I • (⊤ : Submodule R (Mat n R)) := by
  refine Submodule.smul_induction_on hm (fun r hr k _ => ?_) (fun y z hy hz => ?_)
  · rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem_smul hr trivial
  · rw [mul_add, add_mul]; exact add_mem hy hz

private theorem unif {f : 𝔾 p → Mat n R} (hf : ArtinSoluble.IsCont R fun g : D.k => f g) (N : ℕ) :
    ∃ U : OpenNormalSubgroup (𝔾 p), ∀ a u : D.k.toSubgroup, (u : 𝔾 p) ∈ U →
      f (a * u) - f a ∈ IsLocalRing.maximalIdeal R ^ N • (⊤ : Submodule R (Mat n R)) := by
  obtain ⟨M, -, -, hc⟩ := hf
  set J : Submodule R (Mat n R) := IsLocalRing.maximalIdeal R ^ N • ⊤
  have hl : ∀ a : D.k.toSubgroup, ∀ᶠ (b : D.k.toSubgroup) in nhds a, f (b : 𝔾 p) - f (a : 𝔾 p) ∈ J := fun a => by
    refine Filter.Eventually.mono (hc N a) fun b hb => Submodule.smul_mono ?_ le_top hb
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal R]
  have : CompactSpace D.k.toSubgroup := inferInstanceAs (CompactSpace D.k)
  have h := (isCompact_univ (X := D.k.toSubgroup)).eventually_forall_of_forall_eventually
    (x₀ := (1 : D.k.toSubgroup)) (P := fun u a => f ↑(a * u) - f ↑a ∈ J) (fun a _ => by
      have hm : Filter.Tendsto (fun z : D.k.toSubgroup × D.k.toSubgroup => z.2 * z.1) (nhds (1, a)) (nhds a) :=
        (continuous_snd.mul continuous_fst).tendsto' _ _ (mul_one a)
      filter_upwards [hm.eventually (hl a), (continuous_snd.tendsto (1, a)).eventually (hl a)] with z h1 h2
      have := sub_mem h1 h2
      rwa [sub_sub_sub_cancel_right] at this)
  obtain ⟨V, hV, hVs⟩ := (mem_nhds_subtype _ (1 : D.k.toSubgroup) _).1 h
  obtain ⟨O, hOV, hO, h1⟩ := mem_nhds_iff.1 hV
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
  exact ⟨U, fun a u hu => hVs (hOV (hU hu)) a trivial⟩

private theorem exists_deep (𝒜 : Subalgebra R (Mat n R)) (𝔟 : Ideal R) :
    ∃ N, ∀ m ∈ IsLocalRing.maximalIdeal R ^ N • (⊤ : Submodule R (Mat n R)),
      m ∈ IdealSmulOrder 𝒜 𝔟 → m ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule := by
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (IsLocalRing.maximalIdeal R) (IdealSmulOrder 𝒜 𝔟)
  refine ⟨k + 1, fun m h1 h2 => ?_⟩
  have h := (hk (k + 1) k.le_succ).le (Submodule.mem_inf.2 ⟨h1, h2⟩)
  rw [Nat.add_sub_cancel_left, pow_one] at h
  rw [Submodule.mul_smul]
  exact Submodule.smul_mono le_rfl inf_le_right h

private theorem Hyp.conjugatedCochainQuotient_sub_one_mem (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {u : Place p} {P : Mat n R} (hPu : IsUnit P.det)
    (hf : ∀ g ∈ u.D, g ∈ D.k → Cong (𝔟 • 𝒜.toSubmodule) (x g * P) (P * c g)) {g : 𝔾 p} (hgu : g ∈ u.D)
    (hg : g ∈ D.k) : ConjugatedCochainQuotient c x P g - 1 ∈ IdealSmulOrder 𝒜 𝔟 := by
  obtain ⟨f, hfm, h1⟩ := hf g hgu hg
  have h2 : (1 + f) * ConjugatedCochainQuotient c x P g = 1 := by
    simp only [ConjugatedCochainQuotient]
    rw [← mul_assoc, ← mul_assoc, ← h1, mul_assoc (x g), Matrix.mul_nonsing_inv _ hPu, mul_one,
      Matrix.mul_nonsing_inv _ (H.det_x hg)]
  have hA : 1 + f ∈ 𝒜 := add_mem (one_mem 𝒜) (mem_A_of_smul hfm)
  have hd : IsUnit (1 + f).det := det_unit (res1_one_add H.b_le hfm)
  have hy : ConjugatedCochainQuotient c x P g = (1 + f)⁻¹ := (Matrix.inv_eq_right_inv h2).symm
  have e1 : ConjugatedCochainQuotient c x P g - 1 = -((1 + f)⁻¹ * f) := by
    have : (1 + f)⁻¹ * (1 + f) = 1 := Matrix.nonsing_inv_mul _ hd
    rw [mul_add, mul_one] at this
    rw [hy, sub_eq_iff_eq_add']
    exact (eq_sub_of_add_eq this).trans (sub_eq_add_neg _ _)
  rw [e1]
  exact neg_mem (mul_mem_smul_right (matInv_mem 𝒜 hA hd) hfm)

theorem Hyp.exists_triv_wild (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {u : Place p} {P : Mat n R} (hP : P ∈ 𝒜)
    (hPu : IsUnit P.det) (hf : ∀ g ∈ u.D, g ∈ D.k → Cong (𝔟 • 𝒜.toSubmodule) (x g * P) (P * c g)) :
    ∃ t : D.k.toSubgroup → Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R), SmoothOn u.D t ∧
      (∀ a b : D.k.toSubgroup, ↑a ∈ u.D → ↑b ∈ u.D → H.dft a b = H.rep a (t b) - t (a * b) + t a) ∧
      ∀ g : D.k.toSubgroup, ↑g ∈ u.D →
        Cong ((IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule) ((1 + sec (t g)) * x g * P) (P * c g) := by
  classical
  have hmem : ∀ g : D.k.toSubgroup, ↑g ∈ u.D → ConjugatedCochainQuotient c x P g - 1 ∈ IdealSmulOrder 𝒜 𝔟 := fun g hg => H.conjugatedCochainQuotient_sub_one_mem hPu hf hg g.2
  let t : D.k.toSubgroup → Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) := fun g =>
    if h : ↑g ∈ u.D then Submodule.Quotient.mk ⟨ConjugatedCochainQuotient c x P g - 1, hmem g h⟩ else 0
  have ht : ∀ g : D.k.toSubgroup, ∀ h : ↑g ∈ u.D, t g = Submodule.Quotient.mk ⟨ConjugatedCochainQuotient c x P g - 1, hmem g h⟩ :=
    fun g h => dif_pos h
  have hz : ∀ g : D.k.toSubgroup, ConjugatedCochainQuotient c x P g * x g = P * c g * P⁻¹ := fun g => by
    rw [ConjugatedCochainQuotient, mul_assoc, Matrix.nonsing_inv_mul _ (H.det_x g.2), mul_one]
  refine ⟨t, ?_, fun a b ha hb => ?_, fun g hg => ?_⟩
  ·
    obtain ⟨N, hN⟩ := exists_deep 𝒜 𝔟
    obtain ⟨U₁, hU₁⟩ := unif (D := D) H.hx.cont N
    obtain ⟨U₂, hU₂⟩ := unif (D := D) H.hc.cont N
    refine ⟨U₁ ⊓ U₂, fun a w ha hw hwU => ?_⟩
    have haw : ↑(a * w) ∈ u.D := mul_mem ha hw
    rw [ht a ha, ht _ haw]
    refine (Submodule.Quotient.eq _).2 ?_
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
    refine hN _ ?_ (sub_mem (hmem _ haw) (hmem a ha))
    rw [sub_sub_sub_cancel_right]
    have e1 : (x ↑(a * w))⁻¹ - (x a)⁻¹ = (-(x ↑(a * w))⁻¹) * (x ↑(a * w) - x a) * (x a)⁻¹ := by
      have i1 : (x ↑(a * w))⁻¹ * x ↑(a * w) = 1 := Matrix.nonsing_inv_mul _ (H.det_x (a * w).2)
      have i2 : x a * (x a)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (H.det_x a.2)
      rw [neg_mul, mul_sub, i1, neg_sub, sub_mul, one_mul, mul_assoc, i2, mul_one]
    have e2 : ConjugatedCochainQuotient c x P ↑(a * w) - ConjugatedCochainQuotient c x P a = P * (c ↑(a * w) - c a) * (P⁻¹ * (x ↑(a * w))⁻¹) +
        (P * c a * P⁻¹) * ((x ↑(a * w))⁻¹ - (x a)⁻¹) * 1 := by
      simp only [ConjugatedCochainQuotient]; noncomm_ring
    rw [e2]
    refine add_mem (mul_top (hU₂ a w hwU.2) _ _) (mul_top ?_ _ _)
    rw [e1]
    exact mul_top (hU₁ a w hwU.1) _ _
  ·
    have hab : ↑(a * b) ∈ u.D := mul_mem ha hb
    rw [ht a ha, ht b hb, ht _ hab, H.rep_apply, Hyp.dft, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add]
    refine (Submodule.Quotient.eq _).2 ?_
    simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_add]
    set S : Mat n R := x a * (ConjugatedCochainQuotient c x P b - 1) * (x a)⁻¹ with hS
    set Ta : Mat n R := ConjugatedCochainQuotient c x P a - 1 with hTa
    set T : Mat n R := ConjugatedCochainQuotient c x P ↑(a * b) - 1 with hT
    set d : Mat n R := x (↑a * ↑b) * (x a * x b)⁻¹ - 1 with hd
    have hu : IsUnit (x a * x b).det := by rw [Matrix.det_mul]; exact (H.det_x a.2).mul (H.det_x b.2)
    have i1 : (x a)⁻¹ * x a = 1 := Matrix.nonsing_inv_mul _ (H.det_x a.2)
    have i0 : x a * (x a)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (H.det_x a.2)
    have k1 : (1 + T) * (1 + d) * (x a * x b) = P * c ↑(a * b) * P⁻¹ := by
      rw [hT, hd, add_sub_cancel, add_sub_cancel, mul_assoc, mul_assoc (x _), Matrix.nonsing_inv_mul _ hu, mul_one]
      exact hz (a * b)
    have k2 : (1 + Ta) * (1 + S) * (x a * x b) = P * c ↑(a * b) * P⁻¹ := by
      have s1 : 1 + S = x a * ConjugatedCochainQuotient c x P b * (x a)⁻¹ := by
        rw [hS, mul_sub, mul_one, sub_mul, i0, add_sub_cancel]
      calc (1 + Ta) * (1 + S) * (x a * x b)
          = ConjugatedCochainQuotient c x P a * (x a * ConjugatedCochainQuotient c x P b * ((x a)⁻¹ * x a) * x b) := by
            rw [hTa, add_sub_cancel, s1]; simp only [mul_assoc]
        _ = (ConjugatedCochainQuotient c x P a * x a) * (ConjugatedCochainQuotient c x P b * x b) := by rw [i1]; simp only [mul_assoc, mul_one]
        _ = P * c a * (P⁻¹ * P) * c b * P⁻¹ := by rw [hz, hz]; simp only [mul_assoc]
        _ = _ := by rw [Matrix.nonsing_inv_mul _ hPu, mul_one, Subgroup.coe_mul, H.c_mul a.2 b.2]; simp only [mul_assoc]
    have k3 : (1 + T) * (1 + d) = (1 + Ta) * (1 + S) := by
      have h := congrArg (· * (x a * x b)⁻¹) (k1.trans k2.symm)
      simpa only [mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one] using h
    have k4 : d - (S - T + Ta) = Ta * S - T * d := by
      have h5 : (1 + T) * (1 + d) - (1 + Ta) * (1 + S) = 0 := sub_eq_zero.2 k3
      rw [← sub_eq_zero, ← h5]; noncomm_ring
    rw [k4]
    refine Submodule.smul_mono_left (Ideal.mul_mono_left H.b_le) (sub_mem
      (mul_mem_smul_smul (hmem a ha) ?_) (mul_mem_smul_smul (hmem _ hab) (H.dft_mem a b)))
    exact conj_mem_smul (H.nrm_x a.2) (hmem b hb)
  ·
    obtain ⟨f, hfm, h1⟩ := hf g hg g.2
    have hη : sec (t g) - (ConjugatedCochainQuotient c x P g - 1) ∈ (IsLocalRing.maximalIdeal R * 𝔟) • 𝒜.toSubmodule :=
      (Submodule.Quotient.eq (BA₀ 𝒜 𝔟 (IsLocalRing.maximalIdeal R))).1 ((mk_sec (t g)).trans (ht g hg))
    refine ⟨_, mul_mem_smul_left hη (add_mem (one_mem 𝒜) (mem_A_of_smul hfm)), ?_⟩
    have h2 : ConjugatedCochainQuotient c x P g * (x g * P) = P * c g := by
      rw [← mul_assoc, hz, mul_assoc, Matrix.nonsing_inv_mul _ hPu, mul_one]
    calc (1 + sec (t g)) * x g * P
        = ConjugatedCochainQuotient c x P g * (x g * P) + (sec (t g) - (ConjugatedCochainQuotient c x P g - 1)) * (x g * P) := by noncomm_ring
      _ = _ := by
        rw [h2, h1]; noncomm_ring

end ArtinAllFieldsProofs.OrderLiftingStep
