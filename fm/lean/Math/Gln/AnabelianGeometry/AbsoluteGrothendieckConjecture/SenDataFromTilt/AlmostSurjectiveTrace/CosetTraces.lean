import Mathlib

namespace AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂

variable {G : Type*} [Group G]

theorem exists_finset_leftCoset_representatives (M H1 : Subgroup G) [Finite (M ⧸ H1.subgroupOf M)] :
    ∃ Q : Finset G, (∀ q ∈ Q, q ∈ M) ∧ (∀ g ∈ M, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H1) := by
  classical
  have := Fintype.ofFinite (M ⧸ H1.subgroupOf M)
  refine ⟨Finset.univ.image (fun c : M ⧸ H1.subgroupOf M => ((Quotient.out c : M) : G)), ?_, ?_⟩
  · intro q hq
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hq
    exact (Quotient.out c).2
  · intro g hg
    set c : M ⧸ H1.subgroupOf M := (QuotientGroup.mk (⟨g, hg⟩ : M))
    refine ⟨((Quotient.out c : M) : G), ⟨Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · have h1 : (QuotientGroup.mk (Quotient.out c) : M ⧸ H1.subgroupOf M) = QuotientGroup.mk ⟨g, hg⟩ :=
        QuotientGroup.out_eq' c
      have h2 := (QuotientGroup.eq.1 h1)
      rw [Subgroup.mem_subgroupOf] at h2
      simpa using h2
    · rintro q ⟨hq, hqg⟩
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hq
      have h3 : (QuotientGroup.mk (Quotient.out c') : M ⧸ H1.subgroupOf M) = QuotientGroup.mk ⟨g, hg⟩ := by
        apply QuotientGroup.eq.2
        rw [Subgroup.mem_subgroupOf]
        simpa using hqg
      rw [QuotientGroup.out_eq'] at h3
      rw [h3]

theorem smul_sum_coset_translates {F : Type*} [AddCommMonoid F] [DistribMulAction G F]
    (M H1 : Subgroup G) (Q : Finset G) (hQ : ∀ q ∈ Q, q ∈ M)
    (hu : ∀ g ∈ M, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H1)
    (z : F) (hz : ∀ σ ∈ H1, σ ∈ M → σ • z = z) (g : G) (hg : g ∈ M) :
    g • ∑ q ∈ Q, q • z = ∑ q ∈ Q, q • z := by
  classical
  choose! R hR using fun x (hx : x ∈ M) => (hu x hx).exists
  have hgq : ∀ q ∈ Q, g * q ∈ M := fun q hq => M.mul_mem hg (hQ q hq)
  have hgq' : ∀ q ∈ Q, g⁻¹ * q ∈ M := fun q hq => M.mul_mem (M.inv_mem hg) (hQ q hq)
  rw [Finset.smul_sum]
  refine Finset.sum_nbij' (fun q => R (g * q)) (fun q => R (g⁻¹ * q))
    (fun q hq => (hR _ (hgq q hq)).1) (fun q hq => (hR _ (hgq' q hq)).1) ?_ ?_ ?_
  · intro q hq
    have hm := hgq q hq
    refine (hu _ (hgq' _ (hR _ hm).1)).unique (hR _ (hgq' _ (hR _ hm).1)) ⟨hq, ?_⟩
    have : q⁻¹ * (g⁻¹ * R (g * q)) = ((R (g * q))⁻¹ * (g * q))⁻¹ := by group
    rw [this]; exact H1.inv_mem (hR _ hm).2
  · intro q hq
    have hm := hgq' q hq
    refine (hu _ (hgq _ (hR _ hm).1)).unique (hR _ (hgq _ (hR _ hm).1)) ⟨hq, ?_⟩
    have : q⁻¹ * (g * R (g⁻¹ * q)) = ((R (g⁻¹ * q))⁻¹ * (g⁻¹ * q))⁻¹ := by group
    rw [this]; exact H1.inv_mem (hR _ hm).2
  · intro q hq
    have hm := hgq q hq
    have hRm : R (g * q) ∈ M := hQ _ (hR _ hm).1
    have hk : (R (g * q))⁻¹ * (g * q) ∈ M := M.mul_mem (M.inv_mem hRm) hm
    calc g • q • z = (g * q) • z := (mul_smul g q z).symm
      _ = (R (g * q) * ((R (g * q))⁻¹ * (g * q))) • z := by rw [mul_inv_cancel_left]
      _ = R (g * q) • ((R (g * q))⁻¹ * (g * q)) • z := mul_smul _ _ _
      _ = R (g * q) • z := by rw [hz _ (hR _ hm).2 hk]

theorem sum_translates_normalized_eq_one {F : Type*} [Field F] [MulSemiringAction G F]
    (M H1 : Subgroup G) (Q : Finset G) (hQ : ∀ q ∈ Q, q ∈ M)
    (hu : ∀ g ∈ M, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H1)
    (z : F) (hz : ∀ σ ∈ H1, σ ∈ M → σ • z = z) (hy : ∑ q ∈ Q, q • z ≠ 0) :
    (∀ σ ∈ H1, σ ∈ M → σ • (z * (∑ q ∈ Q, q • z)⁻¹) = z * (∑ q ∈ Q, q • z)⁻¹) ∧
      ∑ q ∈ Q, q • (z * (∑ q ∈ Q, q • z)⁻¹) = 1 := by
  have hf := smul_sum_coset_translates M H1 Q hQ hu z hz
  refine ⟨fun σ h1 hm => ?_, ?_⟩
  · rw [smul_mul', smul_inv'', hz σ h1 hm, hf σ hm]
  · have : ∀ q ∈ Q, q • (z * (∑ q ∈ Q, q • z)⁻¹) = q • z * (∑ q ∈ Q, q • z)⁻¹ := by
      intro q hq
      rw [smul_mul', smul_inv'', hf q (hQ q hq)]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, mul_inv_cancel₀ hy]

theorem dedekind_exists_sum_smul_ne_zero {F : Type*} [Field F] [MulSemiringAction G F] (S : Submonoid F)
    (Q : Finset G) (hne : Q.Nonempty)
    (hd : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ∃ x ∈ S, q • x ≠ q' • x) :
    ∃ x ∈ S, ∑ q ∈ Q, q • x ≠ 0 := by
  classical
  by_contra! hc
  let φ : Q → (S →* F) := fun q =>
    (MulSemiringAction.toRingHom G F q.1).toMonoidHom.comp S.subtype
  have hφ : Function.Injective φ := by
    intro a b hab
    by_contra hne'
    have hne'' : a.1 ≠ b.1 := fun h => hne' (Subtype.ext h)
    obtain ⟨x, hx, hxn⟩ := hd a.1 a.2 b.1 b.2 hne''
    exact hxn (DFunLike.congr_fun hab ⟨x, hx⟩)
  have hli := (linearIndependent_monoidHom S F).comp φ hφ
  rw [Fintype.linearIndependent_iff] at hli
  obtain ⟨q0, hq0⟩ := hne
  have h0 := hli (fun _ => 1) (by
    funext s
    simp only [Function.comp_apply, one_smul, Finset.sum_apply]
    have := hc s.1 s.2
    rw [← Finset.sum_coe_sort Q] at this
    simpa [φ] using this) ⟨q0, hq0⟩
  exact one_ne_zero h0

end AbsoluteGrothendieck.SenDataFromTilt.AlmostSurjectiveTrace₂
