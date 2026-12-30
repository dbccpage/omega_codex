import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.Conjugates
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AugmentationLimit
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} (A : F0 D)

lemma mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ y ∈ k, g y = y := IntermediateField.mem_fixingSubgroup_iff k g

lemma exists_moves {l : ℕ} (hl : l.Prime) {L1 L2 : Fld} (h : ArtinGalois.Data.CycExt l L1 L2) : ∃ g ∈ Gal L1, g ∉ Gal L2 := by
  obtain ⟨hle, hfd, hrank, -, -⟩ := h
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have hle' : L2 ≤ L1 := by
    intro y hy
    rw [← InfiniteGalois.fixedField_fixingSubgroup L1, IntermediateField.mem_fixedField_iff]
    intro g hg
    exact (mem_gal.1 (hne g hg)) y hy
  have e : L1 = L2 := le_antisymm hle hle'
  subst e
  have := hfd
  have hpos : 0 < Module.finrank ℚ L1 := Module.finrank_pos
  have h2 := hl.two_le
  have : l * Module.finrank ℚ L1 ≥ 2 * Module.finrank ℚ L1 := Nat.mul_le_mul_right _ h2
  omega

lemma cc_pow {σ : AbsGaloisRat} (hσ : σ ∈ Gal D.F) (hc : A.cc σ = 1) (hω : A.ω σ = 1) (k : ℕ) :
    A.cc (σ ^ k) = k ∧ A.ω (σ ^ k) = 1 := by
  induction k with
  | zero => simp [ArtinGaloisProofs.F8E_8b.cc_one, ArtinGaloisProofs.F8E_8b.omega_one]
  | succ k ih =>
    have hk : σ ^ k ∈ Gal D.F := pow_mem hσ k
    rw [pow_succ, A.cocyc _ hk _ hσ, A.ωmul _ hk _ hσ, ih.1, ih.2, hc, hω]
    push_cast; ring_nf; simp

lemma exists_mem_gal_notMem_mem_gal_Kt {L1 L2 : Fld} {l : ℕ} (hl : l.Prime) (hK : D.K ≤ L1) (hC : ArtinGalois.Data.CycExt l L1 L2)
    (hR : A.Rot L2) (hB : ∀ g ∈ Gal L1, g ∉ Gal L2 → A.ω g = 1) :
    ∃ g ∈ Gal L1, g ∉ Gal L2 ∧ g ∈ Gal A.TildeCompositumField := by
  obtain ⟨g0, hg0, hg0'⟩ := exists_moves hl hC
  obtain ⟨-, σ, hσ, hσc, hσω⟩ := hR
  have h21 : Gal L2 ≤ Gal L1 := ArtinGaloisProofs.F8E_8a.gal_mono hC.1
  have h1K : Gal L1 ≤ Gal D.K := ArtinGaloisProofs.F8E_8a.gal_mono hK
  have hKF : ∀ {x}, x ∈ Gal D.K → x ∈ Gal D.F := fun h => ArtinGaloisProofs.F8E_8b.kF_F (ArtinGaloisProofs.F8E_8b.K_kF h)
  have hσF : σ ∈ Gal D.F := hKF (h1K (h21 hσ))
  have hg0F : g0 ∈ Gal D.F := hKF (h1K hg0)
  set k := (-(A.cc g0)).val
  obtain ⟨ck, ωk⟩ := cc_pow A hσF hσc hσω k
  have hω0 := hB g0 hg0 hg0'
  refine ⟨g0 * σ ^ k, mul_mem hg0 (pow_mem (h21 hσ) k), fun h => hg0' ?_, ?_⟩
  · have := mul_mem h (inv_mem (pow_mem hσ k))
    rwa [mul_inv_cancel_right] at this
  · refine (ArtinGaloisProofs.F8E_8b.mem_galoisGroup_iff_cosetClass_omega A).2 ⟨h1K (mul_mem hg0 (pow_mem (h21 hσ) k)), ?_, ?_⟩
    · rw [A.cocyc _ hg0F _ (pow_mem hσF k), ck, hω0]
      simp [k]
    · rw [A.ωmul _ hg0F _ (pow_mem hσF k), ωk, hω0, mul_one]

lemma exists_eventually_pow_mem_gal {L : ℕ → Fld} (h : IsLimField B.p L) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ D.K ≤ N ∧ ∃ b : ℕ, ∀ᶠ n in NatHyperfilter₂, ∀ h ∈ Gal N, h ^ (B.p ^ b) ∈ Gal (L n) := by
  obtain ⟨N0, b, hfd, hev⟩ := h
  have := hfd
  have : FiniteDimensional ℚ D.K := inferInstance
  refine ⟨N0 ⊔ D.K, IntermediateField.finiteDimensional_sup _ _, le_sup_right, b, ?_⟩
  filter_upwards [hev] with n hn
  obtain ⟨M, k, hNM, hLM, hst, hidx, hkb, -⟩ := hn
  intro g hg
  have hg0 : g ∈ Gal N0 := ArtinGaloisProofs.F8E_8a.gal_mono le_sup_left hg
  set H := (Gal M).subgroupOf (Gal N0)
  have hnorm : H.Normal := by
    refine ⟨fun x hx y => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    rw [mem_gal] at hx ⊢
    intro z hz
    have hz' : ((y : AbsGaloisRat)⁻¹) z ∈ M := hst _ (inv_mem y.2) z hz
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply]
    rw [hx _ hz']
    show (y : AbsGaloisRat) ((y : AbsGaloisRat)⁻¹ z) = z
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hpow := H.pow_index_mem (⟨g, hg0⟩ : Gal N0)
  have hi : H.index = B.p ^ k := hidx
  rw [hi, Subgroup.mem_subgroupOf] at hpow
  have hM : g ^ (B.p ^ k) ∈ Gal M := by simpa using hpow
  have hb : g ^ (B.p ^ b) ∈ Gal M := by
    rw [show B.p ^ b = B.p ^ k * B.p ^ (b - k) by rw [← pow_add]; congr 1; omega, pow_mul]
    exact pow_mem hM _
  exact ArtinGaloisProofs.F8E_8a.gal_mono hLM hb

end ArtinGaloisProofs.AugmentationLimit
