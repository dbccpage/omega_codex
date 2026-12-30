import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.QuotientSpace
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.IdealEntryMatrices
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

section HypV
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.b_smul_le (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) :
    𝔟 • 𝒜.toSubmodule ≤ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule :=
  Submodule.smul_mono_left H.b_le

theorem Hyp.x_mul_eq (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g h : 𝔾 p} (hg : g ∈ D.k) (hh : h ∈ D.k) :
    ∃ f ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule, x (g * h) = (1 + f) * (x g * x h) := by
  obtain ⟨f, hf, e⟩ := H.hx.mul g hg h hh
  exact ⟨f, H.b_smul_le hf, e⟩

theorem Hyp.conj_mul (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g h : 𝔾 p} (hg : g ∈ D.k) (hh : h ∈ D.k) :
    ∀ a ∈ 𝒜, x (g * h) * a * (x (g * h))⁻¹ - x g * (x h * a * (x h)⁻¹) * (x g)⁻¹ ∈
      IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := by
  obtain ⟨f, hf, e⟩ := H.x_mul_eq hg hh
  intro a ha
  have h1 := conj_sub_of_eq ((H.nrm_x hg).mul (H.nrm_x hh)) hf e a ha
  have e2 : x g * (x h * a * (x h)⁻¹) * (x g)⁻¹ = x g * x h * a * (x g * x h)⁻¹ := by
    rw [Matrix.mul_inv_rev]; simp only [mul_assoc]
  rw [e2]; exact h1

theorem Hyp.tr_one (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : Tr 𝒜 (x 1) := by
  obtain ⟨f, hf, h1⟩ := H.x_mul_eq (one_mem D.k) (one_mem D.k)
  have hu : IsUnit (x 1).det := H.det_x (one_mem D.k)
  have hd : IsUnit (1 + f).det := det_unit (res1_one_add le_rfl hf)
  have hA : 1 + f ∈ 𝒜 := add_mem (one_mem 𝒜) (mem_A_of_smul hf)
  have hi : (1 + f)⁻¹ ∈ 𝒜 := matInv_mem 𝒜 hA hd
  have e2 : (1 : Mat n R) = (1 + f) * x 1 := by
    have := congrArg (· * (x 1)⁻¹) h1
    simp only [mul_one] at this
    rw [Matrix.mul_nonsing_inv _ hu, mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ hu, mul_one] at this
    exact this
  have e3 : x 1 = (1 + f)⁻¹ := by rw [Matrix.inv_eq_right_inv e2.symm]
  have hinv : (1 + f)⁻¹ * (1 + f) = 1 := Matrix.nonsing_inv_mul _ hd
  have e4 : x 1 = 1 + (-((1 + f)⁻¹ * f)) := by
    rw [e3]
    calc (1 + f)⁻¹ = (1 + f)⁻¹ * (1 + f) - (1 + f)⁻¹ * f + 0 := by noncomm_ring
      _ = _ := by rw [hinv]; abel
  rw [e4]
  exact tr_one_add (neg_mem (mul_mem_smul_right hi hf))

theorem Hyp.exists_open_tr (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) :
    ∃ U : OpenSubgroup (𝔾 p), ∀ u ∈ U, u ∈ D.k → Tr 𝒜 (x u) := by
  obtain ⟨N, hN⟩ := exists_tr_of_ent (R := R) 𝒜
  obtain ⟨N₀, -, -, hc⟩ := H.hx.cont
  have hev := hc N (1 : D.k.toSubgroup)
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal R] at hev
  obtain ⟨W, hW, hWs⟩ := (mem_nhds_subtype _ _ _).1 hev
  obtain ⟨C, hC, h1C, hCW⟩ := (isTopologicalBasis_isClopen (X := 𝔾 p)).mem_nhds_iff.1 hW
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hC h1C
  refine ⟨U, fun u hu huk => ?_⟩
  have hd : x u - x 1 ∈ IsLocalRing.maximalIdeal R ^ N • N₀ :=
    hWs (show ((⟨u, huk⟩ : D.k.toSubgroup) : 𝔾 p) ∈ W from hCW (hU hu))
  have hx1A : x 1 ∈ 𝒜 := H.hx.memΓ 1 (one_mem D.Γ)
  have hu1 : IsUnit (x 1).det := H.det_x (one_mem D.k)
  have hN1 : Nrm 𝒜 (x 1)⁻¹ := nrm_of_mem (matInv_mem 𝒜 hx1A hu1) (Matrix.isUnit_nonsing_inv_det _ hu1)
  have hw : Nrm 𝒜 (x u * (x 1)⁻¹) := (H.nrm_x huk).mul hN1
  have hinv : x 1 * (x 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu1
  have hwe : x u * (x 1)⁻¹ - 1 = (x u - x 1) * (x 1)⁻¹ := by rw [sub_mul, hinv]
  have htw : Tr 𝒜 (x u * (x 1)⁻¹) := hN _ hw (by rw [hwe]; exact (ent_of_mem_smul hd).mul_right _)
  have e1 : x u = x u * (x 1)⁻¹ * x 1 := by
    rw [mul_assoc, Matrix.nonsing_inv_mul _ hu1, mul_one]
  rw [e1]
  exact tr_mul hw htw H.tr_one

def Hyp.residualConjugationRep (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) :
    D.k.toSubgroup →* (IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R) →ₗ[R] IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)) where
  toFun g := twV 𝒜 (IsLocalRing.maximalIdeal R) (x g) (x g)⁻¹
  map_one' := (twistQuotient_eq_id_iff (H.nrm_x (one_mem D.k)).2).2 H.tr_one
  map_mul' g h := twistQuotient_eq_comp_of_sub_mem (H.nrm_x (mul_mem g.2 h.2)).2 (H.nrm_x g.2).2 (H.nrm_x h.2).2 (H.conj_mul g.2 h.2)

theorem Hyp.residualConjugationRep_eq_one_iff (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) (g : D.k.toSubgroup) :
    H.residualConjugationRep g = 1 ↔ Tr 𝒜 (x g) :=
  twistQuotient_eq_id_iff (H.nrm_x g.2).2

def Hyp.kerV (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : Subgroup (𝔾 p) :=
  H.residualConjugationRep.ker.map D.k.toSubgroup.subtype

theorem Hyp.conj_trivial_of_mem_residualKer (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g : 𝔾 p} (hg : g ∈ H.kerV) : Tr 𝒜 (x g) := by
  obtain ⟨g', hg', rfl⟩ := hg
  exact (H.residualConjugationRep_eq_one_iff g').1 hg'

theorem Hyp.mem_residualKer_of_conj_trivial (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g : 𝔾 p} (hgk : g ∈ D.k) (ht : Tr 𝒜 (x g)) :
    g ∈ H.kerV :=
  ⟨⟨g, hgk⟩, (H.residualConjugationRep_eq_one_iff ⟨g, hgk⟩).2 ht, rfl⟩

theorem Hyp.isClosed_residualKer (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : IsClosed (H.kerV : Set (𝔾 p)) := by
  obtain ⟨U, hU⟩ := H.exists_open_tr
  refine Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (H₁ := (U ⊓ D.k : OpenSubgroup (𝔾 p)).toSubgroup)
    (fun u hu => ?_) (U ⊓ D.k).isOpen)
  have hu' : u ∈ (U : Set (𝔾 p)) ∩ (D.k : Set (𝔾 p)) := by rwa [← OpenSubgroup.coe_inf]
  exact H.mem_residualKer_of_conj_trivial hu'.2 (hU u hu'.1 hu'.2)

theorem Hyp.tr_moving (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {w : Place p} (hw : w ∈ Z) (hnp : w ∉ pPlaces p)
    {g : 𝔾 p} (hg : g ∈ w.I) (hgk : g ∈ D.k) : Tr 𝒜 (x g) := by
  obtain ⟨hm, hwΓ⟩ := (H.hZA w hw).resolve_left hnp
  obtain ⟨q, hqw, hq⟩ := hm.exists_marked D.k
  subst hqw
  obtain ⟨E, hE, f, hf, hτ⟩ := H.hx.chart q hw hq
  have hφ : x q.φ ∈ 𝒜 := H.hx.memΓ q.φ (hwΓ hq.isFrob.mem_D)
  have hadj : (Algebra.adjoin R {x q.φ}).toSubmodule ≤ 𝒜.toSubmodule :=
    fun y hy => (Algebra.adjoin_le (Set.singleton_subset_iff.2 hφ)) hy
  have hE' : E ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := Submodule.smul_mono (H.c_le _) hadj hE
  have hf' := H.b_smul_le hf
  have hτt : Tr 𝒜 (x q.τ) := by
    rw [hτ]; exact tr_mul (nrm_one_add le_rfl hf') (tr_one_add hf') (tr_one_add hE')
  have hτk : q.τ ∈ H.kerV := H.mem_residualKer_of_conj_trivial hq.isTau.1.2 hτt
  exact H.conj_trivial_of_mem_residualKer (hq.isTau.I_le hq.moving H.isClosed_residualKer hτk ⟨hg, hgk⟩)

theorem Hyp.tr_unr (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) :
    ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ D.L → Tr 𝒜 (x g) := by
  intro w hw g hg hgL
  have hgk : g ∈ D.k := Setting.L_le_k D hgL
  by_cases hz : w ∈ Z
  · exact H.tr_moving hz hw hg hgk
  · obtain ⟨f, hf, e⟩ := H.hx.unr w hz g hg hgk
    rw [e, mul_one]; exact tr_one_add (H.b_smul_le hf)

theorem Hyp.x_pow_eq (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {g : 𝔾 p} (hg : g ∈ D.k) (k : ℕ) :
    ∃ f ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule, x (g ^ (k + 1)) = (1 + f) * x g ^ (k + 1) := by
  induction k with
  | zero => exact ⟨0, zero_mem _, by rw [add_zero, one_mul, zero_add, pow_one, pow_one]⟩
  | succ k ih =>
    obtain ⟨f, hf, e⟩ := ih
    obtain ⟨f₁, hf₁, e₁⟩ := H.x_mul_eq (pow_mem hg (k + 1)) hg
    refine ⟨f₁ + f + f₁ * f, add_mem (add_mem hf₁ hf)
      (Submodule.smul_mono_left Ideal.mul_le_left (mul_mem_smul_smul hf₁ hf)), ?_⟩
    rw [pow_succ g (k + 1), e₁, e, pow_succ (x g) (k + 1)]
    noncomm_ring

theorem Hyp.tr_pow (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) :
    ∀ g ∈ D.L, ∃ t : ℕ, Tr 𝒜 (x (g ^ p ^ t)) := by
  intro g hgL
  have hg : g ∈ D.k := Setting.L_le_k D hgL
  obtain ⟨N, hN⟩ := exists_tr_of_ent (R := R) 𝒜
  refine ⟨N, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p ^ N = k + 1 :=
    ⟨p ^ N - 1, (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).symm⟩
  obtain ⟨f, hf, e⟩ := H.x_pow_eq hg k
  rw [← hk] at e
  rw [e]
  have hy : Ent (IsLocalRing.maximalIdeal R) (x g - 1) := fun i j =>
    (IsLocalRing.mem_maximalIdeal _).2 (H.hx.res g hg i j)
  have hent := ent_pow_pt H.p_mem hy N
  rw [add_sub_cancel] at hent
  have hnv : Nrm 𝒜 (x g ^ p ^ N) := (H.nrm_x hg).pow _
  have htv : Tr 𝒜 (x g ^ p ^ N) :=
    hN _ hnv (hent.mono (Ideal.pow_le_pow_right (Nat.le_succ N)))
  exact tr_mul (nrm_one_add le_rfl hf) (tr_one_add hf) htv

end HypV

end ArtinAllFieldsProofs.OrderLiftingStep
