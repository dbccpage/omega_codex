import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.CommonDenominator

namespace PadicSections.G.ReductionWithoutDefect
open _root_.PadicSections.B _root_.PadicSections.V IsLocalRing

variable {E L : Type} [Field E] [Field L] [Algebra E L] {T : Finset L}

open Classical in
theorem ind_ae (D : DegreeOnePlaceMulTable E L T) {r : ℕ} (f : Fin r → L) (hf : LinearIndependent E f) :
    ∃ Z : Finset E, ∀ u : ValuationSubring E, (∀ z ∈ Z, z ∈ u) → ∀ (Fb : Type) [Field Fb]
      [Algebra (ResidueField u) Fb] (G : GoodRed E u L Fb), D.x ∈ G.A → (∀ i, D.om i ∈ G.A) →
      LinearIndependent (ResidueField u) (fun a : ℕ × Fin (D.m + 1) => G.red D.x ^ a.1 * G.red (D.om a.2)) →
      (∀ i, f i ∈ G.A) → LinearIndependent (ResidueField u) (fun i => G.red (f i)) := by
  obtain ⟨q, hq, hq0, hpq⟩ := common_den D f (fun i => hf.ne_zero i)
  choose c hc using fun i => (Finsupp.mem_span_range_iff_exists_finsupp).1 (hpq i)
  obtain ⟨cq, hcq⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hq
  let ev : (ℕ × Fin (D.m + 1) →₀ E) →ₗ[E] L := Finsupp.linearCombination E (mono D)
  have hev : ∀ c', ev c' = c'.sum fun a r => r • mono D a := fun c' => Finsupp.linearCombination_apply E c'
  let Λ : (Fin r → E) →ₗ[E] (ℕ × Fin (D.m + 1) →₀ E) :=
    { toFun := fun μ => ∑ i, μ i • c i
      map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Finset.smul_sum, smul_smul] }
  have hΛ : LinearMap.ker Λ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro μ hμ
    have h1 : ev (Λ μ) = (∑ i, μ i • f i) * q := by
      have h5 : ev (Λ μ) = ∑ i, μ i • ev (c i) := by
        simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
      rw [h5, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hev, hc, smul_mul_assoc]
    rw [hμ, map_zero] at h1
    have h2 : ∑ i, μ i • f i = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h hq0
    exact funext (Fintype.linearIndependent_iff.1 hf μ h2)
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective Λ hΛ
  let J : Finset (ℕ × Fin (D.m + 1)) := Finset.univ.biUnion fun i => (c i).support
  have hJ : ∀ l, (c l).support ⊆ J := fun l a ha => Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, ha⟩
  let B : ℕ × Fin (D.m + 1) → Fin r → E := fun j => ψ (Finsupp.single j 1)
  have hid : ∀ l i, ∑ j ∈ J, c l j * B j i = if l = i then 1 else 0 := by
    intro l i
    have hcl : c l = ∑ j ∈ J, c l j • Finsupp.single j (1 : E) := by
      conv_lhs => rw [← Finsupp.sum_single (c l)]
      rw [Finsupp.sum_of_support_subset _ (hJ l) _ (fun j _ => Finsupp.single_zero j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hL : Λ (Pi.single l 1) = c l := by
      simp [Λ, Pi.single_apply]
    have hψ' : ψ (c l) = Pi.single l 1 := by
      rw [← hL]; exact LinearMap.congr_fun hψ _
    have := congrFun hψ' i
    rw [hcl, map_sum] at this
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this, Pi.single_apply]
    by_cases h : l = i
    · subst h; simp
    · simp [h, Ne.symm h]
  let Zc : Finset E := Finset.univ.biUnion fun l => (c l).support.image (c l)
  let ZB : Finset E := J.biUnion fun j => Finset.univ.image (B j)
  let Zq : Finset E := cq.support.image cq
  refine ⟨Zc ∪ ZB ∪ Zq ∪ Zq.image (·⁻¹), ?_⟩
  intro u hZ Fb _ _ G hx hom hli hfA
  have hZ' : ∀ z, (z ∈ Zc ∨ z ∈ ZB ∨ z ∈ Zq ∨ z ∈ Zq.image (·⁻¹)) → z ∈ u := by
    intro z hz; apply hZ; simp only [Finset.mem_union]; tauto
  have hcu : ∀ l a, c l a ∈ u := by
    intro l a
    by_cases ha : a ∈ (c l).support
    · exact hZ' _ (Or.inl (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩))
    · rw [Finsupp.notMem_support_iff.1 ha]; exact zero_mem u
  have hBu : ∀ j ∈ J, ∀ i, B j i ∈ u := fun j hj i =>
    hZ' _ (Or.inr (Or.inl (Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)))
  have hcqu : ∀ a, cq a ∈ u ∧ (cq a)⁻¹ ∈ u := by
    intro a
    by_cases ha : a ∈ cq.support
    · exact ⟨hZ' _ (Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem _ ha)))),
        hZ' _ (Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ ha)))))⟩
    · rw [Finsupp.notMem_support_iff.1 ha]; simp
  obtain ⟨aq, haq⟩ : ∃ a, cq a ≠ 0 := by
    by_contra h; push Not at h; apply hq0
    rw [← hcq, show cq = 0 from Finsupp.ext fun a => by simp [h a]]; simp
  obtain ⟨hqA, hqv⟩ := sum_unit D G hx hom hli cq (fun a => (hcqu a).1) aq haq (hcqu aq).2
  rw [hcq] at hqA hqv
  have hrq : G.red q ≠ 0 := by
    rw [Defs_red_mem G hqA]; intro hz
    have := (G.res_eq_zero ⟨q, hqA⟩).1 hz
    rw [hqv] at this; exact lt_irrefl _ this
  let cu : Fin r → ℕ × Fin (D.m + 1) → u := fun l a => ⟨c l a, hcu l a⟩
  let Bu : ℕ × Fin (D.m + 1) → Fin r → u := fun j i => if h : j ∈ J then ⟨B j i, hBu j h i⟩ else 0
  have hidu : ∀ l i, ∑ j ∈ J, residue u (cu l j) * residue u (Bu j i) = if l = i then 1 else 0 := by
    intro l i
    have h1 : ∑ j ∈ J, cu l j * Bu j i = if l = i then 1 else 0 := by
      apply Subtype.ext
      rw [show ((∑ j ∈ J, cu l j * Bu j i : u) : E) = u.subtype (∑ j ∈ J, cu l j * Bu j i) from rfl, map_sum]
      rw [Finset.sum_congr rfl (g := fun j => c l j * B j i) (fun j hj => by simp [cu, Bu, hj]), hid l i]
      split_ifs <;> simp
    have h2 := congrArg (residue u) h1
    rw [map_sum] at h2
    simp only [map_mul] at h2
    rw [h2]; split_ifs <;> simp
  have hred : ∀ l, G.red (f l) * G.red q = ∑ a ∈ J, algebraMap (ResidueField u) Fb (residue u (cu l a)) *
      (G.red D.x ^ a.1 * G.red (D.om a.2)) := by
    intro l
    rw [← red_mul G (hfA l) hqA, ← hc l, (red_sum D G hx hom (c l) (hcu l)).2]
    refine Finset.sum_subset (hJ l) fun a _ ha => ?_
    have : cu l a = 0 := Subtype.ext (Finsupp.notMem_support_iff.1 ha)
    show algebraMap (ResidueField u) Fb (residue u (cu l a)) * _ = 0
    rw [this, map_zero, map_zero, zero_mul]
  rw [Fintype.linearIndependent_iff]
  intro μ hμ
  have h0 : ∑ a ∈ J, (∑ l, μ l * residue u (cu l a)) • (G.red D.x ^ a.1 * G.red (D.om a.2)) = 0 := by
    have h4 : (∑ l, μ l • G.red (f l)) * G.red q = 0 := by rw [hμ, zero_mul]
    rw [Finset.sum_mul] at h4
    simp only [smul_mul_assoc, hred, Finset.smul_sum] at h4
    rw [Finset.sum_comm] at h4
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h4
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Algebra.smul_def, map_mul]; ring
  have h3 := linearIndependent_iff'.1 hli J _ h0
  intro i
  calc μ i = ∑ l, μ l * (if l = i then 1 else 0) := by simp
    _ = ∑ l, μ l * ∑ j ∈ J, residue u (cu l j) * residue u (Bu j i) := by simp only [hidu]
    _ = ∑ j ∈ J, (∑ l, μ l * residue u (cu l j)) * residue u (Bu j i) := by
        simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; simp only [mul_assoc]
    _ = 0 := Finset.sum_eq_zero fun j hj => by rw [h3 j hj, zero_mul]

end PadicSections.G.ReductionWithoutDefect
