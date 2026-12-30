import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.PadicPairingVanishing

namespace AbsoluteGrothendieck.ProPTreeDecomposition.TreeCuspOrthogonality
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

def sd_OrthAt (W : Subgroup D) (c c' : D) : Prop :=
  ∀ (g' : ℕ) (a' b' : Fin g' → W), SurfSys p W g' a' b' → ∀ y y', IsLift W c y → IsLift W c' y' →
    Orth p a' b' y y'

theorem sd_cyc_conj (s : D) {c x : D} (hx : x ∈ Cyc c) : s * x * s⁻¹ ∈ Cyc (s * c * s⁻¹) := by
  have hc : Continuous (fun z : D => s * z * s⁻¹) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hx' : x ∈ closure (Subgroup.zpowers c : Set D) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hx
  have := map_mem_closure hc hx' (t := (Subgroup.zpowers (s * c * s⁻¹) : Set D)) (fun z hz => by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, conj_zpow⟩)
  rw [← Subgroup.topologicalClosure_coe] at this
  exact this

theorem sd_cyc_mem (c : D) : c ∈ Cyc c := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers c)

theorem sd_cyc_le {W : Subgroup D} (hW : IsOpen (W : Set D)) {x : D} (hx : x ∈ W) : Cyc x ≤ W :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).mpr hx) (W.isClosed_of_isOpen hW)

theorem sd_lift_pow {W' : Subgroup D} (hWo : IsOpen (W' : Set D)) (hWn : W'.Normal) (c : D) {e0 : ℕ}
    (he0 : 0 < e0) (hW : c ^ e0 ∈ W') (hmin : ∀ m : ℕ, 0 < m → m < e0 → c ^ m ∉ W') (s : D) :
    IsLift W' c ((s * c * s⁻¹) ^ e0) ∧ Cyc ((s * c * s⁻¹) ^ e0) = Cyc (s * c * s⁻¹) ⊓ W' := by
  have hcp : ∀ m : ℕ, (s * c * s⁻¹) ^ m ∈ W' ↔ c ^ m ∈ W' := fun m => by
    rw [conj_pow]
    constructor
    · intro h; have := hWn.conj_mem _ h s⁻¹; simpa [mul_assoc] using this
    · intro h; exact hWn.conj_mem _ h s
  have e := cyc_pow_eq_cyc_inf hWo he0 ((hcp e0).mpr hW) (fun m hm hlt h => hmin m hm hlt ((hcp m).mp h))
  exact ⟨⟨s, e⟩, e⟩

theorem sd_desc [CompactSpace D] [T2Space D] [TotallyDisconnectedSpace D] (hP : ProP p D)
    (hSD : Surf p (⊤ : Subgroup D)) {W W' : Subgroup D} (hWn : W.Normal) (hWo : IsOpen (W : Set D))
    (hW'n : W'.Normal) (hW'o : IsOpen (W' : Set D)) (hle : W' ≤ W) (c c' : D)
    (h' : sd_OrthAt p W' c' c) : sd_OrthAt p W c c' := by
  classical
  intro g a b hS y y' hy hy' l hl hdual
  obtain ⟨t, ht⟩ := hy
  obtain ⟨t', ht'⟩ := hy'
  have hyW : y ∈ W := by have h1 := sd_cyc_mem y; rw [ht] at h1; exact h1.2
  have hyc : y ∈ Cyc (t * c * t⁻¹) := by have h1 := sd_cyc_mem y; rw [ht] at h1; exact h1.1
  have hy'W : y' ∈ W := by have h1 := sd_cyc_mem y'; rw [ht'] at h1; exact h1.2
  obtain ⟨g2, a2, b2, hS2⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p D hP hSD W' hW'o
  have : Finite (D ⧸ W') := W'.quotient_finite_of_isOpen hW'o
  have : W'.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hK0 : 0 < W'.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have hex : ∀ x : D, ∃ n, 0 < n ∧ x ^ n ∈ W' := fun x => ⟨W'.index, hK0, Subgroup.pow_index_mem W' x⟩
  set n := Nat.find (hex y') with hndef
  obtain ⟨hn0, hnW⟩ := Nat.find_spec (hex y')
  have hnmin : ∀ m : ℕ, 0 < m → m < n → y' ^ m ∉ W' := fun m hm hlt hmW =>
    Nat.find_min (hex y') hlt ⟨hm, hmW⟩
  have hlift' : IsLift W' c' (y' ^ n) := by
    refine ⟨t', ?_⟩
    rw [cyc_pow_eq_cyc_inf hW'o hn0 hnW hnmin, ht', inf_assoc, inf_eq_right.mpr hle]
  obtain ⟨ℓ2, hℓ2, hd2⟩ := exists_surfaceForm_eq_eval p hS2 hnW
  set e0 := Nat.find (hex c) with hyp386
  obtain ⟨he0, he0W⟩ := Nat.find_spec (hex c)
  have he0min : ∀ m : ℕ, 0 < m → m < e0 → c ^ m ∉ W' := fun m hm hlt hmW =>
    Nat.find_min (hex c) hlt ⟨hm, hmW⟩
  have hvan0 : ∀ s : D, ∀ z ∈ Cyc (s * c * s⁻¹) ⊓ W', ℓ2 z = 0 := by
    intro s z hz
    obtain ⟨hL, hC⟩ := sd_lift_pow hW'o hW'n c he0 he0W he0min s
    have hmem : (s * c * s⁻¹) ^ e0 ∈ W' := by
      have h1 := sd_cyc_mem ((s * c * s⁻¹) ^ e0); rw [hC] at h1; exact h1.2
    have h0 := h' g2 a2 b2 hS2 (y' ^ n) _ hlift' hL ℓ2 hℓ2 hd2
    rw [← hC] at hz
    exact padicHom_eq_zero_on_cyc p hℓ2 (sd_cyc_le hW'o hmem) h0 z hz
  set K := W'.index with hKdef
  have hyK : y ^ K ∈ Cyc (t * c * t⁻¹) := (Cyc (t * c * t⁻¹)).pow_mem hyc K
  have hwW : y ^ K ∈ W' := Subgroup.pow_index_mem W' y
  have hvan : ∀ s : D, ℓ2 (s⁻¹ * y ^ K * s) = 0 := by
    intro s
    apply hvan0 (s⁻¹ * t)
    refine ⟨?_, ?_⟩
    · have := sd_cyc_conj s⁻¹ hyK
      rw [inv_inv] at this
      rw [show s⁻¹ * t * c * (s⁻¹ * t)⁻¹ = s⁻¹ * (t * c * t⁻¹) * s by group]
      exact this
    · exact (inv_mul_mul_mem_iff_of_normal hW'n s (y ^ K)).mpr hwW
  obtain ⟨_⟩ := nonempty_fintype_quotient_subgroupOf (U := W) hW'o
  have hwV : y ^ K ∈ W := hle hwW
  have hcor : homCorestriction p W W' ℓ2 (y ^ K) = 0 := by
    rw [show y ^ K = ((⟨y ^ K, hwV⟩ : W) : D) from rfl, homCorestriction_apply]
    apply Finset.sum_eq_zero
    intro q _
    have hq : (⟨y ^ K, hwV⟩ : W)⁻¹ • q = q := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rw [smul_mk_subgroupOf]
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      apply QuotientGroup.eq.mpr
      rw [Subgroup.mem_subgroupOf]
      simp only [mul_inv_rev, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv]
      have := (inv_mul_mul_mem_iff_of_normal hW'n ((q.out : W) : D) (y ^ K)).mpr hwW
      simpa [mul_assoc] using this
    rw [hq]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact hvan _
  obtain ⟨ε, hε⟩ := intersectionProjectionFormula_holds p D hP W W' hWo hW'o hle g g2 a b a2 b2 hS hS2
  have hlk : IsHom p W (fun x => (K : ℤ_[p]) * l x) :=
    ⟨continuousOn_const.mul hl.1, fun x hx z hz => by simp only [hl.2 x hx z hz]; ring⟩
  have hdk : ∀ L, IsHom p W L → om p a b (fun x => (K : ℤ_[p]) * l x) L = L (y ^ K) := by
    intro L hL
    rw [AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2.surfaceForm_smul_left, hdual L hL, padicHom_map_pow p hL hyW]
  have e := hε _ ℓ2 hlk hℓ2
  rw [hdk _ (homCorestriction_isHom p hW'o hℓ2), hcor, mul_zero, surfaceForm_eq_neg_swap, hd2 _ (padicHom_restrict_of_le p hle hlk)] at e
  rw [padicHom_map_pow p hl hy'W, neg_eq_zero] at e
  have hK : (K : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hK0.ne'
  have hn : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  rcases mul_eq_zero.mp e with h | h
  · exact absurd h hK
  · rcases mul_eq_zero.mp h with h2 | h2
    · exact absurd h2 hn
    · exact h2

end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.TreeCuspOrthogonality
