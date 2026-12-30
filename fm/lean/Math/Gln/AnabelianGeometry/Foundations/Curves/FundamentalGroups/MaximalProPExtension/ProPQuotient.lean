import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.FixedField

noncomputable section

open scoped Pointwise

namespace PadicSections
namespace K
namespace S3Base

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E] (p : ℕ)

variable (Om) in
private def IsOpenNormalPPowerIndexOverStabilizers (V : Subgroup (E ≃ₐ[F] E)) : Prop :=
  V.Normal ∧ IsOpen (V : Set (E ≃ₐ[F] E)) ∧ (∀ W ∈ S3Over Om F E, S3Stab F E W ≤ V) ∧
    ∃ n : ℕ, V.index = p ^ n

private theorem sep [IsGalois F E] (H : Subgroup (E ≃ₐ[F] E))
    (hH : H.Normal ∧ IsClosed (H : Set (E ≃ₐ[F] E)) ∧
      (∀ W ∈ S3Over Om F E, S3Stab F E W ≤ H) ∧ IsProPQuotient p H)
    (σ : E ≃ₐ[F] E) (hσ : σ ∉ H) : ∃ V, IsOpenNormalPPowerIndexOverStabilizers Om p V ∧ H ≤ V ∧ σ ∉ V := by
  obtain ⟨hN, hC, hS, hP⟩ := hH
  let U : Set (E ≃ₐ[F] E) := (σ • (H : Set (E ≃ₐ[F] E)))ᶜ
  have UOpen : IsOpen U := ((Homeomorph.mulLeft σ).isClosedMap _ hC).isOpen_compl
  have einU : (1 : E ≃ₐ[F] E) ∈ U := by
    refine Set.mem_compl (fun ⟨l, hl, (hgl : σ * l = 1)⟩ ↦ ?_)
    rw [← inv_eq_iff_mul_eq_one] at hgl
    exact hσ (inv_mem_iff.mp (hgl ▸ hl))
  obtain ⟨L, hL⟩ :=
    (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois U).1 (UOpen.mem_nhds einU)
  have hNn : L.toIntermediateField.fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois L.toIntermediateField).2 L.isGalois
  have hNo : IsOpen (L.toIntermediateField.fixingSubgroup : Set (E ≃ₐ[F] E)) :=
    L.toIntermediateField.fixingSubgroup_isOpen
  have hVn : (L.toIntermediateField.fixingSubgroup ⊔ H).Normal := Subgroup.sup_normal _ _
  have hVo : IsOpen ((L.toIntermediateField.fixingSubgroup ⊔ H : Subgroup (E ≃ₐ[F] E)) :
      Set (E ≃ₐ[F] E)) := Subgroup.isOpen_mono le_sup_left hNo
  refine ⟨L.toIntermediateField.fixingSubgroup ⊔ H,
    ⟨hVn, hVo, fun W hW => (hS W hW).trans le_sup_right, hP _ hVn hVo le_sup_right⟩,
    le_sup_right, ?_⟩
  intro hmem
  rcases Subgroup.mem_sup_of_normal_left.mp hmem with ⟨y, hy, z, hz, hyz⟩
  rw [← eq_mul_inv_iff_mul_eq] at hyz
  exact hL (hyz ▸ hy) (mem_leftCoset σ (inv_mem_iff.mpr hz))

private theorem go_inf (hp : p.Prime) {V V' : Subgroup (E ≃ₐ[F] E)} (hV : IsOpenNormalPPowerIndexOverStabilizers Om p V)
    (hV' : IsOpenNormalPPowerIndexOverStabilizers Om p V') : IsOpenNormalPPowerIndexOverStabilizers Om p (V ⊓ V') := by
  obtain ⟨hN, hO, hS, n, hn⟩ := hV
  obtain ⟨hN', hO', hS', n', hn'⟩ := hV'
  refine ⟨Subgroup.normal_inf_normal V V', ?_, fun W hW => le_inf (hS W hW) (hS' W hW), ?_⟩
  · rw [Subgroup.coe_inf]
    exact hO.inter hO'
  · have h1 : (V ⊓ V').index = V'.relIndex V * V.index := by
      rw [← Subgroup.relIndex_mul_index (inf_le_left : V ⊓ V' ≤ V), inf_comm,
        Subgroup.inf_relIndex_right]
    have h2 : V'.relIndex V ∣ p ^ n' := hn' ▸ Subgroup.relIndex_dvd_index_of_normal V' V
    have h3 : (V ⊓ V').index ∣ p ^ (n' + n) := by
      rw [h1, pow_add, hn]
      exact mul_dvd_mul_right h2 _
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 h3
    exact ⟨m, hm⟩

theorem pq [IsGalois F E] (hp : p.Prime) : IsProPQuotient p (S3N Om F E p) := by
  intro U hUn hUo hle
  have htop : IsOpenNormalPPowerIndexOverStabilizers Om p (⊤ : Subgroup (E ≃ₐ[F] E)) := by
    refine ⟨inferInstance, ?_, fun _ _ => le_top, 0, by simp⟩
    rw [Subgroup.coe_top]
    exact isOpen_univ
  have : Nonempty {V : Subgroup (E ≃ₐ[F] E) // IsOpenNormalPPowerIndexOverStabilizers Om p V} := ⟨⟨⊤, htop⟩⟩
  have hc : IsCompact (U : Set (E ≃ₐ[F] E))ᶜ := hUo.isClosed_compl.isCompact
  have hcl : ∀ i : {V : Subgroup (E ≃ₐ[F] E) // IsOpenNormalPPowerIndexOverStabilizers Om p V},
      IsClosed (i.1 : Set (E ≃ₐ[F] E)) := fun i => OpenSubgroup.isClosed ⟨i.1, i.2.2.1⟩
  have hem : ((U : Set (E ≃ₐ[F] E))ᶜ ∩
      ⋂ i : {V : Subgroup (E ≃ₐ[F] E) // IsOpenNormalPPowerIndexOverStabilizers Om p V}, (i.1 : Set (E ≃ₐ[F] E))) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxU, hx⟩
    apply hxU
    apply hle
    rw [mem_iff]
    intro H hH
    by_contra hxH
    obtain ⟨V, hV, -, hxV⟩ := sep p H hH x hxH
    exact hxV (Set.mem_iInter.1 hx ⟨V, hV⟩)
  have hdir : Directed (· ⊇ ·) (fun i : {V : Subgroup (E ≃ₐ[F] E) // IsOpenNormalPPowerIndexOverStabilizers Om p V} =>
      (i.1 : Set (E ≃ₐ[F] E))) := by
    intro i j
    exact ⟨⟨_, go_inf p hp i.2 j.2⟩, fun x hx => (Subgroup.mem_inf.1 hx).1,
      fun x hx => (Subgroup.mem_inf.1 hx).2⟩
  obtain ⟨⟨V, hV⟩, hVU⟩ := hc.elim_directed_family_closed _ hcl (Set.disjoint_iff_inter_eq_empty.2 hem) hdir
  have hVU' : V ≤ U := by
    intro x hx
    by_contra hxU
    have hx' : x ∈ (U : Set (E ≃ₐ[F] E))ᶜ ∩ (V : Set (E ≃ₐ[F] E)) := ⟨hxU, hx⟩
    rw [hVU.inter_eq] at hx'
    exact hx'
  obtain ⟨n, hn⟩ := hV.2.2.2
  have h := Subgroup.index_dvd_of_le hVU'
  rw [hn] at h
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 h
  exact ⟨m, hm⟩

theorem isProPQuotient_placeSubgroup {g : ℕ} {f : Polynomial Om} {C : KCurve Om F f} (h : SmoothCurveCharZeroSetting E p g C) :
    IsProPQuotient p (S3N Om F E p) := by
  have := hypGalois h
  exact pq p h.prime

end S3Base
end K
end PadicSections

end
