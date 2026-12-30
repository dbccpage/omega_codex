import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupOpenSubgroups.PowerQuotientFinite
import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.WeilGroupMap
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OpenSubgroupsBoundedIndex
open LocalCorrespondence

variable {x : LF}

theorem fix_adj {w : x.W} {z : x.Kb} (h : w.1.1 z = z) {L : IntermediateField x.K x.Kb} (hw : w ∈ WeilFixingSubgroup L) :
    w ∈ WeilFixingSubgroup (L ⊔ IntermediateField.adjoin x.K {z}) := by
  show pi x w ∈ (L ⊔ IntermediateField.adjoin x.K {z}).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_comap.1 hw, ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro u hu
  exact ArtinGaloisProofs.KrasnerLocalFields.fix_adjoin _ z h hu

theorem mem_of_fix (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] {z : x.Kb}
    (hz : ∀ w ∈ WeilFixingSubgroup L, w.1.1 z = z) : z ∈ L := by
  set L2 := L ⊔ IntermediateField.adjoin x.K {z} with hL2
  have : FiniteDimensional x.K (IntermediateField.adjoin x.K {z}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral z)
  have hle : L ≤ L2 := le_sup_left
  have hFx : WeilFixingSubgroup L = WeilFixingSubgroup L2 := le_antisymm (fun w hw => fix_adj (hz w hw) hw) (Fx_antitone₂ hle)
  have hfr : Module.finrank x.K L2 ≤ Module.finrank x.K L := by
    rw [← index_weilFixingSubgroup_eq_finrank, ← index_weilFixingSubgroup_eq_finrank, hFx]
  have heq := IntermediateField.eq_of_le_of_finrank_le hle hfr
  rw [heq]
  exact le_sup_right (a := L) (IntermediateField.mem_adjoin_simple_self x.K z)

theorem galAb (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L]
    (hc : ∀ a b : x.W, a * b * a⁻¹ * b⁻¹ ∈ WeilFixingSubgroup L) : IsAbelianGalois x.K L := by
  have hn : Normal x.K L := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ u hu
    obtain ⟨z, hz, rfl⟩ := hu
    set τ : x.Kb ≃ₐ[x.K] x.Kb := AlgEquiv.ofBijective σ (Algebra.IsAlgebraic.algHom_bijective σ)
    set N := IntermediateField.normalClosure x.K L x.Kb
    have hzN : z ∈ N := IntermediateField.le_normalClosure L hz
    obtain ⟨w, hw⟩ := res_surj N (AlgEquiv.restrictNormalHom N τ)
    have hwz : w.1.1 z = σ z := by
      have h1 := res_apply N w ⟨z, hzN⟩
      rw [hw] at h1
      rw [← h1]
      exact AlgEquiv.restrictNormal_commutes τ N ⟨z, hzN⟩
    have hmem : w.1.1 z ∈ L := ?_
    · convert hmem using 1
      exact hwz.symm
    apply mem_of_fix L
    intro h hh
    have h2 : w⁻¹ * h * w ∈ WeilFixingSubgroup L := by
      have := hc w⁻¹ h
      have h3 : w⁻¹ * h * w = (w⁻¹ * h * w⁻¹⁻¹ * h⁻¹) * h := by group
      rw [h3]; exact (WeilFixingSubgroup L).mul_mem this hh
    have h4 := mem_weilFixingSubgroup_iff.1 h2 z hz
    rw [mul_fst, mul_fst, inv_fst] at h4
    have h5 := congrArg w.1.1 h4
    rw [AlgEquiv.apply_symm_apply] at h5
    exact h5
  have : Algebra.IsSeparable x.K L := IntermediateField.isSeparable_tower_bot x.K L
  have : IsGalois x.K L := ⟨⟩
  have hcomm : IsMulCommutative (L ≃ₐ[x.K] L) := ⟨⟨fun g1 g2 => by
    obtain ⟨w1, rfl⟩ := res_surj L g1
    obtain ⟨w2, rfl⟩ := res_surj L g2
    have h1 : res L (w1 * w2 * w1⁻¹ * w2⁻¹) = 1 := by rw [← MonoidHom.mem_ker, ker_res]; exact hc w1 w2
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    calc res L w1 * res L w2 = (res L w1 * res L w2 * (res L w1)⁻¹ * (res L w2)⁻¹) * (res L w2 * res L w1) := by
          group
      _ = res L w2 * res L w1 := by rw [h1, one_mul]⟩⟩
  exact ⟨⟩


def Next (A : Subgroup x.W) (m : ℕ) : Set (Subgroup x.W) :=
  {A' | IsOpen (A' : Set x.W) ∧ 0 < A'.index ∧ A' ≤ A ∧ (∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ A') ∧
    ∀ a ∈ A, a ^ m ∈ A'}

theorem subgroups_finite {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

theorem over_finite (y : LF) {m : ℕ} (hm : m ≠ 0) :
    {T : Subgroup y.Kˣ | ArtinGaloisProofs.RayClassCharacter.LocalPowerSubgroup y.v m ≤ T}.Finite := by
  have := quot_finite y hm
  have := subgroups_finite (G := y.Kˣ ⧸ ArtinGaloisProofs.RayClassCharacter.LocalPowerSubgroup y.v m)
  refine Set.Finite.of_finite_image (f := fun T => T.map (QuotientGroup.mk' (ArtinGaloisProofs.RayClassCharacter.LocalPowerSubgroup y.v m)))
    (Set.toFinite _) ?_
  intro T hT T' hT' h
  have h1 := congrArg (Subgroup.comap (QuotientGroup.mk' (ArtinGaloisProofs.RayClassCharacter.LocalPowerSubgroup y.v m))) h
  simp only [Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at h1
  rwa [sup_eq_left.2 hT, sup_eq_left.2 hT'] at h1

theorem next_finite (hL : LLC) {A : Subgroup x.W} (hA : IsOpen (A : Set x.W)) (hAi : 0 < A.index) {m : ℕ}
    (hm : 0 < m) : (Next A m).Finite := by
  obtain ⟨y, e, -, he⟩ := clause2 hL A hA hAi
  set ι := ArtinGaloisProofs.KrasnerLocalFields.iotaHom hL e with hι
  have hιim : ∀ w', e.Im w' (ι w') := fun w' => ArtinGaloisProofs.KrasnerLocalFields.iota_im hL e w'
  have hrange : ι.range = A := by
    ext w
    rw [MonoidHom.mem_range, he]
    constructor
    · rintro ⟨w', rfl⟩; exact ⟨w', hιim w'⟩
    · rintro ⟨w', hw'⟩; exact ⟨w', ArtinGaloisProofs.KrasnerLocalFields.iota_eq hL e hw'⟩
  obtain ⟨a, ε, r, hIsL⟩ := hL.2.2.1
  have ha : IsArt a := hIsL.1
  have hS := over_finite y hm.ne'
  refine Set.Finite.subset (hS.image fun T => (T.comap (a y)).map ι) ?_
  rintro A' ⟨hA'o, hA'i, hA'A, hcomm, hpow⟩
  set B' := A'.comap ι with hB'
  have hιA : ∀ w', ι w' ∈ A := fun w' => hrange ▸ ⟨w', rfl⟩
  refine ⟨B'.map (a y), ?_, ?_⟩
  · rintro t ⟨s, rfl⟩
    obtain ⟨w', rfl⟩ := (ha y).1 s
    refine ⟨w' ^ m, ?_, by rw [map_pow]; rfl⟩
    show ι (w' ^ m) ∈ A'
    rw [map_pow]
    exact hpow _ (hιA w')
  ·
    have hB'o : IsOpen (B' : Set y.W) := hA'o.preimage (ArtinGaloisProofs.KrasnerLocalFields.iota_cont hL e)
    have hB'i : 0 < B'.index := by
      rw [hB', Subgroup.index_comap, hrange]
      exact Nat.pos_of_ne_zero fun h0 => hA'i.ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.relIndex_dvd_index_of_le hA'A))
    obtain ⟨L'', hfd, hLB⟩ := dict hL hB'o hB'i
    have hab : IsAbelianGalois y.K L'' := galAb L'' fun w1 w2 => by
      rw [hLB, hB', Subgroup.mem_comap, map_mul, map_mul, map_mul, map_inv, map_inv]
      exact hcomm _ (hιA w1) _ (hιA w2)
    have hker : (a y).ker ≤ B' := by
      intro w' hw'
      rw [← hLB, mem_weilFixingSubgroup_iff]
      refine ((ha y).2.2 L'' w').2 ⟨1, ?_⟩
      rw [MonoidHom.mem_ker] at hw'
      rw [hw', map_one, Units.val_one]
    show Subgroup.map ι (Subgroup.comap (a y) (Subgroup.map (a y) B')) = A'
    rw [Subgroup.comap_map_eq, sup_eq_left.2 hker, hB', Subgroup.map_comap_eq, hrange, inf_eq_right.2 hA'A]

end ArtinGaloisProofs.OpenSubgroupsBoundedIndex
