import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.CuspClassCount

namespace AbsoluteGrothendieck.CrossedProductTowers.TowerReduction₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
  [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem procyclic_le_of_mem₂ {a b : F} (h : a ∈ Cyc b) : Cyc a ≤ Cyc b :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h) (Subgroup.isClosed_topologicalClosure _)

theorem mem_cyc_self₂ (a : F) : a ∈ Cyc a := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers a)

theorem noStableNoncuspidalClass_of_ext {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hE : Ext p ρ1 ρ x) (hN : NoStableNoncuspidalProcyclic p ρ1 x) : NoStableNoncuspidalClass p ρ x := by
  rintro c hc hcx ⟨H, hHo, hH0, hH⟩
  obtain ⟨hG, hA, h3, h4, -⟩ := hE
  have hcont : ∀ τ : G1, Continuous (ρ1 τ) := fun τ => hA.comp (continuous_const.prodMk continuous_id)
  have hmap : ∀ (τ : G1) {a b : F}, a ∈ Cyc b → ρ1 τ a ∈ Cyc (ρ1 τ b) := fun τ _ _ h =>
    AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem (ρ1 τ).toMonoidHom (hcont τ) h
  have hinv : ∀ (τ : G1) (a : F), ρ1 τ⁻¹ (ρ1 τ a) = a := fun τ a => by rw [map_inv]; exact (ρ1 τ).symm_apply_apply a
  have hinv2 : ∀ (τ : G1) (a : F), ρ1 τ (ρ1 τ⁻¹ a) = a := fun τ a => by rw [map_inv]; exact (ρ1 τ).apply_symm_apply a
  have hmax : ∀ τ : G1, MaxCyc (ρ1 τ c) := fun τ =>
    ⟨fun h => hc.1 ((map_eq_one_iff _ (ρ1 τ).injective).1 h), fun c' h => procyclic_le_of_mem₂ (by
      have h1 := hmap τ⁻¹ (h (mem_cyc_self₂ _))
      rw [hinv] at h1
      have h2 := hmap τ (hc.2 _ (procyclic_le_of_mem₂ h1) (mem_cyc_self₂ _))
      rwa [hinv2] at h2)⟩
  obtain ⟨k, z, -, -, hZ⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.supportFinitelyManyProcyclic_holds p H0 F ρ g n α β x hyp
  have hi : ∀ τ : G1, ∃ i t, ρ1 τ c ∈ Cyc (t * z i * t⁻¹) := fun τ => by
    let cj : padicInertiaSubgroup p →* padicInertiaSubgroup p := MonoidHom.mk' (fun σ => ⟨_, AbsoluteGrothendieck.ClosedSurfaceGroups.InertiaExtension.conj_mem_padicInertiaSubgroup p τ σ.2⟩) fun a b =>
      Subtype.ext (by simp [mul_assoc])
    have hcj : Continuous cj := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    have := hZ (AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.stab_main p H0 F ρ g n α β x hyp (ρ1 τ c) (H.comap cj ⊓ H0)
      ((hHo.preimage hcj).inter hyp.1.2.1) inf_le_right fun σ hσ => by
        obtain ⟨t, ht⟩ := hH ⟨cj σ, hH0 hσ.1⟩ hσ.1
        let σ1 : G1 := ⟨_, (h3 σ).1 σ.2⟩
        rw [← h4 _ (τ⁻¹ * σ1 * τ) rfl] at ht
        have e1 : ρ σ (ρ1 τ c) = ρ1 τ (ρ1 (τ⁻¹ * σ1 * τ) c) := by
          rw [← h4 σ σ1 rfl, map_mul, map_mul]
          exact (hinv2 τ _).symm
        have e2 : ρ1 τ t * ρ1 τ c * (ρ1 τ t)⁻¹ = ρ1 τ (t * c * t⁻¹) := by simp
        exact ⟨ρ1 τ t, by
          rw [e1, e2]
          exact le_antisymm (procyclic_le_of_mem₂ (hmap τ (ht ▸ mem_cyc_self₂ _))) (procyclic_le_of_mem₂ (hmap τ (ht ▸ mem_cyc_self₂ _)))⟩)
    exact this.resolve_right (hmax τ).1
  choose i t hit using hi
  have heq : ∀ (τ : G1) (a : F), ρ1 τ c ∈ Cyc a → Cyc (ρ1 τ c) = Cyc a := fun τ a h =>
    le_antisymm (procyclic_le_of_mem₂ h) ((hmax τ).2 a (procyclic_le_of_mem₂ h))
  let St : Subgroup G1 :=
    { carrier := {τ | ∃ s : F, s⁻¹ * ρ1 τ c * s ∈ Cyc c}
      one_mem' := ⟨1, by simpa using mem_cyc_self₂ c⟩
      mul_mem' := by
        rintro a b ⟨s, hs⟩ ⟨s', hs'⟩
        have h1 := hmap a hs'
        rw [heq a _ ((mem_cyc_conj_iff_conj_mem _ _ _).2 hs), mem_cyc_conj_iff_conj_mem] at h1
        exact ⟨ρ1 a s' * s, by simpa [mul_assoc] using h1⟩
      inv_mem' := by
        rintro a ⟨s, hs⟩
        have h1 : s * c * s⁻¹ ∈ Cyc (ρ1 a c) := heq a _ ((mem_cyc_conj_iff_conj_mem _ _ _).2 hs) ▸ mem_cyc_self₂ _
        have h2 := hmap a⁻¹ h1
        rw [hinv] at h2
        exact ⟨(ρ1 a⁻¹ s)⁻¹, by simpa using h2⟩ }
  have hcl : IsClosed (St : Set G1) := isClosedMap_fst_of_compactSpace
    {q : G1 × F | q.2⁻¹ * ρ1 q.1 c * q.2 ∈ Cyc c} ((Subgroup.isClosed_topologicalClosure _).preimage
      ((continuous_snd.inv.mul (hA.comp (continuous_fst.prodMk continuous_const))).mul continuous_snd)) |>
    fun h => by
      convert h using 1
      ext τ
      exact ⟨fun ⟨s, hs⟩ => ⟨(τ, s), hs, rfl⟩, fun ⟨q, hq, e⟩ => ⟨q.2, e ▸ hq⟩⟩
  haveI : Finite (G1 ⧸ St) := Finite.of_injective (fun q : G1 ⧸ St => i q.out) fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    have h1 := hit q'.out
    have h2 : t q.out * z (i q.out) * (t q.out)⁻¹ ∈ Cyc (ρ1 q.out c) := heq _ _ (hit q.out) ▸ mem_cyc_self₂ _
    rw [mem_cyc_conj_iff_conj_mem, ← show i q.out = i q'.out from h] at h1
    have h5 := procyclic_le_of_mem₂ h2 ((mem_cyc_conj_iff_conj_mem (t q.out) _ (t q.out * ((t q'.out)⁻¹ * ρ1 q'.out c * t q'.out) *
      (t q.out)⁻¹)).2 (by simpa [mul_assoc] using h1))
    have h6 := hmap q.out⁻¹ h5
    rw [hinv] at h6
    exact ⟨ρ1 q.out⁻¹ (t q'.out * (t q.out)⁻¹), by simpa [mul_assoc] using h6⟩
  haveI : St.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine hN c hc hcx ⟨St.map G1.subtype, hG.isOpenMap_subtype_val _ (St.isOpen_of_isClosed_of_finiteIndex hcl),
    fun σ ⟨τ, ⟨s, hs⟩, e⟩ => ?_⟩
  obtain rfl : τ = σ := Subtype.ext e
  exact ⟨s, heq τ _ ((mem_cyc_conj_iff_conj_mem _ _ _).2 hs)⟩

theorem exists_open_subgroup_map_mem (hG : IsOpen (G1 : Set (padicAbsGaloisGroup p))) {u : G1 → F} (hu : Continuous u) (h1 : u 1 = 1)
    {V : Subgroup F} (hV : IsOpen (V : Set F)) :
    ∃ N : Subgroup (padicAbsGaloisGroup p), IsOpen (N : Set (padicAbsGaloisGroup p)) ∧ ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ N → u σ ∈ V := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hG.isOpenMap_subtype_val _ (hV.preimage hu)) ⟨1, show u 1 ∈ V from h1 ▸ V.one_mem, rfl⟩
  refine ⟨N, N.isOpen, fun σ hσ => ?_⟩
  obtain ⟨τ, h2, h3⟩ := hN hσ
  obtain rfl : τ = σ := Subtype.ext h3
  exact h2

theorem hom_conj_invariant {V : Subgroup F} {φ : V → ℂ_[p]} (hφ : isContinuousHomToCp p V φ) (a b : V) : φ (a * b * a⁻¹) = φ b := by
  have h1 := hφ.2 (a * b * a⁻¹) a
  rw [inv_mul_cancel_right, hφ.2 a b] at h1
  linear_combination -h1

end
end AbsoluteGrothendieck.CrossedProductTowers.TowerReduction₂
