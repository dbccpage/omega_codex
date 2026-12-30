import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConjugatorsNearOne

namespace AbsoluteGrothendieck.PuncturedLineInertia.Zn
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
noncomputable section

section
variable {G F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F]

theorem conj_mem_cyc_conj₇ {a b : F} (s : F) (h : a ∈ Cyc b) : s⁻¹ * a * s ∈ Cyc (s⁻¹ * b * s) := by
  have := grp_map_mem (MulAut.conj s⁻¹).toMonoidHom
    (show Continuous fun z : F => s⁻¹ * z * s⁻¹⁻¹ from (continuous_const.mul continuous_id).mul continuous_const) h
  simpa using this

theorem exists_isOpen_subgroup_conj_mem_cyc (ρ : G →* MulAut F) (hA : Continuous fun q : G × F => ρ q.1 q.2) (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (hK : ∀ (σ : G) (z : F), z ∈ V → ρ σ z ∈ V) (c : F)
    (hc : ∀ σ : G, ConjCyc c (ρ σ c)) :
    ∃ St : Subgroup G, IsOpen (St : Set G) ∧ ∀ σ ∈ St, ∃ s ∈ V, s⁻¹ * ρ σ c * s ∈ Cyc c := by
  have hmap : ∀ (τ : G) {a b : F}, a ∈ Cyc b → ρ τ a ∈ Cyc (ρ τ b) := fun τ _ _ h =>
    grp_map_mem (ρ τ).toMonoidHom (hA.comp (continuous_const.prodMk continuous_id)) h
  have hinv : ∀ (τ : G) (a : F), ρ τ⁻¹ (ρ τ a) = a := fun τ a => by rw [map_inv]; exact (ρ τ).symm_apply_apply a
  let S : Set G := {σ | ∃ s ∈ V, s⁻¹ * ρ σ c * s ∈ Cyc c}
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro a ⟨s, hsV, hs⟩ b ⟨s', hsV', hs'⟩
    have h1 := grp_le_of_mem hs (conj_mem_cyc_conj₇ s (hmap a hs'))
    exact ⟨ρ a s' * s, V.mul_mem (hK a s' hsV') hsV, by simpa [mul_assoc] using h1⟩
  have h1S : (1 : G) ∈ S := ⟨1, V.one_mem, by simpa using grp_self c⟩
  have hS : IsClosed S := by
    have h := isClosedMap_fst_of_compactSpace
      ({q : G × F | q.2 ∈ V} ∩ {q : G × F | q.2⁻¹ * ρ q.1 c * q.2 ∈ Cyc c})
      (((V.isClosed_of_isOpen hV).preimage continuous_snd).inter
        ((Subgroup.isClosed_topologicalClosure _).preimage
          ((continuous_snd.inv.mul (hA.comp (continuous_fst.prodMk continuous_const))).mul continuous_snd)))
    convert h using 1
    ext τ
    exact ⟨fun ⟨s, hs⟩ => ⟨(τ, s), hs, rfl⟩, fun ⟨q, hq, e⟩ => ⟨q.2, hq.1, e ▸ hq.2⟩⟩
  let St : Subgroup G :=
    { carrier := {σ | σ ∈ S ∧ σ⁻¹ ∈ S}
      one_mem' := ⟨h1S, by rw [inv_one]; exact h1S⟩
      mul_mem' := fun {a b} ha hb => ⟨hmul a ha.1 b hb.1, by rw [mul_inv_rev]; exact hmul _ hb.2 _ ha.2⟩
      inv_mem' := fun {a} ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }
  have hcl : IsClosed (St : Set G) := hS.inter (hS.preimage continuous_inv)
  choose t ht using hc
  have key : ∀ σ τ : G, t σ * (t τ)⁻¹ ∈ V → τ⁻¹ * σ ∈ S := fun σ τ hv => by
    have h1 : ρ σ c ∈ Cyc (t σ * c * (t σ)⁻¹) := ht σ ▸ grp_self _
    have h2 := conj_mem_cyc_conj₇ (t σ * (t τ)⁻¹) h1
    rw [show (t σ * (t τ)⁻¹)⁻¹ * (t σ * c * (t σ)⁻¹) * (t σ * (t τ)⁻¹) = t τ * c * (t τ)⁻¹ by group, ← ht τ] at h2
    have h3 := hmap τ⁻¹ h2
    rw [hinv, map_mul, map_mul, map_inv (ρ τ⁻¹)] at h3
    refine ⟨ρ τ⁻¹ (t σ * (t τ)⁻¹), hK _ _ hv, ?_⟩
    rw [map_mul ρ, MulAut.mul_apply]
    exact h3
  haveI : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  haveI : Finite (G ⧸ St) := Finite.of_injective (fun q : G ⧸ St => (((t q.out)⁻¹ : F) : F ⧸ V)) fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    have h1 : t q.out * (t q'.out)⁻¹ ∈ V := by simpa using QuotientGroup.eq.1 h
    have h2 : t q'.out * (t q.out)⁻¹ ∈ V := by simpa using V.inv_mem h1
    refine QuotientGroup.eq.2 ⟨key _ _ h2, ?_⟩
    rw [mul_inv_rev, inv_inv]
    exact key _ _ h1
  haveI : St.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨St, St.isOpen_of_isClosed_of_finiteIndex hcl, fun σ hσ => hσ.1⟩
end

variable (p : ℕ) [Fact p.Prime]

theorem mem_ZG_of_conjCyc_on_open_subgroup {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hP : ProP p F) (hA : isJointlyContinuousAction p H0 F ρ) (c : F)
    (H : Subgroup (padicInertiaSubgroup p)) (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) (hH : H ≤ H0)
    (hk : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ConjCyc c (ρ σ c)) : c ∈ GaloisEigenclassElements p ρ := by
  intro V hV hcV
  obtain ⟨U0, hU0o, hU01, hU0⟩ := grp_loc_triv p ρ hA V hV
  obtain ⟨H', h1, h2, h3⟩ := exists_openSubgroup_inertia_subset p hH0 U0 hU0o hU01
  have hKo : IsOpen ((H ⊓ H' : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hHo.inter h1
  have hle : H ⊓ H' ≤ H0 := inf_le_left.trans hH
  have hkeep : actionPreservesSubgroup p ρ (H ⊓ H') V := fun σ hσ => mulAut_mem_iff_of_inv_mul_mem le_rfl _ (hU0 σ (h3 σ hσ.2))
  have hic : Continuous (Subgroup.inclusion hle) := continuous_subtype_val.subtype_mk _
  obtain ⟨St, hSo, hSt⟩ := exists_isOpen_subgroup_conj_mem_cyc (ρ.comp (Subgroup.inclusion hle))
    (hA.comp ((hic.comp continuous_fst).prodMk continuous_snd)) V hV
    (fun σ z hz => (hkeep (Subgroup.inclusion hle σ) σ.2 z).2 hz) c
    (fun σ => hk (Subgroup.inclusion hle σ) σ.2.1)
  have hm : St.map (H ⊓ H').subtype ≤ H ⊓ H' := Subgroup.map_subtype_le St
  refine ⟨St.map (H ⊓ H').subtype, hKo.isOpenMap_subtype_val _ hSo, hm.trans hle,
    fun σ hσ => hkeep σ (hm hσ), fun σ ⟨τ, hτ, e1⟩ => ?_⟩
  obtain rfl : Subgroup.inclusion hle τ = σ := Subtype.ext e1
  obtain ⟨s, hs, h4⟩ := hSt τ hτ
  obtain ⟨e, he, rfl, h5⟩ := exists_padicInt_hom_range_cyc p hP c
  obtain ⟨u, hu⟩ := (h5 _).1 h4
  refine ⟨Multiplicative.toAdd u, fun l hl => ?_⟩
  have h6 := hom_padicPower_mul p (V.isClosed_of_isOpen hV) hl e he 1 hcV (Multiplicative.toAdd u)
  rw [mul_one, ofAdd_toAdd] at h6
  have h7 : ρ (Subgroup.inclusion hle τ) (e (Multiplicative.ofAdd 1)) = s * e u * s⁻¹ := by
    rw [hu, MonoidHom.comp_apply]; group
  rw [h7, isHom_conj_eq p hl hs h6.1, h6.2]

theorem procyclicClasses_holds : StableProcyclicClassMem p := by
  rintro H0 F _ _ _ _ _ _ ρ n x hH0 hP hA hZ c - hcx ⟨H, hHo, hH, hk⟩
  exact hcx (hZ (mem_ZG_of_conjCyc_on_open_subgroup p ρ hH0 hP hA c H hHo hH hk))

theorem procyclicClass_main : ProPPadicPowers p → StableProcyclicClassMem p := fun _ => procyclicClasses_holds p

end
end AbsoluteGrothendieck.PuncturedLineInertia.Zn
