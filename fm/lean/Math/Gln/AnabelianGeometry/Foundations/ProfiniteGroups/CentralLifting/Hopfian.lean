import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.Surjective

namespace PadicSections
namespace G

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]

theorem finiteIndex_of_isOpen_subgroup₄ (K : Subgroup E) (hK : IsOpen (K : Set E)) : K.FiniteIndex := by
  have := K.quotient_finite_of_isOpen hK
  exact Subgroup.finiteIndex_of_finite_quotient

noncomputable def CosetPermutationHom (K : Subgroup E) {n : ℕ} (e : E ⧸ K ≃ Fin n) :
    E →* Equiv.Perm (Fin n) :=
  (Equiv.permCongrHom e).toMonoidHom.comp (MulAction.toPermHom E (E ⧸ K))

theorem cosetPermutationHom_one (K : Subgroup E) [K.Normal] {n : ℕ} (e : E ⧸ K ≃ Fin n) (g : E) :
    CosetPermutationHom K e g = 1 ↔ g ∈ K := by
  have h0 : CosetPermutationHom K e g = 1 ↔ (MulAction.toPerm g : Equiv.Perm (E ⧸ K)) = 1 := by
    unfold CosetPermutationHom
    rw [MonoidHom.comp_apply]
    exact map_eq_one_iff _ (Equiv.permCongrHom e).injective
  rw [h0]
  constructor
  · intro h
    have h1 : ((MulAction.toPerm g : Equiv.Perm (E ⧸ K))) (QuotientGroup.mk 1) = QuotientGroup.mk 1 := by
      rw [h]; rfl
    rw [MulAction.toPerm_apply, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      QuotientGroup.eq] at h1
    simpa using h1
  · intro h
    ext q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    rw [MulAction.toPerm_apply, MulAction.Quotient.smul_mk, smul_eq_mul, Equiv.Perm.coe_one, id_eq]
    rw [QuotientGroup.eq]
    have := (inferInstance : K.Normal).conj_mem g⁻¹ (inv_mem h) y⁻¹
    simpa [mul_assoc] using this

theorem hopfian_injective_of_surjective [TotallyDisconnectedSpace E]
    (fg : ∃ s : Finset E, (Subgroup.closure (s : Set E)).topologicalClosure = ⊤)
    (φ : E →* E) (hc : Continuous φ) (hs : Function.Surjective φ) : Function.Injective φ := by
  obtain ⟨s, hs'⟩ := fg
  have := t2Space_of_totallyDisconnected_group (E := E)
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra hx1
  have hUo : IsOpen ({x}ᶜ : Set E) := isOpen_compl_singleton
  have h1 : (1 : E) ∈ ({x}ᶜ : Set E) := fun h => hx1 (Set.mem_singleton_iff.mp h).symm
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hUo h1
  have hxN : x ∉ N.toSubgroup := fun h => hN h rfl
  set n := N.toSubgroup.index with hn
  let T : Set (Subgroup E) := {K | K.Normal ∧ IsOpen (K : Set E) ∧ K.index = n}
  have key : ∀ K : T, Nat.card (E ⧸ (K : Subgroup E)) = n := fun K => K.2.2.2
  have hfin : ∀ K : T, Finite (E ⧸ (K : Subgroup E)) := fun K =>
    (K : Subgroup E).quotient_finite_of_isOpen K.2.2.1
  let eK : ∀ K : T, E ⧸ (K : Subgroup E) ≃ Fin n := fun K =>
    @Finite.equivFinOfCardEq _ (hfin K) _ (key K)
  let f : T → (s → Equiv.Perm (Fin n)) := fun K g => CosetPermutationHom (K : Subgroup E) (eK K) g
  have hf : Function.Injective f := by
    intro K1 K2 h12
    have hn1 : (K1 : Subgroup E).Normal := K1.2.1
    have hn2 : (K2 : Subgroup E).Normal := K2.2.1
    set ρ1 := CosetPermutationHom (K1 : Subgroup E) (eK K1)
    set ρ2 := CosetPermutationHom (K2 : Subgroup E) (eK K2)
    have hle : (K1 : Subgroup E) ⊓ (K2 : Subgroup E) ≤ MonoidHom.eqLocus ρ1 ρ2 := by
      intro g hg
      show ρ1 g = ρ2 g
      rw [(cosetPermutationHom_one _ _ g).mpr hg.1, (cosetPermutationHom_one _ _ g).mpr hg.2]
    have hopen : IsOpen ((MonoidHom.eqLocus ρ1 ρ2 : Subgroup E) : Set E) :=
      Subgroup.isOpen_mono hle (IsOpen.inter K1.2.2.1 K2.2.2.1)
    have hcl := Subgroup.isClosed_of_isOpen _ hopen
    have hsub : Subgroup.closure (s : Set E) ≤ MonoidHom.eqLocus ρ1 ρ2 := by
      rw [Subgroup.closure_le]
      intro g hg
      exact congrFun h12 ⟨g, hg⟩
    have htop : (⊤ : Subgroup E) ≤ MonoidHom.eqLocus ρ1 ρ2 := by
      rw [← hs']
      exact Subgroup.topologicalClosure_minimal _ hsub hcl
    apply Subtype.ext
    ext g
    have hg : ρ1 g = ρ2 g := htop (Subgroup.mem_top g)
    rw [← cosetPermutationHom_one (K1 : Subgroup E) (eK K1) g, ← cosetPermutationHom_one (K2 : Subgroup E) (eK K2) g]
    exact ⟨fun h => hg ▸ h, fun h => hg.symm ▸ h⟩
  have hTf : Finite T := Finite.of_injective f hf
  let m : T → T := fun K => ⟨(K : Subgroup E).comap φ, by
    have hn1 : (K : Subgroup E).Normal := K.2.1
    refine ⟨inferInstance, hc.isOpen_preimage _ K.2.2.1, ?_⟩
    rw [Subgroup.index_comap_of_surjective _ hs]
    exact K.2.2.2⟩
  have hm : Function.Injective m := by
    intro K1 K2 h
    exact Subtype.ext (Subgroup.comap_injective hs (congrArg Subtype.val h))
  have hms := Finite.surjective_of_injective hm
  obtain ⟨K, hK⟩ := hms ⟨N.toSubgroup, N.isNormal', N.isOpen', rfl⟩
  apply hxN
  have : x ∈ (m K : Subgroup E) := by
    show φ x ∈ (K : Subgroup E)
    rw [hx]; exact Subgroup.one_mem _
  rw [hK] at this
  exact this

end

theorem exists_continuousMulEquiv_of_bijective {E E' : Type} [Group E] [TopologicalSpace E] [CompactSpace E]
    [Group E'] [TopologicalSpace E'] [T2Space E'] (F : E →* E') (hc : Continuous F)
    (hb : Function.Bijective F) : ∃ G : E ≃ₜ* E', ∀ x, G x = F x := by
  let e := MulEquiv.ofBijective F hb
  have hce : Continuous e.toEquiv := hc
  refine ⟨⟨e, hc, ?_⟩, fun x => rfl⟩
  exact hce.continuous_symm_of_equiv_compact_to_t2

end G
end PadicSections
