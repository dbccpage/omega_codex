import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.ClosedSubgroupOfPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.LiftConstruction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FiltrationQuotient

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' B'' P E' P' E'' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group B''] [TopologicalSpace B''] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  [Group P'] [TopologicalSpace P'] [Group E''] [TopologicalSpace E''] {χ : B →* ℤ_[p]ˣ}
  {M : Mx χ g n F E} {r : B' →* E} {r' : B'' →* E} (A : AddedCusp M r P E') (A' : AddedCusp M r' P' E'')
def isNormalisedIsoOverBases (α : P ≃* P') : Prop := Continuous α ∧ Continuous α.symm ∧ (∀ q, A'.φ (α q) = A.φ q) ∧
  (∀ k t, IsConj (A'.N.S.c k (ofAdd t)) (α (A.N.S.c k (ofAdd t)))) ∧
  ∀ t, α (A.N.S.c (Fin.last n) (ofAdd t)) = A'.N.S.c (Fin.last n) (ofAdd t)
theorem exists_isNormalisedIsoOverBases [Pf P] [Pf P'] (α : P ≃ₜ* P') (h : IsAddedCuspEquivariantIso A A' (fun _ => 1) ⊥ α) : ∃ β : P ≃* P', isNormalisedIsoOverBases A A' β := by
  obtain ⟨h1, h2, ⟨k, h3, h4⟩, -⟩ := h
  have hc : Continuous (α.toMulEquiv.trans (MulAut.conj k⁻¹)) := by
    change Continuous fun x => k⁻¹ * α x * k⁻¹⁻¹
    fun_prop
  refine ⟨α.toMulEquiv.trans (MulAut.conj k⁻¹), hc, ?_, fun q => ?_, fun i t => ?_, fun t => ?_⟩
  · change Continuous fun x => α.symm (k⁻¹⁻¹ * x * k⁻¹)
    fun_prop
  · change A'.φ (k⁻¹ * α q * k⁻¹⁻¹) = _
    simp [h3, h1]
  · refine isConj_map_ofAdd_of_isConj_one (α.toMulEquiv.trans (MulAut.conj k⁻¹)).toMonoidHom hc _ _ ?_ t
    exact (h2 i).trans (isConj_iff.2 ⟨k⁻¹, rfl⟩)
  · have := map_ofAdd_eq_ofAdd_mul_of_map_one (α.toMulEquiv.trans (MulAut.conj k⁻¹)).toMonoidHom hc (A.N.S.c (Fin.last n)) (A'.N.S.c (Fin.last n)) 1 (by
      change k⁻¹ * α _ * k⁻¹⁻¹ = _
      rw [h4]; group) t
    rwa [one_mul] at this
theorem bl_congr_kernelConj_of_normalised (hCU : HyperbolicSurfaceCuspLemma) [Pf P] [Pf E'] [Pf P'] (h : 2 < 2 * g + n) (α : P ≃* P') (hN : isNormalisedIsoOverBases A A' α) (e : E') (he : e ∈ LastCuspNormalisingLifts A) :
    (FilledGroupOfAddedCusp A' h).IsLastCuspAutomorphism (MulAut.congr α (KernelConj A.N e), KernelConj M (r (A.N.π e)), χ (M.π (r (A.N.π e)))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN
  refine ⟨?_, fun q => ?_, fun t => ?_, ?_⟩
  · exact h1.comp ((continuous_kernelConj_apply A.N continuous_const continuous_id).comp h2)
  · obtain ⟨y, rfl⟩ := α.surjective q
    change A'.φ (α (KernelConj A.N e (α.symm (α y)))) = KernelConj M _ (A'.φ (α y))
    rw [α.symm_apply_apply, h3, h3, phi_kernelConj_eq_kernelConj_phi, he.1]
  · change α (KernelConj A.N e (α.symm (A'.N.S.c (Fin.last n) (ofAdd t)))) = A'.N.S.c (Fin.last n) (ofAdd _)
    rw [← h5, α.symm_apply_apply, he.2, h5]
  · refine exists_perm_isConj_cusp_generators hCU A'.N.S (by omega) _ _ fun i => ?_
    obtain ⟨i', hi⟩ := (A.N.mark e _ (j_kernelConj A.N e)).1 i
    refine ⟨i', (h4 i' _).trans ((α.toMonoidHom.map_isConj hi).trans ?_)⟩
    have := (MulAut.congr α (KernelConj A.N e)).toMonoidHom.map_isConj (h4 i 1).symm
    simpa using this
theorem exists_continuous_hom_lift_kernelConj (hCU : HyperbolicSurfaceCuspLemma) [Pf P] [Pf E'] [Pf P'] [Pf E] [T2Space B'] (h : 2 < 2 * g + n) (hr : Continuous r) (hχ : Continuous χ) (α : P ≃* P') (hN : isNormalisedIsoOverBases A A' α)
    (C : Subgroup (MulAut P' × MulAut F × ℤ_[p]ˣ)) [TopologicalSpace C] (hC : ∀ b, b ∈ C ↔ (FilledGroupOfAddedCusp A' h).IsLastCuspAutomorphism b)
    (hc : ∀ (Z : Type) [TopologicalSpace Z] (β : Z → C), (∀ q, Continuous fun z => (β z).1.1 q) → Continuous β)
    {Q : Type} [Group Q] [TopologicalSpace Q] (π : C →ₜ* Q) (hπ : ∀ (b : C) t, b.1 = (MulAut.conj ((FilledGroupOfAddedCusp A' h).c t), 1, 1) → π b = 1) :
    ∃ σ : B' →* Q, Continuous σ ∧ ∀ x, ∃ b : C, π b = σ x ∧ b.1.2 = (KernelConj M (r x), χ (M.π (r x))) := by
  have : CompactSpace (LastCuspNormalisingLifts A) := isCompact_iff_compactSpace.1 (isClosed_subgroupD A hr (hχ.comp (M.π.continuous.comp hr))).isCompact
  let ρ : LastCuspNormalisingLifts A →* C := ((((MulAut.congr α).toMonoidHom.comp (KernelConj A.N)).prod
    ((((KernelConj M).comp r).prod (χ.comp (M.π.toMonoidHom.comp r))).comp A.N.π.toMonoidHom)).comp (LastCuspNormalisingLifts A).subtype).codRestrict C
      fun x => (hC _).2 (bl_congr_kernelConj_of_normalised A A' hCU h α hN x.1 x.2)
  have hρ : Continuous ρ := hc _ _ fun q => hN.1.comp (continuous_kernelConj_apply A.N continuous_subtype_val (continuous_const (y := α.symm q)))
  have hs : Function.Surjective (A.N.π.toMonoidHom.comp (LastCuspNormalisingLifts A).subtype) := fun x => by
    obtain ⟨e, h1, h2⟩ := exists_mem_subgroupD_proj_eq A x
    exact ⟨⟨e, h1⟩, h2⟩
  obtain ⟨σ, h1, h2⟩ := exists_continuous_monoidHom_lift_of_surjective (A.N.π.toMonoidHom.comp (LastCuspNormalisingLifts A).subtype) (A.N.π.continuous.comp continuous_subtype_val) hs (π.toMonoidHom.comp ρ) (π.continuous.comp hρ) (by
    rintro ⟨e, he⟩ hx
    change A.N.π e = 1 at hx
    obtain ⟨q, rfl⟩ := (A.N.ex e).1 hx
    have h6 := he.2 1
    rw [hx, kernelConj_j_eq_conj, map_one r, map_one M.π, map_one χ, Units.val_one, one_mul] at h6
    obtain ⟨t, rfl⟩ := ((hCU p g (n + 1) P A.N.S (by omega)).2.2 (Fin.last n)).2.1 q (mul_inv_eq_iff_eq_mul.1 h6)
    refine hπ _ (toAdd t) (Prod.ext ?_ ?_)
    · change MulAut.congr α (KernelConj A.N (A.N.j _)) = MulAut.conj (A'.N.S.c (Fin.last n) (ofAdd (toAdd t)))
      rw [kernelConj_j_eq_conj, ← hN.2.2.2.2]
      ext x
      simp
    · change (((KernelConj M).comp r).prod (χ.comp (M.π.toMonoidHom.comp r))) (A.N.π (A.N.j _)) = 1
      rw [hx, map_one])
  refine ⟨σ, h1, fun x => ?_⟩
  obtain ⟨e, rfl⟩ := hs x
  exact ⟨ρ e, (h2 e).symm, rfl⟩
end
theorem xb_of_if_on_gx_ci_rl_hi_hc_al_cu_ds : TwoFibresIsomorphic → MarkedAutomorphismsLift → ExactImageCompactModel → NoInvariantFunctional → SurfaceGroupFunctionalLemma → FixedClassVanishing → MarkedAutomorphismMainLemma → HypothesisPassesToNextLevel → HyperbolicSurfaceCuspLemma → CuspDescentAlongSurjection → MovingCuspExists₂ := by
  intro hIF hON hGX hCI hRL hHI hHC hAL hCU hDS p _ g n B F E W hW _ _ _ _ _ _ _ _ _ χ M J hy hA hw
  obtain ⟨w₀⟩ := hW
  obtain ⟨P, E₀, _, _, _, _, _, _, ⟨A⟩⟩ := hw w₀
  obtain ⟨C, Γ, _, _, hC, hI, c1, c2, c3, c4, c5, c6⟩ := hGX p g n P F (FilledGroupOfAddedCusp A hy)
  obtain ⟨Q, _, _, _, π, la, ac, Γ', hs, q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := exists_filtration_quotient_leadingTerm Γ c2 (fun f => by
    obtain ⟨q, rfl⟩ := A.onto f
    exact (A.φ.continuous.comp (c1.comp (Continuous.prodMk_left q))).congr fun b => ((hC _).1 b.2).2.1 q) c3 c5 c6
  have ov : ∀ (b : C) (e : E), (la (π b) = χ (M.π e) ∧ ac (π b) = KernelConj M e) ↔ b.1.2 = (KernelConj M e, χ (M.π e)) := fun b e => by
    rw [q2, q3, Prod.ext_iff, and_comm]; rfl
  have loc : ∀ w, ∃ s : F →* Q, isInnerSection la ac s ∧ ∀ e, M.π e ∈ J w → ∃ b, (la b = χ (M.π e) ∧ ac b = KernelConj M e) ∧ sectionConjAction ac b s = s := fun w => by
    obtain ⟨P', E', _, _, _, _, _, _, ⟨A'⟩⟩ := hw w
    obtain ⟨α₀, h0⟩ := hIF p g n B F E _ P' E' _ P E₀ χ M _ _ A' A hy
    obtain ⟨α, hα⟩ := exists_isNormalisedIsoOverBases A' A α₀ h0
    obtain ⟨σ, h1, h2⟩ := exists_continuous_hom_lift_kernelConj A' A hCU hy continuous_subtype_val hA.1 α hα C hC c4 π fun b t hb => q1 b ((hI b).2 ⟨t, hb⟩)
    have h3 : ∀ x, la (σ x) = χ (M.π x.1) ∧ ac (σ x) = KernelConj M x.1 := fun x => by
      obtain ⟨b, hb, hb'⟩ := h2 x
      rw [← hb]; exact (ov b x.1).2 hb'
    let i : F →* (J w).comap M.π.toMonoidHom := M.j.toMonoidHom.codRestrict _ fun f => by
      change M.π (M.j f) ∈ J w
      rw [Mx_proj_comp_j]; exact one_mem _
    refine ⟨σ.comp i, ⟨h1.comp (M.j.continuous.subtype_mk _), fun f => (h3 _).1.trans ?_, fun f => (h3 _).2.trans (kernelConj_j_eq_conj M f)⟩,
      fun e he => ⟨σ ⟨e, he⟩, h3 _, ?_⟩⟩
    · change χ (M.π (M.j f)) = 1
      rw [Mx_proj_comp_j, map_one]
    · ext f
      obtain ⟨f, rfl⟩ := (ac (σ ⟨e, he⟩)).surjective f
      rw [sectionConjAction_apply_act, (h3 _).2]
      change _ * σ _ * _ = σ _
      rw [← map_inv, ← map_mul, ← map_mul]
      exact congrArg σ (Subtype.ext (j_kernelConj M e f).symm)
  choose s s1 s2 using loc
  obtain ⟨G₀, g1, g2, g3, g4⟩ := exists_closed_section_stabilizer Γ' M hAL hCI hRL hHI hHC hy J w₀ hA q5 q6 q7 q8 q9 s s1 s2 fun e => by
    obtain ⟨β, hβ⟩ := hON p g n P F (FilledGroupOfAddedCusp A hy) M.S (KernelConj M e) (χ (M.π e)) (continuous_kernelConj_apply M continuous_const continuous_id) (M.mark e _ (j_kernelConj M e)) A.old
    exact ⟨π ⟨_, (hC _).2 hβ⟩, (ov _ e).2 rfl⟩
  let G : Subgroup (E × C) := G₀.comap ((MonoidHom.id E).prodMap π.toMonoidHom)
  have : CompactSpace G := isCompact_iff_compactSpace.1 (g1.preimage (continuous_id.prodMap π.continuous)).isCompact
  have : Pf G := {}
  let ρ : G →* E := (MonoidHom.fst _ _).comp G.subtype
  have hρ : Continuous ρ := continuous_fst.comp continuous_subtype_val
  obtain ⟨D, _, _, _, A', hZ⟩ := exists_extension_mem_Z_of_conj_cusp A hy ρ hρ ((MonoidHom.fst _ _).comp (C.subtype.comp ((MonoidHom.snd _ _).comp G.subtype)))
    (c1.comp ((continuous_snd.comp continuous_subtype_val).prodMap continuous_id)) fun x => by
      have h1 := (hC _).1 x.1.2.2
      have h2 := (ov x.1.2 x.1.1).1 (g2 _ x.2)
      change (FilledGroupOfAddedCusp A hy).IsLastCuspAutomorphism (x.1.2.1.1, KernelConj M x.1.1, χ (M.π x.1.1))
      rw [← h2]; exact h1
  obtain ⟨E', _, _, _, h⟩ := hDS p g n B F E G P D χ M ρ A' hy hρ (fun e => by
    obtain ⟨b, hb⟩ := g3 e
    obtain ⟨b, rfl⟩ := hs b
    exact ⟨⟨(e, b), hb⟩, rfl⟩) (by
    rintro ⟨⟨e, b⟩, hx⟩ (rfl : e = 1)
    obtain ⟨t, ht⟩ := (hI b).1 fun j => (q4 j b).1 (g4 _ hx j)
    exact hZ _ t rfl (congrArg Prod.fst ht))
  exact ⟨P, E', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h⟩
end ProPGrothendieck.CuspidalExtension
