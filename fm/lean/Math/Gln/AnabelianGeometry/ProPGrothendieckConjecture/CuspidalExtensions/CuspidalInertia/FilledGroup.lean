import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' P' E'' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  [Group P'] [TopologicalSpace P'] [Group E''] [TopologicalSpace E''] {χ : B →* ℤ_[p]ˣ}
  {M : Mx χ g n F E} {r : B' →* E} (A : AddedCusp M r P E') (A' : AddedCusp M r P' E'')
def FilledGroupOfAddedCusp (h : 2 < 2 * g + n) : FilledCuspSurfaceGroup p g n P F := ⟨A.N.S, A.φ, h, A.onto, A.ker⟩
theorem Bl_congr_kernelConj (hCU : HyperbolicSurfaceCuspLemma) [Pf P] [Pf E'] [Pf P'] (h : 2 < 2 * g + n) (α : P ≃* P') (hN : IsNormalisedCuspidalIso A A' α) (e : E') (he : e ∈ LastCuspNormalisingLifts A) :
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
theorem filledGroup_N_refl : IsNormalisedCuspidalIso A A (MulEquiv.refl P) :=
  ⟨continuous_id, continuous_id, fun _ => rfl, fun _ _ => IsConj.refl _, fun _ => rfl⟩
theorem Bl_symm_trans (h : 2 < 2 * g + n) (α β : P ≃* P') (hN : IsNormalisedCuspidalIso A A' α) (hB : IsNormalisedCuspidalIso A A' β) :
    (FilledGroupOfAddedCusp A' h).IsLastCuspAutomorphism (α.symm.trans β, 1, 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN
  obtain ⟨k1, k2, k3, k4, k5⟩ := hB
  refine ⟨k1.comp h2, fun q => ?_, fun t => ?_, 1, fun i => ?_⟩
  · obtain ⟨y, rfl⟩ := α.surjective q
    change A'.φ (β (α.symm (α y))) = A'.φ (α y)
    rw [α.symm_apply_apply, h3, k3]
  · change β (α.symm (A'.N.S.c (Fin.last n) (ofAdd t))) = A'.N.S.c (Fin.last n) (ofAdd (1 * t))
    rw [one_mul, ← h5, α.symm_apply_apply, k5, h5]
  · refine (k4 i 1).trans ?_
    have := (α.symm.trans β).toMonoidHom.map_isConj (h4 i 1).symm
    simpa [FilledGroupOfAddedCusp] using this
def LiftPairsOverPoint : Subgroup (E' × E'') := (LastCuspNormalisingLifts A).prod (LastCuspNormalisingLifts A') ⊓
  (A.N.π.toMonoidHom.comp (MonoidHom.fst _ _)).eqLocus (A'.N.π.toMonoidHom.comp (MonoidHom.snd _ _))
theorem filledGroup_G_profinite [Pf B'] [Pf E] [Pf P] [Pf E'] [Pf P'] [Pf E''] (hr : Continuous r) (hχ : Continuous fun x => χ (M.π (r x))) :
    Pf (LiftPairsOverPoint A A') := by
  have hc : IsClosed (LiftPairsOverPoint A A' : Set (E' × E'')) :=
    ((isClosed_subgroupD A hr hχ).prod (isClosed_subgroupD A' hr hχ)).inter
      (isClosed_eq (A.N.π.continuous.comp continuous_fst) (A'.N.π.continuous.comp continuous_snd))
  have : CompactSpace (LiftPairsOverPoint A A') := isCompact_iff_compactSpace.1 hc.isCompact
  exact {}
def LiftPairsProjection : LiftPairsOverPoint A A' →ₜ* B' where
  toMonoidHom := A.N.π.toMonoidHom.comp ((MonoidHom.fst _ _).comp (LiftPairsOverPoint A A').subtype)
  continuous_toFun := A.N.π.continuous.comp (continuous_fst.comp continuous_subtype_val)
theorem filledGroup_pr_surjective [Pf P] [Pf E'] [Pf P'] [Pf E''] : Function.Surjective (LiftPairsProjection A A') := by
  intro x
  obtain ⟨e, h1, h2⟩ := exists_mem_subgroupD_proj_eq A x
  obtain ⟨e', h3, h4⟩ := exists_mem_subgroupD_proj_eq A' x
  exact ⟨⟨(e, e'), ⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
def LiftPairsActionAndExponent : LiftPairsOverPoint A A' →* MulAut F × ℤ_[p]ˣ :=
  (((KernelConj M).comp r).prod (χ.comp (M.π.toMonoidHom.comp r))).comp (LiftPairsProjection A A').toMonoidHom
theorem filledGroup_E_top_of_conj_lastCusp [Pf F] [Pf P] [Pf E'] [Pf P'] [Pf E''] (α : P ≃* P') (hN : IsNormalisedCuspidalIso A A' α)
    (h : ∀ x : LiftPairsOverPoint A A', ∃ t, KernelConj A'.N x.1.2 * (MulAut.congr α (KernelConj A.N x.1.1))⁻¹ = MulAut.conj (A'.N.S.c (Fin.last n) (ofAdd t))) :
    IntertwinesKernelConj A A' ⊤ α := by
  intro d _
  obtain ⟨x, hx⟩ := filledGroup_pr_surjective A A' (A.N.π d)
  obtain ⟨t, ht⟩ := h x
  obtain ⟨⟨e, e'⟩, ⟨h1, h2⟩, h3⟩ := x
  change A.N.π e = A.N.π d at hx
  change A.N.π e = A'.N.π e' at h3
  obtain ⟨q, hq⟩ := (A.N.ex (d * e⁻¹)).1 (by simp [hx])
  obtain rfl : d = A.N.j q * e := by rw [hq]; group
  have h4 : A.f e = r (A.N.π e) := h1.1
  have h5 : A'.f e' = r (A'.N.π e') := h2.1
  refine ⟨A'.N.j (α q * (A'.N.S.c (Fin.last n) (ofAdd t))⁻¹) * e', by simp [Mx_proj_comp_j, h3], ?_, fun s => ?_⟩
  · rw [map_mul A'.f, map_mul A.f, A'.fj, A.fj, map_mul A'.φ, map_inv A'.φ, phi_last_cusp_generator_eq_one, hN.2.2.1, h4, h5, h3]; simp
  · have ht' : KernelConj A'.N e' = _ := mul_inv_eq_iff_eq_mul.1 ht
    rw [map_mul (KernelConj A'.N), map_mul (KernelConj A.N), kernelConj_j_eq_conj, kernelConj_j_eq_conj, ht']
    simp [mul_assoc]
end
theorem addedCuspUniqueness_of : LF → HypothesisPassesToNextLevel → HyperbolicSurfaceCuspLemma → FilledCuspFiltrationLemma → FilteredGroupLemma2 → AddedCuspUniqueness := by
  intro hLF hAL hCU hGS hCB p _ g n B F E B' P E' P' E'' W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ χ M r A A' J w₀ α₀ h hr hA hw h0
  obtain ⟨k, α, hk, hα, hN, hE⟩ := exists_conj_normalised_of_ev A A' _ α₀ h0
  refine ⟨h0.1, h0.2.1, h0.2.2.1, (conjEquivariant_iff_exists_lift A A' ⊤ α₀).1 ?_⟩
  rw [show (α₀ : P → P') = fun q => k * α q * k⁻¹ from funext hα]
  refine conjEquivariant_conj_of_phi_eq_one A A' ⊤ α (filledGroup_E_top_of_conj_lastCusp A A' α hN ?_) k hk
  have : Nonempty W := ⟨w₀⟩
  have := filledGroup_G_profinite A A' hr hA.1
  obtain ⟨Bs, Γ, hB, hH, hL⟩ := hGS p g n P' F (FilledGroupOfAddedCusp A' h)
  let ρ : LiftPairsOverPoint A A' →* Bs := (((MulAut.congr α).toMonoidHom.comp ((KernelConj A.N).comp ((MonoidHom.fst _ _).comp (LiftPairsOverPoint A A').subtype))).prod
    (LiftPairsActionAndExponent A A')).codRestrict Bs fun x => (hB _).2 (Bl_congr_kernelConj A A' hCU h α hN x.1.1 x.2.1.1)
  let ρ' : LiftPairsOverPoint A A' →* Bs := (((KernelConj A'.N).comp ((MonoidHom.snd _ _).comp (LiftPairsOverPoint A A').subtype)).prod
    (LiftPairsActionAndExponent A A')).codRestrict Bs fun x => (hB _).2 (by
      have h1 := Bl_congr_kernelConj A' A' hCU h _ (filledGroup_N_refl A') x.1.2 x.2.1.2
      have h2 : A.N.π x.1.1 = A'.N.π x.1.2 := x.2.2
      rw [← h2] at h1
      exact h1)
  have hq : ∀ x, (ρ' x * (ρ x)⁻¹).1 = (KernelConj A'.N x.1.2 * (MulAut.congr α (KernelConj A.N x.1.1))⁻¹, 1) := fun x =>
    Prod.ext rfl (mul_inv_cancel (LiftPairsActionAndExponent A A' x))
  have key := hCB p Bs F _ _ Γ (LiftPairsOverPoint A A') W (fun w => (J w).comap (LiftPairsProjection A A').toMonoidHom) ρ ρ' w₀
    (hAL p B' (LiftPairsOverPoint A A') W _ (LiftPairsProjection A A') J (filledGroup_pr_surjective A A') hA) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x
    obtain ⟨t, ht⟩ := (hH _).1 (key x)
    exact ⟨t, congrArg Prod.fst ht⟩
  · intro x
    rw [Γ.one]
    have h1 := congrArg Prod.snd (hq x)
    exact ⟨MonoidHom.mem_ker.2 (congrArg Prod.snd h1), MonoidHom.mem_ker.2 (congrArg Prod.fst h1)⟩
  · exact continuous_kernelConj_apply M (hr.comp ((LiftPairsProjection A A').continuous.comp continuous_fst)) continuous_snd
  · intro x q h1 h2
    exact hLF p g n F M.S ⟨KernelConj M (r (LiftPairsProjection A A' x)), continuous_kernelConj_apply M continuous_const continuous_id,
      continuous_kernelConj_apply M (a := fun _ => (r (LiftPairsProjection A A' x))⁻¹) continuous_const continuous_id⟩ _ q h (M.mark _ _ (j_kernelConj M _)) h1 h2
  · intro j hj
    refine hL _ (fun x => ρ' x * (ρ x)⁻¹) j (fun q => ?_) hj
    exact continuous_kernelConj_apply A'.N (continuous_snd.comp continuous_subtype_val) (hN.1.comp
      (continuous_kernelConj_apply A.N (continuous_fst.comp continuous_subtype_val).inv (continuous_const (y := α.symm q))))
  · intro w
    obtain ⟨β₀, hβ⟩ := hw w
    obtain ⟨-, β, -, -, hM, hF⟩ := exists_conj_normalised_of_ev A A' _ β₀ hβ
    refine ⟨⟨_, (hB _).2 (Bl_symm_trans A A' h α β hN hM)⟩, ?_, fun x hx => (hH _).2 ?_⟩
    · rw [Γ.one]; exact ⟨rfl, rfl⟩
    · obtain ⟨t, ht⟩ := key_exists_kernelConj_mul_inv_eq_conj A A' hCU h _ β hM hF x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2 hx
      refine ⟨t, Prod.ext (Eq.trans ?_ ht) ?_⟩
      · change KernelConj A'.N x.1.2 * ((α.symm.trans β : MulAut P') * MulAut.congr α (KernelConj A.N x.1.1) * (α.symm.trans β : MulAut P')⁻¹)⁻¹ = _
        congr 2
        ext y
        change β (α.symm (α (KernelConj A.N x.1.1 (α.symm (α (β.symm y)))))) = β (KernelConj A.N x.1.1 (β.symm y))
        simp
      · change LiftPairsActionAndExponent A A' x * (1 * LiftPairsActionAndExponent A A' x * 1⁻¹)⁻¹ = 1
        simp
  · intro x hx
    obtain ⟨t, ht⟩ := key_exists_kernelConj_mul_inv_eq_conj A A' hCU h _ α hN hE x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2 hx
    exact (hH _).2 ⟨t, (hq x).trans (Prod.ext ht rfl)⟩
end ProPGrothendieck.CuspidalExtension
