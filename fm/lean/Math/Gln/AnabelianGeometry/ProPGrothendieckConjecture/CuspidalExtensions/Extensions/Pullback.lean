import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.NormalisedIsomorphisms

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {Q F B E : Type} [Group Q] [TopologicalSpace Q] [Group F] [TopologicalSpace F]
  [Group B] [TopologicalSpace B] [Group E] [TopologicalSpace E] {χ : B →* ℤ_[p]ˣ}
  {la : Q →* ℤ_[p]ˣ} {ac : Q →* MulAut F} (Γ : MeasureFilteredGroup₂ la ac) (M : Mx χ g n F E)
theorem exists_conj_congr_of_fixed_sections [Pf Q] [Pf F] [Pf E] [Pf B] (hCI : NoInvariantFunctional) (hRL : SurfaceGroupFunctionalLemma) (hHI : FixedClassVanishing) (hy : 2 < 2 * g + n) (hχ : Continuous χ)
    (hac : ∀ f, Continuous fun b => ac b f) (hH : ∀ j, IsClosed (Γ.H j : Set Q))
    (lc : ∀ j k φ, IsLocallyConstant fun b : Γ.H j => Γ.pr j b k φ)
    (nj : ∀ j (m : TestFunctionFunctional p (Fin (j + 1) → F)), IsAutomorphismLeadingTerm m ↔ ∃ b ∈ Γ.H (j + 1), Γ.pr (j + 1) b = m)
    {s s' : F →* Q} (hs : isInnerSection la ac s) (hs' : isInnerSection la ac s') {I : Type} (r : I → E) (b b' : I → Q)
    (hb : ∀ x, (la (b x) = χ (M.π (r x)) ∧ ac (b x) = KernelConj M (r x)) ∧ sectionConjAction ac (b x) s = s)
    (hb' : ∀ x, (la (b' x) = χ (M.π (r x)) ∧ ac (b' x) = KernelConj M (r x)) ∧ sectionConjAction ac (b' x) s' = s')
    (x₀ : I) (hx : ¬ IsOfFinOrder (χ (M.π (r x₀)))) : ∃ a ∈ Γ.H 1, ∀ x j, b' x * (a * b x * a⁻¹)⁻¹ ∈ Γ.H j := by
  have hFa : IsCompactMarkedAutGroup M.S (χ.comp M.π.toMonoidHom) (KernelConj M) M.π.toMonoidHom.ker := by
    refine ⟨hχ.comp M.π.continuous, continuous_kernelConj_apply M continuous_fst continuous_snd,
      fun x => M.mark x _ (j_kernelConj M _), inferInstance, isClosed_eq M.π.continuous continuous_const, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨q, rfl⟩ := (M.ex x).1 hx
      exact ⟨q, (kernelConj_j_eq_conj M q).symm⟩
    · rintro _ ⟨q, rfl⟩
      exact ⟨M.j q, Mx_proj_comp_j M q, kernelConj_j_eq_conj M q⟩
  have fx : ∀ a x, sectionConjAction ac (a * b x * a⁻¹) (sectionConjAction ac a s) = sectionConjAction ac a s := fun a x => by
    rw [← sectionConjAction_mul, inv_mul_cancel_right, sectionConjAction_mul, (hb x).2]
  have e1 : ∀ a ∈ Γ.H 1, ∀ x, la (a * b x * a⁻¹) = χ (M.π (r x)) ∧ ac (a * b x * a⁻¹) = KernelConj M (r x) := fun a ha x =>
    ⟨by simp [(hb x).1.1], by simp [(mem_filtration_one_iff.1 ha).2, (hb x).1.2]⟩
  have cg : ∀ j a x, sectionCongr Γ j (sectionConjAction ac a s) s' → sectionCongr Γ j (sectionConjAction ac a s) (sectionConjAction ac (a * b x * a⁻¹) s') := fun j a x h => by
    have := sectionCongr_sectionConjAction (a * b x * a⁻¹) h
    rwa [fx] at this
  have key : ∀ j, ∃ a ∈ Γ.H 1, sectionCongr Γ (j + 1) (sectionConjAction ac a s) s' := by
    intro j
    induction j with
    | zero => exact ⟨1, one_mem _, sectionCongr_one Γ (isInnerSection_sectionConjAction Γ _ hs) hs'⟩
    | succ j ih =>
      obtain ⟨a, ha, h⟩ := ih
      have mv := sectionDiff_sectionConjAction_transport (a * b x₀ * a⁻¹) h
      rw [fx, (e1 a ha x₀).1, (e1 a ha x₀).2] at mv
      have c1 := cg _ a x₀ h
      have c2 := sectionCongr_trans (sectionCongr_symm c1) h
      have := hHI p g n F M.S j E _ _ _ (r x₀) _ _ hy hFa hx (sectionDiff_cocycle lc (isInnerSection_sectionConjAction Γ _ hs) hs' h) mv (by
        rw [sectionDiff_trans_eq_add c1 c2, add_sub_cancel_left]
        exact isMeasureCoboundary_sectionDiff_of_fixed hCI M.S hy hs' ((e1 a ha x₀).1.trans (hb' x₀).1.1.symm) ((e1 a ha x₀).2.trans (hb' x₀).1.2.symm) (hb' x₀).2 c2)
      obtain ⟨c, hc, hc'⟩ := exists_sectionCongr_succ_of_coboundary hRL M.S hy nj (isInnerSection_sectionConjAction Γ _ hs) h this
      exact ⟨c * a, mul_mem hc ha, by rw [sectionConjAction_mul]; exact hc'⟩
  have hc : ∀ j, IsClosed {a | a ∈ Γ.H 1 ∧ sectionCongr Γ (j + 1) (sectionConjAction ac a s) s'} := fun j => by
    refine (hH 1).inter ?_
    change IsClosed {a : Q | ∀ f, sectionConjAction ac a s f * (s' f)⁻¹ ∈ Γ.H (j + 1)}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun f => (hH _).preimage
      (((continuous_id.mul (hs.1.comp ((hac f).comp continuous_inv))).mul continuous_inv).mul continuous_const)
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun j => {a | a ∈ Γ.H 1 ∧ sectionCongr Γ (j + 1) (sectionConjAction ac a s) s'})
    (fun j a h => ⟨h.1, fun f => Γ.anti _ (h.2 f)⟩) key (hc 0).isCompact hc
  rw [Set.mem_iInter] at ha
  refine ⟨a, (ha 0).1, fun x j => Γ.anti j ?_⟩
  have := mem_H_succ_of_sectionCongr hCI M.S hy hs' (a := a * b x * a⁻¹ * (b' x)⁻¹) (mem_filtration_one_iff.2
    ⟨by rw [map_mul, (e1 a (ha 0).1 x).1, map_inv, (hb' x).1.1, mul_inv_cancel],
     by rw [map_mul, (e1 a (ha 0).1 x).2, map_inv, (hb' x).1.2, mul_inv_cancel]⟩) j (by
      have e : sectionConjAction ac (b' x)⁻¹ s' = s' := by
        conv_lhs => rw [← (hb' x).2, ← sectionConjAction_mul, inv_mul_cancel, sectionConjAction_one]
      rw [sectionConjAction_mul, e]
      exact sectionCongr_trans (sectionCongr_symm (cg _ a x (ha j).2)) (ha j).2)
  simpa only [mul_inv_rev, inv_inv] using inv_mem this
end
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' P' E'' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  [Group P'] [TopologicalSpace P'] [Group E''] [TopologicalSpace E''] {χ : B →* ℤ_[p]ˣ} {M : Mx χ g n F E} {r : B' →* E} (A : AddedCusp M r P E')
theorem exists_continuous_hom_lifting_kernelConj (A' : AddedCusp M r P' E'') (hCU : HyperbolicSurfaceCuspLemma) [Pf P] [Pf E'] [Pf P'] [Pf E] [T2Space B'] (h : 2 < 2 * g + n) (hr : Continuous r) (hχ : Continuous χ) (α : P ≃* P') (hN : IsNormalisedCuspidalIso A A' α)
    (C : Subgroup (MulAut P' × MulAut F × ℤ_[p]ˣ)) [TopologicalSpace C] (hC : ∀ b, b ∈ C ↔ (FilledGroupOfAddedCusp A' h).IsLastCuspAutomorphism b)
    (hc : ∀ (Z : Type) [TopologicalSpace Z] (β : Z → C), (∀ q, Continuous fun z => (β z).1.1 q) → Continuous β)
    {Q : Type} [Group Q] [TopologicalSpace Q] (π : C →ₜ* Q) (hπ : ∀ (b : C) t, b.1 = (MulAut.conj ((FilledGroupOfAddedCusp A' h).c t), 1, 1) → π b = 1) :
    ∃ σ : B' →* Q, Continuous σ ∧ ∀ e ∈ LastCuspNormalisingLifts A, ∃ b : C, π b = σ (A.N.π e) ∧
      b.1 = (MulAut.congr α (KernelConj A.N e), KernelConj M (r (A.N.π e)), χ (M.π (r (A.N.π e)))) := by
  have : CompactSpace (LastCuspNormalisingLifts A) := isCompact_iff_compactSpace.1 (isClosed_subgroupD A hr (hχ.comp (M.π.continuous.comp hr))).isCompact
  let ρ : LastCuspNormalisingLifts A →* C := ((((MulAut.congr α).toMonoidHom.comp (KernelConj A.N)).prod
    ((((KernelConj M).comp r).prod (χ.comp (M.π.toMonoidHom.comp r))).comp A.N.π.toMonoidHom)).comp (LastCuspNormalisingLifts A).subtype).codRestrict C
      fun x => (hC _).2 (Bl_congr_kernelConj A A' hCU h α hN x.1 x.2)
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
  exact ⟨σ, h1, fun e he => ⟨ρ ⟨e, he⟩, (h2 ⟨e, he⟩).symm, rfl⟩⟩
theorem exists_pullback_ev_iff [Pf E] [Pf B'] [Pf E''] (A' : AddedCusp M (MonoidHom.id E) P' E'') (hr : Continuous r) :
    ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : Pf D) (A'' : AddedCusp M r P' D), A''.φ = A'.φ ∧ ∀ α, IsAddedCuspEquivariantIso A A'' id ⊤ α ↔ IsAddedCuspEquivariantIso A A' r ⊤ α := by
  let D : Subgroup (E'' × B') := (A'.N.π.toMonoidHom.comp (.fst _ _)).eqLocus (r.comp (.snd _ _))
  have Dc : IsClosed (D : Set (E'' × B')) := isClosed_eq (A'.N.π.continuous.comp continuous_fst) (hr.comp continuous_snd)
  have : CompactSpace D := isCompact_iff_compactSpace.1 Dc.isCompact
  have hD : ∀ e : D, A'.N.π e.1.1 = r e.1.2 := fun e => e.2
  let j : P' →ₜ* D := ⟨(A'.N.j.toMonoidHom.prod 1).codRestrict D fun q => (Mx_proj_comp_j A'.N q).trans (map_one r).symm,
    (A'.N.j.continuous.prodMk continuous_const).subtype_mk _⟩
  let π : D →ₜ* B' := ⟨(MonoidHom.snd _ _).comp D.subtype, continuous_snd.comp continuous_subtype_val⟩
  let f : D →ₜ* E'' := ⟨(MonoidHom.fst _ _).comp D.subtype, continuous_fst.comp continuous_subtype_val⟩
  refine ⟨D, _, _, {}, ⟨⟨A'.N.S, j, π, fun a b h => A'.N.inj (congrArg f h), fun x => ?_, fun e => ⟨fun h => ?_, ?_⟩, fun e σ h => ?_⟩,
    A'.f.comp f, A'.φ, A'.fj, fun e => (A'.base _).trans (congrArg M.π (hD e)), A'.onto, A'.ker, A'.old, A'.orientationCompat, fun x => ?_⟩, rfl,
    fun α => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun e => imp_congr_right fun _ => ⟨?_, ?_⟩⟩
  · obtain ⟨e, h⟩ := A'.N.surj (r x)
    exact ⟨⟨(e, x), h⟩, rfl⟩
  · obtain ⟨q, hq⟩ := (A'.N.ex e.1.1).1 ((hD e).trans ((congrArg r h).trans (map_one r)))
    exact ⟨q, Subtype.ext (Prod.ext hq h.symm)⟩
  · rintro ⟨q, rfl⟩; rfl
  · have := A'.N.mark e.1.1 σ fun q => congrArg f (h q)
    rwa [hD] at this
  · obtain ⟨e, h1, h2, h3⟩ := A'.pt (r x)
    exact ⟨⟨(e, x), h1⟩, rfl, h2, Subtype.ext (Prod.ext h3 (show x * 1 * x⁻¹ = 1 by simp))⟩
  · rintro ⟨d, h1, h2, h3⟩
    exact ⟨d.1.1, (hD d).trans (congrArg r h1), h2, fun q s h => congrArg f (h3 q s h)⟩
  · rintro ⟨d, h1, h2, h3⟩
    exact ⟨⟨(d, A.N.π e), h1⟩, rfl, h2, fun q s h => Subtype.ext (Prod.ext (h3 q s h) (show A.N.π e * 1 * (A.N.π e)⁻¹ = 1 by simp))⟩
end ProPGrothendieck.CuspidalExtension
