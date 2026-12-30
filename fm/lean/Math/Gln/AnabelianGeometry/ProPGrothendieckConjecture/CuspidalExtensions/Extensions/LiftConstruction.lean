import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.TrivialActions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.FilledGroup

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' P' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  [Group P'] [TopologicalSpace P'] {χ : B →* ℤ_[p]ˣ} {M : Mx χ g n F E} {r : B' →* E}
theorem exists_continuous_monoidHom_lift_of_surjective {G H K : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H] [TopologicalSpace H] [T2Space H] [Group K] [TopologicalSpace K]
    (π : G →* H) (hc : Continuous π) (hs : Function.Surjective π) (l : G →* K) (hl : Continuous l) (hk : ∀ x, π x = 1 → l x = 1) :
    ∃ l' : H →* K, Continuous l' ∧ ∀ x, l' (π x) = l x := by
  let l' := π.liftOfSurjective hs ⟨l, hk⟩
  have h : ∀ x, l' (π x) = l x := fun x => π.liftOfRightInverse_comp_apply _ _ _ x
  refine ⟨l', ?_, h⟩
  rw [(hc.isClosedMap.isQuotientMap hc hs).continuous_iff]
  rwa [show l' ∘ π = l from funext h]
theorem padicHom_comp_eq_one_of_map_one (l : F →ₜ* Multiplicative ℤ_[p]) (c : Multiplicative ℤ_[p] →ₜ* F) (h : l (c (ofAdd 1)) = 1) (t) : l (c t) = 1 := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun t => l (c (ofAdd t)) = 1) (toAdd t) (isClosed_eq ?_ continuous_const) fun m => ?_
  · exact l.continuous.comp (c.continuous.comp continuous_ofAdd)
  · have h1 : ofAdd ((m : ℤ_[p])) = ofAdd (1 : ℤ_[p]) ^ m := by rw [← ofAdd_nsmul]; simp
    rw [h1, map_pow, map_pow, h, one_pow]
theorem exists_padicHom_factor_through_phi [Pf P] [Pf F] (A : AddedCusp M r P E') (l : P →ₜ* Multiplicative ℤ_[p]) (hl : ∀ i t, l (A.N.S.c i t) = 1) :
    ∃ l' : F →ₜ* Multiplicative ℤ_[p], (∀ i t, l' (M.S.c i t) = 1) ∧ ∀ q, l' (A.φ q) = l q := by
  obtain ⟨l', h1, h2⟩ := exists_continuous_monoidHom_lift_of_surjective A.φ.toMonoidHom A.φ.continuous A.onto l.toMonoidHom l.continuous (fun x hx => by
    have h : x ∈ (A.φ.toMonoidHom.ker : Set P) := hx
    rw [A.ker] at h
    exact closure_minimal (t := (l.toMonoidHom.ker : Set P)) (Subgroup.normalClosure_le_normal (by rintro _ rfl; exact hl _ _))
      (isClosed_eq l.continuous continuous_const) h)
  refine ⟨⟨l', h1⟩, fun i => padicHom_comp_eq_one_of_map_one _ _ ?_, h2⟩
  have := isConj_iff_eq.1 (l'.map_isConj (A.old i))
  exact this.trans ((h2 _).trans (hl _ _))
theorem om_comp_eq_mul_om [Pf P] [Pf F] (A : AddedCusp M r P E') (σ : P → P) (τ : F →ₜ* F) (u : ℤ_[p]) (h : M.S.HasCuspExponent τ u) (hσ : ∀ q, A.φ (σ q) = τ (A.φ q))
    (l m : P →ₜ* Multiplicative ℤ_[p]) (hl : ∀ i t, l (A.N.S.c i t) = 1) (hm : ∀ i t, m (A.N.S.c i t) = 1) :
    A.N.S.om (l ∘ σ) (m ∘ σ) = u * A.N.S.om l m := by
  obtain ⟨l', l1, l2⟩ := exists_padicHom_factor_through_phi A l hl
  obtain ⟨m', m1, m2⟩ := exists_padicHom_factor_through_phi A m hm
  have k : ∀ l' : F →ₜ* Multiplicative ℤ_[p], (∀ i t, l' (M.S.c i t) = 1) → ∀ i t, (l'.comp τ) (M.S.c i t) = 1 := fun l' h' i =>
    padicHom_comp_eq_one_of_map_one _ _ (by
      obtain ⟨i', hi⟩ := h.1 i
      exact (isConj_iff_eq.1 (l'.toMonoidHom.map_isConj hi)).symm.trans (h' _ _))
  have e1 : l ∘ σ = (l'.comp τ) ∘ A.φ := funext fun q => by simp [← l2, hσ]
  have e2 : m ∘ σ = (m'.comp τ) ∘ A.φ := funext fun q => by simp [← m2, hσ]
  rw [e1, e2, A.orientationCompat _ _ (k _ l1) (k _ m1), show (l : P → _) = l' ∘ A.φ from funext fun q => (l2 q).symm,
    show (m : P → _) = m' ∘ A.φ from funext fun q => (m2 q).symm, A.orientationCompat _ _ l1 m1]
  exact h.2 l' m' l1 m1
theorem exists_extension_mem_Z_of_conj_cusp [Pf P] [Pf F] [Pf E] (A : AddedCusp M r P E') (hy : 2 < 2 * g + n) {G : Type} [Group G] [TopologicalSpace G] [Pf G] (ρ : G →* E) (hρ : Continuous ρ)
    (β : G →* MulAut P) (ha : Continuous fun z : G × P => β z.1 z.2) (hB : ∀ x, (FilledGroupOfAddedCusp A hy).IsLastCuspAutomorphism (β x, KernelConj M (ρ x), χ (M.π (ρ x)))) :
    ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : Pf D) (A' : AddedCusp M ρ P D),
      ∀ x t, ρ x = 1 → β x = MulAut.conj ((FilledGroupOfAddedCusp A hy).c t) → x ∈ A'.Z := by
  let D := P ⋊[β] G
  let q : D ≃ P × G := SemidirectProduct.equivProd
  let _ : TopologicalSpace D := TopologicalSpace.induced q inferInstance
  let h : D ≃ₜ P × G := q.toHomeomorphOfIsInducing ⟨rfl⟩
  have hl : Continuous fun e : D => e.left := continuous_fst.comp h.continuous
  have hr : Continuous fun e : D => e.right := continuous_snd.comp h.continuous
  have : CompactSpace D := h.symm.compactSpace
  have : TotallyDisconnectedSpace D := h.symm.totallyDisconnectedSpace
  have : ContinuousMul D := ⟨by
    rw [h.isInducing.continuous_iff]
    exact ((hl.comp continuous_fst).mul (ha.comp ((hr.comp continuous_fst).prodMk (hl.comp continuous_snd)))).prodMk
      ((hr.comp continuous_fst).mul (hr.comp continuous_snd))⟩
  have : ContinuousInv D := ⟨by
    rw [h.isInducing.continuous_iff]
    exact (ha.comp (hr.inv.prodMk hl.inv)).prodMk hr.inv⟩
  have : IsTopologicalGroup D := {}
  have cj : ∀ (e : D) (s : P), e * SemidirectProduct.inl s * e⁻¹ = SemidirectProduct.inl (e.left * β e.right s * e.left⁻¹) := fun e s => by
    rw [map_mul, map_mul, SemidirectProduct.inl_aut, map_inv, map_inv]
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right e]
    simp only [mul_inv_rev, mul_assoc]
  have hφ : ∀ x s, A.φ (β x s) = KernelConj M (ρ x) (A.φ s) := fun x => (hB x).2.1
  let f : D →* E := MonoidHom.mk' (fun e => M.j (A.φ e.left) * ρ e.right) fun a b => by
    change M.j (A.φ (a.left * β a.right b.left)) * ρ (a.right * b.right) = _
    simp only [map_mul, hφ, j_kernelConj]
    group
  have hf : ∀ e, f e = M.j (A.φ e.left) * ρ e.right := fun _ => rfl
  let N : Mx (χ.comp (M.π.toMonoidHom.comp ρ)) g (n + 1) P D :=
    { S := A.N.S
      j := ⟨SemidirectProduct.inl, by rw [h.isInducing.continuous_iff]; exact continuous_id.prodMk continuous_const⟩
      π := ⟨SemidirectProduct.rightHom, hr⟩
      inj := SemidirectProduct.inl_injective
      surj := SemidirectProduct.rightHom_surjective
      ex := fun e => by
        change e ∈ (SemidirectProduct.rightHom : D →* G).ker ↔ e ∈ (SemidirectProduct.inl : _ →* D).range
        rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      mark := fun e σ hσ => by
        have h1 : ∀ s, σ s = e.left * β e.right s * e.left⁻¹ := fun s => SemidirectProduct.inl_injective ((hσ s).trans (cj e s))
        have h2 : M.π (f e) = M.π (ρ e.right) := by simp [hf, Mx_proj_comp_j]
        refine ⟨fun i => ?_, om_comp_eq_mul_om A σ ⟨(KernelConj M (f e)).toMonoidHom, continuous_kernelConj_apply M continuous_const continuous_id⟩ _ ?_ fun s => ?_⟩
        · obtain ⟨s, hs⟩ := (hB e.right).2.2.2
          exact ⟨s i, (hs i).trans (isConj_iff.2 ⟨e.left, (h1 _).symm⟩)⟩
        · have := M.mark (f e) _ (j_kernelConj M (f e))
          rw [h2] at this
          exact this
        · change _ = KernelConj M (f e) (A.φ s)
          rw [h1, hf, map_mul (KernelConj M), kernelConj_j_eq_conj]
          simp [hφ] }
  refine ⟨D, inferInstance, inferInstance, {},
    { N := N
      f := ⟨f, (M.j.continuous.comp (A.φ.continuous.comp hl)).mul (hρ.comp hr)⟩
      φ := A.φ
      fj := fun s => by
        change f (SemidirectProduct.inl s) = _
        simp [hf]
      base := fun e => by
        change M.π (f e) = M.π (ρ e.right)
        simp [hf, Mx_proj_comp_j]
      onto := A.onto
      ker := A.ker
      old := A.old
      orientationCompat := A.orientationCompat
      pt := fun x => ⟨SemidirectProduct.inr x, rfl, ?_, ?_⟩ }, fun x t h1 h2 => ⟨h1, ⟨((FilledGroupOfAddedCusp A hy).c t)⁻¹, x⟩, rfl, ?_, fun s => ?_⟩⟩
  · change f (SemidirectProduct.inr x) = _
    simp [hf]
  · refine (cj _ _).trans (congrArg SemidirectProduct.inl ?_)
    have := (hB x).2.2.1 1
    rw [mul_one] at this
    change 1 * β x _ * 1⁻¹ = _
    rw [one_mul, inv_one, mul_one]
    exact this
  · change M.j (A.φ (A.N.S.c (Fin.last n) (ofAdd t))⁻¹) * ρ x = 1
    rw [map_inv, phi_last_cusp_generator_eq_one, h1]; simp
  · refine mul_inv_eq_iff_eq_mul.1 ((cj _ _).trans (congrArg SemidirectProduct.inl ?_))
    change _ * β x s * _ = s
    rw [h2]; simp [mul_assoc]
end ProPGrothendieck.CuspidalExtension
