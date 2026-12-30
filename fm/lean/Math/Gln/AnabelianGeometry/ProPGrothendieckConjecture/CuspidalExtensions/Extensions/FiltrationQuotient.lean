import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.Shuffles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
theorem exists_filtration_quotient_leadingTerm {p : ℕ} [Fact p.Prime] {B F : Type} [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F]
    {la : B →* ℤ_[p]ˣ} {ac : B →* MulAut F} (Γ : MeasureFilteredGroup₂ la ac)
    (hla : Continuous la) (hac : ∀ f, Continuous fun b => ac b f) (hH : ∀ j, IsClosed (Γ.H j : Set B))
    (lc : ∀ j k φ, IsLocallyConstant fun b : Γ.H j => Γ.pr j b k φ)
    (nj : ∀ j (m : TestFunctionFunctional p (Fin (j + 1) → F)), IsAutomorphismLeadingTerm m ↔ ∃ b ∈ Γ.H (j + 1), Γ.pr (j + 1) b = m) :
    ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (π : B →ₜ* Q) (la' : Q →* ℤ_[p]ˣ) (ac' : Q →* MulAut F) (Γ' : MeasureFilteredGroup₂ la' ac'),
      Function.Surjective π ∧ (∀ b, (∀ j, b ∈ Γ.H j) → π b = 1) ∧ (∀ b, la' (π b) = la b) ∧ (∀ b, ac' (π b) = ac b) ∧ (∀ j b, π b ∈ Γ'.H j ↔ b ∈ Γ.H j) ∧
      Continuous la' ∧ (∀ f, Continuous fun b => ac' b f) ∧ (∀ j, IsClosed (Γ'.H j : Set Q)) ∧
      (∀ j k φ, IsLocallyConstant fun b : Γ'.H j => Γ'.pr j b k φ) ∧
      ∀ j (m : TestFunctionFunctional p (Fin (j + 1) → F)), IsAutomorphismLeadingTerm m ↔ ∃ b ∈ Γ'.H (j + 1), Γ'.pr (j + 1) b = m := by
  obtain ⟨Q, _, _, _, π, hs, hk⟩ := exists_profinite_quotient_ker_eq (⨅ j, Γ.H j) (Subgroup.normal_iInf_normal Γ.no) (by rw [Subgroup.coe_iInf]; exact isClosed_iInter hH)
  have k1 : ∀ j, π.toMonoidHom.ker ≤ Γ.H j := fun j => hk ▸ iInf_le _ j
  let la' := π.toMonoidHom.liftOfSurjective hs ⟨la, (k1 1).trans (Γ.one ▸ inf_le_left)⟩
  let ac' := π.toMonoidHom.liftOfSurjective hs ⟨ac, (k1 1).trans (Γ.one ▸ inf_le_right)⟩
  have l1 : ∀ x, la' (π x) = la x := fun x => π.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ x
  have l2 : ∀ x, ac' (π x) = ac x := fun x => π.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ x
  have hm : ∀ j b, π b ∈ (Γ.H j).map π.toMonoidHom ↔ b ∈ Γ.H j := fun j b => by
    change b ∈ ((Γ.H j).map π.toMonoidHom).comap π.toMonoidHom ↔ _
    rw [Subgroup.comap_map_eq_self (k1 j)]
  let pr : ∀ j, Q → TestFunctionFunctional p (Fin j → F) := fun j x => Γ.pr j (Function.surjInv hs x)
  have hp : ∀ j, ∀ b ∈ Γ.H j, pr j (π b) = Γ.pr j b := fun j b hb => by
    have h : b⁻¹ * Function.surjInv hs (π b) ∈ π.toMonoidHom.ker := by
      change π _ = 1
      rw [map_mul, Function.surjInv_eq hs]; simp
    funext k φ
    have := Γ.mul j k φ b hb _ (k1 j h)
    rw [(Γ.ker j _ (k1 j h)).1 (k1 _ h), mul_inv_cancel_left, add_zero] at this
    exact this
  have hq := π.continuous.isClosedMap.isQuotientMap π.continuous hs
  let Γ' : MeasureFilteredGroup₂ la' ac' :=
    { H := fun j => (Γ.H j).map π.toMonoidHom
      pr := pr
      one := by
        ext x
        obtain ⟨b, rfl⟩ := hs x
        rw [hm, Γ.one]
        simp only [Subgroup.mem_inf, MonoidHom.mem_ker, l1, l2]
      anti := fun j => Subgroup.map_mono (Γ.anti j)
      no := fun j => (Γ.no j).map _ hs
      ct := fun x => by
        obtain ⟨b, rfl⟩ := hs x
        rw [l2]; exact Γ.ct b
      per := fun x U => by
        obtain ⟨b, rfl⟩ := hs x
        simp only [← map_pow π, l2]
        exact Γ.per b U
      mul := by
        rintro j k φ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        change pr j (π a * π b) k φ = pr j (π a) k φ + pr j (π b) k φ
        rw [← map_mul, hp j _ ha, hp j _ hb, hp j _ (mul_mem ha hb), Γ.mul j k φ a ha b hb]
      ms := by
        rintro j _ ⟨a, ha, rfl⟩
        change IsPadicMeasure₂ (pr j (π a))
        rw [hp j _ ha]; exact Γ.ms j a ha
      ker := by
        rintro j _ ⟨a, ha, rfl⟩
        change π a ∈ _ ↔ ∀ k φ, pr j (π a) k φ = 0
        rw [hp j _ ha, hm]; exact Γ.ker j a ha
      cj := by
        rintro x j _ ⟨a, ha, rfl⟩ k φ ψ hT
        obtain ⟨b, rfl⟩ := hs x
        change pr j (π b * π a * (π b)⁻¹) k φ = pr j (π a) k ψ
        rw [l1, l2] at hT
        rw [← map_mul, ← map_inv, ← map_mul, hp j _ ha, hp j _ ((Γ.no j).conj_mem _ ha _), Γ.cj b j a ha k φ ψ hT]
      co := by
        rintro j _ ⟨a, ha, rfl⟩
        change ∀ k r, pr j (π a) k _ = 0
        rw [hp j _ ha]; exact Γ.co j a ha }
  refine ⟨Q, inferInstance, inferInstance, inferInstance, π, la', ac', Γ', hs, fun b hb => hk.ge (Subgroup.mem_iInf.2 hb), l1, l2, hm, ?_, fun f => ?_,
    fun j => π.continuous.isClosedMap _ (hH j), fun j k φ U => ?_, fun j m => (nj j m).trans ⟨?_, ?_⟩⟩
  · rw [hq.continuous_iff]; exact hla.congr fun b => (l1 b).symm
  · rw [hq.continuous_iff]
    exact (hac f).congr fun b => by simp [l2]
  · have : CompactSpace (Γ.H j) := isCompact_iff_compactSpace.1 (hH j).isCompact
    let u : Γ.H j → Γ'.H j := fun b => ⟨π b, (hm j _).2 b.2⟩
    have hu : Continuous u := (π.continuous.comp continuous_subtype_val).subtype_mk _
    rw [← (hu.isClosedMap.isQuotientMap hu (by rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩)).isOpen_preimage]
    convert lc j k φ U using 1
    ext b
    change pr j (π b) k φ ∈ U ↔ _
    rw [hp j _ b.2]; rfl
  · rintro ⟨b, hb, rfl⟩
    exact ⟨π b, (hm _ _).2 hb, hp _ _ hb⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, (hp _ _ hb).symm⟩
end ProPGrothendieck.CuspidalExtension
