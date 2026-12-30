import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.MaximalAllowedFields

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

def RelativeGaloisClosure (F E : Fld) : Fld := ⨆ g : Gal F, E.map ((g : AbsGaloisRat) : Qb →ₐ[ℚ] Qb)

theorem le_galoisClosure (F E : Fld) : E ≤ RelativeGaloisClosure F E := fun x hx =>
  le_iSup (fun g : Gal F => E.map ((g : AbsGaloisRat) : Qb →ₐ[ℚ] Qb)) 1 ⟨x, hx, rfl⟩

theorem map_le_galoisClosure {F E : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal F) : E.map (g : Qb →ₐ[ℚ] Qb) ≤ RelativeGaloisClosure F E :=
  le_iSup (fun g : Gal F => E.map ((g : AbsGaloisRat) : Qb →ₐ[ℚ] Qb)) ⟨g, hg⟩

theorem stable_galoisClosure (F E : Fld) : Stab F (RelativeGaloisClosure F E) := by
  rw [Stab_iff]
  intro g hg
  rw [RelativeGaloisClosure, IntermediateField.map_iSup]
  refine iSup_le fun h => ?_
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact map_le_galoisClosure (F := F) (E := E) (mul_mem hg h.2) ⟨y, hy, rfl⟩

theorem galoisClosure_le {F E Ω : Fld} (hS : Stab F Ω) (h : E ≤ Ω) : RelativeGaloisClosure F E ≤ Ω := by
  refine iSup_le fun g => ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hS g g.2 y (h hy)

theorem isComplexConjugation_conj {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (g : AbsGaloisRat) : RegularReciprocity.St.IsComplexConjugationElement (g⁻¹ * c * g) := by
  obtain ⟨φ, hφ⟩ := hc
  refine ⟨φ.comp (g : Qb →+* Qb), fun z => ?_⟩
  have : g ((g⁻¹ * c * g) z) = c (g z) := by
    simp [AlgEquiv.mul_apply]
  simp only [RingHom.comp_apply]
  rw [show ((g : Qb →+* Qb) ((g⁻¹ * c * g) z)) = g ((g⁻¹ * c * g) z) from rfl, this, hφ]
  rfl

theorem fix_iff {E : Fld} {c : AbsGaloisRat} : E ≤ IntermediateField.fixedField (Subgroup.zpowers c) ↔ ∀ x ∈ E, c x = x := by
  rw [IntermediateField.le_iff_le, Subgroup.zpowers_le, ← Gal, mem_Gal]

theorem totallyReal_galoisClosure {F E : Fld} (h : TotReal E) : TotReal (RelativeGaloisClosure F E) := by
  rw [TotReal_iff]
  intro c hc
  refine iSup_le fun g => ?_
  rw [fix_iff]
  rintro _ ⟨y, hy, rfl⟩
  have h1 := h _ (isComplexConjugation_conj hc (g : AbsGaloisRat)) y hy
  have h2 : (g : AbsGaloisRat) ((((g : AbsGaloisRat))⁻¹ * c * (g : AbsGaloisRat)) y) = c ((g : AbsGaloisRat) y) := by simp [AlgEquiv.mul_apply]
  rw [h1] at h2
  exact h2.symm

theorem Der_conj {F : Fld} {m : ℕ} {h g : AbsGaloisRat} (hh : h ∈ Der F m) (hg : g ∈ Gal F) : g⁻¹ * h * g ∈ Der F m := by
  obtain ⟨h', hh', rfl⟩ := hh
  have := (derivedSeries_normal (↥(Gal F)) m).conj_mem h' hh' (⟨g, hg⟩ : Gal F)⁻¹
  refine ⟨_, this, ?_⟩
  simp

theorem derived_le_gal_galoisClosure {F E : Fld} {m : ℕ} (h : Der F m ≤ Gal E) : Der F m ≤ Gal (RelativeGaloisClosure F E) := by
  have : RelativeGaloisClosure F E ≤ IntermediateField.fixedField (Der F m) := by
    refine iSup_le fun g => ?_
    rw [IntermediateField.le_iff_le]
    intro k hk
    show k ∈ Gal _
    rw [mem_Gal]
    rintro _ ⟨y, hy, rfl⟩
    have h1 := (mem_Gal.mp (h (Der_conj hk g.2))) y hy
    have h2 : (g : AbsGaloisRat) ((((g : AbsGaloisRat))⁻¹ * k * (g : AbsGaloisRat)) y) = k ((g : AbsGaloisRat) y) := by simp [AlgEquiv.mul_apply]
    rw [h1] at h2
    exact h2.symm
  exact (IntermediateField.le_iff_le _ _).mp this

theorem prosoluble_galoisClosure {F E : Fld} {m : ℕ} (h : Der F m ≤ Gal E) : PS F (RelativeGaloisClosure F E) := prosoluble_of_derived_le_gal m (derived_le_gal_galoisClosure h)

theorem galoisClosure_le_normalClosure₂ (F E : Fld) : RelativeGaloisClosure F E ≤ IntermediateField.normalClosure ℚ E Qb := by
  refine iSup_le fun g => ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (((g : AbsGaloisRat) : Qb →ₐ[ℚ] Qb).comp E.val).fieldRange_le_normalClosure ⟨⟨y, hy⟩, rfl⟩

theorem fd_of_le {A B : Fld} (h : A ≤ B) [FiniteDimensional ℚ B] : FiniteDimensional ℚ A :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).toRingHom.injective

theorem finiteDimensional_galoisClosure (F E : Fld) [FiniteDimensional ℚ E] : FiniteDimensional ℚ (RelativeGaloisClosure F E) := fd_of_le (galoisClosure_le_normalClosure₂ F E)

theorem Der_succ_le {F F' E : Fld} {m : ℕ} (h1 : Der F m ≤ Gal F')
    (h2 : ∀ a ∈ Gal F', ∀ b ∈ Gal F', a * b * a⁻¹ * b⁻¹ ∈ Gal E) : Der F (m + 1) ≤ Gal E := by
  rw [Der, derivedSeries_succ, Subgroup.map_commutator, Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  exact h2 a (h1 ha) b (h1 hb)

theorem cyc_comm {e : ℕ} {F' F'' : Fld} (h : CycExt e F' F'') :
    ∀ a ∈ Gal F', ∀ b ∈ Gal F', a * b * a⁻¹ * b⁻¹ ∈ Gal F'' := by
  obtain ⟨-, -, -, hst, σ, hσ, hpow⟩ := h
  have hpw : ∀ n : ℕ, ∀ x ∈ F'', (σ ^ n) x ∈ F'' := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (hst σ hσ x hx)
  have hc : ∀ (m n : ℕ) (y : Qb), (σ ^ m) ((σ ^ n) y) = (σ ^ (m + n)) y := by
    intro m n y; rw [pow_add, AlgEquiv.mul_apply]
  have hinv : ∀ a ∈ Gal F', ∃ n : ℕ, ∃ k : ℕ, (∀ x ∈ F'', a x = (σ ^ n) x) ∧ (∀ x ∈ F'', a⁻¹ x = (σ ^ k) x) ∧
      ∀ x ∈ F'', (σ ^ (n + k)) x = x := by
    intro a ha
    obtain ⟨n, hn⟩ := hpow a ha
    obtain ⟨k, hk⟩ := hpow a⁻¹ (inv_mem ha)
    refine ⟨n, k, hn, hk, fun x hx => ?_⟩
    rw [← hc, ← hk x hx, ← hn _ (hst _ (inv_mem ha) x hx)]
    simp
  intro a ha b hb
  obtain ⟨na, ka, hna, hka, hak⟩ := hinv a ha
  obtain ⟨nb, kb, hnb, hkb, hbk⟩ := hinv b hb
  rw [mem_Gal]
  intro x hx
  simp only [AlgEquiv.mul_apply]
  rw [hkb x hx, hka _ (hpw _ _ hx), hnb _ (hpw _ _ (hpw _ _ hx)), hna _ (hpw _ _ (hpw _ _ (hpw _ _ hx))),
    hc, hc, hc]
  have : na + nb + ka + kb = (na + ka) + (nb + kb) := by ring
  rw [this, ← hc, hbk x hx, hak x hx]

theorem prosoluble_galoisClosure_of_cyclic {F F' F'' : Fld} {e m : ℕ} (h1 : Der F m ≤ Gal F') (h : CycExt e F' F'') : PS F (RelativeGaloisClosure F F'') :=
  prosoluble_galoisClosure (Der_succ_le h1 (cyc_comm h))

end ArtinGaloisProofs.b1_omega
