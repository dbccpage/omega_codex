import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.GaloisClosure

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

example : IsGalois ℚ Qb := inferInstance

theorem pow_fin_mem {A B : Fld} (hAB : A ≤ B) [FiniteDimensional ℚ B] (hS : Stab A B) :
    ∀ g ∈ Gal A, g ^ Module.finrank A (IntermediateField.extendScalars hAB) ∈ Gal B := by
  intro g hg
  have : FiniteDimensional ℚ (IntermediateField.extendScalars hAB) := inferInstanceAs (FiniteDimensional ℚ B)
  have : FiniteDimensional A (IntermediateField.extendScalars hAB) :=
    Module.Finite.of_restrictScalars_finite ℚ A _
  have : Normal A (IntermediateField.extendScalars hAB) := by
    rw [IntermediateField.normal_iff_forall_map_le']
    intro σ
    rintro _ ⟨y, hy, rfl⟩
    exact hS (σ.restrictScalars ℚ) (mem_Gal.mpr fun x hx => σ.commutes ⟨x, hx⟩) y hy
  have : IsGalois A (IntermediateField.extendScalars hAB) := IsGalois.mk
  let g' : Qb ≃ₐ[A] Qb := IntermediateField.fixingSubgroupEquiv A ⟨g, hg⟩
  have h1 : AlgEquiv.restrictNormalHom (IntermediateField.extendScalars hAB)
      (g' ^ Module.finrank A (IntermediateField.extendScalars hAB)) = 1 := by
    rw [map_pow, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  rw [mem_Gal]
  intro x hx
  have h2 := AlgEquiv.restrictNormal_commutes (g' ^ Module.finrank A (IntermediateField.extendScalars hAB))
    (IntermediateField.extendScalars hAB) ⟨x, hx⟩
  have h3 : (g' ^ Module.finrank A (IntermediateField.extendScalars hAB)).restrictNormal
      (IntermediateField.extendScalars hAB) = 1 := h1
  rw [h3] at h2
  have h4 : ∀ (n : ℕ) (y : Qb), (g' ^ n) y = (g ^ n) y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih => intro y; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; rfl
  rw [← h4]
  exact h2.symm

theorem finrank_tower {A B : Fld} (hAB : A ≤ B) [FiniteDimensional ℚ B] :
    Module.finrank ℚ A * Module.finrank A (IntermediateField.extendScalars hAB) = Module.finrank ℚ B := by
  have : FiniteDimensional ℚ (IntermediateField.extendScalars hAB) := inferInstanceAs (FiniteDimensional ℚ B)
  have : FiniteDimensional A (IntermediateField.extendScalars hAB) :=
    Module.Finite.of_restrictScalars_finite ℚ A _
  exact Module.finrank_mul_finrank ℚ A (IntermediateField.extendScalars hAB)

theorem cyc_pow {e : ℕ} {F' F'' : Fld} (h : CycExt e F' F'') : ∀ g ∈ Gal F', g ^ e ∈ Gal F'' := by
  have hfd : FiniteDimensional ℚ F'' := h.2.1
  have hfd' : FiniteDimensional ℚ F' := fd_of_le h.1
  have ht := (finrank_tower h.1).trans h.2.2.1
  have hpos : 0 < Module.finrank ℚ F' := Module.finrank_pos
  have he : Module.finrank F' (IntermediateField.extendScalars h.1) = e := by
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [ht, mul_comm]
  have := pow_fin_mem h.1 h.2.2.2.1
  rw [he] at this
  exact this

theorem mem_of_fix {F : Fld} {x : Qb} (h : ∀ g ∈ Gal F, g x = x) : x ∈ F := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup F]
  exact (IntermediateField.mem_fixedField_iff _ _).mpr h

theorem Gal_conj {F W : Fld} (hS : Stab F W) {g k : AbsGaloisRat} (hg : g ∈ Gal F) (hk : k ∈ Gal W) : g * k * g⁻¹ ∈ Gal W := by
  rw [mem_Gal] at hk ⊢
  intro x hx
  have := hk _ (hS g⁻¹ (inv_mem hg) x hx)
  simp only [AlgEquiv.mul_apply, this]
  simp

theorem Gal_anti {A B : Fld} (h : A ≤ B) : Gal B ≤ Gal A := fun k hk => mem_Gal.mpr fun x hx => mem_Gal.mp hk x (h hx)

theorem surj {F W Ω : Fld} [FiniteDimensional ℚ W] (hFΩ : F ≤ Ω) (hSW : Stab F W) (hdis : Ω ⊓ W = F) :
    ∀ g ∈ Gal F, ∃ h ∈ Gal Ω, ∀ x ∈ W, g x = h x := by
  intro g hg
  have hΩF : Gal Ω ≤ Gal F := Gal_anti hFΩ
  have hopen : IsOpen ((Gal Ω ⊔ Gal W : Subgroup AbsGaloisRat) : Set AbsGaloisRat) :=
    Subgroup.isOpen_mono le_sup_right (IntermediateField.fixingSubgroup_isOpen W)
  have hclosed : IsClosed ((Gal Ω ⊔ Gal W : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen _ hopen
  have hfix : IntermediateField.fixedField (Gal Ω ⊔ Gal W) ≤ F := by
    rw [← hdis]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    exact ⟨mem_of_fix fun k hk => hx k (le_sup_left (a := Gal Ω) hk),
      mem_of_fix fun k hk => hx k (le_sup_right (b := Gal W) hk)⟩
  have hcl := InfiniteGalois.fixingSubgroup_fixedField (⟨Gal Ω ⊔ Gal W, hclosed⟩ : ClosedSubgroup AbsGaloisRat)
  have hgS : g ∈ Gal Ω ⊔ Gal W := by
    have : g ∈ (IntermediateField.fixedField (Gal Ω ⊔ Gal W)).fixingSubgroup :=
      mem_Gal.mpr fun x hx => mem_Gal.mp hg x (hfix hx)
    have h5 : g ∈ ((⟨Gal Ω ⊔ Gal W, hclosed⟩ : ClosedSubgroup AbsGaloisRat) : Subgroup AbsGaloisRat) := hcl ▸ this
    exact h5
  have hLE : Gal Ω ≤ Subgroup.normalizer (Gal W) := by
    intro h hh
    rw [Subgroup.mem_normalizer_iff]
    intro k
    constructor
    · exact fun hk => Gal_conj hSW (hΩF hh) hk
    · intro hk
      have := Gal_conj hSW (inv_mem (hΩF hh)) hk
      simpa [mul_assoc] using this
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hLE, Set.mem_mul] at hgS
  obtain ⟨h, hh, m, hm, rfl⟩ := hgS
  refine ⟨h, hh, fun x hx => ?_⟩
  rw [AlgEquiv.mul_apply, mem_Gal.mp hm x hx]

theorem inf_le_Gal_sup (A B : Fld) : Gal A ⊓ Gal B ≤ Gal (A ⊔ B) := by
  have : A ⊔ B ≤ IntermediateField.fixedField (Gal A ⊓ Gal B) :=
    sup_le ((IntermediateField.le_iff_le _ _).mpr inf_le_left) ((IntermediateField.le_iff_le _ _).mpr inf_le_right)
  exact (IntermediateField.le_iff_le _ _).mp this

theorem disj {F W Ω E : Fld} [FiniteDimensional ℚ W] (hFΩ : F ≤ Ω) (hFW : F ≤ W) (hSW : Stab F W) (hdis : Ω ⊓ W = F)
    {e n : ℕ} (hcop : Nat.Coprime e n) (he : ∀ h ∈ Gal Ω, h ^ e ∈ Gal E) (hn : ∀ g ∈ Gal F, g ^ n ∈ Gal W) :
    (Ω ⊔ E) ⊓ W = F := by
  refine le_antisymm ?_ (le_inf (hFΩ.trans le_sup_left) hFW)
  rintro x ⟨hx1, hx2⟩
  apply mem_of_fix
  intro g hg
  obtain ⟨h, hh, hgh⟩ := surj hFΩ hSW hdis g hg
  have hb : ((1 : ℕ) : ℤ) = e * Nat.gcdA e n + n * Nat.gcdB e n := by
    rw [← Nat.Coprime.gcd_eq_one hcop]; exact Nat.gcd_eq_gcd_ab e n
  have hk : (h ^ e) ^ Nat.gcdA e n ∈ Gal (Ω ⊔ E) :=
    inf_le_Gal_sup Ω E ⟨zpow_mem (pow_mem hh e) _, zpow_mem (he h hh) _⟩
  have hm : (h ^ n) ^ Nat.gcdB e n ∈ Gal W := zpow_mem (hn h (Gal_anti hFΩ hh)) _
  have hsplit : (h ^ e) ^ Nat.gcdA e n * (h ^ n) ^ Nat.gcdB e n = h := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hb]
    simp
  rw [hgh x hx2, ← hsplit, AlgEquiv.mul_apply, mem_Gal.mp hm x hx2, mem_Gal.mp hk x hx1]

theorem cc_sq {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext z
  apply φ.injective
  rw [AlgEquiv.mul_apply, hφ, hφ]
  simp

theorem TotReal_cyc {e : ℕ} (ho : Odd e) {F' F'' : Fld} (hT : TotReal F') (h : CycExt e F' F'') : TotReal F'' := by
  intro c hc
  have hcF : c ∈ Gal F' := mem_Gal.mpr (hT c hc)
  have := cyc_pow h c hcF
  obtain ⟨k, rfl⟩ := ho
  have h2 : c ^ (2 * k + 1) = c := by
    rw [pow_succ, pow_mul, pow_two, cc_sq hc, one_pow, one_mul]
  rw [h2] at this
  exact mem_Gal.mp this

end ArtinGaloisProofs.b1_omega
