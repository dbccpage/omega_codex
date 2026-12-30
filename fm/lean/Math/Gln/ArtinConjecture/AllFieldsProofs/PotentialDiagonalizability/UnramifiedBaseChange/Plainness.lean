import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedBaseChange.Norm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RootOfUnityAdjunction
open PadicHodge ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
open scoped IntermediateField
variable {p : ℕ} [Fact p.Prime]

theorem adj_eq (F : PadicCoeffField p) (ζ : Qp p) : adj F ζ = IntermediateField.adjoin ℚ_[p] ((F : Set (Qp p)) ∪ {ζ}) :=
  IntermediateField.restrictScalars_adjoin ℚ_[p] F {ζ}

theorem adj_le {F T : PadicCoeffField p} {ζ : Qp p} (hF : F ≤ T) (hζ : ζ ∈ T) : adj F ζ ≤ T := by
  rw [adj_eq, IntermediateField.adjoin_le_iff]
  rintro x (hx | hx)
  · exact hF hx
  · rw [Set.mem_singleton_iff.1 hx]; exact hζ

theorem fd_adj (F : PadicCoeffField p) [FiniteDimensional ℚ_[p] F] {ζ : Qp p} {N : ℕ} (hN : 0 < N) (hζ : ζ ^ N = 1) :
    FiniteDimensional ℚ_[p] (adj F ζ) := by
  have hint : IsIntegral ℚ_[p] ζ := ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', by simp [hζ]⟩
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮ζ⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hle : adj F ζ ≤ F ⊔ ℚ_[p]⟮ζ⟯ :=
    adj_le le_sup_left (le_sup_right (a := F) (IntermediateField.mem_adjoin_simple_self ℚ_[p] ζ))
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

theorem fix_of_forall {S : Set (Qp p)} {s : Γ p} (h : ∀ x ∈ S, s x = x) :
    s ∈ (IntermediateField.adjoin ℚ_[p] S).fixingSubgroup := by
  have hle : IntermediateField.adjoin ℚ_[p] S ≤ IntermediateField.fixedField (Subgroup.zpowers s) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    have := (Subgroup.zpowers_le (H := MulAction.stabilizer (Γ p) x)).2
      (MulAction.mem_stabilizer_iff.2 (h x hx)) hf
    exact MulAction.mem_stabilizer_iff.1 this
  exact (IntermediateField.le_iff_le _ _).1 hle (Subgroup.mem_zpowers s)

theorem mem_fix_adj {F : PadicCoeffField p} {ζ : Qp p} {s : Γ p} (hs : s ∈ F.fixingSubgroup) (hζ : s ζ = ζ) :
    s ∈ (adj F ζ).fixingSubgroup := by
  rw [adj_eq]
  refine fix_of_forall fun x hx => ?_
  rcases hx with hx | hx
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs x hx
  · rw [Set.mem_singleton_iff.1 hx]; exact hζ

theorem fix_le_adj {F : PadicCoeffField p} {ζ : Qp p} {s : Γ p} (hs : s ∈ (adj F ζ).fixingSubgroup) : s ∈ F.fixingSubgroup :=
  IntermediateField.fixingSubgroup_le (le_adj F ζ) hs

theorem fix_of_deg0 {s : Γ p} (h : HasDeg s 0) {ζ : Qp p} {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N)
    (hζ : ζ ^ N = 1) : s ζ = ζ := by
  have h1 := h ζ (norm_eq_one_of_pow_eq_one₇ hN hζ).le
  rw [pow_zero, pow_one] at h1
  exact rootOfUnity_eq_of_norm_sub_lt_one hN hp (by rw [← map_pow, hζ, map_one]) hζ h1

theorem plain_adj {K : PadicCoeffField p} (h : Plain K) {ζ : Qp p} {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) (hζ : ζ ^ N = 1) :
    Plain (adj K ζ) := by
  have := h.fd
  refine ⟨fd_adj K hN hζ, fun s hs => h.mu s (fix_le_adj hs), ?_⟩
  obtain ⟨s, hs, h0, hne⟩ := h.ex
  exact ⟨s, mem_fix_adj hs (fix_of_deg0 h0 hN hp hζ), h0, hne⟩

theorem plainAt_adjoin_rootOfUnity {K : PadicCoeffField p} {x : PadicHodge.Fl p} (h : ArtinAllFieldsProofs.AuxiliaryFieldChoice.KPlainAt K x) {ζ : Qp p} {N : ℕ} (hN : 0 < N)
    (hp : ¬ p ∣ N) (hζ : ζ ^ N = 1) : ArtinAllFieldsProofs.AuxiliaryFieldChoice.KPlainAt (adj K ζ) x := by
  refine ⟨plain_adj h.toPlain hN hp hζ, ?_⟩
  obtain ⟨s, hs, h0, hx, hne⟩ := h.kummer
  exact ⟨s, mem_fix_adj hs (fix_of_deg0 h0 hN hp hζ), h0, hx, hne⟩

theorem stable_adj {A B : PadicCoeffField p} (hst : ∀ s ∈ A.fixingSubgroup, ∀ x ∈ B, s x ∈ B) {ζ : Qp p}
    : ∀ s ∈ (adj A ζ).fixingSubgroup, ∀ x ∈ adj B ζ, s x ∈ adj B ζ := by
  intro s hs x hx
  have hsA := fix_le_adj hs
  have hsζ : s ζ = ζ := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs ζ (self_mem_adj A ζ)
  have hmap : IntermediateField.map (s : Qp p →ₐ[ℚ_[p]] Qp p) (adj B ζ) ≤ adj B ζ := by
    rw [adj_eq, IntermediateField.adjoin_map, ← adj_eq, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy | hy, rfl⟩
    · exact le_adj B ζ (hst s hsA y hy)
    · rw [Set.mem_singleton_iff.1 hy]
      show s ζ ∈ adj B ζ
      rw [hsζ]; exact self_mem_adj B ζ
  exact hmap ⟨x, hx, rfl⟩

theorem tower_adjoin {A B : PadicCoeffField p} (h : IsGaloisTower₂ A B) (ζ : Qp p) : IsGaloisTower₂ (adj A ζ) (adj B ζ) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hab ih =>
    exact ih.tail ⟨adj_le (hab.1.trans (le_adj c ζ)) (self_mem_adj c ζ), stable_adj hab.2⟩

end ArtinAllFieldsProofs.RootOfUnityAdjunction
