import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.LocalSteps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ChainFixedFields
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice ArtinAllFieldsProofs.PotentialDiagonalisability ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem isOpen_fix (L : PField p) (h : FiniteDimensional ℚ_[p] L) :
    IsOpen (L.fixingSubgroup : Set (PadicHodge.Γ p)) :=
  (InfiniteGalois.isOpen_iff_finite L).2 h

theorem res_props (H H' : Subgroup (PadicHodge.Γ p)) (hO : IsOpen (H' : Set (PadicHodge.Γ p))) (hle : H' ≤ H) (ρ : PadicHodge.LRep p n) :
    (PadicHodge.Crys H ρ → PadicHodge.Crys H' ρ) ∧ (PadicHodge.DeR H ρ → PadicHodge.DeR H' ρ) ∧
      (PadicHodge.DeR H ρ → ∀ (γ : PadicHodge.Γ p) (M : Multiset ℤ), PadicHodge.HasHT H ρ γ M → PadicHodge.HasHT H' ρ γ M) := by
  have h := (PadicHodge.local_admissibility_laws p).res n H H' ρ ρ 1 1 hO (fun g hg => by simpa using hle hg) (fun g _ => by simp)
  refine ⟨h.1, h.2.2.1, fun hD γ M hM => ?_⟩
  have hI := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham n H ρ hD
  have := ((h.2.2.2.1 hI).2 γ M).1
  simpa using this (by simpa using hM)

theorem step_res (M : PField p) (ρ ρ' : PadicHodge.LRep p n) (h : ConjStepM M ρ ρ' ∨ FamStepM M ρ ρ') :
    ∃ H : Subgroup (PadicHodge.Γ p), IsFiniteSubextensionGroup M H ∧ ∀ H' : Subgroup (PadicHodge.Γ p), IsOpen (H' : Set (PadicHodge.Γ p)) → H' ≤ H →
      (ConjStepOn H' ρ ρ' ∨ FamStepOn H' ρ ρ') := by
  rcases h with h | h
  · obtain ⟨H, X, hOv, hC, hR, hR', hc⟩ := h
    exact ⟨H, hOv, fun H' hO hle => Or.inl ⟨X, (res_props H H' hO hle ρ).1 hC, fun g hg => hR g (hle hg),
      fun g hg => hR' g (hle hg), fun g hg => hc g (hle hg)⟩⟩
  · obtain ⟨H, X, 𝒜, r, Mw, x, y, hOv, hD, hcl, hmem, ⟨c, hc1, hc⟩, hU, hprops, hx, hy⟩ := h
    refine ⟨H, hOv, fun H' hO hle => Or.inr ⟨X, 𝒜, r, Mw, x, y, hD, hcl, fun g hg => hmem g (hle hg),
      ⟨c, hc1, fun z g hg => hc z g (hle hg)⟩, fun ε hε => ?_, fun z => ?_, hx, hy⟩⟩
    · obtain ⟨U, hUo, hUb⟩ := hU ε hε
      exact ⟨U, hUo, fun g hgU hgH' => hUb g hgU (hle hgH')⟩
    · obtain ⟨hC, hDR, hHT⟩ := hprops z
      have hr := res_props H H' hO hle (r z)
      exact ⟨hr.1 hC, hr.2.1 hDR, fun γ => hr.2.2 hDR γ (Mw γ) (hHT γ)⟩

theorem chain (M : PField p) (V V' : PadicHodge.LRep p n) (hR : ConnectsWithin M V V') :
    ∃ H : Subgroup (PadicHodge.Γ p), IsFiniteSubextensionGroup M H ∧
      ∀ H' : Subgroup (PadicHodge.Γ p), IsOpen (H' : Set (PadicHodge.Γ p)) → H' ≤ H → RelOn H' V V' := by
  induction hR with
  | refl =>
    exact ⟨⊤, ⟨by simp, le_top⟩,
      fun H' _ _ => Relation.ReflTransGen.refl⟩
  | @tail b c _ hst ih =>
    obtain ⟨H₀, ⟨hO₀, hM₀⟩, hH₀⟩ := ih
    obtain ⟨H₁, ⟨hO₁, hM₁⟩, hH₁⟩ := step_res M b c hst
    refine ⟨H₀ ⊓ H₁, ⟨?_, le_inf hM₀ hM₁⟩, fun H' hO hle => ?_⟩
    · exact hO₀.inter hO₁
    · exact Relation.ReflTransGen.tail (hH₀ H' hO (le_trans hle inf_le_left))
        (hH₁ H' hO (le_trans hle inf_le_right))

theorem field_in (𝒦 : PField p) (π : PadicAlgCl p) (x : PadicHodge.Fl p) (M : PField p) (hM : IsPlainTowerUnion 𝒦 π x M)
    (H : Subgroup (PadicHodge.Γ p)) (hH : IsFiniteSubextensionGroup M H) :
    ∃ 𝒦' : PField p, IsGaloisTower₂ 𝒦 𝒦' ∧ Plain 𝒦' ∧ 𝒦' ≤ M ∧ 𝒦'.fixingSubgroup ≤ H := by
  obtain ⟨hO, hMH⟩ := hH
  let Hc : ClosedSubgroup (PadicHodge.Γ p) := ⟨H, Subgroup.isClosed_of_isOpen H hO⟩
  set L : PField p := IntermediateField.fixedField H with hLdef
  have hGL : L.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  have hfd : FiniteDimensional ℚ_[p] L := (InfiniteGalois.isOpen_iff_finite L).1 (by rw [hGL]; exact hO)
  have hLM : L ≤ M := by
    intro y hy
    rw [← InfiniteGalois.fixedField_fixingSubgroup M]
    rw [IntermediateField.mem_fixedField_iff]
    intro s hs
    exact (IntermediateField.mem_fixedField_iff H y).1 hy s (hMH hs)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[p] L
  obtain ⟨𝒦', hT, hP, hle, hmem⟩ := hM.towers (α : PadicAlgCl p) (hLM α.2)
  have hL𝒦' : L ≤ 𝒦' := by
    have h1 : IntermediateField.map L.val (IntermediateField.adjoin ℚ_[p] {α}) = L := by
      rw [hα]
      exact (AlgHom.fieldRange_eq_map L.val).symm.trans (IntermediateField.fieldRange_val L)
    rw [← h1, IntermediateField.adjoin_map]
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.image_singleton, Set.mem_singleton_iff] at hz
    rw [hz]; exact hmem
  exact ⟨𝒦', hT, hP, hle, by rw [← hGL]; exact IntermediateField.fixingSubgroup_antitone hL𝒦'⟩

end ArtinAllFieldsProofs.ChainFixedFields
