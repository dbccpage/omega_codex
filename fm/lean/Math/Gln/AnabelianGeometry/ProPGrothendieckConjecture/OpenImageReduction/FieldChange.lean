import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps

noncomputable section
namespace ProPGrothendieck.OpenImageReduction
open IntermediateField
theorem sh_fld {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {A : Finset Ω}
    (a : L = adjoin K (A : Set Ω)) (H : Subgroup (Ω ≃ₐ[L] Ω)) (o : IsOpen (H : Set (Ω ≃ₐ[L] Ω))) :
    ∃ (B : Finset Ω) (M : IntermediateField K Ω) (l : L ≤ M), M = adjoin K (B : Set Ω) ∧ (A : Set Ω) ⊆ B ∧ (galoisInclusionHom₂ l).range = H := by
  classical
  have := hs_gal L
  obtain ⟨B, hB⟩ := FreeGroupTowers.exists_finset_fixing_mem_of_isOpen (fun x : {x // ∀ s ∈ H, s x = x} => x.1) o fun s h => rep_fix _ (H.isClosed_of_isOpen o) s fun x m => h ⟨x, m⟩
  have u : (A : Set Ω) ⊆ (A ∪ B.image Subtype.val : Finset Ω) := Finset.coe_subset.2 Finset.subset_union_left
  refine ⟨_, _, a.le.trans (adjoin.mono _ _ _ u), rfl, u, le_antisymm ?_ fun s w => ⟨hsU s (hs_fix s fun x u => ?_), rfl⟩⟩
  · rintro _ ⟨s, rfl⟩
    exact hB _ fun x u => s.commutes ⟨x, subset_adjoin _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ u))⟩
  obtain u | u := Finset.mem_union.1 u
  · exact s.commutes ⟨x, a.ge (subset_adjoin _ _ u)⟩
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 u
  exact y.2 s w
theorem sh : FiniteCoversOfSource := by
  rintro p _ P K k Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π - _ R n le o ⟨Ω, _, _, _, L, _, A, e, φ, a1, a2, a3, rfl, a4, a5⟩
  obtain ⟨B, M, l, m, u, r⟩ := sh_fld a1 (R.comap φ) (o.preimage a3)
  have := hs_alg l
  obtain ⟨ψ, w⟩ : ∃ ψ : (Ω ≃ₐ[M] Ω) →* R, ∀ s, (ψ s : E) = φ (galoisInclusionHom₂ l s) := ⟨(φ.comp (galoisInclusionHom₂ l)).codRestrict R fun s => r.le ⟨s, rfl⟩, fun _ => rfl⟩
  have c : Continuous (galoisInclusionHom₂ l) := continuous_galois_monoidHom_of_apply_eq _ fun _ _ => rfl
  refine ⟨Ω, _, _, ‹_›, M, this, B, e, ψ, m, (hs_tr M).trans ((hs_tr L).symm.trans a2), ?_, top_unique fun g _ => ?_, fun s x y h => ?_, fun V a b s c => ?_⟩
  · exact continuous_induced_rng.2 ((a3.comp c).congr fun s => (w s).symm)
  · obtain ⟨s, h⟩ := le g.2
    obtain ⟨s, rfl⟩ := r.ge (show φ s ∈ R from h ▸ g.2)
    exact ⟨s, Subtype.ext ((w s).trans h)⟩
  · rw [a4 (galoisInclusionHom₂ l s) x y h, ← w]; rfl
  · exact Subtype.ext ((w s).trans (a5 V a (u.trans b) (galoisInclusionHom₂ l s) c))
end ProPGrothendieck.OpenImageReduction
