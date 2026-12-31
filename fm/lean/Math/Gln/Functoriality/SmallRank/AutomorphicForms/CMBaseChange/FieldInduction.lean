import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.QuadraticCMStep
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem galOver_sup₂ {k k₁ L : Fld} (g : GalOver k L) (h : k ≤ k₁) : GalOver k₁ (L ⊔ k₁) :=
  ⟨le_sup_right, fun x hx y hy => mem_Gal_sup.2 ⟨g.2 x (Gal_anti h hx) y (mem_Gal_sup.1 hy).1,
    by simpa using (Gal k₁).mul_mem ((Gal k₁).mul_mem hx (mem_Gal_sup.1 hy).2) ((Gal k₁).inv_mem hx)⟩⟩
theorem mem_ovr_of_pt_mem {P : Ideal Zb} {hP : P.IsMaximal} {S : Set (AutomorphicTensorProduct.Pl k)} (h : (PolarisedDeformation.pt k P hP).v ∈ S) : P ∈ ovr S :=
  ⟨hP, _, h, rfl⟩
theorem ovr_biUnion_ov (h : k ≤ k') (R : Finset (AutomorphicTensorProduct.Pl k)) :
    ovr (↑(R.biUnion (ov h)) : Set (AutomorphicTensorProduct.Pl k')) = ovr (↑R : Set (AutomorphicTensorProduct.Pl k)) := by
  have := (AutomorphicTensorProduct.splitF k k' k' h (le_refl k')).2.2.1 (↑R : Set (AutomorphicTensorProduct.Pl k))
  rw [← this]; congr 1; ext w
  simp [AutomorphicTensorProduct.mem_placesOver₅]
theorem cv_mem_biUnion_ov [IsCMField k] [IsCMField k'] (h : k ≤ k') {R : Finset (AutomorphicTensorProduct.Pl k)} (hR : ∀ v ∈ R, cv v ∈ R) :
    ∀ w ∈ R.biUnion (ov h), cv w ∈ R.biUnion (ov h) := by
  intro w hw
  obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.1 hw
  exact Finset.mem_biUnion.2 ⟨cv v, hR v hv, AutomorphicTensorProduct.mem_placesOver₅.2 (by rw [AutomorphicTensorProduct.placeBelow_conjPlace, AutomorphicTensorProduct.mem_placesOver₅.1 hw])⟩
theorem split_of_mem_biUnion_placesOver [IsCMField k] [IsCMField k'] (h : k ≤ k') {R : Finset (AutomorphicTensorProduct.Pl k)} (hR : ∀ v ∈ R, Split v) :
    ∀ w ∈ R.biUnion (ov h), Split w := by
  intro w hw
  obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.1 hw
  exact (AutomorphicTensorProduct.splitF k k' k' h (le_refl k')).2.2.2.2.2.2 w (by rw [AutomorphicTensorProduct.mem_placesOver₅.1 hw]; exact hR v hv)
end
theorem field_induction_on_decomposition_groups (f0 : F0) (f1 : F1) (cg : CyclicStepTranslation) (Φ : Phi) (hG : Good Φ) (hD : Down Φ)
    (k : Fld) [NumberField k] [IsCMField k] (hB : Base k) (L : Fld) [NumberField L] [IsCMField L] (g : GalOver k L)
    (S : Set (Ideal Zb)) (hS : ∀ P : Ideal Zb, P.IsMaximal → P ∉ S → Ine P ⊓ Gal k ≤ Gal L)
    (μ : Fld → Set (Ideal Zb) → ℕ)
    (hμ : ∀ (k₁ : Fld) [NumberField k₁] [IsCMField k₁] (R : Finset (AutomorphicTensorProduct.Pl k₁)), k ≤ k₁ → IsUnramifiedCMField k₁ →
      (∀ v ∈ R, Split v ∧ cv v ∈ R) → (∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl k₁)), Dec P ⊓ Gal k₁ ≤ Gal L) ∨
      ∀ U : Finset (AutomorphicTensorProduct.Pl k₁), ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (d : ℕ) (s σ η : _)
        (C : CycExt k₁ k' d s σ η), d.Prime ∧ IsUnramifiedCMField k' ∧ LinearlyDisjointFromGalois k₁ k' (L ⊔ k₁) ∧ (∀ v ∈ U, v ∉ R → SplitIn C.le v) ∧
        μ k' (ovr (↑R : Set (AutomorphicTensorProduct.Pl k₁))) < μ k₁ (ovr (↑R : Set (AutomorphicTensorProduct.Pl k₁))))
    (n : ℕ) : ∀ (k₁ : Fld) [NumberField k₁] [IsCMField k₁] (K₁ : Fld) [NumberField K₁] [IsCMField K₁] (h₁ : k₁ ≤ K₁)
      (R₁ : Finset (AutomorphicTensorProduct.Pl k₁)), k ≤ k₁ → IsUnramifiedCMField k₁ → K₁ ≤ L ⊔ k₁ → (∀ v ∈ R₁, Split v ∧ cv v ∈ R₁) →
      ovr (↑R₁ : Set (AutomorphicTensorProduct.Pl k₁)) = S → μ k₁ S < n → Φ k₁ K₁ h₁ R₁ := by
  induction n with
  | zero => intro k₁ _ _ K₁ _ _ h₁ R₁ _ _ _ _ _ hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro k₁ _ _ K₁ _ _ h₁ R₁ hk hU hK hR hRS hn
    have B₁ : Base k₁ := (f0 k hB k₁ hk).1
    obtain ⟨nfL, cmL⟩ := (f0 k hB L g.1).2.2.2 k₁ hk
    have g₁ := galOver_sup₂ g hk
    rcases hμ k₁ R₁ hk hU hR with hc | hc
    · refine hG k₁ B₁ K₁ (L ⊔ k₁) h₁ g₁ R₁ hK ?_ ?_
      · intro P hP x hx
        refine mem_Gal_sup.2 ⟨?_, hx.2⟩
        by_cases hPS : P ∈ S
        · exact hc P (hRS ▸ hPS) ⟨Ine_le_Dec P hx.1, hx.2⟩
        · exact hS P hP hPS ⟨hx.1, Gal_anti hk hx.2⟩
      · intro v hv
        refine ⟨(hR v hv).1, (hR v hv).2, ?_⟩
        obtain ⟨P, hP, rfl⟩ := (f1 k₁ _ g₁).2.2.2.2.2.1 v
        exact ((f1 k₁ _ g₁).1 P hP).2 fun x hx => mem_Gal_sup.2 ⟨hc P (mem_ovr_of_pt_mem hv) hx, hx.2⟩
    · refine hD k₁ B₁ K₁ h₁ R₁ fun U => ?_
      obtain ⟨k', nf', cm', d, s, σ, η, C, hd, hU', hDj, hsp, hlt⟩ := hc U
      obtain ⟨nfK, cmK⟩ := (f0 k₁ B₁ K₁ h₁).2.2.2 k' C.le
      obtain ⟨Q, e1, e2⟩ := cg k₁ K₁ (L ⊔ k₁) k' h₁ d s σ η C hd hK g₁ hDj
      subst e1
      have hKL : Q.K' ≤ L ⊔ Q.k' := by
        rw [e2]; exact sup_le (hK.trans (sup_le le_sup_left (C.le.trans le_sup_right))) le_sup_right
      refine ⟨Q, hsp, ih Q.k' Q.K' Q.h' _ (hk.trans C.le) hU' hKL (fun w hw =>
        ⟨split_of_mem_biUnion_placesOver C.le (fun v hv => (hR v hv).1) w hw, cv_mem_biUnion_ov C.le (fun v hv => (hR v hv).2) w hw⟩)
        ((ovr_biUnion_ov _ _).trans hRS) ?_⟩
      rw [hRS] at hlt; omega
theorem fInd (f0 : F0) (f1 : F1) (cg : CyclicStepTranslation) (sf : CyclicStepLowersDecomposition) : FieldInductionPrinciple := by
  intro Φ hG hD k _ _ hB K _ _ h R₀
  obtain ⟨-, -, ⟨L, nfL, cmL, hKL, g⟩, -⟩ := f0 k hB K h
  have fin : {v : AutomorphicTensorProduct.Pl k | ¬ UnrIn g.1 v}.Finite := (f1 k L g).2.2.1
  obtain ⟨R, hsub, hbad, hRcv⟩ : ∃ R : Finset (AutomorphicTensorProduct.Pl k), R₀ ⊆ R ∧ (∀ v, v ∉ R → UnrIn g.1 v) ∧ ∀ v ∈ R, cv v ∈ R := by
    refine ⟨(R₀ ∪ fin.toFinset) ∪ (R₀ ∪ fin.toFinset).image cv, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · simp [hv]
    · by_contra hn; exact hv (Finset.mem_union_left _ (Finset.mem_union_right _ (fin.mem_toFinset.2 hn)))
    · rcases Finset.mem_union.1 hv with hv | hv
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
        rw [AutomorphicTensorProduct.conjPlace_conjPlace₂]; exact Finset.mem_union_left _ hu
  obtain ⟨μ, hμ⟩ := sf k L g
  refine ⟨R, hsub, hD k hB K h R fun U => ?_⟩
  obtain ⟨k', nf', cm', s, σ, ξ, C, hOk, hDj, hBs, hUs⟩ := AutomorphicTensorProduct.quad AutomorphicTensorProduct.places AutomorphicTensorProduct.splitF k L R U hB.1 inferInstance g
  obtain ⟨nfK, cmK⟩ := (f0 k hB K h).2.2.2 k' C.le
  obtain ⟨Q, e1, e2⟩ := cg k K L k' h 2 s σ ξ C Nat.prime_two hKL g hDj
  subst e1
  have hKL' : Q.K' ≤ L ⊔ Q.k' := by
    rw [e2]; exact sup_le (hKL.trans le_sup_left) le_sup_right
  refine ⟨Q, fun v hv _ => hUs v hv, field_induction_on_decomposition_groups f0 f1 cg Φ hG hD k hB L g (ovr (↑R : Set (AutomorphicTensorProduct.Pl k))) ?_ μ hμ _ Q.k' Q.K' Q.h' _ C.le hOk.1 hKL'
    (fun w hw => ⟨?_, cv_mem_biUnion_ov C.le hRcv w hw⟩) (ovr_biUnion_ov _ _) (Nat.lt_succ_self _)⟩
  · intro P hP hPn
    exact ((f1 k L g).2.1 P hP).1 (hbad _ fun hv => hPn (mem_ovr_of_pt_mem hv))
  · obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.1 hw
    exact (hBs v hv).2 w (AutomorphicTensorProduct.mem_placesOver₅.1 hw)
end CMBaseChange
