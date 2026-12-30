import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.ComponentExistence.Small
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.FrameChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem compactSpace_fixingSubgroup_padicField (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] : CompactSpace 𝒦.fixingSubgroup :=
  isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed 𝒦).isCompact

theorem exists_point_eq_of_dense_family {𝒦 : PField p} {n : ℕ} {m : PadicAbsoluteGaloisGroup₂ p → Fin (n + 1) → ℤ} {E : PField p} (kr : KisinCrystallineLiftingRing 𝒦 n m E) {X : Dom E}
    {ρ : 𝒦.fixingSubgroup → Mat n X} (hX : IsComp 𝒦 m X ρ) {E' : PField p} (le : E ≤ E') (B : Dom E')
    (ρ' : 𝒦.fixingSubgroup → Mat n B) (hρ' : IsLift ρ') (hd : B.Dense fun b => ∃ x : X.Pt, pt ρ x = pt ρ' b) (b : B.Pt) :
    ∃ x : X.Pt, pt ρ x = pt ρ' b := by
  have hcr : B.Dense fun b => IsCrys 𝒦 m (toL (pt ρ' b)) := fun a ha =>
    hd a fun c hc => ha c (by obtain ⟨x, hx⟩ := hc; rw [← hx]; exact hX.crys x)
  obtain ⟨c, x, hx⟩ : ∃ (c : B.Pt) (x : X.Pt), pt ρ x = pt ρ' c := by
    by_contra h
    exact one_ne_zero (hd 1 fun c hc => absurd ⟨c, hc⟩ h)
  obtain ⟨y, hy⟩ := hX.max E' le B ρ' hρ' (kr.closed E' le B ρ' hρ' hcr) ⟨c, x, hx.symm⟩ b
  exact ⟨y, hy.symm⟩

theorem conjugate_point_mem_component (C : Const p) (w : ℕ) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {E : PField p}
    [FiniteDimensional ℚ_[p] E] (kr : KisinCrystallineLiftingRing 𝒦 (2 * C.b) (hodge C w) E) (X : Dom E)
    (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X) (hX : IsComp 𝒦 (hodge C w) X ρ)
    (V W : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p)) (hW : IsLiftQ W) (hV : IsLiftQ V) (hc : Conj W V)
    (hP : ∃ x : X.Pt, pt ρ x = V) : ∃ x : X.Pt, pt ρ x = W := by
  have := compactSpace_fixingSubgroup_padicField 𝒦
  exact conj_closed (ι := Unit) (G := fun _ => 𝒦.fixingSubgroup) E
    (Φ := fun c => ∃ x : X.Pt, pt ρ x = c ())
    (fun E' le B ρ' hρ' hd b => exists_point_eq_of_dense_family kr hX le B (ρ' ()) (hρ' ()) hd b)
    (fun c c' γ hγ e h => componentExistence_small C w 𝒦 X ρ hX (c ()) (c' ()) (γ ()) (hγ ()) (e ()) h)
    (c := fun _ => V) (c' := fun _ => W) (fun _ => ⟨hV, hW, hc⟩) hP

end ArtinAllFieldsProofs.CrystallinePath
