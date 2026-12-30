import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryTransfer.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.SmoothVectors
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.FiniteComponents
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Lift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open AdelicSymplecticBasics (Pl Fv)
open scoped NumberField Classical Topology UnitaryBaseChange
noncomputable section
namespace ArtinAllFieldsProofs.DefiniteFrameTransfer
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : UnitaryBaseChange.Fr E n 𝔅) {w : Pl E}
theorem good_isoOfPullbackFstId (hw : w ∉ Z.SB) {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin (2 * n + 1)) w)} (h : (Z.pull hw ρ).Good) : ρ.Good := by
  let e := UnitaryBaseChange.LatticeDatumFiniteComponent.glE Z hw
  have eq : ∀ a, Z.gl hw (e.symm a) = a := fun a => by rw [UnitaryBaseChange.LatticeDatumFiniteComponent.gl_eq hw]; exact e.apply_symm_apply a
  refine ⟨fun y => ?_, h.2.1, fun W hW => h.2.2 W fun a y hy => hW _ y hy⟩
  have := (h.1 y).preimage e.symm.continuous
  convert this using 1
  ext a
  show ρ.π a y = y ↔ ρ.π (Z.gl hw (e.symm a)) y = y
  rw [eq]
theorem inert_orb {v : Pl E} (hw : UnitaryLift.cP v = v) : ¬ UnitaryLift.Split (UnitaryLift.orb v) ∧ (UnitaryLift.chosenPlaceAbove₂ (UnitaryLift.orb v)).1 = v := by
  have hv : ¬ UnitaryLift.Split (UnitaryLift.orb v) := fun f => f (UnitaryLift.atO v) hw
  exact ⟨hv, congrArg Subtype.val (UnitaryBaseChange.UnitaryLiftFromAscent.eq_chosenPlaceAbove_of_not_split hv (UnitaryLift.atO v)).symm⟩
def irrOf {x : LocalCorrespondence.LF} {N : ℕ} (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) x.v)) (h : ρ.Good) : LocalCorrespondence.Irr x N where
  V := ρ.Y
  addCommGroup₂ := ρ.addCommGroup₂
  mod := ρ.mod
  π := ρ.π
  smooth := h.1
  irr := by
    have := h.2.1
    haveI : Nontrivial (Subrepresentation ρ.π) := ⟨⟨⊥, ⊤, fun e => by
      obtain ⟨y, hy⟩ := exists_ne (0 : ρ.Y)
      have : y ∈ (⊥ : Subrepresentation ρ.π).toSubmodule := by rw [e]; trivial
      exact hy ((Submodule.mem_bot ℂ).1 this)⟩⟩
    refine ⟨fun W => ?_⟩
    rcases h.2.2 W.toSubmodule (fun g y hy => W.apply_mem_toSubmodule g hy) with e | e
    · exact Or.inl (Subrepresentation.toSubmodule_injective e)
    · exact Or.inr (Subrepresentation.toSubmodule_injective e)
theorem sc_of_mult (hE1 : ArtinGalois.EllipticPrimeRank.E1) {k : CharactersWithLocalConditions.Fld} [NumberField k] {v : Pl k} {N : ℕ} (hN : 1 ≤ N)
    {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin N) v)} (h : ρ.Good) {e : ℕ} (he : 2 ≤ e) {ϖ : (LocalCorrespondence.lf v).Kˣ}
    {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf v)) ℂ} {β : Matrix (Fin N) (Fin N) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ (LocalCorrespondence.lf v))}
    (hϖ : RamanujanSelberg.Unif v ϖ) (hψ₀ : ψ₀ ≠ 1) (hβ : Irreducible β.charpoly)
    (hm : ArtinGalois.EllipticPrimeRank.mult e ϖ ψ₀ β (irrOf (x := LocalCorrespondence.lf v) ρ h) ≠ 0) : AutomorphicRepresentationsGL.SC ρ := by
  unfold ArtinGalois.EllipticPrimeRank.mult at hm
  obtain ⟨a, ha, ha0⟩ := ArtinGaloisProofs.CuspidalIsomorphismTransfer.ex_of_finrank hm
  obtain ⟨c, C, H⟩ := hE1 N hN (LocalCorrespondence.lf v)
  exact ArtinGaloisProofs.SplitInversionFormula.supercuspidal_rep_of_supercuspidal hN (H.2.2.1 e _ ⟨he, ϖ, ψ₀, β, a, hϖ, hψ₀, hβ, ha0, ha⟩).1
theorem inf_wt {K : Type} [Field K] [NumberField K] {b : ℕ} {a : (K →+* ℂ) → Fin (2 * b + 1) → ℤ}
    {Pi : AutomorphicRepresentationsGL.Cusp K (Fin (2 * b + 1))} (h : Pi.Wt a) (τ : K →+* ℂ) :
    Pi.inf τ = (Finset.univ.val.map fun j : Fin (2 * b + 1) => -(a τ j + ((b : ℤ) - j.val))).map fun m : ℤ => (m : ℂ) := by
  rw [(h τ).2, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, AutomorphicRepresentationsGL.rhoB]
  push_cast
  ring
end ArtinAllFieldsProofs.DefiniteFrameTransfer
