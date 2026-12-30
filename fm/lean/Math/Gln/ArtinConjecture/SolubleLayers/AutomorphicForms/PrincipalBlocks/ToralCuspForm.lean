import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.PrincipalBlocks.BlockParameters
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.PrincipalSeriesLevel
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.Semisimplicity
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalUniquenessLemmas
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Traces
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
namespace ArtinSoluble.X.PrincipalBernsteinBlock
open ArtinGalois.Fam

namespace Global
variable {x : LocalCorrespondence.LF} {n : ℕ} {V U : LocalCorrespondence.WD x n}

theorem trace_eq {A B : LocalCorrespondence.Mat n} {X : GL (Fin n) ℂ} (h : B * X.1 = X.1 * A) : A.trace = B.trace := by
  rw [X.eq_mul_inv_iff_mul_eq.2 h, Matrix.trace_units_conj]

theorem tr_eq : V.Iso U → V.tr = U.tr := fun ⟨_, _, h⟩ => funext fun u => trace_eq (h u)

open AutomorphicRepresentationsGL.GaloisRepresentationBasics (IsSemisimpleMatrixRep brauer_nesbitt_semisimple₂) in
theorem conj_iff : (∃ X : GL (Fin n) ℂ, ∀ u, LocalCorrespondence.LF.deg u = 0 → U.ρ u * X.1 = X.1 * V.ρ u) ↔ ∀ u, LocalCorrespondence.LF.deg u = 0 → V.tr u = U.tr u := by
  refine ⟨fun ⟨_, h⟩ u d => trace_eq (h u d), fun h => ?_⟩
  let I := ((MonoidHom.snd _ (Multiplicative ℤ)).comp x.W.subtype).ker
  have ss (V : LocalCorrespondence.WD x n) : IsSemisimpleMatrixRep (V.ρ.comp I.subtype) := fun S hS => by
    obtain ⟨p, e⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
    have f := ArtinGaloisProofs.InertiaFiniteSemisimple.inertia_finite V
    let l : LocalCorrespondence.Mat n →* Module.End ℂ (Fin n → ℂ) := ⟨⟨Matrix.mulVecLin, Matrix.mulVecLin_one⟩, Matrix.mulVecLin_mul⟩
    exact ArtinGaloisProofs.InertiaFiniteSemisimple.compl_of_finite (l.comp (V.ρ.comp I.subtype)) S hS (S.subtype ∘ₗ p)
      ⟨fun y => (p y).2, fun y m => congrArg Subtype.val (LinearMap.congr_fun e ⟨y, m⟩)⟩
      ((f.image2 (fun a b : LocalCorrespondence.Mat n => a.mulVecLin * (S.subtype ∘ₗ p) * b.mulVecLin) f).subset
        (Set.range_subset_iff.2 fun g => ⟨_, ⟨_, g.2, rfl⟩, _, ⟨_, g⁻¹.2, rfl⟩, rfl⟩))
  exact (brauer_nesbitt_semisimple₂ (ss V) (ss U) (funext fun g => h g g.2)).imp fun _ e u d => (e ⟨u, d⟩).symm

end Global

open Global in
theorem exists_block {B : Base} {D : Datum B} {c : Coef B} {w : RamanujanSelberg.Pl D.K} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (ok : D.SatisfiesStandingConditions) (cusp : RamanujanSelberg.IsCuspForm φ0)
    (tor : Toral w φ0) (ic : IcO c w φ0) {σ₀} (loc : ArtinGalois.Aut.Loc w φ0 σ₀) : ∃ 𝔤 : SymplecticTransfer.Fam D.N w, 𝔤.IsSupercuspidalFamily₂ ∧ Princ 𝔤 {z | B.iC.symm z ∈ c.Ep} ∧
      ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ → (InFam 𝔤 σ.π ↔ SameInertialClass w φ φ0) := by
  obtain ⟨-, -, ⟨a, ε, r, L⟩, -, -, uniq, -⟩ := RegularReciprocity.LocalGlobal₂.locSan.1
  have par {φ : RamanujanSelberg.G D.K D.N → ℂ} {σ} (h : ArtinGalois.Aut.Loc w φ σ) : ArtinGalois.Aut.HasFiniteLocalParameter r w φ (r _ _ σ) := ⟨σ, h, 1, by simp, by simp⟩
  have tr {φ : RamanujanSelberg.G D.K D.N → ℂ} {σ a' ε' r' V} (h : ArtinGalois.Aut.Loc w φ σ) (L' : LocalCorrespondence.IsLocalLanglandsData a' ε' r') : ArtinGalois.Aut.HasFiniteLocalParameter r' w φ V → V.tr = (r _ _ σ).tr := fun ⟨τ, k, i⟩ => by
    obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty (Fin D.N)
    · exact funext fun _ => congrArg Matrix.trace (Subsingleton.elim ..)
    rw [tr_eq ((L.2.2.inj ..).1 (ArtinGaloisProofs.LocalComponentUniqueness.localComponent_unique j.pos h k)), tr_eq (uniq _ _ _ _ _ _ L L' ..), tr_eq i]
  obtain ⟨U, sum⟩ := tor a ε r L _ (par loc)
  obtain ⟨𝔤, sc, pr, H⟩ := exists_fam L U
  refine ⟨𝔤, sc, { pr with val := fun i g m => (pr.val i g m).imp fun z => .imp_left ?_ }, fun φ _ σ h => (H σ).trans ?_⟩
  · rintro ⟨i, u, d, rfl⟩
    obtain ⟨χ, -, e⟩ := ArtinSoluble.X.D9.PrincipalCongruenceSubgroup₄.exists_char L (U i)
    have one := (L.1 _).2.1 u
    rw [d, zpow_zero] at one
    exact (ic a ε r L _ (par loc) U sum i (a _ u) _ ((Valued.toNormedField.norm_le_one_iff.1 one.le).antisymm (Valued.toNormedField.one_le_norm_iff.1 one.ge))
      fun g k => by rw [e, e, k]).1
  have e (u) : ∑ i, (U i).ρ u 0 0 = (r _ _ σ₀).tr u := by rw [(ArtinGaloisProofs.e_ranks.tr_sum sum).2]; simp [LocalCorrespondence.LF.nrm, LocalCorrespondence.WD.tr, Matrix.trace_fin_one]
  simp only [e]
  exact ⟨fun k _ _ _ L' _ _ p q => conj_iff.2 (by rwa [tr h L' p, tr loc L' q]), fun k => conj_iff.1 (k a ε r L _ _ (par h) (par loc))⟩

end ArtinSoluble.X.PrincipalBernsteinBlock
