import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.LevelPoints
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacters.BaseChangeAvatar
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterAvatar
open ArtinGalois.Fam

theorem le_chain {F : ℕ → ℕ → DworkFamily.St.Fld} {e : ℕ → ℕ} {m n : ℕ}
    (h : ∀ i < m, ArtinGalois.Data.CycExt (e i) (F i n) (F (i + 1) n)) : ∀ i ≤ m, F 0 n ≤ F i n := by
  intro i
  induction i with
  | zero => exact fun _ => le_rfl
  | succ i ih => exact fun hi => (ih (Nat.le_of_succ_le hi)).trans (h i hi).1

theorem main [CanP] (hI : AutomorphicInputs) (aS : WeightRingProperties) : ArtinGalois.ZV.CenEx := by
  intro J D c A 𝔊 φ0 𝓕 a b Sl Bz _ _ _ _ _ χ x Fs hA
  obtain ⟨⟨-, hμ, -⟩, ⟨g, hg, -⟩, -⟩ := id hA
  refine ⟨hg.mono fun n hn => ArtinGaloisProofs.F8c_frob.ex_cen hI aS c hμ hn.1, fun R => ?_⟩
  filter_upwards [hg, R.chain] with n hn hch
  obtain ⟨h0, hst, -⟩ := hch
  let _i := R.inst n
  intro φ' hbc
  have hle : D.K ≤ R.F R.m n := h0 ▸ le_chain hst R.m le_rfl
  have := ArtinGaloisProofs.CentralCharacterValuation.tcK D
  have hw := hn.1.2.2.1
  rw [ArtinGaloisProofs.GenEigenspaceTensorSums.lamOf_basic (ArtinGaloisProofs.F8c_frob.m_zero aS c χ hμ)] at hw
  exact exists_centralCharacterAvatar_baseChange hI J hle J.fp.out.pos hbc fun χ1 _ hp => ArtinGaloisProofs.F8c_frob.centralCharacter_parameter_eq_zero hw hp

end ArtinGaloisProofs.CentralCharacterAvatar

theorem ArtinGalois.FiniteOrderLevelPoints.cenExN_holds : ArtinGalois.FiniteOrderLevelPoints.CenExN := by
  unfold ArtinGalois.FiniteOrderLevelPoints.CenExN
  intro _ hI aS
  exact ArtinGaloisProofs.CentralCharacterAvatar.main hI aS
