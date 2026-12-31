import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.RegularPoint
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.NearDiagonalBlock
open ArtinAllFields
open ArtinSoluble Iwasawa Fld BaseChange₃ BaseChange₃.AuxiliaryPrimeTowers Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {𝔭 : Ideal S.Λ}

theorem zeta_notMem [𝔭.IsPrime] (free : ∀ w ∈ S, ¬ S.Collides 𝔭 w) (e : corank S 𝔭 = 0) : S.zeta ∉ 𝔭 := fun hz0 => by
  obtain ⟨Q⟩ := nonempty_square S
  have b := IsBalanced.xi F.le S.isLevel
  obtain ⟨m, z, hz⟩ := b.isPrimeSet.exists_reps
  obtain ⟨u, P⟩ := Q.pres
  have ker : RingHom.ker (algebraMap S.Λ 𝔭.ResidueField) = 𝔭 := Ideal.ker_algebraMap_residueField 𝔭
  have lo w (hw : w ∈ S) : localInv ((universalCharRep S).base 𝔭.ResidueField).lin w = ⊥ := C.localInv_eq_bot (by
    have := collides_ker.not.1 (show ¬ S.Collides (RingHom.ker (algebraMap S.Λ 𝔭.ResidueField)) w from ker.symm ▸ free w hw)
    push Not at this
    exact this.imp fun g k => by rwa [MatRep.map_apply, Matrix.map_apply, MatRep.ofChar_apply])
  have gl : ((universalCharRep S).base 𝔭.ResidueField).lin.invariants = ⊥ :=
    le_bot_iff.1 (le_trans (by exact fun v k g _ => k g) (lo _ (strict_ne S).some_mem.1).le)
  have c := count (ρ := (universalCharRep S).base 𝔭.ResidueField) ((C.isRep_universalChar ℤ_[p] S.isLevel).base 𝔭.ResidueField) b.stable (strict_ne S) hz
    (P.base_symbol 𝔭.ResidueField)
  rw [Finset.sum_eq_zero fun i _ => by rw [lo _ (hz.mem i).1, finrank_bot], gl, finrank_bot, add_zero, add_zero] at c
  rw [show finrank 𝔭.ResidueField (((universalCharRep S).base 𝔭.ResidueField).SelmerClasses S.Λ S.set (S.set \ E.P)) = 0 from e] at c
  have d : algebraMap S.Λ 𝔭.ResidueField Q.D.det = 0 := Q.det_eq (x := algebraMap S.Λ 𝔭.ResidueField) (RingHom.mem_ker.1 (ker.symm ▸ hz0))
  obtain ⟨v, ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((RingHom.map_det _ _).symm.trans d)
  refine ne ?_
  have := Submodule.finrank_eq_zero.1 c.symm
  exact LinearMap.ker_eq_bot'.1 this v (by exact hv)

end ArtinAllFieldsProofs.NearDiagonalBlock
