import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.RamificationBreaks
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AbstractCount.IdempotentFreeModule
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AbstractCount.EigenspaceRank
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
set_option autoImplicit false
open IsLocalRing

namespace ArtinGalois.BMid

theorem countAlg_holds : CountAlg := by
  intro p _ E Δ _ _ H θ d e fd hΔ he
  obtain ⟨hfin, -, -, -, hl, -, hm⟩ := LocalLiftingRing.oEx p E fd
  have := hl
  have : Finite (ResidueField (LocalLiftingRing.OE E)) := by
    refine Finite.of_surjective (fun y : (LocalLiftingRing.rs E).range => residue (LocalLiftingRing.OE E) y.2.choose) fun z => ?_
    obtain ⟨o, rfl⟩ := residue_surjective z
    refine ⟨⟨LocalLiftingRing.rs E o, o, rfl⟩, ?_⟩
    have h : LocalLiftingRing.rs E (⟨LocalLiftingRing.rs E o, o, rfl⟩ : (LocalLiftingRing.rs E).range).2.choose = LocalLiftingRing.rs E o :=
      (⟨LocalLiftingRing.rs E o, o, rfl⟩ : (LocalLiftingRing.rs E).range).2.choose_spec
    apply Ideal.Quotient.eq.2
    exact le_maximalIdeal (RingHom.ker_ne_top (LocalLiftingRing.rs E))
      ((RingHom.mem_ker (f := LocalLiftingRing.rs E)).2 (by rw [map_sub, h, sub_self]))
  have hp : (p : ResidueField (LocalLiftingRing.OE E)) = 0 := by
    rw [← map_natCast (residue (LocalLiftingRing.OE E)), residue_eq_zero_iff, hm]
    rw [SubringClass.coe_natCast]
    rw [← map_natCast (algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨r, f, hf, hr⟩ := ArtinGaloisProofs.EigenspaceRankAlgebra.free_range hp hΔ e he
  rw [ArtinGaloisProofs.EigenspaceRankAlgebra.finrank_image H θ r e he f hf hr]
  have h1 := ArtinGaloisProofs.EigenspaceRankAlgebra.finrank_image (⊤ : Subgroup Δ) (1 : (⊤ : Subgroup Δ) →* (LocalLiftingRing.OE E)ˣ) r e he f hf hr
  rw [Subgroup.index_top, mul_one] at h1
  simp only [MonoidHom.one_apply, Units.val_one] at h1
  rw [mul_comm H.index]
  congr 1
  refine h1.symm.trans ?_
  congr 2
  all_goals ext x; simp

end ArtinGalois.BMid
