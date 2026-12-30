import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace Z



open PadicSections.B PadicSections.V

theorem kummerCover_goodReduction_of_genus_irreducible_places (hG : KummerGaussRing.{0}) (hVT : ValuationEqTransfer.{0}) (hTr : FieldMapAsAlgebra.{0})
    (hFun : FiniteExtIsFunctionField.{0}) (hRk : SimpleSubfieldDegreeTower.{0}) (hTransferStatement₂ : TranscendentalMapPreserved.{0})
    (hGen : UnramifiedKummerCoverGenus.{0}) (hIrr : KummerReductionIrreducible.{0}) (hPl : KummerCoverPlaceReduction.{0}) : Api_Kummer5G.{0} := by
  intro E _ O F _ _ Fb _ _ F' _ _ _ _ N hC hPk hPE hN G hND c hf hfv hF'
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; exact hN (by simp))
  obtain ⟨hirr, Db, hDb⟩ := hIrr E O F Fb F' N hC hPk hPE hN G hND c hf hfv hF'
  have hirr' : Irreducible (Polynomial.X ^ N - Polynomial.C (G.res ⟨c.f, hf⟩)) := by
    rwa [← Defs_red_mem G hf]
  obtain ⟨B, hBc, hBu, hBv, hy, ι, hι, hadj, hrk⟩ :=
    hG F G.A Fb G.res G.res_surj G.res_eq_zero F' N c.y c.f hN0 c.pow c.gen c.deg hf hfv hirr'
  letI alg : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField B) :=
    (ι.comp (algebraMap (IsLocalRing.ResidueField O) Fb)).toAlgebra
  letI algι : Algebra Fb (IsLocalRing.ResidueField B) := ι.toAlgebra
  haveI : IsScalarTower (IsLocalRing.ResidueField O) Fb (IsLocalRing.ResidueField B) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsAlgClosed E := hC.1
  obtain ⟨hadj', hrk'⟩ := hTr Fb (IsLocalRing.ResidueField B) ι _ N hN0 hadj hrk
  haveI : FiniteDimensional Fb (IsLocalRing.ResidueField B) :=
    Module.finite_of_finrank_pos (by rw [hrk']; exact hN0)
  have hfunb : IsFunField (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField B) :=
    hFun _ Fb _ hC.2.2.2.1 inferInstance G.isFunField_reduction
  have hfB : algebraMap F F' c.f ∈ B := (hBc _).2 hf
  have hpow : (IsLocalRing.residue B ⟨c.y, hy⟩) ^ N =
      algebraMap Fb (IsLocalRing.ResidueField B) (G.red c.f) := by
    show _ = ι _
    rw [Defs_red_mem G hf, hι _ hf hfB, ← map_pow]
    congr 1
    exact Subtype.ext (by simp [c.pow])
  let G' : GoodRed E O F' (IsLocalRing.ResidueField B) :=
    { A := B
      int_iff := fun e => by rw [IsScalarTower.algebraMap_apply E F F', hBc, G.int_iff]
      val_surj := fun a => by
        obtain ⟨b, hb⟩ := hBv a
        obtain ⟨e, he⟩ := G.val_surj b
        refine ⟨e, ?_⟩
        rw [hb, IsScalarTower.algebraMap_apply E F F']
        exact hVT F F' G.A B hBc b _ he
      res := IsLocalRing.residue B
      res_surj := IsLocalRing.residue_surjective
      res_eq_zero := fun a => by
        rw [IsLocalRing.residue_eq_zero_iff]
        exact B.valuation_lt_one_iff a
      res_const := fun e he => by
        show _ = ι (algebraMap _ Fb _)
        rw [← G.res_const e he]
        have h1 : algebraMap F F' (algebraMap E F e) ∈ B := (hBc _).2 ((G.int_iff e).2 he)
        rw [hι _ ((G.int_iff e).2 he) h1]
        congr 1
        exact Subtype.ext (IsScalarTower.algebraMap_apply E F F' e)
      genus := N * (G.genus - 1) + 1
      fun_F := hF'
      isFunField_reduction := hfunb
      genus_F := hGen E F F' N c.y c.f c.D hC.1 (F0Help_natCast hC N hN) c.pow c.div c.gen
        c.deg G.fun_F hF' G.genus G.genus_F
      isGenus_reduction := hGen _ Fb _ N _ (G.red c.f) Db hC.2.2.2.1 hN hpow hDb hadj' hrk' G.isFunField_reduction
        hfunb G.genus G.isGenus_reduction }
  have hred : ∀ f : F, f ∈ G.A → G'.red (algebraMap F F' f) = ι (G.red f) := fun f hf' => by
    rw [Defs_red_mem G hf', Defs_red_mem G' ((hBc f).2 hf'), hι _ hf' ((hBc f).2 hf')]
  have hady : IntermediateField.adjoin ι.fieldRange {G'.red c.y} = ⊤ := by
    rw [Defs_red_mem G' hy]; exact hadj
  have hnd : G'.NoDefect := by
    obtain ⟨x, hx, htr, hpos, heq⟩ := hND
    refine ⟨algebraMap F F' x, (hBc x).2 hx, ?_, ?_, ?_⟩
    · rw [hred x hx]
      exact hTransferStatement₂ _ Fb _ (G.red x) htr
    · rw [hRk E F F' N x hN0 c.deg hpos]; exact Nat.mul_pos hN0 hpos
    · rw [hRk E F F' N x hN0 c.deg hpos, heq, hred x hx]
      exact (hRk _ Fb _ N (G.red x) hN0 hrk' (heq ▸ hpos)).symm
  exact ⟨IsLocalRing.ResidueField B, inferInstance, alg, G', ι, hnd, hy, hady, hrk, hBc, hred,
    fun B2 h => hBu B2 h,
    hPl E O F Fb F' N _ hC hPk hPE hN G hND c hf hfv G' ι hnd (fun _ => rfl) hy hady hrk hBc hred⟩

end Z
end G
end PadicSections
