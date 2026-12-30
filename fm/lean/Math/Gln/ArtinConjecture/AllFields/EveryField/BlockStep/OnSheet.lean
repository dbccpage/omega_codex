import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Sheet.Branch
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Sheet.ValueRing
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeEigenline
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Product
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open scoped Classical
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {𝔱 : ComplexChoices W D}
  {𝔶 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W]

open BlockStep₂.SheetValues in
set_option maxHeartbeats 800000 in
theorem ZetaOperatorFamily.katz_xi (𝔷 : ZetaOperatorFamily 𝔱) (y : MC.SimpleBase A 𝔶) : ∀ᶠ S in high A, ∃ (Λ : Type) (_ : CommRing Λ) (_ : ArtinSoluble.CA.IsCNL Λ) (_ : ArtinSoluble.PComplete p Λ)
    (f : 𝒰 (OO W) D.K n →+* Λ) (j : Λ →+* FractionRing (𝒰 (OO W) D.K n ⧸ Cond.locus {} 𝔶 S)) (ρ : ArtinSoluble.MatRep D.K.G (Fin (n + 1)) Λ),
    f.Finite ∧ Function.Injective j ∧ j.comp f = gen _ ∧ (∀ g, ρ g = ((uS (OO W) D.K n).mat g).map f) ∧
    ∀ s T, BlockStep₂.IsDeepModulus S T → ∃ μ, Associated μ (BlockStep₂.xi T (bif s then MC.dualRep ρ else ρ)) ∧
      ∀ (U : OpenSubgroup T.LevelClassGroup) g (l : LocallyConstant (BlockStep₂.ClassGroupModTorsion T) ℤ), (∀ a, l (BlockStep₂.ClassGroupModTorsion.mk T a) = if a / g ∈ U then 1 else 0) →
        ∃ h, (𝔷.zetaAlphabet true S).val 𝔶 (gen (Cond.locus {} 𝔶 S)) ⟨((none, s), ⟨T, U, g, 0⟩), h⟩ = j (ArtinSoluble.Iwasawa.integral μ l) := by
  filter_upwards [y.2, MC.SheetLoci.exists_on y.1 (n + 1), y.1.eventually_isUnobstructed.filter_mono (inf_le_left : high A ≤ _)] with S sim sheet U
  have a : (RankInduction₂.blk D (n + 1)).At 𝔶 := U.at_of_std (Sh.SolutionCorrespondence.std_blk _ ∅)
  obtain ⟨R, _, _, _, _, _, _, π, _, su, ker⟩ := Sh.SolutionCorrespondence.exists_ring (U.nice a).prime (le_sup_left.trans (U.nice a).ge) (U.p_mem a).1
  obtain ⟨P, 𝔰, ⟨dp, large, rep, seed, h0, ind, z⟩, dat, ht, hx⟩ := sheet π su ker
  rw [← Sh.SolutionCorrespondence.locus_sheet] at ker
  obtain ⟨loc, -, of⟩ := MC.MainConjecturePropagation.pointData_spec (𝔱.fr n S) rep z
  rw [dat] at loc of
  have : ArtinSoluble.PComplete p R := .of_mem (maximalIdeal _) rep.p_mem
  obtain ⟨ρ, isRep, hρ⟩ := EisensteinContinuation₃.FamilyConstruction.exists_rep rep.repIsFlagged rep.p_mem
  obtain ⟨C, L, _, _, f, u, inj, iu, H⟩ := exists_val 𝔷.𝒪 𝔱.𝔫 D.f1 dp large rep seed of ind h0 isRep hρ
  obtain ⟨Λ, _, _, i, j, l, fin, ij, il, e, el, V⟩ := exists_values dp (sim (𝔱.fr n S) 𝔱.𝔫).isLine π su ker inj iu
  have := loc_fin fin
  have pΛ := pc p i
  refine ⟨Λ, inferInstance, inferInstance, pΛ, i.comp π.toRingHom, j, ρ.map i, fin.comp (.of_surjective _ su), ij, e, fun g => ?_, fun s T m => ?_⟩
  · refine congrArg (Matrix.map · i) ((hρ g).trans (?_ : _ = ((uS (OO W) D.K n).mat g).map π.toRingHom))
    rw [GPt.mat, ht, hx, Sol.mat, map_toMat]; rfl
  obtain ⟨val, has, H⟩ := H s
  obtain ⟨μ, xi, v⟩ := H T m
  replace V := fun U g => V (𝔷.zetaAlphabet true S) ⟨_, katz_ok_none_of_isDeep_of_large 𝔷 dp large m s U g⟩ val has _ (v U g _ (op_katz 𝔷 s U g))
  obtain ⟨μ, rfl⟩ := exists_measure (p := p) il μ fun U g => (V U g).imp fun _ => And.left
  refine ⟨_, by cases s <;> exact xi Λ i l fin il el μ rfl, fun U g φ hφ => ?_⟩
  obtain ⟨x, a, b⟩ := V U g
  exact ⟨_, b.trans (congrArg j (il (by rw [a, integral_cell (p := p) _ μ hφ]; simp)))⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃
