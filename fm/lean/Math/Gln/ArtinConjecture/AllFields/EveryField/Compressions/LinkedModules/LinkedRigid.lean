import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Main
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Linkage
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.ThetaNonvanishing
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.ThinPolynomial
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.LinkedModules
open CategoryTheory IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (Oper TruncatedStageRing)
open ArtinAllFields.Cx (Af IsClassFn)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] [CommRing R] {D : Setting p} {n b : ℕ}
  {S : D.K.Lev} {𝔱 : ComplexChoices W D}
variable {A : D.Cls} {𝔶 : Ideal (𝒰 (OO W) D.K n)}
seal Frame.cx Frame.op ModuleLinkage.rep ComplexChoices.crit ComplexChoices.comp Frame.ord

theorem comp_frac {𝔞 : LevelAlphabet 𝔱 S} (G : 𝔞.Generic A 𝔶 b) [IsLocalRing R] {g : 𝕋 (OO W) D.K n →+* R} {val} (k : (IsLocalRing.maximalIdeal R).comap g = hecke ((blk D b).locus 𝔶 S))
    (h : IsComp 𝔱 n b S (𝔞.set n) g val) (l) :
    ∃ a c, IsUnit (g c) ∧ IsLocalRing.residue R (g c) * IsLocalRing.residue R (val (𝔞.op n l)) = IsLocalRing.residue R (g a) := by
  obtain ⟨a, c, m, t⟩ := ModuleLinkage.frac G l
  refine ⟨a, c, by_contra fun u => m (k.le u), ?_⟩
  rw [← IsLocalRing.ker_residue] at k
  obtain ⟨e, θ, o, su, th⟩ := ModuleLinkage.exists_line G ((IsLocalRing.residue R).comp g) k
  obtain rfl := ThetaCoefficients.unique o su h.ord
  exact th t

theorem ne_of_kerOf_eq {L K K' : Type} [CommRing K] [CommRing K'] {s : R →+* K} {s' : R →+* K'} {θ : L → K} {θ' : L → K'} (e : kerOf s θ = kerOf s' θ') (l) : θ' l ≠ 0 → θ l ≠ 0 := by
  simpa using mt (SetLike.ext_iff.1 e (Purity₃.TowerConstituents.X R l)).1

set_option maxHeartbeats 600000 in
theorem rigid (𝔷 : ZetaOperatorFamily 𝔱) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) :
    ∀ᶠ S in high A, (𝔷.zetaAlphabet true S).Generic A 𝔶 b → ∀ ℓ, IsMass (𝔷 := 𝔷) (S := S) ℓ → ∀ M, LinkedAt (𝔷.zetaAlphabet true S) 𝔶 b M → Rigid _ ℓ 𝔶 M := by
  filter_upwards [CompressionRigidity.val_ne 𝔷 y y' b] with S ne G ℓ ms M h
  obtain ⟨o, R, _, _, g, val, k, -, h, ker⟩ := h
  have eq := Purity₃.TowerConstituents.kerOf_eq (𝔞 := 𝔷.zetaAlphabet true S) G.toReady (JetComparison.inner (b := b) G.unob).toNice o.1
  obtain ⟨e, su, E⟩ := h.on
  obtain ⟨c, v, pr⟩ := ModuleLinkage.exists_vec E
  obtain ⟨φ, l⟩ := CompressionRigidity.exists_link h.pt.art (ModuleLinkage.rep (𝔱.crit n b S) g) ((𝔷.zetaAlphabet true S).op n) ((𝔷.zetaAlphabet true S).ops n) (fun _ => rfl) v g (ModuleLinkage.scal (𝔷.zetaAlphabet true S) v E.1)
    (pr _ fun T m => ModuleLinkage.mem_range (𝔷.zetaAlphabet true S) _ g T (su T m)) (fun l => CompressionRigidity.onTop b g ((𝔷.zetaAlphabet true S).op n l)) (fun _ => by rw [ModuleLinkage.rep_eq]; rfl)
    (down (𝔷.zetaAlphabet true S) M) o.2.simple ((𝔷.zetaAlphabet true S).val 𝔶 M.g) (fun f => (ModuleLinkage.val_mem_iff G k h f).trans (SetLike.ext_iff.1 eq f).symm) (comp_frac G k h) ker
  have un : IsUnit (g p) := by_contra fun u => G.lineY.char (k.le u)
  rw [map_natCast] at un
  exact CompressionRigidity.isRigid 𝔷 (Purity₃.TowerConstituents.deep G.toReady) G.large G.fits g un l (fun l => (ne G l).imp fun l => .imp_right (ne_of_kerOf_eq eq l)) ms

end ArtinAllFields.EF.Rat.LinkedModules
