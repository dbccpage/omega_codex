import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Simple
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.OverWitt
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Hypotheses
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.SheetLoci
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.FiniteHeckeLoci
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ClassicalPoints
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Summand
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W U R R' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing U] [CommRing R]
  [CommRing R'] {S : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R}

variable (S) in
structure OnSheet [IsCNL R] [Algebra ℤ_[p] R] (P : GPt F n R) (𝔰 : Ideal R) : Prop where
  f1 : F.F1
  deep : S.IsDeep
  large : S.Large
  isRep : Sh.IsRep S P
  seed : Sh.IsSeedAt S P 𝔰
  char : (p : R) ≠ 0
  ind : ∀ j, ∃ 𝔯 ≤ 𝔰, 𝔯.IsPrime ∧ ∀ i, P.t i ∈ 𝔯 ↔ i ≠ j
  η_zero : ∀ v ∉ S.primes, P.η v = 0

theorem Inputs.exists_th (inp : Inputs) (F : Fld E) (W : Type) [CommRing W] [h : OverWitt p W] :
    ∃ (O : Type) (_ : CommRing O) (_ : Algebra ℤ_[p] O) (_ : ArtinAllFields.IsCoef p O) (_ : Algebra O W), Module.Finite O W ∧ Nonempty (OrdTh E O) := by
  obtain ⟨f, fin⟩ : ∃ f : Z.K.Witt p →+* W, f.Finite := h.out
  exact ⟨Z.K.Witt p, _, _, _, f.toAlgebra, fin, inp.ord p E F.odd⟩

theorem OnSheet.simple [OverWitt p W] [FFinite p R] [IsCNL R] [IsDomain R] [Algebra ℤ_[p] R] [Algebra (OO W) R] {P : GPt F n R} {𝔰} (h : OnSheet S P 𝔰) (inp : Inputs)
    (poor : 𝔫.MultiplicitySumUpperBound ⊤ (eig 𝔣 ((pointData P).hom (OO W)).toRingHom) ⊥) : Simple 𝔣 𝔫 (RingHom.ker ((pointData P).hom (OO W))) := by
  obtain ⟨O, _, _, _, _, _, ⟨𝒪⟩⟩ := inp.exists_th F W
  obtain ⟨l, rel, of⟩ := MainConjecturePropagation.pointData_spec 𝔣 h.isRep h.η_zero
  exact MainConjecturePropagation.simple 𝒪 h.f1 h.deep h.large h.isRep h.seed of h.char (fun j => (h.ind j).imp fun _ k => ⟨k.2.1, bot_le, k.1, k.2.2⟩) rel poor

open LocalAtP
variable {D : Setting p} {A : D.Cls} {X : Set (WildPrime D.K)} {𝔶 : Ideal (𝒰 (OO W) D.K n)} {𝔭 : Ideal (PlainUniversalRing (OO W) D Empty n)}

theorem exists_sheetIndicator₂ (y : IsBase A 𝔶) (b : ℕ) : ∀ᶠ S in high A, ∀ {R : Type} [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] [Algebra (OO W) R]
    (f : 𝒰 (OO W) D.K n →ₐ[OO W] R), Function.Surjective f → RingHom.ker f = (blk D b).locus 𝔶 S → ∃ (P : GPt D.K n R) (𝔰 : _), OnSheet S P 𝔰 ∧
      (pointData P).hom _ = f.comp (data _ D.K n) ∧ P.t = ((uS _ D.K n).map f).t ∧ P.x = ((uS _ D.K n).map f).x := by
  filter_upwards [SheetLoci.exists_on y b] with S h R _ _ _ _ f su ker
  obtain ⟨P, 𝔰, ⟨a, b, c, d, e, f, g⟩, r⟩ := h f su ker
  exact ⟨P, 𝔰, ⟨D.f1, a, b, c, d, e, f, g⟩, r⟩

theorem simple_sheet (inp : Inputs) (y : IsBase A 𝔶) (h : IsPBase 0 A 𝔭 X) (hX : DistinguishedWildPrimes D ⊆ X) (l : Lifts 𝔶 𝔭) (b : ℕ)
    (fin : ∃ f : Witt p →+* W, f.Finite := by exact ArtinAllFields.EF.MC.OverWitt.out) : ∀ᶠ S in high A,
    let J₁ := (parallelLocus 0 𝔭 (blk D b) S).comap ((uP (OO W) D Empty n).dat.hom (OO W))
    hecke ((blk D b).locus 𝔶 S) ∈ Set.Icc (hecke (Cond.locus {} 𝔶 S)) J₁ ∧
    ∀ (𝔣 : Frame W n S) 𝔫, ∀ J ∈ Set.Icc (hecke (Cond.locus {} 𝔶 S)) J₁, J.IsPrime → Simple 𝔣 𝔫 J := by
  have : OverWitt p W := ⟨fin⟩
  have at' : (blk D b).ideal (OO W) (uP _ D Empty n).toLoc ≤ 𝔭 :=
    (LocalAtP.Lo.le_core (fun _ _ _ e => hX (RankInduction₂.FlaggedLoci.blk_wt.1 e).1.1) nofun).trans h.level.choose_spec
  filter_upwards [SheetLoci.between inp.ord y, l.locus h y, (y.eventually_isUnobstructed.and h.isLocus).filter_mono (inf_le_left : high A ≤ _), ParallelLoci.poor_of_generization_parallel_locus y h hX l b] with S btw lift ⟨U, lo⟩ poor
  obtain ⟨𝔮, N, q⟩ := lift _ isPar_blk at'
  rw [← ParallelLoci.hecke_lifts q] at poor ⊢
  refine ⟨⟨Ideal.comap_mono (SheetLoci.sheet_le U b), Ideal.comap_mono N.ge⟩, fun 𝔣 𝔫 => btw 𝔣 𝔫 ?_ 𝔮 ((SheetLoci.sheet_le U b).trans N.ge) N.prime (fun m => ?_)
    fun J a b => poor J a b 𝔣 𝔫⟩
  · exact fun R _ _ _ _ _ _ P 𝔰 ⟨a, b, c, d, e, f, g⟩ => OnSheet.simple ⟨D.f1, a, b, c, d, e, f, g⟩ inp
  · have := SetLike.ext_iff.1 q (p : PlainUniversalRing (OO W) D Empty n)
    simp only [Ideal.mem_comap, map_natCast] at this
    exact (lo _ isPar_blk at').p_mem.1 (this.1 m)

end ArtinAllFields.EF.MC
