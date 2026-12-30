import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SymbolVanishingDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.IwasawaProductPrimes.FiniteProduct
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.IwasawaProduct.Basic
noncomputable section
namespace ArtinAllFields.EisensteinLadder.LinkLocus
open ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {S T U : F.Lev}
variable {𝔭 : Ideal (Iwasawa O S.LevelClassGroup)}

theorem isPrime_product {Γ ι : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [Fintype ι] [DecidableEq ι]
    (𝔭 : ι → Ideal (Iwasawa O Γ)) [∀ i, (𝔭 i).IsPrime] (hp : ∀ i, (p : Iwasawa O Γ) ∈ 𝔭 i) :
    (Ideal.span {(p : Iwasawa O (ι → Γ))} ⊔ ⨆ i, (𝔭 i).map
      (push O ⟨MonoidHom.mulSingle (fun _ : ι => Γ) i, continuous_mulSingle (A := fun _ : ι => Γ) i⟩)).IsPrime :=
  ArtinAllFieldsProofs.CompleteLocalDomainArc.isPrime_pi (Fintype.card ι) ι rfl 𝔭 inferInstance hp

theorem raise_raise (h : S ≤ T) (h' : T ≤ U) : raise (raise 𝔭 h) h' = raise 𝔭 (h.trans h') := ArtinAllFieldsProofs.IwasawaProductBasic.raise_raise' h h'
theorem zp_raise_eq_comap (h : S ≤ T) : zp (raise 𝔭 h) = (zp 𝔭).comap (down h) := ArtinAllFieldsProofs.IwasawaProductBasic.zp_raise_eq_comap_down h
theorem IsLinkLocusPrime.raise (h𝔭 : IsLinkLocusPrime 𝔭) (h : S ≤ T) : IsLinkLocusPrime (raise 𝔭 h) := ArtinAllFieldsProofs.IwasawaProductBasic.on_raise h𝔭 h
theorem IsLinkLocusPrime.of_raise [𝔭.IsPrime] {h : S ≤ T} (h𝔭 : IsLinkLocusPrime (LinkLocus.raise 𝔭 h)) (s : Spares S T (zp 𝔭)) : IsLinkLocusPrime 𝔭 := ArtinAllFieldsProofs.IwasawaProductBasic.on_of_raise h𝔭 s

variable (S) in
def link (z : Sd F O n) (j : Fin n) : Pt O S.LevelClassGroup z.B := .ofChr z.ι (S.desc (z.χ j.castSucc / z.χ j.succ))

variable {z z' : Sd F O n}
theorem link_spec (h : z.IsAt S) (j) : IsLocalHom (link S z j) ∧ S.IsLink (zp (RingHom.ker (link S z j))) ∧
    ∀ g, (link S z j).chr (S.toCl g) = (z.χ j.castSucc / z.χ j.succ) g := ArtinAllFieldsProofs.IwasawaProductBasic.link_facts h j
theorem raise_link (h : z.IsAt S) (l : S ≤ T) (j) : raise (RingHom.ker (link S z j)) l = RingHom.ker (link T z j) := ArtinAllFieldsProofs.IwasawaProductBasic.raise_ker h.has l j.castSucc j.succ

theorem exists_common (h : z.IsAt S) (h' : z'.IsAt S) (H : ∀ j, Joined (RingHom.ker (link S z j)) (RingHom.ker (link S z' j))) :
    ∃ 𝔤, S.IsSeedPt 𝔤 ∧ 𝔤 ≤ z.pt S ∧ 𝔤 ≤ z'.pt S :=
  ArtinAllFieldsProofs.IwasawaProductBasic.exists_seed (fun P hP hp => @isPrime_product p _ O _ _ S.LevelClassGroup (Fin (n + 1)) _ _ _ _ _ P hP hp) h h' H

end ArtinAllFields.EisensteinLadder.LinkLocus
