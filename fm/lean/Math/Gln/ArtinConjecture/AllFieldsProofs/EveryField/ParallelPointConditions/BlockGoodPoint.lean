import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.LowerLevelCharts
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.BlockGoodPoint
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.RankInduction₂.Purity₃ ArtinAllFields.EF.RankInduction₂.Purity₃.TowerConstituents
open ArtinAllFields.Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [ArtinAllFields.EF.IsScal p W] [Algebra ℤ_[p] W] {D : ArtinAllFields.EF.Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 : Ideal (𝒰 (OO W) D.K n)} {𝔞 : LevelAlphabet 𝔱 S}

theorem eigenvalueRatio_block_locus (r : Ready 𝔱 A 𝔶 S) (line : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke ((blk D b).locus 𝔶 S))) {X a c}
    (m : X ∈ (𝔱.fr n S).polys (𝔞.set n)) (h : (𝔱.fr n S).ThU (Cond.locus {} 𝔶 S) X a c) :
    (𝔱.fr n S).ThU ((blk D b).locus 𝔶 S) X a c := fun a' c' h' => by
  have := TowerConstituents.noeth r
  have inn : Inner ((blk D b).locus 𝔶 S) ((blk D b).locus 𝔶 S) 𝔶 := PurityFamilies.inner_blk r.unob le_rfl
  have i : Inner (Cond.locus {} 𝔶 S) ((blk D b).locus 𝔶 S) 𝔶 := { inn with toNice := nice_sheet r inn.toNice }
  have ge := sheet_le r (at_blk r b)
  have Z : ∀ X ∈ 𝔞.set n, _ := Set.forall_mem_range.2 (𝔞.letter n)
  obtain ⟨a₁, c₁, ne, e⟩ := r.line.defAt (deep r) (nice r).prime (nice r).ge Z (i.smooth r.base r.level r.unob (r.unob.at_of_std std) rfl).1 m
  have k := thU (r.line.th_mono (deep r) (nice r).prime (nice r).ge Z line (Ideal.comap_mono ge) m e) _ _ h'
  refine ((r.unob.nice (at_blk r b)).prime.mem_or_mem (x := data _ _ n c₁) ?_).resolve_left fun z => ne z
  convert add_mem (Ideal.mul_mem_left _ (data _ _ n c') (ge (h _ _ e))) (Ideal.mul_mem_left _ c k) using 1; ring

theorem notBad_of_nice {𝔮 : Ideal (𝒰 (OO W) D.K n)} (r : Ready 𝔱 A 𝔶 S) (N : Nice ((blk D b).locus 𝔶 S) 𝔮 𝔶) (ch : (p : 𝒰 (OO W) D.K n) ∉ 𝔮)
    (line : (𝔱.fr n S).IsLine 𝔱.𝔫 (hecke ((blk D b).locus 𝔶 S))) (g : ¬ 𝔞.Bad 𝔶 b 𝔮) : 𝔱.NotBad n b S (𝔞.set n) 𝔶 𝔮 :=
  have ⟨X, m, ⟨a, ha, c, hc, h⟩, z⟩ := LevelAlphabet.misses r N ch g
  ⟨X, m, ⟨a, ha, c, hc, eigenvalueRatio_block_locus r line m h⟩, z⟩

end ThetaMeasures.BlockGoodPoint
