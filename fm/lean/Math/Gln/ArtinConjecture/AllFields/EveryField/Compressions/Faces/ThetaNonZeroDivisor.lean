import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.NonZeroDivisors.CharacterSums
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Product
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble.CA Gal RankInduction₂ Purity₃ Filter IsLocalRing
open Pat (OO)
open MC (𝔸 co)
open LocalAtP (meas)
variable {p : ℕ} [Fact p.Prime] {W B R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing B] [IsCNL B] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b m : ℕ} {S T T' : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}
variable [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱)

theorem exists_other (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) : ∀ᶠ S in high A, ∀ 𝔮 𝔯,
    RankInduction₂.Inner (Cond.locus {} 𝔶 S) 𝔮 𝔶 → 𝔮 ≤ 𝔯 → RankInduction₂.Nice (Cond.locus { zero := .univ } 𝔶 S) 𝔯 𝔶 → (p : 𝒰 (OO W) D.K n) ∉ 𝔯 →
    ∃ a, Other (S := S) 𝔷 (RankInduction₂.hecke (Cond.locus {} 𝔶 S)) (RankInduction₂.hecke 𝔮) a := by
  filter_upwards [ArcLemmas.MeasureNonZeroDivisors.ind_split 𝔷 y, ArcLemmas.MeasureNonZeroDivisors.high_ready 𝔱 y'] with S H r 𝔮 𝔯 inn le ni ch
  obtain ⟨a, one, th⟩ := ArcLemmas.MeasureNonZeroDivisors.exists_denom r inn
  refine ⟨a, one, th, fun κ T l N hN reg B _ _ _ g μ ν loc ker e => ArcLemmas.MeasureNonZeroDivisors.noDiv_at loc ker inn.char hN ?_ ν⟩
  have ok := ArcLemmas.MeasureNonZeroDivisors.admissible_of_isDeep (Purity₃.TowerConstituents.deep r) l
  have sp : ArcLemmas.MeasureNonZeroDivisors.Split S 𝔶 𝔯 := ⟨ni, ch⟩
  have := inn.prime
  obtain ⟨K, _, φ, inj⟩ : ∃ (K : Type) (_ : Field K) (φ : B →+* K), Function.Injective φ := ⟨FractionRing B, inferInstance, _, IsFractionRing.injective B _⟩
  rw [← RingHom.ker_comp_of_injective g inj] at ker
  have ne : φ (g (a 1)) ≠ 0 := fun z => one (ker.le z)
  exact (ArcLemmas.MeasureNonZeroDivisors.ind_congr inj ne fun _ _ _ => (mul_div_cancel₀ _ ne).symm).2 <|
    ((H κ T ok N hN reg 𝔯 sp).mono r (sp.nice r.unob ∅) (inn.ge.trans (Purity₃.TowerConstituents.ker_gen 𝔮).ge) ((Purity₃.TowerConstituents.ker_gen 𝔮).trans_le le)).hecke r inn.toNice ker.le fun U x k =>
      ⟨_, _, one, th _ ((ok U x k).letter n), (mul_div_cancel₀ _ ne).trans (congrArg φ (e (U, x, k)))⟩

end ArtinAllFields.EF.Rat.CompressionFaces
