import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.NonZeroDivisors.CharacterSums
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Product
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Gal Filter Function
open Pat (OO ultraLimitHom StageIndex₂)
open Ex (OrdinaryComplexParts Unital emap)
open ArtinSoluble.CA (IsCNL)
variable {p : ℕ} [Fact p.Prime] {W R B : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] [CommRing B] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)}

open MC in
theorem reg_sheet [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱) (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) {c k} (le : c + k ≤ n) :
    ∀ᶠ S in high A, ∀ κ (T : D.K.Lev), 𝔷.X κ ⊔ S ≤ T → ∀ N ∈ [⊥, CommGroup.torsion T.LevelClassGroup], 𝔷.Reg S κ T N →
    ∀ (B K : Type) [CommRing B] [IsCNL B] [Field K] (g : 𝕋 (OO W) D.K k →+* B) (φ : B →+* K) val (x : K) (μ ν : 𝔸 B T.LevelClassGroup), IsLocalHom g → Injective φ →
    RingHom.ker g = hecke (Cond.locus {} (summand 𝔶 c k) S) → (𝔱.fr k S).Has ((𝔱.fr k S).ord 𝔱.𝔫) (φ.comp g) val → x ≠ 0 →
    (∀ U a j, φ (co μ U a j) = x * val (𝔷.op k S (κ, ⟨T, U, a, j⟩))) →
    (∀ (U : OpenSubgroup T.LevelClassGroup) a j, N ≤ U.toSubgroup → co (μ * ν) U a j = 0) → ∀ (U : OpenSubgroup T.LevelClassGroup) a j, N ≤ U.toSubgroup → co ν U a j = 0 := by
  filter_upwards [MeasureNonZeroDivisors.ind_split 𝔷 ((MeasureNonZeroDivisors.bases y).2 le), MeasureNonZeroDivisors.high_ready 𝔱 (y c k le)] with S H r κ T l N hN reg B K _ _ _ g φ val x μ ν loc inj ker has ne e
  have := inj.isDomain φ
  obtain ⟨𝔯, sp, -⟩ := MeasureNonZeroDivisors.exists_split r.unob 0
  exact MeasureNonZeroDivisors.noDiv_at loc ker (r.unob.p_mem (MeasureNonZeroDivisors.at_zero r.unob ∅)).1 hN ((MeasureNonZeroDivisors.ind_congr inj ne e).2
    ((H κ T (MeasureNonZeroDivisors.admissible_of_isDeep (TowerConstituents.deep r) l) N hN reg 𝔯 sp).sheet r sp ((RingHom.ker_comp_of_injective g inj).trans ker) has)) ν

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
