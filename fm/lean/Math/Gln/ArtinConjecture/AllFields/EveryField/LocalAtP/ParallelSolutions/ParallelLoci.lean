import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.GenericSummand
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {𝔭 𝔮 : Ideal (PlainUniversalRing O D J n)}
  {X : Set (WildPrime D.K)} {𝔠 : Cond D.K} {a b : ℕ}

theorem base_spec (v : WildPrime D.K) : up (base D v).1 ∧ carry D v ∈ D.F ∧ carry D v • (base D v).1.place = v.1.place ∧
    base D (base D v) = base D v ∧ (base D v ∈ DistinguishedWildPrimes D ↔ v ∈ DistinguishedWildPrimes D) :=
  ⟨Lo.up_base v, (Lo.carry_spec v).1, (Lo.carry_spec v).2, Lo.base_base v, Lo.base_mem_VV_iff v⟩
theorem isPar_blk : IsPar (blk D b) n := Lo.par_blk
theorem isPar_z (s : IsSeg D a n b) : IsPar (Bases.zCond D a n b) (n + n + 1) := Lo.par_z s.le

theorem IsPBase.smoothAt (o : d.Ok) (h : IsPBase d A 𝔭 X) : ∀ᶠ S in far A, SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.F) (plainSolutionIdeal O d D.F S) 𝔭 := Lo.far_smooth o h

theorem IsPar.smooth (h : IsPar 𝔠 n) {𝔮 : Ideal (PlainLocalUniversalRing O D Empty n)} (q : 𝔮.IsPrime) (l : conditionLocalIdeal₂ O n 𝔠 ≤ 𝔮) (av : (uQ O D Empty n).Avoids O 1 𝔮) :
    SmoothAt (Algebra.ofId O _) (𝔠.coef O) (conditionLocalIdeal₂ O n 𝔠) 𝔮 := Lo.smooth h q l av

theorem IsPBase.isLocus {𝔶 : Ideal (PlainUniversalRing O D Empty n)} (h : IsPBase 0 A 𝔶 X) :
    ∀ᶠ S in far A, ∀ 𝔠, IsPar 𝔠 n → 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔶 → IsLocus 𝔶 𝔠 S (parallelLocus 0 𝔶 𝔠 S) := (Lo.eventually_far_un h).mono fun _ U _ => U.isLocus

variable (B : Bases O A) (s : IsSeg D a n b)
include s
theorem Bases.P_le_Z : ∀ᶠ S in far A, B.P a _ b S ⊔ B.P a _ (n + 1 + b) S ≤ B.Z a n b S := (Lo.eventually_far_un (B.isBase a (n + n + 1))).mono fun _ U =>
  sup_le (U.mono (Lo.par_z s.le) (Lo.z_core.trans U.core) Lo.par_blk (le_of_eq_of_le (by rw [zero_add]) (Lo.blk_le_z s.le (.inl rfl))))
    (U.mono (Lo.par_z s.le) (Lo.z_core.trans U.core) Lo.par_blk (Lo.blk_le_z s.le (.inr rfl)))
theorem Bases.sub_Z : ∀ᶠ S in far A, (B.Z a n b S).comap (((uP O D Empty _).sub 0 n).hom O) = B.P a n b S := by
  have h := B.isBase a (n + n + 1)
  have k := B.akin a (n + n + 1) 0 n (by omega)
  rw [← Lo.sb] at k ⊢
  filter_upwards [Lo.sub_z h s.le, Lo.locus_akin (Lo.base_sub (by omega) h) (B.isBase a n) k] with S e e'
  exact e.trans (e' _ Lo.par_blk Lo.blk_core)

end ArtinAllFields.EF.LocalAtP
