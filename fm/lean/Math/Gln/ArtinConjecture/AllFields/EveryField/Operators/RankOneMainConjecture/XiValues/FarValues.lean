import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.XiValues.ExplicitLocalUnit
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.XiValues.FieldExtension
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev frob)
open ArtinSoluble.L (Chars)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af wild)
open ArtinAllFields.EF.Op.EulerCycleRatio (boundaryValueAtZeta evZ)
open ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant (rc lv)
variable {p k : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} [B.Over F.G] {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {S : F.Lev}
  (V : ∀ v, L.Vec.Vectors (𝔬.M v) .one)

variable (W : Type) [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [Ints p W] [Fits p W]

variable {𝔬 V} in
theorem RankOneXiValues.xiLoc_eq {O : Type} [CommRing O] [IsCNL O] [PComplete p O] [Ints p O] {t} {l : ∀ v, ExplicitLocalUnit.Loc t O (V v)} (hl : ExplicitLocalUnit.IsLoc l) (h : Small S (1 : MatRep F.G Unit O)) (X : F.Lev) :
    ∃ b : (𝔸 O X.H)ˣ, ∀ T, Small T (1 : MatRep F.G Unit O) → ExplicitLocalUnit.xiLoc l T = glob X T b.1 * Xi B t Ints.unr (1 : MatRep F.G Unit O) T := by
  obtain ⟨b, u, e⟩ := hl.good.xi_eq h X
  have un (v) : IsUnit ((l v).b t) := by
    obtain ⟨e, u, h⟩ := (l v).pair.unit
    exact (Bool.forall_bool (p := fun s => IsUnit ((l v).b s))).2 (IsUnit.mul_iff.1 (h ▸ u.map (algebraMap _ ((l v).E.𝔸 (C.Rec.CompletedUnramifiedIntegers p v.K))))).symm t
  have un := IsUnit.prod_univ_iff.2 fun v => (un v).ringInverse.map (l v).a
  unfold ExplicitLocalUnit.xiLoc ExplicitLocalUnit.xi₁
  generalize ∏ v, (l v).a (Ring.inverse ((l v).b t)) = β at un
  refine ⟨((un.map (Det.pu (𝕆 O) ((wildLev F).mapH X le_rfl))).mul u).unit, fun T h => ?_⟩
  have eq : glob X T (Det.pu (𝕆 O) ((wildLev F).mapH X le_rfl) β) = glob (wildLev F) T β := (Iwasawa.push_push ..).trans <| congrArg (Iwasawa.push _ · β) <|
    ContinuousMonoidHom.ext fun a => congrArg T.art (Fld.Lev.levelNormHom_levelNormHom _ _ _ le_rfl le_rfl (fun _ m => Gal.wildLev_le X m.1) a)
  rw [e T h, IsUnit.unit_spec, RingHom.map_mul, eq, mul_assoc]

theorem exists_xi : ∃ (A : Ext p W) (b : (𝔸 A.O 𝔬.X.H)ˣ), ∀ S, Mod 𝔬.X S → ∀ k, ∃ (𝒞 : L.Fam.Coef p) (c : (Iwasawa 𝒞.WW S.LevelClassGroup)ˣ) (u : (𝕀 A.O S.LevelClassGroup)ˣ),
    ∀ x : OneSidedWeightCharacter k 𝔨 S A.O, x.Has (x.ev (inc _ _ u.1 * glob _ S b.1 * measureRingMap A.i (Xi B 𝔨.s Ints.unr (1 : MatRep F.G Unit W) S))) fun n χ y => scal 𝔬 V n χ ≠ 0 ∧
      ∀ l, IsPartialLValueAtZero B χ l → algebraMap _ (Ultra ℂ_[p]) (gam k 𝔬 * l) = 𝒞.isPoint_ultralimitRing.evHom χ c.1 * algebraMap _ _ (scal 𝔬 V n χ * y) := by
  obtain ⟨A, j, hj⟩ := RankOneXiValues.exists_ext W fun v : B.PrimesAboveP F.K => v.K
  obtain ⟨l, hl, H⟩ := exists_xiLoc 𝔬 V j hj
  obtain ⟨_, ⟨b₁, rfl⟩, e₁⟩ := Xi_map B 𝔨.s Ints.unr (RankOneXiValues.small 𝔬 W le_rfl) le_rfl A.i
  rw [Ints.comp_unr (RingHom.ext A.e_i), show (1 : MatRep F.G Unit W).map A.i = 1 from MonoidHom.ext fun _ => A.i.mapMatrix.map_one] at e₁
  obtain ⟨b₂, e₂⟩ := RankOneXiValues.xiLoc_eq hl (RankOneXiValues.small 𝔬 A.O le_rfl) 𝔬.X
  refine ⟨A, b₂ * b₁⁻¹, fun S md k => ?_⟩
  obtain ⟨𝒞, c, u, H⟩ := H S md k
  obtain ⟨_, ⟨u₁, rfl⟩, e₁⟩ := e₁ S md.le
  have key {R R' C : Type} [CommRing R] [CommRing R'] [CommRing C] (f : R →+* C) (g : R' →+* C) (u v : Rˣ) (a b : R'ˣ) (x) :
      f (u * v⁻¹).1 * g (a * b⁻¹).1 * (f v * g b * x) = f u * (g a * x) := by
    rw [← mul_assoc, mul_mul_mul_comm, ← f.map_mul, ← g.map_mul]; simp [mul_assoc]
  exact ⟨𝒞, c, u * u₁⁻¹, by rw [e₁, key, ← e₂ S (RankOneXiValues.small 𝔬 A.O md.le)]; exact H⟩

end ArtinAllFields.EF.MC.RankOneMainConjecture
