import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Period.EulerProduct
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

variable (W : Type) [CommRing W] [IsCNL W] [Ints p W]

open ArtinSoluble.C ArtinSoluble.C.Mix ArtinSoluble.L in
theorem exists_typ_val_eq_gam_mul (md : Mod 𝔬.X S) : ∀ (x : OneSidedWeightCharacter k 𝔨 S W) n ζ χ, x.IsAt n ζ χ → ∃ (ψ : Z.Twist F.K) (S' ψ' : _),
    (∀ g, (χ (S.toCl g)).1 = ((ψ g).1 : ℂ_[p])) ∧ C.Mix.IsPt S.set ψ ∧ (L.CharacterCase.halfSystemType B 𝔨.s).Crit (k • (L.CharacterCase.half B 𝔨.s).indicator 1) ∧
    C.Mix.IsAlgSeq B.toZ S.set ψ (k • (L.CharacterCase.half B 𝔨.s).indicator 1) S' ψ' ∧
    (∀ (v : B.PrimesAboveP F.K) σ, L.wt (B.comp v.emb (χ.comp S.toCl)) σ = if L.side σ = 𝔨.s then (k : ℂ_[p]) else 0) ∧
    ∀ y, IsPartialLValueAtZero B χ y → ∀ᶠ m in NatHyperfilter, (L.CharacterCase.halfSystemType B 𝔨.s).val (fixedGrp F.K) (S' m) ∅ (ψ' m) = gam k 𝔬 * y := by
  intro x n ζ χ h
  have big := x.big
  have fixed := AlgebraicCharacterPeriod.fixed 𝔫
  obtain ⟨int, w⟩ := AlgebraicCharacterPeriod.of_isAt h
  have a := AlgebraicCharacterPeriod.isAlg χ fixed md.fixed int (w := fun t => if t = 𝔨.s then k else 0) (κ := k • (L.CharacterCase.half B 𝔨.s).indicator 1)
    (fun g => by by_cases m : B.side g = 𝔨.s <;> simp [L.CharacterCase.mem_half, m]) w
  obtain ⟨ψ, e, s⟩ := AlgebraicSequences₂.of_fixed (L := F.K) fixed a (AlgebraicCharacterPeriod.setSeq fixed md.fixed) (.of_forall fun _ => AlgebraicCharacterPeriod.isChar χ fixed md.fixed)
  replace e (g : F.G) : (χ (S.toCl g)).1 = ArtinSoluble.P.toPadicComplex₂ (ψ g).1 := by rw [e, AlgebraicCharacterPeriod.av_toGQ_eq_apply_cl χ fixed md.fixed, cl_coe]
  refine ⟨ψ, _, _, e, ⟨fun u o g m => Units.ext (ArtinSoluble.P.toPadicComplex₂.injective ?_), fun g => ?_⟩, AlgebraicCharacterPeriod.crit _ (by omega), s, fun v σ => (w v σ).trans (by simp),
    fun y l => .of_forall fun _ => AlgebraicCharacterPeriod.val_eq 𝔬 md.fixed (by omega) x.even a l⟩
  · rw [← e, show S.toCl g = 1 from toCl_inertia o m]; simp
  · rw [← ArtinSoluble.P.norm_toCp_eq, map_sub, map_one, ← e]; exact Chars.norm_sub_one_lt χ _

end ArtinAllFields.EF.MC.RankOneMainConjecture
