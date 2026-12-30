import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.HeckeSeries.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.HeckeSeries.TestFunction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.HeckeSeriesTerm
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.FourierTransform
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

theorem HeckeSeriesUnfolding.heckeTerm_eq (h l) : letI := 𝔬.alg; term 𝔬 h l = EF.Op.EulerCycleRatio.GaussianSeries₂.RankOneHeckeSeries.tm 𝔬.𝔰 h l := rfl

theorem HeckeSeriesUnfolding.term_alg (md : Mod 𝔬.X S) (χ : S.LevelClassGroup →* ℂ_[p]) (alg : ∀ g, χ g ∈ 𝔨.Q.ι.fieldRange) (a) (l : (𝔫.fld)ˣ) : term 𝔬 (test χ a) l ∈ 𝔨.Q.ι.fieldRange := by
  letI := 𝔬.alg
  have := Fact.mk 𝔬.𝔰.prime
  obtain ⟨D⟩ := RankOneTateIntegral.nonempty_dat (K := 𝔫.fld) 𝔬.𝔰.ker_e
  have pt := RankOneTateIntegral.fn_pt D 𝔬.𝔰.coprime (S := lv 𝔫 S) (fun _ m => (isModulus md).2.1 (EF.Op.MayerVietoris₅.wild_mul.ge (.inr m))) (χ := χ.comp (rc 𝔫 S))
    (fun u => by rw [χ.comp_apply, EF.Op.EulerCycleRatio.RatioDeterminant.rc_princ, χ.map_one]) (fun a h => by rw [χ.comp_apply, EF.Op.EulerCycleRatio.RatioDeterminant.rc_unram 𝔫 md.fixed h, χ.map_one]) (a := a) (l := l) rfl
  have e := RankOneTateIntegral.integ_fourier 𝔬.𝔰 (χ := fun z => χ.comp (rc 𝔫 S) (RankOneTateIntegral.atJ 𝔬.𝔰.j z)) l.ne_zero (D.uniformizerPow_ne_zero₃ _) (fun u n z d => congrArg χ (RankOneTateIntegral.map_wildIdele_mul_of_isWildMultiple 𝔬.𝔰.coprime (rc 𝔫 S) n d)) pt
  rw [← eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (NeZero.ne _))] at e
  rw [show term 𝔬 (test χ a) l = _ from e, RankOneTateIntegral.gs]
  have root (x) : (𝔬.𝔰.e x).1 ∈ 𝔨.Q.ι.fieldRange := of_pow _ x.den_pos <| by
    rw [← Subring.coe_pow, ← AddChar.map_nsmul_eq_pow, (𝔬.𝔰.ker_e _).2 (by simp [𝔬.𝔰.prime.ne_one])]; exact one_mem _
  refine mul_mem (inv_mem (pow_mem (natCast_mem ..) _)) (mul_mem ?_ ?_) <;> split_ifs
  exacts [alg _, zero_mem _, sum_mem fun _ _ => mul_mem (alg _) (root _), zero_mem _]

theorem exists_unfold (md : Mod 𝔬.X S) (big : 20 ≤ k) : ∃ (T : _) (c : Wˣ), IsCocycleOnClassicalVectors k 𝔬 S T ∧ ∀ (x : OneSidedWeightCharacter k 𝔨 S W) n ζ χ, x.IsAt n ζ χ → ∀ a : (Af 𝔫.fld)ˣ,
    ∃ s, IsSer 𝔬 (test (fun g => (χ g).1) a) s ∧
      Ints.e (p := p) c.1 * (cube 𝔬 fun r => T r (test (fun g => (χ g).1) a)) = (NumberField.Units.torsionOrder 𝔫.fld : ℂ_[p]) * gam k 𝔬 * s := by
  letI := 𝔬.alg
  obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have H := EF.Op.EulerCycleRatio.GaussianSeries₂.RankOneHeckeSeries.main (HeckeSeriesUnfolding.isModulus md) big (ArtinAllFields.Zeta.ZetaKatzMeasure.isFund (K := 𝔫.fld))
  rw [show EF.Op.EulerCycleRatio.GaussianSeries₂.RankOneHeckeSeries.wt 𝔬.𝔰 (k + 1) = fun σ => if L.side σ.2 = 𝔬.𝔰.s then ((k + 1 : ℕ) : ℤ) else 0 from rfl, 𝔬.s_eq] at H
  obtain ⟨T, s, J, H⟩ := H
  obtain ⟨c, e⟩ := s.isUnit.map (Int.castRingHom W)
  refine ⟨T, c, J, fun x n ζ χ h a => ?_⟩
  have m := HeckeSeriesUnfolding.test_mem md a h
  have alg (l : (𝔫.fld)ˣ) : ∃ z, 𝔨.Q.ι z = term 𝔬 (test (fun g => (χ g).1) a) l := HeckeSeriesUnfolding.term_alg 𝔬 md ((Units.coeHom _).comp χ.toMonoidHom) (HeckeSeriesUnfolding.chr_alg h) a l
  have inv (g u) := EF.Op.EulerCycleRatio.GaussianSeries₂.RankOneHeckeSeries.heckeTerm_mul_of_invariant (g := g) (HeckeSeriesUnfolding.isModulus md) m (HeckeSeriesUnfolding.test_smul md a _ (g := g) u)
  generalize test (fun g => (χ g).1) a = f at m alg inv
  simp only [← HeckeSeriesUnfolding.heckeTerm_eq] at H inv
  obtain ⟨z, sum, eq⟩ := H f m (fun l => Function.invFun 𝔨.Q.ι (term 𝔬 f l)) (fun l => Function.invFun_eq (alg l)) fun g u l => by rw [inv g u]
  refine ⟨𝔨.Q.ι z, ?_, by rw [e, eq_intCast, map_intCast]; exact eq⟩
  rw [IsSer, ← show ArtinSoluble.C.Zeta.MixedLevelCochains.GlobalUnits 𝔫.fld = (Units.map (algebraMap (NumberField.RingOfIntegers 𝔫.fld) 𝔫.fld).toMonoidHom).range from Subgroup.ext fun _ => ArtinSoluble.C.Zeta.MixedLevelCochains.mem_units_iff_exists]
  refine ⟨_, z, sum, 𝔨.j_eq z, fun l => (𝔨.j_eq _).symm.trans ((Function.invFun_eq (alg _)).trans ?_)⟩
  obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul (ArtinSoluble.C.Zeta.MixedLevelCochains.GlobalUnits 𝔫.fld) l
  rw [e, Units.val_mul, mul_comm, inv _ g.2]

end ArtinAllFields.EF.MC.RankOneMainConjecture
