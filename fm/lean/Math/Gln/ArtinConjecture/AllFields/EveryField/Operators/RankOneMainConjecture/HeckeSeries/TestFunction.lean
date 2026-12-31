import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.UnitCube.Value
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Period.EulerProduct
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.IdelicWeights
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.TranslationTwist
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.TameWildComponents
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.HeckeSeriesUnfolding
open Filter ArtinAllFields.Cx ArtinAllFields.EF.Op.EulerCycleRatio ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant
open ArtinSoluble.L.Loc (Weight algHom)
variable {p k n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : ArtinSoluble.L.Base p} [B.Over F.G] {𝔨 : GlobalChoices₂ B} {𝔬 : FieldChoices 𝔨 𝔫} {S : F.Lev}
  {W : Type} [CommRing W] [ArtinSoluble.CA.IsCNL W] [Ints p W] {x : OneSidedWeightCharacter k 𝔨 S W} {ζ : ℂ_[p]} {χ : ArtinSoluble.L.Chars S.LevelClassGroup ℂ_[p]}

theorem pow_eq (h : x.IsAt n ζ χ) (g) : (χ g).1 ^ p ^ (2 * n) = Ints.e (x.ψ g).1 ^ p ^ (2 * n) := by
  rw [← S.toCl_out g, h.eq, mul_pow, AlgebraicCharacterPeriod.evZ_onePow_pow_eq_one _ h.root.1, one_mul]

theorem of_pow {L : Type} [Field L] (ι : ℂ →+* L) {y : L} (pos : 0 < n) (h : y ^ n ∈ ι.fieldRange) : y ∈ ι.fieldRange := by
  let _ := ι.toAlgebra
  obtain ⟨z, e⟩ := h
  exact minpoly.mem_range_of_degree_eq_one ℂ y (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible (.of_pow pos (e ▸ isIntegral_algebraMap (x := z)))))

theorem chr_alg (h : x.IsAt n ζ χ) (g) : (χ g).1 ∈ 𝔨.Q.ι.fieldRange := of_pow _ (NeZero.pos (p ^ (2 * n))) <| by
  obtain ⟨c, -, e⟩ := x.wt
  rw [pow_eq h, ← S.toCl_out g, e]
  exact 𝔨.Q.ι.fieldRange.pow_mem (𝔨.Q.ι.mem_fieldRange.2 ⟨𝔨.Q.j.symm (c (S.out g)), congrArg (algebraMap _ ℂ_[p]) (𝔨.Q.j.apply_symm_apply _)⟩) _

variable (md : Mod 𝔬.X S) (a : (Af 𝔫.fld)ˣ)
include md

theorem isModulus : letI := 𝔬.alg; 𝔬.𝔰.IsModulus (lv 𝔫 S) := letI := 𝔬.alg; ⟨(𝔫.isLev S 0).1, by rw [𝔬.j_eq]; exact 𝔬.wild_lt.trans_subset (𝔫.lev_mono _ md.le 0)⟩

theorem test_mem (h : x.IsAt n ζ χ) : letI := 𝔬.alg; test (fun g => (χ g).1) a ∈ alg 𝔬.𝔰 (lv 𝔫 S) .one fun σ => if ArtinSoluble.L.side σ.2 = 𝔨.s then k else 0 := by
  letI := 𝔬.alg
  have lev := KernelInterpolation.lev_of (isModulus md)
  have t := R1Cube.test_entry (R1Cube.test_shell lev.1 a)
  obtain ⟨c, hc, e⟩ := x.wt
  have near := eventually_eq_algebraicCharacter 𝔫 𝔬.𝔰 md.fixed 𝔬.π_eq le_rfl hc ((Ints.e (p := p)).toMonoidHom.comp ((Units.coeHom _).comp x.ψ)) e
  have := twist_mem (𝒱 := .one) (w := 0) 𝔬.𝔰 lev (Submodule.subset_span ⟨_, t, _, ⟨1, rfl⟩, rfl⟩) (χ := ((Units.coeHom _).comp χ.toMonoidHom).comp (rc 𝔫 S))
    ((near.and (rc_pow 𝔫 md.fixed (NeZero.ne (p ^ (2 * n))))).mono fun u k => Eq.trans (by
      obtain ⟨g, e⟩ := k.2
      rw [MonoidHom.comp_apply, e, MonoidHom.map_pow, MonoidHom.map_pow]; exact pow_eq h g) k.1) a⁻¹
  rw [add_zero] at this
  refine SetLike.mem_coe.1 (Set.mem_of_eq_of_mem (funext fun y => Eq.symm ?_) (SetLike.mem_coe.2 this))
  rw [Pi.mul_apply, Set.indicator_apply, mul_ite, mul_zero]
  refine if_ctx_congr .rfl (fun m => (congrArg _ (Finset.prod_eq_one fun v _ => ?_)).trans (mul_one _)) fun _ => rfl
  obtain ⟨g, e⟩ := (KernelInterpolation.isUnit_π 𝔬.𝔰 v).2 (t.3 m _ (lev.2 (KernelInterpolation.place_mem_wild₂ 𝔬.𝔰 v)))
  have one (A : Matrix _ _ ℂ_[p]) (a b) : Weight.one.ρ A a b = 1 := (map_one (ArtinSoluble.L.Loc.evalMat A) :)
  rw [← e, ArtinSoluble.L.Loc.LocalModelProperties.extendByZeroFromUnits_val]
  simp [mc, algHom, Weight.twist, Weight.tens, Weight.rep, one, show Weight.one.shift = 0 from rfl, Matrix.trace, show Fintype.card Weight.one.d = 1 from rfl]

theorem test_smul (f : S.LevelClassGroup → ℂ_[p]) {g : (𝔫.fld)ˣ} (m : g ∈ ArtinSoluble.C.Zeta.MixedLevelCochains.GlobalUnits 𝔫.fld) (y) : test f a ((princ g).1 • y) = test f a y := by
  have fin : (lv 𝔫 S).Finite := (𝔫.isLev S 0).1
  have u (v) : ArtinSoluble.Z.K.Ad.val v (princ g).1 = 1 := (v.valuedAdicCompletion_eq_valuation' g.1).trans (m v trivial)
  refine if_ctx_congr (forall_congr' fun v => by rw [Matrix.smul_apply, smul_eq_mul, map_mul, u, one_mul]) (fun i => congrArg f ?_) fun _ => rfl
  have := rc_princ 𝔫 (S := S) g
  rw [← part_mul_compl (lv 𝔫 S) (princ g), MonoidHom.map_mul, rc_unram 𝔫 md.fixed fun v _ => u v, mul_one] at this
  rw [cl_smul fin ((R1Cube.test_entry (R1Cube.test_shell fin a)).3 i), pow_one, MonoidHom.map_mul, map_inv, map_inv, this, inv_one, mul_one]

end ArtinAllFields.EF.MC.RankOneMainConjecture.HeckeSeriesUnfolding
