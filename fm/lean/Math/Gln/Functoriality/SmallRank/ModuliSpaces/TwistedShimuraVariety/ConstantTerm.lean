import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.ActionOnTriples
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.HeckeFunctionLevel
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.ParabolicSubgroup
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.FinitelyManyEigenlines
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.SimilitudeConjugacy
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.TowerCohomology
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Semisimplification
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.GoodPlaces
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Valuations
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.MassTransportAdjoint
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.SummandTraceIdentity
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.ConstantTermOfSlice
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (GLw HFn Inf KOs VanishesOnLatticeClassesMod Over conv hk lat qw)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (fr_inj fs_fibre hr kl_conv lat_key not_opp_self)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {I : Inf k B N} {T : Tower C I} {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)}


theorem localMatrix_eq_one_of_oppositeCentral {a : ℚ} {c : TwistedUnitarySimilitudeGroup B C} (h : IsTwistedOppositeCentral E₀ w a c) : cw ψ c = 1 := by
  obtain ⟨z, e, hz⟩ := h
  have hn : ¬ Opp E₀ w w := not_opp_self
  rw [cw, e, localComponent_tmul, hz, if_neg hn, ← Algebra.TensorProduct.one_def, map_one]


theorem finrank_act (M : Model T E₀ K ψ) (v : Over k w) (p : T.Pt) (δ : TwistedUnitarySimilitudeGroup B C) :
    Module.finrank (Ew k w) (M.W v (T.act p δ)) = Module.finrank (Ew k w) (M.W v p) := by
  rw [M.W_act]
  let e : (Fin N → Ew k w) ≃ₗ[Ew k w] (Fin N → Ew k w) :=
    LinearEquiv.ofLinear (cw ψ δ⁻¹).mulVecLin (cw ψ δ).mulVecLin
      (LinearMap.ext fun x => by simp [Matrix.mulVec_mulVec, localComponent_inv_mul₂])
      (LinearMap.ext fun x => by simp [Matrix.mulVec_mulVec, localComponent_mul_inv₂])
  have h : (M.W v p).comap (cw ψ δ).mulVecLin = (M.W v p).map e.toLinearMap := by
    ext x
    simp only [Submodule.mem_comap, Submodule.mem_map, Matrix.mulVecLin_apply]
    constructor
    · intro hx; exact ⟨_, hx, by simp [e, Matrix.mulVec_mulVec, localComponent_inv_mul₂]⟩
    · rintro ⟨y, hy, rfl⟩; simpa [e, Matrix.mulVec_mulVec, localComponent_mul_inv₂] using hy
  rw [h, LinearEquiv.finrank_map_eq]

theorem kills_conv (M : Model T E₀ K ψ) (v : Over k w) (hsm : T.sm K) {φ φ' : TwistedUnitarySimilitudeGroup B C → ℤ}
    (h : HFn K φ) (h' : HFn K φ') (hk : M.Kills v φ') : M.Kills v (conv K φ φ') :=
  kl_conv K T.act (M.red v) {p | 2 ≤ Module.finrank (Ew k w) (M.W v p)} T.act_mul
    (fun p hp g => by simp only [Set.mem_ofPred_eq] at hp ⊢; rwa [finrank_act M v]) (fun p a ha => red_K M v hsm p ha)
    h h' hk

variable (J : Inc (C := C) ψ) (hK : GoodAt E₀ K ψ)
include J hK

theorem kills_heckeLift (M : Model T E₀ K ψ) (v : Over k w) (hsm : T.sm K) (c : ℕ → TwistedUnitarySimilitudeGroup B C)
    (hc : ∀ a : ℕ, IsTwistedOppositeCentral E₀ w (((qw w : ℚ) ^ a)⁻¹) (c a)) {D : GLw w N → ℤ} (hD : HFn (KOs w N) D)
    (hk : VanishesOnLatticeClassesMod w N D) : M.Kills v (upW K ψ D) := by
  intro p hp z
  have hU := J.heckeFunction_localExtension hK hD
  rw [J.transfer hK (fun δ => if M.red v (T.act p δ) = z then upW K ψ D δ else 0)
    (fun g a ha => by dsimp only; rw [T.act_mul, red_K M v hsm _ ha, hr K hU g a ha])
    (fun δ hδ => by simp only [J.localExtension_eq_ite hK, if_neg hδ, ite_self])
    (hU.2.subset fun x hx => by
      simp only [Set.mem_ofPred_eq] at hx ⊢; intro h0; exact hx (by simp [h0]))]
  simp only [J.localExtension_inclusion hK]
  set W := M.W v p
  have key : ∀ g₁ g₂ : GLw w N, W.mkQ '' lat w N g₁ = W.mkQ '' lat w N g₂ →
      Valued.v g₁.val.det = Valued.v g₂.val.det →
      M.red v (T.act p (J.ι g₁)) = M.red v (T.act p (J.ι g₂)) := by
    refine lat_key W (fun g => M.red v (T.act p (J.ι g)))
      (fun a g => M.red v (T.act p (J.ι g * c a))) (fun a y z => v.Fr a y z) ?_
      (fun a y₁ y₂ z h₁ h₂ => fr_inj v h₁ h₂)
    intro g δ a hI hdet hlat
    have := M.frob v (T.act p (J.ι g)) (J.ι δ) (c a) a (J.atW δ) (by rw [← map_inv, J.localComponent_inclusion]; exact hI)
      (fun y hy => by
        obtain ⟨y', hy', hm⟩ := hlat y hy
        refine ⟨y', hy', ?_⟩
        rw [M.W_act, Submodule.mem_comap, Matrix.mulVecLin_apply, J.localComponent_inclusion, J.localComponent_inclusion]; exact hm)
      (by rw [J.localComponent_inclusion]; exact hdet) (hc a)
    rwa [← T.act_mul, ← mul_assoc, ← map_mul] at this
  let ρ : GLw w N → Set ((Fin N → Ew k w) ⧸ W) × WithZero (Multiplicative ℤ) :=
    fun g => (W.mkQ '' lat w N g, Valued.v g.val.det)
  let P : Set ((Fin N → Ew k w) ⧸ W) × WithZero (Multiplicative ℤ) → Prop :=
    fun b => ∃ g₀, ρ g₀ = b ∧ M.red v (T.act p (J.ι g₀)) = z
  have exists_place_above₆ : ∀ b, ∑ᶠ y : GLw w N ⧸ KOs w N, (if ρ y.out = b then D y.out else 0) = 0 := by
    intro b
    by_cases hb : ∃ g₀, ρ g₀ = b
    · obtain ⟨g₀, rfl⟩ := hb
      refine Eq.trans ?_ (hk W hp g₀)
      exact finsum_congr fun y => by simp only [ρ, Prod.mk.injEq]
    · exact finsum_eq_zero_of_forall_eq_zero fun y => if_neg fun h => hb ⟨_, h⟩
  refine Eq.trans ?_ (fs_fibre (fun y : GLw w N ⧸ KOs w N => D y.out) hD.2 (fun y => ρ y.out) P (fun b => by convert exists_place_above₆ b))
  refine finsum_congr fun y => ?_
  have hiff : M.red v (T.act p (J.ι y.out)) = z ↔ P (ρ y.out) :=
    ⟨fun h => ⟨y.out, rfl, h⟩, fun ⟨g₀, e, h⟩ => (key _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)).symm.trans h⟩
  by_cases h1 : M.red v (T.act p (J.ι y.out)) = z
  · rw [if_pos h1, if_pos (hiff.1 h1)]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h))]
end PointReduction₂
end TwistedShimuraCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (GLw RationalFiniteAdeles SplitE hk)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (Uni inv_mul_mem_integralGLSet_of_isBlockDiagonal bd_inv' iwasawa_exists_levi_unipotent_integral_decomposition opp_c uni_conj uni_inv uni_mul)


variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld}


variable (J : Inc (C := C) ψ)
include J

theorem Inc.isUni_ι {g : GLw w N} : IsUni ψ (J.ι g) ↔ Uni g.val := by
  unfold IsUni; rw [J.localComponent_inclusion]; exact ⟨fun h => h.2, fun h => ⟨J.atW g, h⟩⟩

theorem Inc.isUni_eq {n : TwistedUnitarySimilitudeGroup B C} (h : IsUni ψ n) : n = J.ι (cwG ψ n) := J.isTwistedLocalAtPlace_iff.1 h.1

theorem Inc.uni_w {n : TwistedUnitarySimilitudeGroup B C} (h : IsUni ψ n) : Uni (cwG ψ n).val := by
  rw [localComponentGL_val]; exact h.2


theorem Inc.actsTriviallyOnIgusa_of_unipotent (hs : SplitE E₀ w) {n : TwistedUnitarySimilitudeGroup B C} (h : IsUni ψ n) : TwistedActsTriviallyOnIgusa ψ E₀ n := by
  have hu := h.2
  obtain ⟨h1, h2⟩ := HilbertGaloisRepresentation.TwistedShimuraCohomology.isTwistedLocalAtPlace_iff₂.1 h.1
  refine ⟨fun i hi => by rw [hu i 0 (Or.inr rfl), if_neg hi], by rw [hu 0 0 (Or.inr rfl), if_pos rfl, map_one],
    fun i j hi _ => hu i j (Or.inl hi), fun u hu1 hu2 => ?_, ⟨1, h1, ?_⟩⟩
  · exact h2 u hu1 fun e' => hu2 (e' ▸ (opp_c hs : Opp E₀ w (conjPlace k w)))
  · rw [show ((((1 : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k) : Ad k)) w = 1 from rfl, map_one]

theorem Inc.iwasawa_unitarySimilitude {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hK : GoodAt E₀ K ψ) (δ : TwistedUnitarySimilitudeGroup B C) :
    ∃ n m κ : TwistedUnitarySimilitudeGroup B C, IsUni ψ n ∧ m ∈ MM (C := C) ψ ∧ κ ∈ K ∧ δ = n * m * κ := by
  obtain ⟨m₀, n₀, k₀, hm, hn, hk, e⟩ := iwasawa_exists_levi_unipotent_integral_decomposition (cwG ψ δ)
  refine ⟨J.ι (m₀ * n₀ * m₀⁻¹), J.ι m₀ * J.rest δ, J.ι k₀, ?_, ?_, J.ι_K hK hk, ?_⟩
  · rw [J.isUni_ι]; exact uni_conj m₀ n₀ hm.1 (bd_inv' hm).1 hn
  · exact mul_mem (J.inclusion_mem_levi_iff.2 hm) (J.rest_mem_levi δ)
  · conv_lhs => rw [J.dec δ, e]
    rw [mul_assoc _ (J.ι m₀ * J.rest δ), mul_assoc (J.ι m₀), ← J.comm' k₀ δ, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul]
    congr 2; group

theorem Inc.levi_uniq {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hK : GoodAt E₀ K ψ) {X X' n n' : TwistedUnitarySimilitudeGroup B C}
    (hX : X ∈ MM (C := C) ψ) (hX' : X' ∈ MM (C := C) ψ) (hn : IsUni ψ n) (hn' : IsUni ψ n')
    (e : ((n * X : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = ((n' * X' : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K)) : X⁻¹ * X' ∈ K := by
  rw [QuotientGroup.eq] at e
  have eκ : (n * X)⁻¹ * (n' * X') = X⁻¹ * (n⁻¹ * n') * X' := by group
  rw [eκ] at e
  have hν : IsUni ψ (n⁻¹ * n') := by
    rw [J.isUni_eq hn, J.isUni_eq hn', ← map_inv, ← map_mul, J.isUni_ι, Units.val_mul]
    exact uni_mul (uni_inv (J.uni_w hn)) (J.uni_w hn')
  have h1 := J.w_K hK e
  rw [map_mul, map_mul, map_inv] at h1
  have h2 := inv_mul_mem_integralGLSet_of_isBlockDiagonal (by rw [localComponentGL_val]; exact (J.mem_levi_iff₂.1 hX)) (by rw [localComponentGL_val]; exact (J.mem_levi_iff₂.1 hX'))
    (J.uni_w hν) h1
  have h3 := J.rest_K hK e
  rw [J.rest_mul, J.rest_mul, J.isUni_eq hν, J.rest_ι, mul_one] at h3
  rw [J.dec (X⁻¹ * X'), J.rest_mul]
  refine mul_mem (J.ι_K hK ?_) h3
  rwa [map_mul, map_inv]
end PointReduction₂
end TwistedShimuraCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (GLw qw)
namespace PointReduction₂
open _root_.UnitarySimilitudeShimura.B1
export _root_.UnitarySimilitudeShimura.B1 (bd_diag dg0_comm diagFirstEntries exists_unif)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w}
  [NeZero N] {E₀ : Fld}

theorem localMatrix_inv_eq_one_of_oppositeCentral {a : ℚ} {c : TwistedUnitarySimilitudeGroup B C} (h : IsTwistedOppositeCentral E₀ w a c) : cw ψ c⁻¹ = 1 := by
  have := localComponent_inv_mul₂ ψ c; rwa [localMatrix_eq_one_of_oppositeCentral h, Matrix.mul_one] at this

variable (J : Inc (C := C) ψ)
include J

theorem Inc.u_diag {r : ℕ} {u : MM (C := C) ψ} {c : TwistedUnitarySimilitudeGroup B C} (h : IsTwistedUOperatorElement ψ E₀ r u c) :
    cw ψ u.1 = Matrix.diagonal fun i => if i = 0 then cw ψ u.1 0 0 else 1 := by
  have hb := J.mem_levi_iff₂.1 u.2
  ext i j
  rw [Matrix.diagonal_apply]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj; simp
    · rw [hb.2 j hj, if_neg (Ne.symm hj)]
  · by_cases hj : j = 0
    · subst hj; rw [hb.1 i hi, if_neg hi]
    · rw [h.2.2.2 i j hi hj]; by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij]

theorem Inc.levi_element_localMatrix_aux {r : ℕ} {u : MM (C := C) ψ} {c : TwistedUnitarySimilitudeGroup B C} (h : IsTwistedUOperatorElement ψ E₀ r u c) :
    cw ψ (u.1 * c⁻¹) = cw ψ u.1 := by rw [localComponent_mul₃, localMatrix_inv_eq_one_of_oppositeCentral h.1, Matrix.mul_one]

theorem Inc.u_comm {r : ℕ} {u : MM (C := C) ψ} {c : TwistedUnitarySimilitudeGroup B C} (h : IsTwistedUOperatorElement ψ E₀ r u c)
    (descentField1 : c ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C)) {m : TwistedUnitarySimilitudeGroup B C} (hm : m ∈ MM (C := C) ψ) :
    u.1 * m = m * u.1 := by
  have hc : ∀ x, c * x = x * c := fun x => ((Subgroup.mem_center_iff.1 descentField1) x).symm
  set D := cwG ψ (u.1 * c⁻¹)
  have hu : u.1 = J.ι D * c := by rw [← J.isTwistedLocalAtPlace_iff.1 h.2.1, inv_mul_cancel_right]
  have hD : D * cwG ψ m = cwG ψ m * D := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, localComponentGL_val, localComponentGL_val, J.levi_element_localMatrix_aux h, J.u_diag h]
    exact dg0_comm (J.mem_levi_iff₂.1 hm)
  rw [hu, J.dec m, mul_assoc, hc, ← mul_assoc (J.ι D), ← mul_assoc (J.ι D), ← map_mul, hD, map_mul,
    mul_assoc (J.ι _), J.comm' D m]
  simp only [mul_assoc]

theorem Inc.exists_IsU (r : ℕ) {c : TwistedUnitarySimilitudeGroup B C} (hc : IsTwistedOppositeCentral E₀ w (((qw w : ℚ) ^ r)⁻¹) c) :
    ∃ u : MM (C := C) ψ, IsTwistedUOperatorElement ψ E₀ r u c := by
  obtain ⟨ϖ, hϖ⟩ := exists_unif (k := k) (w := w)
  have h0 : ϖ ≠ 0 := fun e => by rw [e, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  set S : (Ew k w)ˣ := (Units.mk0 ϖ h0)⁻¹ ^ r
  have hS : Valued.v S.val = WithZero.exp (r : ℤ) := by
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, map_pow, map_inv₀, hϖ,
      ← WithZero.exp_neg, ← WithZero.exp_nsmul]; congr 1; simp
  set D : GLw w N := diagFirstEntries S 1
  have hD : D.val = Matrix.diagonal fun i => if i.val < 1 then S.val else 1 := rfl
  have hmem : J.ι D * c ∈ MM (C := C) ψ := by
    rw [J.mem_levi_iff₂, localComponent_mul₃, J.localComponent_inclusion, localMatrix_eq_one_of_oppositeCentral hc, Matrix.mul_one, hD]; exact bd_diag _
  refine ⟨⟨_, hmem⟩, hc, by rw [mul_inv_cancel_right]; exact J.atW D, ?_, fun i j hi hj => ?_⟩
  · simp only [localComponent_mul₃, J.localComponent_inclusion, localMatrix_eq_one_of_oppositeCentral hc, Matrix.mul_one, hD, Matrix.diagonal_apply_eq]
    rw [if_pos (by simp)]; exact hS
  · simp only [localComponent_mul₃, J.localComponent_inclusion, localMatrix_eq_one_of_oppositeCentral hc, Matrix.mul_one, hD, Matrix.diagonal_apply]
    have : ¬ i.val < 1 := fun h => hi (Fin.ext (by rw [Fin.val_zero]; omega))
    simp [this]
end PointReduction₂
end TwistedShimuraCohomology

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
namespace SimilitudeQuotient
open _root_.UnitaryShimuraModels.UniformisationClosure
export _root_.UnitaryShimuraModels.UniformisationClosure (qa rationalUnit_val)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdelicConjHermitianUnit k B}

theorem sim_quot {β : B} {x y : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν₁ ν₂ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ} (hx : TwistedShimuraCohomology.Sim C β x ν₁)
    (hy : TwistedShimuraCohomology.Sim C β y ν₂) : TwistedShimuraCohomology.Sim C (C.b0 : B) (x⁻¹ * y) (ν₂ * ν₁⁻¹) := by
  unfold TwistedShimuraCohomology.Sim at *
  set d := dag B (adc C.toAdConj) with hd
  set b : Ad k ⊗[k] B := 1 ⊗ₜ[k] β with hb
  set b₀ : Ad k ⊗[k] B := 1 ⊗ₜ[k] (C.b0 : B) with hb₀
  set X := x.val with hX
  set X' := (x⁻¹ : UnitaryTraceComparison.FiniteAdelicUnits k B).val with hX'
  set Y := y.val with hY
  set n₁ : Ad k ⊗[k] B := ((ν₁ : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] 1 with hn₁
  set n₁' : Ad k ⊗[k] B := (((ν₁⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] 1 with hn₁'
  have h1 : d X' * d X = 1 := by
    rw [hd, ← adjointInvolution_mul, hX, hX', Units.mul_inv, dagger_one]
  have h2 : X * X' = 1 := Units.mul_inv x
  have hnn : n₁' * n₁ = 1 := by
    rw [hn₁, hn₁', Algebra.TensorProduct.tmul_mul_tmul, ← Subring.coe_mul, Units.inv_mul]
    simp [Algebra.TensorProduct.one_def]
  have hc : ∀ z, n₁' * z = z * n₁' := UnitarySimilitudeShimura.cen _
  have hx' : d X * b * X = n₁ * b₀ := by
    rw [hx, hn₁, hb₀, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h3 : n₁' * (d X * b * X) = b₀ := by
    rw [hx', ← mul_assoc, hnn, one_mul]
  have h4 : d X' * b₀ * X' = n₁' * b := by
    rw [← h3]
    calc d X' * (n₁' * (d X * b * X)) * X' = n₁' * ((d X' * d X) * b * (X * X')) := by
          rw [← mul_assoc (d X'), ← hc (d X')]; simp only [mul_assoc]
      _ = _ := by rw [h1, h2, one_mul, mul_one]
  have hval : ((x⁻¹ * y : UnitaryTraceComparison.FiniteAdelicUnits k B)).val = X' * Y := rfl
  rw [hval, adjointInvolution_mul]
  calc d Y * d X' * b₀ * (X' * Y) = d Y * (d X' * b₀ * X') * Y := by noncomm_ring
    _ = d Y * (n₁' * b) * Y := by rw [h4]
    _ = n₁' * (d Y * b * Y) := by
      rw [← mul_assoc (d Y), ← hc (d Y)]; simp only [mul_assoc]
    _ = _ := by
      rw [hy, hn₁', Algebra.TensorProduct.tmul_mul_tmul, ← Subring.coe_mul, ← Units.val_mul, mul_comm ν₁⁻¹, one_mul]

theorem sim_hom {β : B} {γ : Bˣ} {c : ℚ} {x : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ} (hc : c ≠ 0)
    (hβ : β = algebraMap k B c * (star (γ : B) * β * γ)) (hx : TwistedShimuraCohomology.Sim C β x ν) :
    TwistedShimuraCohomology.Sim C β (UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * x) (qa c⁻¹ (inv_ne_zero hc) * ν) := by
  unfold TwistedShimuraCohomology.Sim at *
  have hck : (c : k) ≠ 0 := by exact_mod_cast hc
  have h1 : star (γ : B) * β * γ = algebraMap k B ((c⁻¹ : ℚ) : k) * β := by
    conv_rhs => rw [hβ]
    rw [← mul_assoc, ← map_mul]
    simp [inv_mul_cancel₀ hck]
  have h2 : dag B (adc C.toAdConj) (1 ⊗ₜ[k] (γ : B)) * (1 ⊗ₜ[k] β) * (1 ⊗ₜ[k] (γ : B)) =
      ((((qa (k := k) c⁻¹ (inv_ne_zero hc)) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B)) * (1 ⊗ₜ[k] β) := by
    have e : ∀ a : k, (1 : Ad k) ⊗ₜ[k] (algebraMap k B a * β) = (algebraMap k (Ad k) a) ⊗ₜ[k] β := by
      intro a
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        TensorProduct.smul_tmul]
    rw [dagger_tmul₂, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, h1, map_one, one_mul, one_mul, mul_one, one_mul, e]
    rfl
  rw [Units.val_mul, rationalUnit_val, adjointInvolution_mul]
  calc _ = dag B (adc C.toAdConj) x.val * (dag B (adc C.toAdConj) (1 ⊗ₜ[k] (γ : B)) * (1 ⊗ₜ[k] β) * (1 ⊗ₜ[k] (γ : B))) * x.val := by
        noncomm_ring
    _ = _ := by
      have e : ∀ (z z' : Ad k ⊗[k] B), (∀ w, z * w = w * z) →
          dag B (adc C.toAdConj) x.val * (z * z') * x.val = z * (dag B (adc C.toAdConj) x.val * z' * x.val) := by
        intro z z' hz
        rw [← mul_assoc, ← hz]; simp only [mul_assoc]
      rw [h2, e _ _ (UnitarySimilitudeShimura.cen _), hx, Algebra.TensorProduct.tmul_mul_tmul, ← Subring.coe_mul,
        ← Units.val_mul, one_mul]

end SimilitudeQuotient
end TwistedShimuraGeometry

end
end
section
open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Lev)
namespace SimilitudeQuotient
open _root_.UnitaryShimuraModels.UniformisationClosure
export _root_.UnitaryShimuraModels.UniformisationClosure (countable_cosets countable_units eig_finite minpoly_conj sel)

variable (c : TwistedCommonSetting)

theorem v_ne (t : c.Tri) : t.v ≠ 0 := by
  intro h
  have := t.line
  simp [h] at this

theorem code (i : Lev c.D) (hr : i.r = 0) (δ : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B) (τ : c.Tri) (γ : c.Bˣ) (lam : ℂ)
    (hom : τ.Hom τ γ lam δ) (hd : (minpoly c.k (γ : c.B)).natDegree = c.D.N) :
    ∃ (Cd : Type) (_ : Countable Cd) (f : c.Tri → Cd), ∀ (t₁ t₂ : c.Tri) (γ₁ γ₂ : c.Bˣ) (l₁ l₂ : ℂ),
      t₁.Hom t₁ γ₁ l₁ δ → t₂.Hom t₂ γ₂ l₂ δ → f t₁ = f t₂ →
      ∃ (z : ℂ) (a : c.D.G), a ∈ i.K ∧ t₂.Hom t₁ 1 z (c.b.eG a).1 := by
  classical
  have descentField1 := c.dat.central
  have hcB := countable_units c.k c.B
  have heig := fun (g : c.Bˣ) (h : (minpoly c.k (g : c.B)).natDegree = c.D.N) =>
    eig_finite (c.I.φ.comp (algebraMap c.k Qb)) c.I.ψ c.I.arch.1 (g : c.B) h
  choose! F hFfin hF using heig
  let E : Set (Fin c.D.N → ℂ) := ⋃ g : c.Bˣ, ⋃ (_ : (minpoly c.k (g : c.B)).natDegree = c.D.N), F g
  have hE : E.Countable := Set.countable_iUnion fun g => Set.countable_iUnion fun h => (hFfin g h).countable
  obtain ⟨C₁, _, f₁, hf₁⟩ := sel E hE (fun (t : c.Tri) e => ∃ z : ℂ, t.v = z • e)
  obtain ⟨C₀, _, f₀, hf₀⟩ := countable_cosets c.D i hr
  let x₀ : c.Bˣ → UnitaryTraceComparison.FiniteAdelicUnits c.k c.B := fun b => if h : ∃ t : c.Tri, t.β = b then (Classical.choose h).x else 1
  have hx₀ : ∀ t : c.Tri, ∃ ν, TwistedShimuraCohomology.Sim c.C (t.β : c.B) (x₀ t.β) ν := by
    intro t
    have h : ∃ t' : c.Tri, t'.β = t.β := ⟨t, rfl⟩
    simp only [x₀, dif_pos h]
    have := (Classical.choose h).sim
    rwa [Classical.choose_spec h] at this
  let gu : c.Tri → TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup c.B c.C := fun t => ⟨(x₀ t.β)⁻¹ * t.x, by
    obtain ⟨ν₁, h1⟩ := hx₀ t
    obtain ⟨ν₂, h2⟩ := t.sim
    exact ⟨_, sim_quot h1 h2⟩⟩
  refine ⟨c.Bˣ × C₁ × C₀, inferInstance, fun t => (t.β, f₁ t, f₀ (c.b.eG.symm (gu t))), ?_⟩
  intro t₁ t₂ γ₁ γ₂ l₁ l₂ h₁ h₂ he
  obtain ⟨eβ, e₁, e₀⟩ : t₁.β = t₂.β ∧ f₁ t₁ = f₁ t₂ ∧ f₀ (c.b.eG.symm (gu t₁)) = f₀ (c.b.eG.symm (gu t₂)) := by
    simpa using he
  have hline : ∀ (t : c.Tri) (g : c.Bˣ) (l : ℂ), t.Hom t g l δ → ∃ e ∈ E, ∃ z : ℂ, t.v = z • e := by
    intro t g l ht
    have hm := minpoly_conj hom.2.2 ht.2.2
    have hdg : (minpoly c.k (g : c.B)).natDegree = c.D.N := by rw [hm, hd]
    obtain ⟨e, he, z, hz⟩ := hF g hdg t.v l (v_ne c t) ht.2.1
    exact ⟨e, Set.mem_iUnion.2 ⟨g, Set.mem_iUnion.2 ⟨hdg, he⟩⟩, z, hz⟩
  obtain ⟨e, ⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩ := hf₁ t₁ t₂ (hline _ _ _ h₁) (hline _ _ _ h₂) e₁
  have hz₁0 : z₁ ≠ 0 := by
    rintro rfl
    exact v_ne c t₁ (by simpa using hz₁)
  refine ⟨z₂ / z₁, (c.b.eG.symm (gu t₁))⁻¹ * c.b.eG.symm (gu t₂), hf₀ _ _ e₀, ?_, ?_, ?_⟩
  · refine ⟨1, one_pos, ?_⟩
    simp [eβ]
  · simp [hz₁, hz₂, smul_smul, div_mul_cancel₀ _ hz₁0]
  · have h3 : ((c.b.eG ((c.b.eG.symm (gu t₁))⁻¹ * c.b.eG.symm (gu t₂))).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B) =
        ((x₀ t₁.β)⁻¹ * t₁.x)⁻¹ * ((x₀ t₂.β)⁻¹ * t₂.x) := by
      simp [gu]
    rw [h3, eβ, map_one, one_mul]
    group

end SimilitudeQuotient
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Act Entry Lev IsImageAtLevel₂ LevelStructureCalculus NaiveModuliObject₂ ModuliObjectBaseChange Rel RelCalc Sh ShEx Sp TowerPointCalculus sC sQ spm)
open AbS
namespace SimilitudeQuotient
open _root_.UnitaryShimuraModels.UniformisationClosure
variable (c : TwistedCommonSetting)

def levelThreeFour : Lev c.D := ⟨3, 4, 0, 1, Fin.elim0, by norm_num, by norm_num, one_pos, fun s => s.elim0⟩

theorem discriminant_ne_zero₃ : c.D.dis ≠ 0 := sub_ne_zero.2 c.D.a_ne

theorem unit_of_inj {Ω : Type} [Field Ω] (s : 𝓞 c.k →+* Ω) (hs : Function.Injective s) : IsUnit (s c.D.dis) :=
  IsUnit.mk0 _ fun h => discriminant_ne_zero₃ c (hs (by rw [h, map_zero]))

theorem sQ_inj : Function.Injective (sQ c.k) :=
  (algebraMap c.k Qb).injective.comp (RingOfIntegers.coe_injective)

theorem sC_inj : Function.Injective (sC c.k c.I.φ) := c.I.φ.injective.comp (sQ_inj c)

theorem delta_mem {τ : c.Tri} {γ : c.Bˣ} {lam : ℂ} {δ : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B} (hom : τ.Hom τ γ lam δ) :
    δ ∈ TwistedShimuraCohomology.GUs c.B c.C := by
  obtain ⟨q, hq, hβ⟩ := hom.1
  obtain ⟨ν, hν⟩ := τ.sim
  have h1 := sim_quot hν (sim_hom hq.ne' hβ hν)
  rw [hom.2.2, inv_mul_cancel_left] at h1
  exact ⟨_, h1⟩

theorem pts_countable (ue : UniformisationExists) (ui : UniformisationRelIffHom) (lv : LevelStructureCalculus) (i : Lev c.D) (hr : i.r = 0)
    {s₀ : 𝓞 c.k →+* c.k} (S : Sh i s₀) (s : c.k →+* ℂ) (δ₀ : c.D.G)
    {τ : c.Tri} {γ : c.Bˣ} {lam : ℂ} (hom : τ.Hom τ γ lam (c.b.eG δ₀).1)
    (hd : (minpoly c.k (γ : c.B)).natDegree = c.D.N) :
    {x : Sp ℂ ⟶ S.X | ∃ (q : c.ComplexTowerPoint) (u : NaiveModuliObject₂ i ℂ), Rel δ₀ q q ∧ IsImageAtLevel₂ i q u ∧ x ≫ S.c = S.pt s u}.Countable := by
  obtain ⟨Cd, _, f, hf⟩ := code c i hr (c.b.eG δ₀).1 τ γ lam hom hd
  have key : ∀ x : {x : Sp ℂ ⟶ S.X | ∃ (q : c.ComplexTowerPoint) (u : NaiveModuliObject₂ i ℂ), Rel δ₀ q q ∧ IsImageAtLevel₂ i q u ∧ x ≫ S.c = S.pt s u},
      ∃ (q : c.ComplexTowerPoint) (u : NaiveModuliObject₂ i ℂ) (t : c.Tri) (γ₁ : c.Bˣ) (l₁ : ℂ), IsImageAtLevel₂ i q u ∧ x.1 ≫ S.c = S.pt s u ∧
        c.Un q t ∧ t.Hom t γ₁ l₁ (c.b.eG δ₀).1 := by
    rintro ⟨x, q, u, h1, h2, h3⟩
    obtain ⟨t, ht⟩ := ue c q
    obtain ⟨γ₁, l₁, hh⟩ := ((ui c).1 q q t t δ₀ ht ht).1 h1
    exact ⟨q, u, t, γ₁, l₁, h2, h3, ht, hh⟩
  choose q u t γ₁ l₁ h1 h2 h3 h4 using key
  have hinj : Function.Injective fun x => f (t x) := by
    intro x y he
    obtain ⟨z, a, ha, hh⟩ := hf _ _ _ _ _ _ (h4 x) (h4 y) he
    have hrel : Rel a (q x) (q y) := ((ui c).1 (q y) (q x) (t y) (t x) a (h3 y) (h3 x)).2 ⟨1, z, hh⟩
    have hunit := unit_of_inj c (sC c.k c.I.φ) (sC_inj c)
    have hiso := ((lv c.k c.D ℂ (sC c.k c.I.φ) i hunit).2.2 (q x) (q y) (u x) (u y) (h1 x) (h1 y)).2 ⟨a, ha, hrel⟩
    have hpt := (S.pt_iff s (u x) (u y)).2 hiso
    have : IsClosedImmersion S.c := S.cl
    have : Mono S.c := inferInstance
    exact Subtype.ext ((cancel_mono S.c).1 (by rw [h2 x, h2 y, hpt]))
  exact Set.countable_coe_iff.1 hinj.countable

end SimilitudeQuotient

theorem cmPointsAlgebraic_of (ue : UniformisationExists) (us : UniformisationSurjective₂) (ui : UniformisationRelIffHom) (tc : TowerPointCalculus) (sx : ShEx) (en : Entry)
    (lv : LevelStructureCalculus) (rc : RelCalc) (ac : Act) (ob : ModuliObjectBaseChange) : CMPointsAlgebraic := by
  intro c τ γ lam δ hom hd
  obtain ⟨p, hp⟩ := us c τ
  let δ₀ : c.D.G := c.b.eG.symm ⟨δ, SimilitudeQuotient.delta_mem c hom⟩
  have heδ : (c.b.eG δ₀).1 = δ := by simp [δ₀]
  have hom' : τ.Hom τ γ lam (c.b.eG δ₀).1 := by rw [heδ]; exact hom
  have rel₀ : Rel δ₀ p p := ((ui c).1 p p τ τ δ₀ hp hp).2 ⟨γ, lam, hom'⟩
  let i := SimilitudeQuotient.levelThreeFour c
  let s₀ : 𝓞 c.k →+* c.k := algebraMap (𝓞 c.k) c.k
  have hs₀ : Function.Injective s₀ := RingOfIntegers.coe_injective
  have hok : i.Ok s₀ := ⟨IsUnit.mk0 _ (by simp [i, SimilitudeQuotient.levelThreeFour]), IsUnit.mk0 _ (by simp [i, SimilitudeQuotient.levelThreeFour]),
    SimilitudeQuotient.unit_of_inj c s₀ hs₀⟩
  obtain ⟨⟨S⟩, -⟩ := sx c.k c.D i c.k s₀ hs₀ hok
  let ak : c.k →+* Qb := algebraMap c.k Qb
  let φ₀ : Qb →+* ℂ := c.I.φ
  let s : c.k →+* ℂ := φ₀.comp ak
  have hcnt := SimilitudeQuotient.pts_countable c ue ui lv i rfl S s δ₀ hom' hd
  have hC := SimilitudeQuotient.unit_of_inj c (sC c.k c.I.φ) (SimilitudeQuotient.sC_inj c)
  have hQ := SimilitudeQuotient.unit_of_inj c (sQ c.k) (SimilitudeQuotient.sQ_inj c)
  have lvC := lv c.k c.D ℂ (sC c.k c.I.φ) i hC
  obtain ⟨u, hu⟩ := en c.k c.D ℂ (sC c.k c.I.φ) i p
  obtain ⟨x, hx⟩ := (S.adm s u s.injective).2 ((lvC.1 u).2 ⟨p, hu⟩)
  have horb : {y : Sp ℂ ⟶ S.X | ∃ α : ℂ →+* ℂ, α.comp φ₀ = φ₀ ∧ y = spm α ≫ x} ⊆
      {x : Sp ℂ ⟶ S.X | ∃ (q : c.ComplexTowerPoint) (u : NaiveModuliObject₂ i ℂ), Rel δ₀ q q ∧ IsImageAtLevel₂ i q u ∧ x ≫ S.c = S.pt s u} := by
    rintro y ⟨α, hα, rfl⟩
    have hαs : α.comp s = s := by rw [← RingHom.comp_assoc, hα]
    have hαC : α.comp (sC c.k c.I.φ) = sC c.k c.I.φ := by
      show (α.comp φ₀).comp _ = _
      rw [hα]
    obtain ⟨t1, t2, -, t4, -⟩ := tc c.k c.D ℂ ℂ (sC c.k c.I.φ) (sC c.k c.I.φ) α hαC hC
    obtain ⟨p', hb⟩ := t1 p
    obtain ⟨u', g, hg⟩ := (ob c.k c.D ℂ ℂ α).1 i u
    refine ⟨p', u', (t2 p p p' p' δ₀ hb hb).1 rel₀, t4 i p p' u u' g hb hg hu, ?_⟩
    have := S.pt_bc s α u u' g hg
    rw [hαs] at this
    rw [this, Category.assoc, hx]
  obtain ⟨x₀, rfl⟩ := UniformisationClosure.factor φ₀ x (hcnt.mono (horb.trans fun _ h => h))
  have hover : (x₀ ≫ S.c) ≫ S.π = spm ak := by
    have h1 : spm φ₀ ≫ (x₀ ≫ S.c) ≫ S.π = spm s := by
      have := S.pt_over s u
      rw [← hx, Category.assoc, Category.assoc] at this
      simpa using this
    have h2 : (spm (Spec.preimage ((x₀ ≫ S.c) ≫ S.π)).hom) = (x₀ ≫ S.c) ≫ S.π := Spec.map_preimage _
    set r := (Spec.preimage ((x₀ ≫ S.c) ≫ S.π)).hom
    rw [← h2] at h1 ⊢
    have h3 : spm (φ₀.comp r) = spm (φ₀.comp ak) := by
      have e : ∀ f : c.k →+* Qb, spm (φ₀.comp f) = spm φ₀ ≫ spm f := fun f => by
        simp [spm, CommRingCat.ofHom_comp, Spec.map_comp]
      rw [e r]; exact h1
    have h4 : φ₀.comp r = φ₀.comp ak := congrArg CommRingCat.Hom.hom (Spec.map_injective h3)
    have h5 : r = ak := RingHom.ext fun a => φ₀.injective (congrFun (congrArg DFunLike.coe h4) a)
    rw [h5]
  obtain ⟨u₀, hu₀⟩ := S.pt_surj ak (x₀ ≫ S.c) hover
  have adm₀ : u₀.Adm (sQ c.k) := (S.adm ak u₀ ak.injective).1 ⟨x₀, hu₀.symm⟩
  obtain ⟨p₀, hp₀⟩ := ((lv c.k c.D Qb (sQ c.k) i hQ).1 u₀).1 adm₀
  obtain ⟨q1, q2, -, q4, -⟩ := tc c.k c.D Qb ℂ (sQ c.k) (sC c.k c.I.φ) φ₀ rfl hQ
  obtain ⟨p₀', hb₀⟩ := q1 p₀
  obtain ⟨u₀', g₀, hg₀⟩ := (ob c.k c.D Qb ℂ φ₀).1 i u₀
  have hLv := q4 i p₀ p₀' u₀ u₀' g₀ hb₀ hg₀ hp₀
  have hpt : S.pt s u₀' = S.pt s u := by
    have h := S.pt_bc ak φ₀ u₀ u₀' g₀ hg₀
    rw [hu₀] at h
    exact h.trans (by rw [← hx, Category.assoc])
  obtain ⟨a, -, ha⟩ := (lvC.2.2 p₀' p u₀' u hLv hu).1 ((S.pt_iff s u₀' u).1 hpt)
  obtain ⟨p₁, hp₁⟩ := ac c.k c.D Qb (sQ c.k) p₀ a hQ
  obtain ⟨p₁', hb₁⟩ := q1 p₁
  have rel' : Rel a p₀' p₁' := (q2 p₀ p₁ p₀' p₁' a hb₀ hb₁).1 hp₁
  have R := rc c.k c.D ℂ (sC c.k c.I.φ)
  have r1 : Rel 1 p₁' p := by
    have := R.2.1 a⁻¹ a p₁' p₀' p (R.2.2.1 a p₀' p₁' rel') ha
    simpa using this
  have r2 : Rel 1 p p₁' := by
    have := R.2.2.1 1 p₁' p r1
    simpa using this
  exact ⟨p₁, p₁', hb₁, (ui c).2.2.1 p p₁' τ hp r2⟩

end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Dat Div IsProj Lev InfinitelyManySplitPlaces ModuliObjectBaseChange FinitePlace₂ Sh ShEx ShField ShProj sW)
namespace ProjectiveModel₂
open _root_.UnitaryShimuraModels.GenericFibreUniqueness
export _root_.UnitaryShimuraModels.GenericFibreUniqueness (of_not_mem injective_toLocalRing localRing_unit pick)
open CharactersWithLocalConditions AutomorphyLiftingStatement

variable {k : Fld} [NumberField k]



variable {D : Dat k}


theorem setup (hMW : InfinitelyManySplitPlaces) (c : TwistedCommonSetting) (i : Lev c.D) (R : Finset (Pl c.k)) :
    ∃ (dv : Div c.D) (w : FinitePlace₂ c.k), w ∉ R ∧ UnitarySimilitudeShimura.SplitE c.E₀ w ∧ i.Ok (sW w) ∧ IsUnit ((dv.l : ℕ) : UnitarySimilitudeShimura.LocalizedIntegers w) := by
  obtain ⟨s, hs⟩ := c.dat.ne
  obtain ⟨dv, -⟩ := c.div s hs
  have hn : i.n ≠ 0 := by have := i.hn; omega
  have ht : i.t ≠ 0 := by have := i.ht; omega
  have hl : dv.l ≠ 0 := dv.prime.ne_zero
  obtain ⟨w, hw, ha, hsp⟩ := pick hMW c.base R ((i.n : 𝓞 c.k) * (i.t : 𝓞 c.k) * (dv.l : 𝓞 c.k)) (by
    simp [hn, ht, hl])
  have hI : ∀ {x y : 𝓞 c.k}, x * y ∉ w.asIdeal → x ∉ w.asIdeal ∧ y ∉ w.asIdeal := fun h =>
    ⟨fun hx => h (Ideal.mul_mem_right _ _ hx), fun hy => h (Ideal.mul_mem_left _ _ hy)⟩
  obtain ⟨h12, h3⟩ := hI ha
  obtain ⟨h1, h2⟩ := hI h12
  exact ⟨dv, w, hw, hsp, of_not_mem w h1 h2 (c.b.twistedDisNotMemOfSplit w hsp), by simpa using localRing_unit w h3⟩

theorem proj_model (hSE : ShEx) (hSP : ShProj) (hMW : InfinitelyManySplitPlaces) (c : TwistedCommonSetting) (i : Lev c.D) (R : Finset (Pl c.k)) :
    ∃ (w : FinitePlace₂ c.k) (S₁ : Sh i (sW w)), w ∉ R ∧ UnitarySimilitudeShimura.SplitE c.E₀ w ∧ i.Ok (sW w) ∧ IsProj S₁.f := by
  obtain ⟨dv, w, hw, hsp, hok, hu⟩ := setup hMW c i R
  obtain ⟨S₁⟩ := (hSE c.k c.D i (UnitarySimilitudeShimura.LocalizedIntegers w) (sW w) (injective_toLocalRing w) hok).1
  exact ⟨w, S₁, hw, hsp, hok, hSP c.k c.D dv i (UnitarySimilitudeShimura.LocalizedIntegers w) (sW w) S₁ (injective_toLocalRing w) hok hu⟩

end ProjectiveModel₂

theorem genericFibre_of (hMW : InfinitelyManySplitPlaces) (hSE : ShEx) (hSP : ShProj) (hSF : ShField) (hOB : ModuliObjectBaseChange) : GenFib := by
  intro c K _ _ s₀ hs i S
  obtain ⟨w, S₁, -, -, hok, hp⟩ := ProjectiveModel₂.proj_model hSE hSP hMW c i ∅
  obtain ⟨S₂, j, h⟩ := GenericFibreUniqueness.to_k hSE w hok S₁
  letI := GenericFibreUniqueness.localRingAlgebra w
  have hp₂ : IsProj S₂.f := GenericFibreUniqueness.isProj_baseChange₂ _ h hp
  let σ : c.k →+* K := IsFractionRing.lift hs
  have hσ : σ.comp (algebraMap (𝓞 c.k) c.k) = s₀ := RingHom.ext fun x => IsFractionRing.lift_algebraMap hs x
  obtain ⟨S₃, -, j₃, h₃, -⟩ := hSF c.k c.D i c.k K σ (algebraMap _ _) S₂ (RingOfIntegers.coe_injective)
  have hp₃ : IsProj S₃.f := GenericFibreUniqueness.isProj_baseChange₂ _ h₃ hp₂
  revert S₃ j₃
  rw [hσ]
  intro S₃ j₃ h₃ hp₃
  obtain ⟨-, e, -, -, he, -⟩ := GenericFibreUniqueness.sh_iso hOB hs S S₃
  exact GenericFibreUniqueness.isProj_iso e he hp₃

end TwistedShimuraGeometry

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Ctx ExistsLocalSetting InfinitelyManySplitPlaces ModuliObjectBaseChange ProjectiveModelSetting ShEx ShProj ShSmooth sW)
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
namespace ProjectiveModel₂
open _root_.UnitaryShimuraModels.GenericFibreUniqueness




end ProjectiveModel₂

theorem genericSmooth_of (hMW : InfinitelyManySplitPlaces) (hSE : ShEx) (hSP : ShProj) (hOB : ModuliObjectBaseChange) (hCx : ExistsLocalSetting) (hSS : ShSmooth)
    (hBD : PELDatumDictionary) (hGP : GenPure) : GenSmooth := by
  classical
  intro c i S
  obtain ⟨R, hR⟩ := (hBD c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).2.2.2.1 i 1
  obtain ⟨w, S₁, hw, hsp, hok, hproj⟩ := ProjectiveModel₂.proj_model hSE hSP hMW c i (R ∪ c.S)
  simp only [Finset.mem_union, not_or] at hw
  have hspl : Nonempty (Spl c.B c.D.N w) := c.dat.split w hw.2
  obtain ⟨l, ψ, hl⟩ := c.loc w hsp hspl
  have hgood : l.Good i := (hR w hw.1 l ψ hl).1
  have hprop : IsProper S₁.f := GenericFibreUniqueness.isProper_of_isProj hproj
  obtain ⟨v⟩ := GenericFibreUniqueness.exists_Over w
  obtain ⟨𝒪, e, -, hov, hloc, hinj, -, hfin, -⟩ := hCx c.k c.D w l i S₁ v hgood hprop
  let c' : Ctx := { k := c.k, D := c.D, w := w, l := l, Ω := Qb,
                    alg := fun x => Algebra.IsAlgebraic.isAlgebraic x, 𝒪 := 𝒪,
                    s := (e.toRingHom.comp v.toO).comp (sW w), ov := hov, t := i.t, ht := hgood.2.1 }
  let h : ProjectiveModelSetting c' := { i := i, ht := rfl, good := hgood, R := UnitarySimilitudeShimura.LocalizedIntegers w, s₀ := sW w,
                                         r := e.toRingHom.comp v.toO, loc := hloc, inj := hinj, inj₀ := GenericFibreUniqueness.injective_toLocalRing w,
                                         alg := fun x => GenericFibreUniqueness.alg_range _ x, hs := rfl, res := GenericFibreUniqueness.localRing_res w, S := S₁,
                                         proper := hprop }
  letI := GenericFibreUniqueness.localRingAlgebra w
  have := GenericFibreUniqueness.localRing_frac w
  obtain ⟨S₂, j, hpb⟩ := GenericFibreUniqueness.to_k hSE w hok S₁
  have hsm : SmoothOfRelativeDimension (c.D.N - 1) S₁.f :=
    hSS c' h c.k S₂.X S₂.f j hfin hpb (hGP c i S₂)
  have := smoothOfRelativeDimension_isStableUnderBaseChange (n := c.D.N - 1)
  have hsm₂ : SmoothOfRelativeDimension (c.D.N - 1) S₂.f :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension (c.D.N - 1)) hpb hsm
  obtain ⟨-, e', -, -, he, -⟩ := GenericFibreUniqueness.sh_iso hOB RingOfIntegers.coe_injective S S₂
  rw [← he]
  have h3 := smoothOfRelativeDimension_comp (n := 0) (m := c.D.N - 1) (f := e'.hom) S₂.f
  rwa [zero_add] at h3

end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped Classical NumberField TensorProduct Matrix
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (GLw KOs Sp)
namespace TwistedLocalHeckeLift
open _root_.UnitarySimilitudeShimura.LocalHeckeLift
export _root_.UnitarySimilitudeShimura.LocalHeckeLift (Sp localSubgroup_ext mem_kos up)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B}


theorem localComponent_val₂ {w : Pl k} (ψ : Spl B N w) (δ : TwistedUnitarySimilitudeGroup B C) : (cwG ψ δ).val = cw ψ δ := rfl

theorem eq_of_localComponent_eq {w : Pl k} (ψ : Spl B N w) {x y : TwistedUnitarySimilitudeGroup B C} (hx : IsTwistedLocalAtPlace w x) (hy : IsTwistedLocalAtPlace w y)
    (h : cwG ψ x = cwG ψ y) : x = y := by
  obtain ⟨g, hg, e⟩ := hx
  obtain ⟨g', hg', e'⟩ := hy
  have h1 : ψ (pr B w (x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) = ψ (pr B w (y.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) := congrArg Units.val h
  have h2 := ψ.injective h1
  rw [← e, ← e'] at h2
  have h3 : g = g' := @localSubgroup_ext k _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C w g g' hg hg' h2
  exact Subtype.ext (by rw [← e, ← e', h3])

theorem splitting_of_goodAt {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ : Spl B N w} {a : GLw w N →* TwistedUnitarySimilitudeGroup B C}
    (hG : GoodAt E₀ K ψ) (hI : IsInc ψ a) (hc : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ) :
    Sp (cwG ψ) a K (KOs w N) where
  pa g := (hI g).2
  comm := hc
  aK g hg := by
    have hg' := (mem_kos g).1 hg
    refine hG.2.1 _ (hI g).1 ?_ ?_
    · rw [← localComponent_val₂, (hI g).2]; exact hg'.1
    · rw [← localComponent_val₂, map_inv, (hI g).2]; exact hg'.2
  pK δ hδ := (mem_kos _).2 ⟨hG.1 δ hδ, by
    rw [← map_inv, localComponent_val₂]; exact hG.1 _ (inv_mem hδ)⟩

theorem heckeLift_eq_lift_localComponent {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ : Spl B N w} {a : GLw w N →* TwistedUnitarySimilitudeGroup B C}
    (hI : IsInc ψ a) (D : GLw w N → ℤ) : upW K ψ D = up (cwG ψ) a K D := by
  funext δ
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨x, hx, e⟩
    refine ⟨cwG ψ x, ?_⟩
    rwa [eq_of_localComponent_eq ψ (hI _).1 hx (hI _).2]
  · rintro ⟨h, e⟩
    exact ⟨a h, (hI h).1, e⟩

end TwistedLocalHeckeLift
namespace D
open _root_.UnitarySimilitudeShimura.D
end D
end TwistedShimuraCohomology

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
noncomputable section
namespace TwistedShimuraCohomology.D
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.D
export _root_.UnitarySimilitudeShimura.D (CommutesWithGroup)
open UnitarySimilitudeShimura.Hk
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem pack_cg (X : Pack T E₀ l) (i : ℕ) {g : G} (hg : g ∈ Gal k) : CommutesWithGroup (X.R i) (X.ρ i g) :=
  X.comm i g hg


end TwistedShimuraCohomology.D

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
noncomputable section
namespace TwistedShimuraCohomology.D
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.D
export _root_.UnitarySimilitudeShimura.D (conv_inv heckeFunction_comp_inv₃ kos_inv up_inv)
open UnitarySimilitudeShimura.Hk
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B} {S : Finset (Pl k)}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]


theorem heckeLift_inv {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} {w : Pl k} {ψ : Spl B N w} {a : GLw w N →* TwistedUnitarySimilitudeGroup B C}
    (hG : GoodAt E₀ K ψ) (hI : IsInc ψ a) (hcm : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ) (D : GLw w N → ℤ) :
    (fun δ => upW K ψ D δ⁻¹) = upW K ψ fun g => D g⁻¹ := by
  funext δ
  rw [TwistedLocalHeckeLift.heckeLift_eq_lift_localComponent hI, TwistedLocalHeckeLift.heckeLift_eq_lift_localComponent hI]
  exact up_inv (TwistedLocalHeckeLift.splitting_of_goodAt hG hI hcm) D δ

theorem heckeLift_conv_conv_eq_zero_off_middle [IsTopologicalGroup (TwistedUnitarySimilitudeGroup B C)] (hB1 : FixedPointsViaConstantTerm) (X : Pack T E₀ l) {K : Subgroup (TwistedUnitarySimilitudeGroup B C)}
    (hyp : Hyp k E₀ B N C S) (hsm : T.sm K) {w : Pl k} {ψ : Spl B N w} (M : Model T E₀ K ψ)
    (v : Over k w) (hsp : SplitE E₀ w) (hG : GoodAt E₀ K ψ) (hl : (l : Zb) ∉ v.P) (hA : M.Aff)
    {a : GLw w N →* TwistedUnitarySimilitudeGroup B C} (hI : IsInc ψ a) (hcm : ∀ g δ, cwG ψ δ = 1 → Commute (a g) δ)
    {D : GLw w N → ℤ} (hD : IsResultantHeckeFunction w N D) {g : TwistedUnitarySimilitudeGroup B C → ℤ} (hg : HFn K g) :
    ∀ i, i ≠ N - 1 → ∀ x ∈ subgroupFixedVectors K (X.R i),
      hk K (X.R i) (conv K (upW K ψ D) (conv K g (upW K ψ D))) x = 0 := by
  obtain ⟨ho, hc⟩ := T.small_isOpen_isCompact K hsm
  obtain ⟨b1, b2, -, -⟩ := hB1 k E₀ B N C S I T K w ψ M v hyp hsm hsp hG
  obtain ⟨hU, hKill⟩ := b1 D hD.hf
  obtain ⟨hU', hKill'⟩ := b1 _ (kos_inv hD.hf)
  have h1 := (b2 g _ hg hU)
  have h2 := (b2 _ _ hU h1.1)
  have e : (fun x => conv K (upW K ψ D) (conv K g (upW K ψ D)) x⁻¹) =
      conv K (fun x => conv K g (upW K ψ D) x⁻¹) (fun x => upW K ψ D x⁻¹) := by
    funext x; exact conv_inv hU h1.1 x
  have hk' : M.Kills v fun x => conv K (upW K ψ D) (conv K g (upW K ψ D)) x⁻¹ := by
    rw [e, heckeLift_inv hG hI hcm D]
    exact (b2 _ _ (heckeFunction_comp_inv₃ ho hc h1.1) hU').2 (hKill' hD.kill')
  exact X.conc K w ψ M v _ hsm hl hA h2.1 (h2.2 (h1.2 (hKill hD.kill))) hk'

end TwistedShimuraCohomology.D

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
noncomputable section
namespace TwistedShimuraCohomology.D
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.D
export _root_.UnitarySimilitudeShimura.D (CommutesWithGroup galoisRestrictFixedVectorsBaseChange galois_fixedBaseChangeEnd_congr galois_fixedBaseChangeEnd_mul galoisRestrictFixedVectorsBaseChange_pow)
open UnitarySimilitudeShimura.Hk


variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]



def TwistedGaloisOnFixedVectors (X : Pack T E₀ l) (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) (g : G) :
    Module.End (Ql l) (Ql l ⊗[ℚ_[l]] subgroupFixedVectors K (X.R (N - 1))) :=
  if h : g ∈ Gal k then galoisRestrictFixedVectorsBaseChange (Ql l) K (pack_cg X (N - 1) h) else 1

theorem twistedGaloisOnFixedVectors_of_mem (X : Pack T E₀ l) (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) {g : G} (h : g ∈ Gal k) :
    TwistedGaloisOnFixedVectors X K g = galoisRestrictFixedVectorsBaseChange (Ql l) K (pack_cg X (N - 1) h) := dif_pos h

theorem twistedGaloisOnFixedVectors_one (X : Pack T E₀ l) (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) : TwistedGaloisOnFixedVectors X K 1 = 1 := by
  have h1 : (1 : G) ∈ Gal k := one_mem _
  rw [twistedGaloisOnFixedVectors_of_mem X K h1]
  have e := (X.hom (N - 1)).2
  have : galoisRestrictFixedVectorsBaseChange (Ql l) K (pack_cg X (N - 1) h1) = galoisRestrictFixedVectorsBaseChange (Ql l) K (CommutesWithGroup.one (R₀ := X.R (N - 1))) := galois_fixedBaseChangeEnd_congr e _ _
  have h2 := galoisRestrictFixedVectorsBaseChange_pow (L := Ql l) (K := K) (CommutesWithGroup.one (R₀ := X.R (N - 1))) 0
  rw [pow_zero] at h2
  rw [this]
  rw [h2]
  exact galois_fixedBaseChangeEnd_congr (by simp) _ _

theorem twistedGaloisOnFixedVectors_mul (X : Pack T E₀ l) (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) {a c : G} (ha : a ∈ Gal k) (hc : c ∈ Gal k) :
    TwistedGaloisOnFixedVectors X K (a * c) = TwistedGaloisOnFixedVectors X K a * TwistedGaloisOnFixedVectors X K c := by
  rw [twistedGaloisOnFixedVectors_of_mem X K ha, twistedGaloisOnFixedVectors_of_mem X K hc, twistedGaloisOnFixedVectors_of_mem X K (mul_mem ha hc), ← galois_fixedBaseChangeEnd_mul]
  exact galois_fixedBaseChangeEnd_congr ((X.hom (N - 1)).1 a ha c hc) _ _

end TwistedShimuraCohomology.D

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
noncomputable section
namespace TwistedShimuraCohomology.D
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.D
export _root_.UnitarySimilitudeShimura.D (galoisRestrictFixedVectors)
open UnitarySimilitudeShimura.Hk
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem twistedGaloisOnFixedVectors_tmul (X : Pack T E₀ l) (K : Subgroup (TwistedUnitarySimilitudeGroup B C)) {g : G} (h : g ∈ Gal k) (c : Ql l)
    (x : subgroupFixedVectors K (X.R (N - 1))) : TwistedGaloisOnFixedVectors X K g (c ⊗ₜ[ℚ_[l]] x) = c ⊗ₜ[ℚ_[l]] galoisRestrictFixedVectors K (pack_cg X (N - 1) h) x := by
  rw [twistedGaloisOnFixedVectors_of_mem X K h]; rfl

theorem continuousOn_twistedGaloisOnFixedVectors (X : Pack T E₀ l) {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hsm : T.sm K)
    [FiniteDimensional ℚ_[l] (subgroupFixedVectors K (X.R (N - 1)))]
    (φ : (Ql l ⊗[ℚ_[l]] subgroupFixedVectors K (X.R (N - 1))) →ₗ[Ql l] Ql l) (t : Ql l ⊗[ℚ_[l]] subgroupFixedVectors K (X.R (N - 1))) :
    ContinuousOn (fun g => φ (TwistedGaloisOnFixedVectors X K g t)) (Gal k) := by
  induction t using TensorProduct.induction_on with
  | zero => simpa using continuousOn_const
  | add t t' h h' =>
    simp only [map_add]
    exact h.add h'
  | tmul c x =>
    let bU := Module.finBasis ℚ_[l] (subgroupFixedVectors K (X.R (N - 1)))
    let ψ : subgroupFixedVectors K (X.R (N - 1)) →ₗ[ℚ_[l]] Ql l :=
      (φ.restrictScalars ℚ_[l]) ∘ₗ (TensorProduct.mk ℚ_[l] (Ql l) (subgroupFixedVectors K (X.R (N - 1))) 1)
    choose u hu using fun s => LinearMap.exists_extend (bU.coord s)
    have hc : ContinuousOn (fun g => c * ∑ s, algebraMap ℚ_[l] (Ql l) (u s (X.ρ (N - 1) g x)) * ψ (bU s))
        (Gal k) := by
      refine continuousOn_const.fun_mul (continuousOn_finsetSum _ fun s _ => ContinuousOn.fun_mul ?_ continuousOn_const)
      exact (continuous_algebraMap ℚ_[l] (Ql l)).comp_continuousOn
        (X.cont (N - 1) K hsm x x.2 (u s))
    refine hc.congr fun g hg => ?_
    have hy := pack_cg X (N - 1) hg
    rw [twistedGaloisOnFixedVectors_tmul X K hg]
    set y := galoisRestrictFixedVectors K (pack_cg X (N - 1) hg) x
    have e1 : c ⊗ₜ[ℚ_[l]] y = c • ((1 : Ql l) ⊗ₜ[ℚ_[l]] y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have e2 : φ ((1 : Ql l) ⊗ₜ[ℚ_[l]] y) = ψ y := rfl
    rw [e1, map_smul, e2, smul_eq_mul]
    congr 1
    conv_lhs => rw [← bU.sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, Algebra.smul_def]
    congr 2
    have := LinearMap.congr_fun (hu s) y
    simpa [y] using this.symm

end TwistedShimuraCohomology.D

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped Classical NumberField TensorProduct Matrix
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter AutomorphicRepresentationsGL
noncomputable section
namespace TwistedShimuraCohomology.D
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.D
export _root_.UnitarySimilitudeShimura.D (galoisRestrictFixedVectors)
open UnitarySimilitudeShimura.Hk
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} [NeZero N] {C : AdelicConjHermitianUnit k B}
  {I : Inf k B N} {T : Tower C I} {l : ℕ} [Fact l.Prime]

theorem twisted_isSubquotientOfBaseChange (X : Pack T E₀ l) {K : Subgroup (TwistedUnitarySimilitudeGroup B C)}
    {W : Submodule (Ql l) (Ql l ⊗[ℚ_[l]] subgroupFixedVectors K (X.R (N - 1)))} (b : Module.Basis (Fin N) (Ql l) W)
    (hW : ∀ g, ∀ x ∈ W, TwistedGaloisOnFixedVectors X K g x ∈ W) {H : Subgroup G} (hH : H ≤ Gal k) {Rw : Rep N (Ql l)}
    (hRw : ∀ g ∈ Gal k, (Rw g).val = LinearMap.toMatrix b b ((TwistedGaloisOnFixedVectors X K g).restrict (hW g)))
    {r₀ : Rep N (Ol l)} (hIso : AutomorphyLiftingStatement.Iso (Gal k) Rw (gen r₀)) :
    IsSubquotientOfBaseChange H (X.ρ (N - 1)) (subgroupFixedVectors K (X.R (N - 1))) (gen r₀) := by
  obtain ⟨Y, hY⟩ := hIso
  let j₀ := (subgroupFixedVectors K (X.R (N - 1))).subtype.baseChange (Ql l)
  have hj : Function.Injective j₀ := by
    have : (j₀ : _ → _) = (subgroupFixedVectors K (X.R (N - 1))).subtype.lTensor (Ql l) := LinearMap.baseChange_eq_ltensor _
    rw [this]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  let e := Submodule.equivMapOfInjective j₀ hj W
  let π : W.map j₀ →ₗ[Ql l] (Fin N → Ql l) :=
    (Matrix.toLin' Y.val) ∘ₗ b.equivFun.toLinearMap ∘ₗ e.symm.toLinearMap
  have hkey : ∀ g ∈ Gal k, ∀ w', (X.ρ (N - 1) g).baseChange (Ql l) (j₀ w') = j₀ (TwistedGaloisOnFixedVectors X K g w') := fun g hg w' => by
    rw [twistedGaloisOnFixedVectors_of_mem X K hg]
    have h1 : (X.ρ (N - 1) g) ∘ₗ (subgroupFixedVectors K (X.R (N - 1))).subtype =
        (subgroupFixedVectors K (X.R (N - 1))).subtype ∘ₗ galoisRestrictFixedVectors K (pack_cg X (N - 1) hg) := rfl
    have h2 := congrArg (LinearMap.baseChange (Ql l)) h1
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h2
    exact LinearMap.congr_fun h2 w'
  refine ⟨W.map j₀, π, Submodule.map_le_iff_le_comap.2 fun x _ => LinearMap.mem_range_self _ x, ?_, ?_⟩
  · intro t
    refine ⟨e (b.equivFun.symm (Y⁻¹.val *ᵥ t)), ?_⟩
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  · intro g hg x
    have hgk := hH hg
    obtain ⟨w, rfl⟩ := e.surjective x
    have e1 : (X.ρ (N - 1) g).baseChange (Ql l) (e w : Ql l ⊗[ℚ_[l]] _) = j₀ (TwistedGaloisOnFixedVectors X K g w) :=
      hkey g hgk w
    have hm : (X.ρ (N - 1) g).baseChange (Ql l) (e w : Ql l ⊗[ℚ_[l]] _) ∈ W.map j₀ := by
      rw [e1]; exact ⟨_, hW g w w.2, rfl⟩
    refine ⟨hm, ?_⟩
    let w₂ : W := ⟨TwistedGaloisOnFixedVectors X K g w, hW g w w.2⟩
    have e2 : (⟨_, hm⟩ : W.map j₀) = e w₂ := Subtype.ext e1
    rw [e2]
    simp only [π, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Matrix.toLin'_apply]
    have e3 : b.equivFun w₂ = (Rw g).val *ᵥ b.equivFun w := by
      rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply, hRw g hgk]
      exact (LinearMap.toMatrix_mulVec_repr b b ((TwistedGaloisOnFixedVectors X K g).restrict (hW g)) w).symm
    have hconj : (gen r₀ g).val * Y.val = Y.val * (Rw g).val := by
      have h : gen r₀ g * Y = Y * Rw g := by rw [hY g hgk, inv_mul_cancel_right]
      exact congrArg Units.val h
    rw [e3, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hconj]

end TwistedShimuraCohomology.D

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraCohomology.TwistedSimilitudeGroup
open _root_.UnitarySimilitudeShimura
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup
export _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup (placesOverPrimesBelow_finite ex_prime Sm_sub_one_of_integral zO zO_apply_eq_ite zO_mul_zO_inv)
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {κ : Type} [Fintype κ] {E₀ : Fld}

namespace TwistedGoodPlaces
open _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup.GoodPlaces₂
export _root_.UnitarySimilitudeShimura.AdelicSimilitudeGroup.GoodPlaces₂ (ZZ finite_placesOneNotInLattice div_fin lat_of_nsmul Sm_zO_tmul_sub_one)


lemma cpt_int (e : Module.Basis κ k B) {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hc : IsCompact (K : Set (TwistedUnitarySimilitudeGroup B C))) :
    ∃ M : ℕ, 0 < M ∧ ∀ δ ∈ K, ∀ u : Pl k, (M : 𝓞 k) ∉ u.asIdeal →
      pr B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val ∈ localBasisLattice e u := by
  have hcont : Continuous fun x : TwistedUnitarySimilitudeGroup B C => (x.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val :=
    Units.continuous_val.comp continuous_subtype_val
  obtain ⟨M, hM, hM'⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e (hc.image hcont)
  refine ⟨M, hM, fun δ hδ u hu => lat_of_nsmul e hu ?_⟩
  have := (HeckeEigenvectors.mem_adelicLattice_iff₂ e).1 (hM' _ ⟨δ, hδ, rfl⟩) u
  rwa [map_nsmul] at this




lemma Sm_sub_one_of_integral_twisted (e : Module.Basis κ k B) (F : Finset (Pl k)) {w : Pl k} (g : GAt C) (hg : g ∈ Gvt C w)
    (h0 : (1 : LocalAlgebraAt B w) ∈ localBasisLattice e w) (h1 : pr B w g.1.1 ∈ localBasisLattice e w) (h2 : pr B w (g⁻¹).1.1 ∈ localBasisLattice e w)
    (hwF : w ∉ F) (hcF : conjPlace k w ∉ F)
    (he : ∀ i, (1 : Ew k (conjPlace k w)) ⊗ₜ[k] st C (e i) ∈ localBasisLattice e (conjPlace k w)) : IsIntegralVanishingOn e F (g.1.1 - 1) :=
  @Sm_sub_one_of_integral k _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ C κ _ e F w g hg h0 h1 h2 hwF hcF he

theorem good_one (e : Module.Basis κ k B) {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (ho : IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C)))
    (hc : IsCompact (K : Set (TwistedUnitarySimilitudeGroup B C))) : ∃ R : Finset (Pl k), ∀ w ∉ R, SplitE E₀ w →
      (∀ i, (1 : Ew k (conjPlace k w)) ⊗ₜ[k] star (e i) ∈ localBasisLattice e (conjPlace k w)) →
      ∀ ψ : Spl B N w, ordOf B ψ = localBasisLattice e w → GoodAt E₀ K ψ := by
  obtain ⟨M, hM, hM'⟩ := cpt_int e hc
  obtain ⟨F, hF⟩ := mem_openSubgroup_of_sub_one_small e K ho
  have hfin : ((F : Set (Pl k)) ∪ ZZ e).Finite := F.finite_toSet.union (finite_placesOneNotInLattice e)
  have hZ : (⋃ i, {u : Pl k | (1 : Ew k u) ⊗ₜ[k] st C (e i) ∉ localBasisLattice e u}).Finite :=
    Set.finite_iUnion fun i => lat_ae e _
  refine ⟨(div_fin (k := k) hM).toFinset ∪ (placesOverPrimesBelow_finite hfin).toFinset ∪ (finite_placesOneNotInLattice e).toFinset ∪ F ∪
    F.image (conjPlace k) ∪ hZ.toFinset.image (conjPlace k), fun w hw _ _ ψ hψ => ?_⟩
  rw [Finset.mem_union, not_or] at hw
  obtain ⟨hw, w6⟩ := hw
  simp only [Finset.mem_union, not_or, Finset.mem_image, Set.Finite.mem_toFinset, not_exists, not_and] at hw
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := hw
  have hcF : conjPlace k w ∉ F := fun h => w5 _ h (cPl_cPl w)
  have he' : ∀ i, (1 : Ew k (conjPlace k w)) ⊗ₜ[k] st C (e i) ∈ localBasisLattice e (conjPlace k w) := fun i => by
    by_contra h
    exact w6 (Finset.mem_image.2 ⟨conjPlace k w, hZ.mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, h⟩), cPl_cPl w⟩)
  have h0 : (1 : LocalAlgebraAt B w) ∈ localBasisLattice e w := by
    have : (1 : Ew k w) ⊗ₜ[k] (1 : B) ∈ localBasisLattice e w := not_not.1 w3
    rwa [← Algebra.TensorProduct.one_def] at this
  refine ⟨fun δ hδ i j => ?_, ?_, ?_⟩
  · have : pr B w (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val ∈ ordOf B ψ := hψ.symm ▸ hM' δ hδ w w1
    exact this i j
  · rintro δ ⟨g, hg, hgd⟩ i1 i2
    have e1 : (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = g.1.1 := by rw [hgd]
    have e2 : ((δ⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (g⁻¹).1.1 := by
      show ((δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)⁻¹).val = ((g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)⁻¹).val
      rw [hgd]
    have p1 : pr B w g.1.1 ∈ localBasisLattice e w := by
      have : pr B w g.1.1 ∈ ordOf B ψ := by rw [← e1]; exact fun i j => i1 i j
      rw [hψ] at this; exact this
    have p2 : pr B w (g⁻¹).1.1 ∈ localBasisLattice e w := by
      have : pr B w (g⁻¹).1.1 ∈ ordOf B ψ := by rw [← e2]; exact fun i j => i2 i j
      rw [hψ] at this; exact this
    refine hF δ ?_ ?_
    · rw [e1]; exact Sm_sub_one_of_integral_twisted e F g hg h0 p1 p2 w4 hcF he'
    · have : ((δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)⁻¹).val = (g⁻¹).1.1 := e2
      rw [this]
      exact Sm_sub_one_of_integral_twisted e F g⁻¹ (inv_mem hg) h0 p2 (by rwa [inv_inv]) w4 hcF he'
  · rintro a δ hv ⟨z, hz, hzu⟩
    have ha : a ≠ 0 := by
      rintro rfl
      simp at hv
    obtain ⟨p, hp, hpw⟩ := ex_prime w
    have ez : z = zO E₀ w hp hpw a := FiniteAdeleRing.ext _ fun u => by rw [hzu, zO_apply_eq_ite]; rfl
    have hv' : Valued.v (((a⁻¹ : ℚ) : Ew k w)) = 1 := by
      rw [Rat.cast_inv, map_inv₀, hv, inv_one]
    have hinv : ((δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B)⁻¹).val = zO E₀ w hp hpw a⁻¹ ⊗ₜ[k] (1 : B) := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hz, ez, Algebra.TensorProduct.tmul_mul_tmul, mul_one, zO_mul_zO_inv w hp hpw ha]
      rfl
    refine hF δ ?_ ?_
    · rw [hz, ez]; exact Sm_zO_tmul_sub_one e F hp hpw w2 hv
    · rw [hinv]; exact Sm_zO_tmul_sub_one e F hp hpw w2 hv'

end TwistedGoodPlaces

theorem good {S : Finset (Pl k)} (h : Hyp k E₀ B N C S) (K K' : Subgroup (TwistedUnitarySimilitudeGroup B C))
    (ho : IsOpen (K : Set (TwistedUnitarySimilitudeGroup B C))) (hc : IsCompact (K : Set (TwistedUnitarySimilitudeGroup B C)))
    (ho' : IsOpen (K' : Set (TwistedUnitarySimilitudeGroup B C))) (hc' : IsCompact (K' : Set (TwistedUnitarySimilitudeGroup B C))) :
    ∃ R : Finset (Pl k), ∀ w ∉ R, SplitE E₀ w → ∃ ψ : Spl B N w, GoodAt E₀ K ψ ∧ GoodAt E₀ K' ψ := by
  have hn : 0 < N := by have := h.one; omega
  let e := Module.finBasisOfFinrankEq k B h.dat.dim
  obtain ⟨T₀, hT₀, hg⟩ := good_ae (B := B) (n := N) hn e
  obtain ⟨R₁, h₁⟩ := TwistedGoodPlaces.good_one (E₀ := E₀) (N := N) e ho hc
  obtain ⟨R₂, h₂⟩ := TwistedGoodPlaces.good_one (E₀ := E₀) (N := N) e ho' hc'
  refine ⟨R₁ ∪ R₂ ∪ S ∪ hT₀.toFinset ∪ hT₀.toFinset.image (conjPlace k), fun w hw hs => ?_⟩
  simp only [Finset.mem_union, not_or, Finset.mem_image, Set.Finite.mem_toFinset, not_exists, not_and] at hw
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, w5⟩ := hw
  have w5' : conjPlace k w ∉ T₀ := fun h => w5 _ h (cPl_cPl w)
  obtain ⟨ψ, hψ⟩ := (hg w w4).2 (h.dat.split w w3).some
  exact ⟨ψ, h₁ w w1 hs (hg _ w5').1 ψ hψ, h₂ w w2 hs (hg _ w5').1 ψ hψ⟩
end TwistedShimuraCohomology.TwistedSimilitudeGroup

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (GLw KOs hk)
namespace TwistedParahoricLevel
open _root_.UnitarySimilitudeShimura.Cg
export _root_.UnitarySimilitudeShimura.Cg (SplitProductSubgroup IsCommutingSplitting dec_rest)
open ParahoricTrace₂
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w} [NeZero N]
  (J : PointReduction₂.Inc (C := C) ψ)
include J

theorem sdJ : IsCommutingSplitting (cwG ψ) J.ι := ⟨J.localComponentGL_inclusion, J.comm⟩

theorem parabolicLevel_eq {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (hK : GoodAt E₀ K ψ) : TwistedLineStabiliser K ψ = SplitProductSubgroup (sdJ J) (KPw w N) K := by
  refine le_antisymm ((Subgroup.closure_le _).2 fun δ hδ => ⟨?_, ?_⟩) fun δ hδ => ?_
  · rw [mem_localParahoric_iff]
    exact ⟨J.w_K hK hδ.1, fun i hi => hδ.2 i hi⟩
  · exact J.rest_K hK hδ.1
  · rw [dec_rest (p := cwG ψ) (a := J.ι) δ]
    refine mul_mem (Subgroup.subset_closure ⟨J.ι_K hK (mem_localParahoric_iff.1 hδ.1).1, fun i hi => ?_⟩)
      (Subgroup.subset_closure ⟨hδ.2, fun i hi => ?_⟩)
    · rw [← PointReduction₂.localComponentGL_val, J.localComponentGL_inclusion]; exact (mem_localParahoric_iff.1 hδ.1).2 i hi
    · rw [← PointReduction₂.localComponentGL_val, (sdJ J).p_rest, Units.val_one, Matrix.one_apply_ne hi, map_zero]; exact zero_lt_one

theorem inclusion_mem_levi {g : GLw w N} (hg : g ∈ Mw w N) : J.ι g ∈ MM (C := C) ψ := by
  rw [J.inclusion_mem_levi_iff]
  exact ⟨fun i hi => ((mem_localLevi_iff.1 hg) i hi).1, fun j hj => ((mem_localLevi_iff.1 hg) j hj).2⟩

theorem mem_levi_of_localComponent_eq_one {δ : TwistedUnitarySimilitudeGroup B C} (h : cwG ψ δ = 1) : δ ∈ MM (C := C) ψ := by
  rw [J.mem_levi_iff₂, ← PointReduction₂.localComponentGL_val, h, Units.val_one]; exact B1.bd_one

theorem localComponent_mem_localLevi {δ : TwistedUnitarySimilitudeGroup B C} (h : δ ∈ MM (C := C) ψ) : cwG ψ δ ∈ Mw w N := by
  rw [J.mem_levi_iff₂] at h
  exact mem_localLevi_iff.2 fun i hi => ⟨h.1 i hi, h.2 i hi⟩

theorem isUni_iff {n : TwistedUnitarySimilitudeGroup B C} : IsUni ψ n ↔ n = J.ι (cwG ψ n) ∧ IsUniW w N (cwG ψ n) :=
  ⟨fun h => ⟨J.isTwistedLocalAtPlace_iff.1 h.1, h.2⟩, fun h => ⟨J.isTwistedLocalAtPlace_iff.2 h.1, h.2⟩⟩

theorem constantTerm_slice {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (SK : LocalHeckeLift.Sp (cwG ψ) J.ι K (KOs w N)) {φ : TwistedUnitarySimilitudeGroup B C → ℤ}
    (hφ : ∀ g, ∀ k ∈ K, φ (g * k) = φ g) (m : MM (C := C) ψ) {h : GLw w N} {l : TwistedUnitarySimilitudeGroup B C} (hl : cwG ψ l = 1)
    (e : m.1 = J.ι h * l) : ct K ψ φ m = ctW w N (fun g => φ (J.ι g * l)) h := by
  unfold ct ctW
  set G : TwistedUnitarySimilitudeGroup B C → ℤ := fun g => if ∃ n, IsUni ψ n ∧ ((n * m.1 : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = (g : TwistedUnitarySimilitudeGroup B C ⧸ K)
    then φ g else 0
  have h1 : ∀ δ : TwistedUnitarySimilitudeGroup B C ⧸ K, (if ∃ n, IsUni ψ n ∧ ((n * m.1 : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = δ then φ δ.out else 0)
      = G δ.out := fun δ => by simp only [G, QuotientGroup.out_eq']
  have hGr : ∀ g, ∀ k ∈ K, G (g * k) = G g := fun g k hk => by
    simp only [G, QuotientGroup.mk_mul_of_mem g hk, hφ g k hk]
  have hGs : ∀ g, G g ≠ 0 → ∃ h', ∃ k ∈ K, g = J.ι h' * l * k := by
    intro g hg
    have hne : ∃ n, IsUni ψ n ∧ ((n * m.1 : TwistedUnitarySimilitudeGroup B C) : TwistedUnitarySimilitudeGroup B C ⧸ K) = (g : TwistedUnitarySimilitudeGroup B C ⧸ K) := by
      by_contra x; exact hg (if_neg x)
    obtain ⟨n, hn, he⟩ := hne
    rw [QuotientGroup.eq] at he
    refine ⟨cwG ψ n * h, _, he, ?_⟩
    rw [map_mul, ← ((isUni_iff J).1 hn).1, mul_assoc n, ← e]
    group
  rw [finsum_congr h1, SK.sum_sl hl G hGr hGs]
  refine finsum_congr fun η => ?_
  simp only [G]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨n, hn, he⟩
    refine ⟨cwG ψ n, ((isUni_iff J).1 hn).2, ?_⟩
    have e2 : n * m.1 = J.ι (cwG ψ n * h) * l := by
      rw [e, map_mul, ← ((isUni_iff J).1 hn).1, mul_assoc]
    rw [e2] at he
    have := SK.mk_eq hl he
    rwa [QuotientGroup.out_eq'] at this
  · rintro ⟨nw, hn, he⟩
    refine ⟨J.ι nw, (isUni_iff J).2 ⟨by rw [J.localComponentGL_inclusion], by rw [J.localComponentGL_inclusion]; exact hn⟩, ?_⟩
    rw [e, ← mul_assoc, ← map_mul, ← SK.sl_mk hl, he]
    rfl
end TwistedParahoricLevel
end TwistedShimuraCohomology

end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
noncomputable section
namespace TwistedShimuraCohomology
open _root_.UnitarySimilitudeShimura
export _root_.UnitarySimilitudeShimura (HFn KOs SP)
namespace TwistedParahoricLevel
open _root_.UnitarySimilitudeShimura.Cg
open ParahoricTrace₂
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdelicConjHermitianUnit k B} {w : Pl k} {ψ : Spl B N w} [NeZero N]
  (J : PointReduction₂.Inc (C := C) ψ)
include J

theorem localComponent_eq_one_of_oppositeCentral {E₀ : Fld} {q : ℚ} {c : TwistedUnitarySimilitudeGroup B C} (h : IsTwistedOppositeCentral E₀ w q c) : cwG ψ c = 1 :=
  Units.ext (by rw [PointReduction₂.localComponentGL_val]; exact PointReduction₂.localMatrix_eq_one_of_oppositeCentral h)

theorem u_dec {E₀ : Fld} {r : ℕ} {u : MM (C := C) ψ} {c : TwistedUnitarySimilitudeGroup B C} (hu : IsTwistedUOperatorElement ψ E₀ r u c) :
    u.1 = J.ι (cwG ψ u.1) * c := by
  have h := J.isTwistedLocalAtPlace_iff.1 hu.2.1
  rw [map_mul, map_inv, localComponent_eq_one_of_oppositeCentral J hu.1, inv_one, mul_one] at h
  exact eq_mul_of_mul_inv_eq h

theorem isDiagFirstEntryValuation_of {E₀ : Fld} {r : ℕ} {u : MM (C := C) ψ} {c : TwistedUnitarySimilitudeGroup B C} (hu : IsTwistedUOperatorElement ψ E₀ r u c) :
    IsDiagFirstEntryValuation w N r (cwG ψ u.1) := ⟨localComponent_mem_localLevi J u.2, hu.2.2.1, hu.2.2.2⟩

theorem heckeFunction_central_mul {K' : Subgroup (TwistedUnitarySimilitudeGroup B C)} {F : TwistedUnitarySimilitudeGroup B C → ℤ} (hF : HFn K' F) {c : TwistedUnitarySimilitudeGroup B C}
    (hcz : c ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C)) : HFn K' fun g => F (c * g) := by
  have hc : ∀ g, g * c = c * g := fun g => Subgroup.mem_center_iff.1 hcz g
  refine ⟨fun x hx g => ⟨?_, ?_⟩, ?_⟩
  · show F (c * (x * g)) = F (c * g)
    rw [← mul_assoc, ← hc, mul_assoc, (hF.1 x hx _).1]
  · show F (c * (g * x)) = F (c * g)
    rw [← mul_assoc, (hF.1 x hx _).2]
  · refine (hF.2.preimage (MulAction.injective c).injOn).subset fun δ hδ => ?_
    show F (c • δ).out ≠ 0
    rw [Hk.smul_out, LocalHeckeLift.out_r (fun g x hx => (hF.1 x hx g).2)]
    exact hδ

theorem ext_slice {E₀ : Fld} {K : Subgroup (TwistedUnitarySimilitudeGroup B C)} (SK : LocalHeckeLift.Sp (cwG ψ) J.ι K (KOs w N))
    (SP : LocalHeckeLift.Sp (cwG ψ) J.ι (TwistedLineStabiliser K ψ) (KPw w N)) {T : TwistedUnitarySimilitudeGroup B C → ℤ} (hT : ∀ g, ∀ k ∈ K, T (g * k) = T g) {r : ℕ}
    {u : MM (C := C) ψ} {c : TwistedUnitarySimilitudeGroup B C} (hu : IsTwistedUOperatorElement ψ E₀ r u c) (hcz : c ∈ Subgroup.center (TwistedUnitarySimilitudeGroup B C))
    {F : TwistedUnitarySimilitudeGroup B C → ℤ} (hF : Ext K ψ (fun m => ct K ψ T (m * u⁻¹)) F) {l : TwistedUnitarySimilitudeGroup B C} (hl : cwG ψ l = 1) :
    IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N (fun g => T (J.ι g * l)) (m.1 * (cwG ψ u.1)⁻¹)) (fun h => F (c * (J.ι h * l))) := by
  have hc1 := localComponent_eq_one_of_oppositeCentral J hu.1
  have hc : ∀ g, g * c = c * g := fun g => Subgroup.mem_center_iff.1 hcz g
  have hcM : c ∈ MM (C := C) ψ := mem_levi_of_localComponent_eq_one J hc1
  have hlM : l ∈ MM (C := C) ψ := mem_levi_of_localComponent_eq_one J hl
  set uw := cwG ψ u.1
  have hu' := u_dec J hu
  set fg : MM (C := C) ψ → ℤ := fun m => ct K ψ T (m * u⁻¹)
  let Mm : Mw w N → MM (C := C) ψ := fun m => ⟨c * (J.ι m.1 * l), mul_mem hcM (mul_mem (inclusion_mem_levi J m.2) hlM)⟩
  have hcw : ∀ m : Mw w N, cwG ψ (Mm m).1 = m.1 := fun m => by
    show cwG ψ (c * (J.ι m.1 * l)) = m.1
    rw [map_mul, map_mul, hc1, J.localComponentGL_inclusion, hl, one_mul, mul_one]
  have key : ∀ m : Mw w N, ctW w N (fun g => T (J.ι g * l)) (m.1 * uw⁻¹) = fg (Mm m) := by
    intro m
    refine (constantTerm_slice J SK hT (Mm m * u⁻¹) hl ?_).symm
    show c * (J.ι m.1 * l) * u.1⁻¹ = _
    have h2 : l * (J.ι uw)⁻¹ = (J.ι uw)⁻¹ * l := by rw [← map_inv]; exact (J.comm _ l hl).eq.symm
    rw [hu', mul_inv_rev, ← hc (J.ι m.1 * l), map_mul, map_inv]
    calc J.ι m.1 * l * c * (c⁻¹ * (J.ι uw)⁻¹) = J.ι m.1 * (l * (J.ι uw)⁻¹) := by group
      _ = _ := by rw [h2]; group
  have hfr : ∀ g, ∀ x ∈ K.subgroupOf (MM (C := C) ψ), fg (g * x) = fg g := fun g x hx => (hF.hf.1 x hx g).2
  have hMl : ∀ x : Mw w N, ∀ m : Mw w N, Mm (x * m) = ⟨J.ι x.1, inclusion_mem_levi J x.2⟩ * Mm m := fun x m =>
    Subtype.ext (by
      show c * (J.ι (x.1 * m.1) * l) = J.ι x.1 * (c * (J.ι m.1 * l))
      rw [map_mul, mul_assoc (J.ι x.1), ← mul_assoc c, ← hc (J.ι x.1), mul_assoc])
  have hMr : ∀ x : Mw w N, ∀ m : Mw w N, Mm (m * x) = Mm m * ⟨J.ι x.1, inclusion_mem_levi J x.2⟩ := fun x m =>
    Subtype.ext (by
      show c * (J.ι (m.1 * x.1) * l) = c * (J.ι m.1 * l) * J.ι x.1
      rw [map_mul, mul_assoc (J.ι m.1), (J.comm x.1 l hl).eq]; group)
  have hKx : ∀ x ∈ (KOs w N).subgroupOf (Mw w N), (⟨J.ι x.1, inclusion_mem_levi J x.2⟩ : MM (C := C) ψ) ∈
      K.subgroupOf (MM (C := C) ψ) := fun x hx => Subgroup.mem_subgroupOf.2 (SK.aK _ (Subgroup.mem_subgroupOf.1 hx))
  refine ⟨⟨fun x hx m => ⟨?_, ?_⟩, ?_⟩, fun m hm => ?_, SP.heckeFunction_slice (heckeFunction_central_mul J hF.hF hcz) hl,
    fun m hm => ?_, fun g hg => ?_⟩
  · show ctW w N _ ((x * m).1 * uw⁻¹) = ctW w N _ (m.1 * uw⁻¹)
    rw [key, key, hMl, (hF.hf.1 _ (hKx x hx) _).1]
  · show ctW w N _ ((m * x).1 * uw⁻¹) = ctW w N _ (m.1 * uw⁻¹)
    rw [key, key, hMr, hfr _ _ (hKx x hx)]
  ·
    let Φ : Mw w N ⧸ (KOs w N).subgroupOf (Mw w N) → MM (C := C) ψ ⧸ K.subgroupOf (MM (C := C) ψ) :=
      fun η => ((Mm η.out : MM (C := C) ψ) : MM (C := C) ψ ⧸ K.subgroupOf (MM (C := C) ψ))
    have hΦ : Function.Injective Φ := by
      intro η η' e
      simp only [Φ] at e
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at e
      have e2 : (((Mm η.out)⁻¹ * Mm η'.out : MM (C := C) ψ) : TwistedUnitarySimilitudeGroup B C) = J.ι (η.out.1⁻¹ * η'.out.1) := by
        show (c * (J.ι η.out.1 * l))⁻¹ * (c * (J.ι η'.out.1 * l)) = _
        have h3 : (c * (J.ι η.out.1 * l))⁻¹ * (c * (J.ι η'.out.1 * l)) = l⁻¹ * (J.ι (η.out.1⁻¹ * η'.out.1) * l) := by
          rw [map_mul, map_inv]; group
        rw [h3, (J.comm _ l hl).eq, inv_mul_cancel_left]
      rw [e2] at e
      have e3 := SK.pK _ e
      rw [J.localComponentGL_inclusion] at e3
      rw [← QuotientGroup.out_eq' η, ← QuotientGroup.out_eq' η', QuotientGroup.eq, Subgroup.mem_subgroupOf]
      exact e3
    refine (hF.hf.2.preimage hΦ.injOn).subset fun η hη => ?_
    have hη' : ctW w N (fun g => T (J.ι g * l)) (η.out.1 * uw⁻¹) ≠ 0 := hη
    show fg (Φ η).out ≠ 0
    rw [LocalHeckeLift.out_r hfr, ← key]; exact hη'
  ·
    have hm' : ctW w N (fun g => T (J.ι g * l)) (m.1 * uw⁻¹) ≠ 0 := hm
    rw [key] at hm'
    have hs := hF.sl _ hm'
    refine ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
    · have := hs.1 i hi; rwa [← PointReduction₂.localComponentGL_val, hcw] at this
    · have := hs.2 i j hi hj; rwa [← PointReduction₂.localComponentGL_val, hcw] at this
  · show F (c * (J.ι m.1 * l)) = ctW w N _ (m.1 * uw⁻¹)
    rw [key]
    refine hF.res (Mm m) ⟨fun i hi => ?_, fun i j hi hj => ?_⟩
    · rw [← PointReduction₂.localComponentGL_val, hcw]; exact hm.1 i hi
    · rw [← PointReduction₂.localComponentGL_val, hcw]; exact hm.2 i j hi hj
  · obtain ⟨α', hα', β', hβ', m', hm', e'⟩ := hF.supp _ hg
    refine ⟨cwG ψ α', SP.pK _ hα', cwG ψ β', SP.pK _ hβ', ⟨cwG ψ m'.1, localComponent_mem_localLevi J m'.2⟩,
      ⟨fun i hi => ?_, fun i j hi hj => ?_⟩, ?_⟩
    · rw [PointReduction₂.localComponentGL_val]; exact hm'.1 i hi
    · rw [PointReduction₂.localComponentGL_val]; exact hm'.2 i j hi hj
    · have := congrArg (cwG ψ) e'
      rw [map_mul, map_mul, map_mul, map_mul, hc1, J.localComponentGL_inclusion, hl, one_mul, mul_one] at this
      exact this
end TwistedParahoricLevel
end TwistedShimuraCohomology

end
end
end HilbertGaloisRepresentation
end
end
