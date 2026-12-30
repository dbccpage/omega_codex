import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.UnitaryQuotient
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.SphericalHeckeOperators
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.ComplexParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.ConjugateSelfDualWeight
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
section
open scoped Matrix
set_option linter.unusedSectionVars false
noncomputable section
section
open NumberField IsDedekindDomain Polynomial
open scoped Classical
namespace TotallyRealModularity.ChebotarevDegreeOne₃
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL UnitarySimilitudeShimura.FromSplitPrimes

theorem chebotarevDegreeOne_aux : ChebotarevDegreeOne₂ := by
  intro K N hKN hN g hg B
  have hc : Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  have fK : FiniteDimensional ℚ K := Module.Finite.of_injective (IntermediateField.inclusion hKN).toLinearMap (IntermediateField.inclusion hKN).toRingHom.injective
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := fK }
  obtain ⟨M, c1, c2, c3, -⟩ := exists_normal' hN
  have := c1
  obtain ⟨P, p1, p2, p2', φ, p3, p4⟩ := hc ⊥ M c1 (c3.over bot_le) g (AutomorphicTensorProduct.mem_Gal_bot _)
    (B.filter Nat.Prime) (by simp)
  have := p1
  have : NumberField (⊥ : Fld) := CharactersWithLocalConditions.nf ⊥
  have kM : K ≤ M := hKN.trans c2
  have hφ : φ ∈ Gal K := by
    have := inv_mem ((mul_mem_cancel_right hg).1 (Gal_anti kM p4))
    simpa using this
  have hD : Dec P ≤ Gal K := fun g' hg' => by
    obtain ⟨j, i, hi, n, hn, rfl⟩ := CharactersWithLocalConditions.cyc M bot_le p3 (AutomorphicTensorProduct.mem_Gal_bot g') hg'
    exact mul_mem (mul_mem (pow_mem hφ j) (Gal_anti kM (p2' hi))) (Gal_anti kM hn)
  have F := ((frob_iff (k := ⊥) (k' := K) bot_le p1 fun x hx => hD hx.1).2 φ).2 p3
  exact ⟨P, p1, fun p a b => p2 p (by simp [a, b]), hD,
    fun x hx => Gal_anti c2 (p2' ⟨hx, AutomorphicTensorProduct.mem_Gal_bot x⟩), φ, F, Gal_anti c2 p4⟩
end TotallyRealModularity.ChebotarevDegreeOne₃
end

namespace TotallyRealModularity.ChebotarevDegreeOne₃
open CharactersWithLocalConditions AutomorphyLiftingStatement

section
variable {A : Type} [Field A] [IsAlgClosed A] {H : Subgroup G} {r : Rep 2 A}

lemma tr_comm (hr : IsHom H r) (a b : G → A) (ha : IsHom H a) (hb : IsHom H b)
    (ht : ∀ g ∈ H, (r g).val.trace = a g + b g) {x y g : G} (hx : x ∈ H) (hy : y ∈ H) (hg : g ∈ H) :
    ((r g).val * ((r x).val * (r y).val - (r y).val * (r x).val)).trace = 0 := by
  have e1 : (r g).val * ((r x).val * (r y).val) = (r (g * (x * y))).val := by
    rw [hr _ hg _ (H.mul_mem hx hy), hr _ hx _ hy]; rfl
  have e2 : (r g).val * ((r y).val * (r x).val) = (r (g * (y * x))).val := by
    rw [hr _ hg _ (H.mul_mem hy hx), hr _ hy _ hx]; rfl
  rw [mul_sub, Matrix.trace_sub, e1, e2, ht _ (H.mul_mem hg (H.mul_mem hx hy)),
    ht _ (H.mul_mem hg (H.mul_mem hy hx)), ha _ hg _ (H.mul_mem hx hy), ha _ hx _ hy,
    ha _ hg _ (H.mul_mem hy hx), ha _ hy _ hx, hb _ hg _ (H.mul_mem hx hy), hb _ hx _ hy,
    hb _ hg _ (H.mul_mem hy hx), hb _ hy _ hx]
  ring

lemma eq_zero_of_tr {D : Matrix (Fin 2) (Fin 2) A}
    (h : ∀ M : Matrix (Fin 2) (Fin 2) A, (M * D).trace = 0) : D = 0 := by
  ext i j
  have := h (Matrix.single j i 1)
  fin_cases i <;> fin_cases j <;> simpa [Matrix.trace, Matrix.mul_apply, Matrix.single_apply] using this

theorem not_irr (hr : IsHom H r) (h : Irr H r) (a b : G → A) (ha : IsHom H a) (hb : IsHom H b)
    (ht : ∀ g ∈ H, (r g).val.trace = a g + b g) : False := by
  have S := burnside two_pos hr h
  have c1 : ∀ x ∈ H, ∀ y ∈ H, (r x).val * (r y).val = (r y).val * (r x).val := fun x hx y hy => by
    refine sub_eq_zero.1 (eq_zero_of_tr fun M => ?_)
    have hM : M ∈ Submodule.span A ((fun g => (r g).val) '' (H : Set G)) := S ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun M _ => (M * ((r x).val * (r y).val - (r y).val * (r x).val)).trace = 0)
      ?_ (by simp) (fun _ _ _ _ p q => by rw [add_mul, Matrix.trace_add, p, q, add_zero])
      (fun c _ _ p => by rw [Matrix.smul_mul, Matrix.trace_smul, p, smul_zero]) hM
    rintro _ ⟨g, hg, rfl⟩
    exact tr_comm hr a b ha hb ht hx hy hg
  have c2 : ∀ y ∈ H, ∀ M : Matrix (Fin 2) (Fin 2) A, M * (r y).val = (r y).val * M := fun y hy M => by
    have hM : M ∈ Submodule.span A ((fun g => (r g).val) '' (H : Set G)) := S ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun M _ => M * (r y).val = (r y).val * M)
      ?_ (by simp) (fun _ _ _ _ p q => by rw [add_mul, mul_add, p, q])
      (fun c _ _ p => by rw [Matrix.smul_mul, Matrix.mul_smul, p]) hM
    rintro _ ⟨g, hg, rfl⟩
    exact c1 g hg y hy
  have c3 : ∀ M N : Matrix (Fin 2) (Fin 2) A, M * N = N * M := fun M N => by
    have hN : N ∈ Submodule.span A ((fun g => (r g).val) '' (H : Set G)) := S ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun N _ => M * N = N * M)
      ?_ (by simp) (fun _ _ _ _ p q => by rw [add_mul, mul_add, p, q])
      (fun c _ _ p => by rw [Matrix.smul_mul, Matrix.mul_smul, p]) hN
    rintro _ ⟨g, hg, rfl⟩
    exact c2 g hg M
  have := congrFun (congrFun (c3 (Matrix.single 0 1 1) (Matrix.single 1 0 1)) 0) 0
  simp [Matrix.mul_apply, Matrix.single_apply] at this
end
end TotallyRealModularity.ChebotarevDegreeOne₃
end
end
section
open NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.Ch
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open LocalCoefficients.Lift (archimedeanComponentAt_eq_embedding zpow_mul_uC_zpow_eq_chC ite_one_zpow)
variable {M : Type} [Field M] [NumberField M]

theorem algebraicCharacter_apply_iE {η : Hecke M} {a : (M →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η a) (φ : M →+* ℂ) (z : ℂˣ) :
    (η.χ (iE φ z) : ℂ) = chC (-a φ - -a (conjugation₂ φ)) ((((-a φ : ℤ) : ℂ) + (-a (conjugation₂ φ) : ℤ)) / 2) z := by
  rw [← zpow_mul_uC_zpow_eq_chC (-a φ) (-a (conjugation₂ φ)), h _ (iE_snd_eq_one φ z) fun w => ?_]
  · simp only [archimedeanComponentAt_eq_embedding, embeddingComponent_iE, mul_zpow, Finset.prod_mul_distrib, ite_one_zpow,
      Finset.prod_ite_eq', Finset.mem_univ, if_true]
  · rcases emb_tri φ with ⟨w', rfl⟩ | ⟨w', rfl⟩ | ⟨w', rfl⟩
    · rw [iE, embeddingCases_real]
      by_cases e : w = w'
      · subst e; simp [iR]
      · simp [iR, e]
    · rw [iE, embeddingCases_complex]; simp [iC]
    · rw [iE, embeddingCases_conj]; simp [iC]

theorem abI_iE_eq_norm_sq (φ : M →+* ℂ) (z : ℂˣ) : abI (iE φ z) = ‖(z : ℂ)‖ ^ 2 := by
  have h := algebraicCharacter_apply_iE (LocalCoefficients.Gal.alg_norm M 1) φ z
  have h1 : ((Hecke.abs M ((1 : ℤ) : ℂ)).χ (iE φ z) : ℂ) = (abI (iE φ z) : ℂ) := by
    show ((abI (iE φ z) : ℝ) : ℂ) ^ (((1 : ℤ) : ℂ)) = _
    simp
  rw [h1] at h
  have h2 : chC (- -1 - - -1) ((((- -1 : ℤ) : ℂ) + (- -1 : ℤ)) / 2) (z : ℂ) = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    simp [chC]
  exact Complex.ofReal_injective (h.trans h2)

def hf (η : Hecke M) : Hecke M := η.mul (Hecke.abs M (1 / 2))

theorem hf_apply_iE {η : Hecke M} {a : (M →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η a) (hp : ∀ τ, a τ + a (conjugation₂ τ) = 1)
    (φ : M →+* ℂ) (z : ℂˣ) : ((hf η).χ (iE φ z) : ℂ) = chC (a (conjugation₂ φ) - a φ) 0 z := by
  have e : ((hf η).χ (iE φ z) : ℂ) = (η.χ (iE φ z) : ℂ) * ((abI (iE φ z) : ℝ) : ℂ) ^ (1 / 2 : ℂ) := rfl
  have n0 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simp
  have p := hp φ
  have c : (((-a φ : ℤ) : ℂ) + (-a (conjugation₂ φ) : ℤ)) / 2 = -1 / 2 := by
    have : ((a φ : ℂ) + a (conjugation₂ φ)) = 1 := by exact_mod_cast p
    push_cast; linear_combination -this / 2
  rw [e, algebraicCharacter_apply_iE h, abI_iE_eq_norm_sq, c, show -a φ - -a (conjugation₂ φ) = a (conjugation₂ φ) - a φ by ring]
  have s : ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ‖(z : ℂ)‖ := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (norm_nonneg _)]
  rw [s]
  simp only [chC, mul_zero, Complex.cpow_zero, mul_one, mul_assoc]
  rw [show (2 : ℂ) * (-1 / 2) = ((-1 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast, zpow_neg_one,
    inv_mul_cancel₀ n0, mul_one]

theorem hf_norm {η : Hecke M} {a : (M →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η a) (hp : ∀ τ, a τ + a (conjugation₂ τ) = 1) :
    ‖((hf η).χ (aI 1) : ℂ)‖ = 1 := by
  set x : IdeleGroup₃ M := aI 1 with hx
  have f2 : x.2 = 1 := rfl
  have f1 : ∀ w, 0 < (x.1.1 w : ℝ) := fun w => Real.exp_pos _
  set t : (M →+* ℂ) → ℝ := fun τ => ‖((R.archimedeanComponentAt τ x : ℂˣ) : ℂ)‖ with ht
  have t0 : ∀ τ, t τ ≠ 0 := fun τ => by simp [ht]
  have tc : ∀ τ, t (conjugation₂ τ) = t τ := fun τ => by
    simp only [ht, archimedeanComponentAt_eq_embedding, embeddingComponent_conj, unitsConj_val]; simp
  have e1 : ‖(η.χ x : ℂ)‖ = ∏ τ, t τ ^ (-a τ) := by
    rw [h x f2 f1]; simp [ht]
  have e2 : abI x = ∏ τ, t τ := by
    have := LocalCoefficients.Gal.alg_norm M 1 x f2 f1
    have h3 := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) this
    have h4 : ((Hecke.abs M ((1 : ℤ) : ℂ)).χ x : ℂ) = (abI x : ℂ) := by
      show ((abI x : ℝ) : ℂ) ^ (((1 : ℤ) : ℂ)) = _
      simp
    simp only [h4] at h3
    rw [Complex.norm_real, Real.norm_of_nonneg (ideleNorm_pos₂ x).le] at h3
    rw [h3]; simp [ht]
  have e3 : (∏ τ, t τ ^ (-a τ)) = ∏ τ, t τ ^ (-a (conjugation₂ τ)) := by
    refine (Equiv.prod_comp (Function.Involutive.toPerm conjugation₂ embeddingConj_embeddingConj) fun τ => t τ ^ (-a τ)).symm.trans ?_
    exact Finset.prod_congr rfl fun τ _ => by simp [tc]
  have e4 : ‖(η.χ x : ℂ)‖ ^ 2 * abI x = 1 := by
    have e6 : ‖(η.χ x : ℂ)‖ * ‖(η.χ x : ℂ)‖ * abI x = (∏ τ, t τ ^ (-a τ)) * (∏ τ, t τ ^ (-a (conjugation₂ τ))) * ∏ τ, t τ := by
      rw [← e3, ← e1, e2]
    rw [sq, e6, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun τ _ => ?_
    rw [← zpow_add₀ (t0 τ), ← zpow_add_one₀ (t0 τ)]
    have := hp τ
    rw [show -a τ + -a (conjugation₂ τ) + 1 = 0 by omega, zpow_zero]
  have e5 : ‖((hf η).χ x : ℂ)‖ ^ 2 = 1 := by
    have e : ((hf η).χ x : ℂ) = (η.χ x : ℂ) * ((abI x : ℝ) : ℂ) ^ (1 / 2 : ℂ) := rfl
    rw [e, norm_mul, mul_pow, ← e4]
    congr 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (ideleNorm_pos₂ x)]
    simp only [one_div, Complex.inv_re, Complex.re_ofNat, Complex.normSq_ofNat]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (ideleNorm_pos₂ x).le]
    norm_num
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e5

end TotallyRealModularity.Ch
end
end
section
open NumberField Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.ChebotarevDegreeOne₃
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp Hecke IsGaloisCharacterOfHecke CP pz antiholomorphicExponents rhoB)
open PolarisedDeformation (pt c1)
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem parC_twAbs₂ {n : ℕ} (π : Cusp K (Fin n)) (z : ℂ) (w : CP K) :
    (π.twAbs z).parC w = (π.parC w).map fun x => (x.1, x.2 + z) := by
  rw [Cusp.twAbs_eq, ((LocalCoefficients.locInf K n π).2 w).2.2.1 (Hecke.abs K z) 0 z fun y => by
    refine (AutomorphicTensorProduct.Sl.abs_det_complexPlace_cpow w z (Matrix.GeneralLinearGroup.scalar (Fin 1) y)).trans ?_
    simp]
  simp

def HasComplexParametersPlusMinusOne (π : Cusp K (Fin 1)) : Prop := ∀ w, ∀ x ∈ π.parC w, x = (1, 0) ∨ x = (-1, 0)

theorem inf_int [IsCMField K] {π : Cusp K (Fin 1)} (h : HasComplexParametersPlusMinusOne π) (τ : K →+* ℂ) :
    ∃ m : ℤ, (π.twAbs (-1 / 2)).inf τ = {-(m : ℂ)} := by
  have c : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  let w : CP K := ⟨_, c⟩
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 (BaseChangeAndInduction.Ar.card_complexParam LocalCoefficients.locInf π w)
  have e : (π.twAbs (-1 / 2)).parC w = {(x.1, x.2 + -1 / 2)} := by
    rw [parC_twAbs₂, hx]; simp
  have hx' := h w x (by simp [hx])
  rcases InfinitePlace.embedding_mk_eq τ with t | t
  · have := RankinSelbergTheory.UnitaryExponents.inf_emb (π.twAbs (-1 / 2)) w
    rw [show w.1.embedding = τ from t, e] at this
    rcases hx' with rfl | rfl
    · exact ⟨0, by rw [this]; simp [pz]; try norm_num⟩
    · exact ⟨1, by rw [this]; simp [pz]; try norm_num⟩
  · have := RankinSelbergTheory.UnitaryExponents.inf_conj (π.twAbs (-1 / 2)) w
    rw [show ComplexEmbedding.conjugate w.1.embedding = τ by (rw [show w.1.embedding = _ from t]; exact star_star τ), e] at this
    rcases hx' with rfl | rfl
    · exact ⟨1, by rw [this]; simp [antiholomorphicExponents]; try norm_num⟩
    · exact ⟨0, by rw [this]; simp [antiholomorphicExponents]; try norm_num⟩

theorem abs_unif (v : AutomorphicTensorProduct.Pl K) :
    (((Hecke.abs K (-1 / 2)).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = ((√(SymplecticTransfer.qv v : ℝ) : ℝ) : ℂ) := by
  rw [Hecke.loc_apply]
  show ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v _) : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = _
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le)]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.inv_rpow (SymplecticTransfer.residueCard_pos₃ v).le, ← Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ v).le]
  norm_num

theorem mul_unif (χ : Hecke K) (v : AutomorphicTensorProduct.Pl K) :
    (((χ.mul (Hecke.abs K (-1 / 2))).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = ((√(SymplecticTransfer.qv v : ℝ) : ℝ) : ℂ) * ((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) := by
  rw [LocalCoefficients.Lift.mul_loc, Units.val_mul, abs_unif, mul_comm]

theorem mul_unr {χ : Hecke K} {v : AutomorphicTensorProduct.Pl K} (u : χ.Unr v) : (χ.mul (Hecke.abs K (-1 / 2))).Unr v := fun x hx => by
  rw [LocalCoefficients.Lift.mul_loc, u x hx, one_mul, Hecke.loc_apply]
  apply Units.ext
  simp [Hecke.abs, Hecke.mk', AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, hx]

theorem nu_of [IsCMField K] (ι : Ql l ≃+* ℂ) {χ : Hecke K} (h : HasComplexParametersPlusMinusOne χ.cusp) :
    ∃ (a : (K →+* ℂ) → ℤ) (ν : G → (Ol l)ˣ), LocalCoefficients.IsRChar ι (χ.mul (Hecke.abs K (-1 / 2))) a ν := by
  have eη : χ.cusp.twAbs (-1 / 2) = (χ.mul (Hecke.abs K (-1 / 2))).cusp := by
    rw [Cusp.twAbs_eq, Hecke.cusp_tw]
    exact congrArg Hecke.cusp (Hecke.ext' fun _ => rfl)
  choose a ha using inf_int h
  have wt : (χ.mul (Hecke.abs K (-1 / 2))).cusp.Wt fun τ _ => a τ := fun τ => ⟨antitone_const, by
    rw [← eη, ha τ]; simp [rhoB]⟩
  have al := LocalCoefficients.alg_of_wt wt
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar (l := l) _ _ al ι
  exact ⟨_, ν, hν⟩

theorem frob_of (ι : Ql l ≃+* ℂ) {χ : Hecke K} {a} {ν : G → (Ol l)ˣ}
    (hν : LocalCoefficients.IsRChar ι (χ.mul (Hecke.abs K (-1 / 2))) a ν) : ∃ B : Finset ℕ, ∀ P hP, Off B P →
      ∃ α, AutomorphicTensorProduct.sat (χ.cusp.loc (pt K P hP).v) = {α} ∧ ∀ φ, IsFrob K P φ →
        ι ((ν φ⁻¹ : Ol l) : Ql l) = ((√(GaloisComparison.qq K P : ℝ) : ℝ) : ℂ) * α := by
  have hr : IsRep (Gal K) (c1 ν) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hν.ch
  obtain ⟨-, B₀, hB₀⟩ := PolarisedDeformation.quotientKrullDim.attached_of_heckeCharacter ι 0 ν hr hν.rc (fun g _ => by simp)
  obtain ⟨B₁, hB₁⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae (k := K) inferInstance (LocalCoefficients.BaseChangeRankOne.unr_ae χ)
  refine ⟨B₀ ∪ B₁, fun P hP o => ?_⟩
  have o₀ : Off B₀ P := fun p hp => o p (Finset.mem_union_left _ hp)
  have o₁ : Off B₁ P := fun p hp => o p (Finset.mem_union_right _ hp)
  have u : χ.Unr (pt K P hP).v := hB₁ P hP o₁ hP
  have u' : (χ.mul (Hecke.abs K (-1 / 2))).Unr (pt K P hP).v := mul_unr u
  refine ⟨_, PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ u, fun φ hφ => ?_⟩
  have F := (hB₀ P hP o₀).2.2 φ hφ
  rw [PolarisedDeformation.quotientKrullDim.charpoly1, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, PolarisedDeformation.quotientKrullDim.c1_val, PolarisedDeformation.hp,
    PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton _ u'] at F
  have F' : ι ((ν φ⁻¹ : Ol l) : Ql l) =
      (((χ.mul (Hecke.abs K (-1 / 2))).loc (pt K P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) := by
    simpa using F
  have q : (SymplecticTransfer.qv (pt K P hP).v : ℝ) = (GaloisComparison.qq K P : ℝ) := by
    have := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over (K := K) (w := (pt K P hP).v) (P := P) ⟨hP, rfl⟩
    exact_mod_cast this.symm
  rw [F', ← q]
  exact mul_unif χ _

theorem char_data [IsCMField K] (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin 1)} (h : HasComplexParametersPlusMinusOne π) :
    ∃ (ν : G → (Ol l)ˣ) (B : Finset ℕ), TensorProductLifting.IsCh (Gal K) ν ∧ ∀ P hP, Off B P →
      ∃ α, AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) = {α} ∧ ∀ φ, IsFrob K P φ →
        ι ((ν φ⁻¹ : Ol l) : Ql l) = ((√(GaloisComparison.qq K P : ℝ) : ℝ) : ℂ) * α := by
  obtain ⟨χ, hχ⟩ := (AutomorphicRepresentationsGL.gl1.2 K π).exists
  obtain rfl : π = χ.cusp := Subtype.ext hχ
  obtain ⟨a, ν, hν⟩ := nu_of ι h
  obtain ⟨B, hB⟩ := frob_of ι hν
  exact ⟨ν, B, hν.ch, hB⟩
end TotallyRealModularity.ChebotarevDegreeOne₃
end
end
section
open NumberField Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.ChebotarevDegreeOne₃
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp Hecke CP)
open PolarisedDeformation (pt c1 UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (cf)
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

lemma hs_coeff (q : ℕ) (α β : ℂ) : (hs q {α, β}).coeff 1 =
    -(((√(q : ℝ) : ℝ) : ℂ) * α + ((√(q : ℝ) : ℝ) : ℂ) * β) := by
  have e : hs q {α, β} = X ^ 2 - C (((√(q : ℝ) : ℝ) : ℂ) * α + ((√(q : ℝ) : ℝ) : ℂ) * β) * X +
      C (((√(q : ℝ) : ℝ) : ℂ) * α * (((√(q : ℝ) : ℝ) : ℂ) * β)) := by
    simp only [hs, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, map_add, map_mul]
    ring
  rw [e, coeff_add, coeff_sub, coeff_C_mul, coeff_X_one, coeff_X_pow, coeff_C]
  simp

theorem pair_false [IsCMField K] (ι : Ql l ≃+* ℂ) {π₁ π₂ : Cusp K (Fin 1)} (h₁ : HasComplexParametersPlusMinusOne π₁) (h₂ : HasComplexParametersPlusMinusOne π₂)
    {R : Rep 2 (Ol l)} (hR : IsRep (Gal K) R) (irr : Irr (Gal K) (red R))
    (hf : AlmostAllDegreeOnePlaces K fun P hP => UnramifiedWithFrobeniusCharpoly ι K P R (hs (GaloisComparison.qq K P) (sI {cf π₁ one_pos, cf π₂ one_pos} P hP))) : False := by
  obtain ⟨ν₁, B₁, c₁, d₁⟩ := char_data ι h₁
  obtain ⟨ν₂, B₂, c₂, d₂⟩ := char_data ι h₂
  obtain ⟨B₃, d₃⟩ := hf
  have t : ∀ g ∈ Gal K, (gen R g).val.trace = ((ν₁ g : Ol l) : Ql l) + ((ν₂ g : Ol l) : Ql l) := fun g hg => by
    refine UnitarySimilitudeShimura.FromSplitPrimes.dense_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (f := fun g => (gen R g).val.trace)
      (f' := fun g => ((ν₁ g : Ol l) : Ql l) + ((ν₂ g : Ol l) : Ql l))
      (continuous_id.matrix_trace.comp_continuousOn hR.2) (c₁.2.add c₂.2) (B₁ ∪ B₂ ∪ B₃)
      (fun P hP o hD φ hφ => ?_) hg
    obtain ⟨α, a1, a2⟩ := d₁ P hP fun p hp => o p (by simp [hp])
    obtain ⟨β, b1, b2⟩ := d₂ P hP fun p hp => o p (by simp [hp])
    have F := (d₃ P hP (fun p hp => o p (by simp [hp])) hD).2 φ hφ
    have e : sI {cf π₁ one_pos, cf π₂ one_pos} P hP = {α, β} := by
      simp only [sI, AutomorphicTensorProduct.satI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
      rw [a1, b1]; rfl
    rw [e] at F
    apply ι.injective
    have c := congrArg (fun p => p.coeff 1) F
    simp only [Polynomial.coeff_map, hs_coeff] at c
    show ι (gen R φ⁻¹).val.trace = ι (((ν₁ φ⁻¹ : Ol l) : Ql l) + ((ν₂ φ⁻¹ : Ol l) : Ql l))
    rw [map_add, a2 φ hφ, b2 φ hφ, Matrix.trace_eq_neg_charpoly_coeff, map_neg]
    simpa using congrArg Neg.neg c
  have t2 : ∀ g ∈ Gal K, (red R g).val.trace =
      IsLocalRing.residue (Ol l) (ν₁ g) + IsLocalRing.residue (Ol l) (ν₂ g) := fun g hg => by
    have e : (R g).val.trace = (ν₁ g : Ol l) + (ν₂ g : Ol l) := by
      apply FaithfulSMul.algebraMap_injective (Ol l) (Ql l)
      have := t g hg
      simpa [gen, Matrix.trace_fin_two] using this
    have := congrArg (IsLocalRing.residue (Ol l)) e
    simpa [red, Matrix.trace_fin_two] using this
  refine not_irr (A := kl l) (fun a ha b hb => ?_) irr _ _ (fun a ha b hb => ?_) (fun a ha b hb => ?_) t2
  · simp [red, hR.1 a ha b hb]
  · simp [c₁.1 a ha b hb]
  · simp [c₂.1 a ha b hb]

lemma rank_singleton_eq_rk (c : AutomorphicTensorProduct.CF K) : AutomorphicTensorProduct.rank {c} = c.rk := by
  rw [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton]

lemma rank_pair_eq_add (a b : AutomorphicTensorProduct.CF K) : AutomorphicTensorProduct.rank {a, b} = a.rk + b.rk := by
  rw [AutomorphicTensorProduct.rank, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton]

lemma coI_pair (a b : AutomorphicTensorProduct.CF K) (w : CP K) : TotallyRealFunctoriality.coI {a, b} w = a.f.parC w + b.f.parC w := by
  rw [TotallyRealFunctoriality.coI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]

theorem cuspCM_aux : CuspCM := by
  intro l _ K _ _ ι A R _ rk hc hR irr hf
  have h1 : ∀ B : Multiset (AutomorphicTensorProduct.CF K), Multiset.card B ≤ (B.map AutomorphicTensorProduct.CF.rk).sum := fun B => by
    induction B using Multiset.induction with
    | empty => simp
    | cons c s ih =>
      have : 0 < c.rk := c.2
      rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      omega
  have h1 : Multiset.card A ≤ 2 := (h1 A).trans_eq rk
  obtain h0 | h0 | h0 : Multiset.card A = 0 ∨ Multiset.card A = 1 ∨ Multiset.card A = 2 := by omega
  · rw [Multiset.card_eq_zero] at h0
    subst h0
    simp [AutomorphicTensorProduct.rank] at rk
  · obtain ⟨c, rfl⟩ := Multiset.card_eq_one.1 h0
    rw [rank_singleton_eq_rk] at rk
    obtain ⟨⟨n, π⟩, hn⟩ := c
    obtain rfl : n = 2 := rk
    exact ⟨π, rfl⟩
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h0
    rw [rank_pair_eq_add] at rk
    simp only [coI_pair] at hc
    obtain ⟨⟨n, π₁⟩, hn⟩ := a
    obtain ⟨⟨m, π₂⟩, hm⟩ := b
    have e : n + m = 2 := rk
    have hn' : 0 < n := hn
    have hm' : 0 < m := hm
    obtain rfl : n = 1 := by omega
    obtain rfl : m = 1 := by omega
    exfalso
    have pm : ∀ w, π₁.parC w + π₂.parC w = {(1, 0), (-1, 0)} := hc
    refine pair_false ι (π₁ := π₁) (π₂ := π₂) (fun w x hx => ?_) (fun w x hx => ?_) hR irr hf
    · have := (pm w ▸ Multiset.mem_add.2 (Or.inl hx) : x ∈ ({(1, 0), (-1, 0)} : Multiset (ℤ × ℂ)))
      simpa using this
    · have := (pm w ▸ Multiset.mem_add.2 (Or.inr hx) : x ∈ ({(1, 0), (-1, 0)} : Multiset (ℤ × ℂ)))
      simpa using this
end TotallyRealModularity.ChebotarevDegreeOne₃
namespace TotallyRealModularity
theorem chebotarevDegreeOne_holds : ChebotarevDegreeOne₂ := ChebotarevDegreeOne₃.chebotarevDegreeOne_aux
theorem cuspCMOf : CuspCMOf := fun _ => ChebotarevDegreeOne₃.cuspCM_aux
end TotallyRealModularity
end
end
section
open NumberField CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionArchimedean
open AutomorphicRepresentationsGL AutomorphicTensorProduct
theorem inf_hf (I : AutomorphicRepresentationsGL.T.LocInf) {M : Fld} [NumberField M] {η : Hecke M} {a : (M →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η a)
    (hp : ∀ τ, a τ + a (conjugation₂ τ) = 1) (φ : M →+* ℂ) :
    (hf η).cusp.inf φ = {((a (conjugation₂ φ) - a φ : ℤ) : ℂ) / 2} := by
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, show (hf η).cusp.parameterAtEmbedding φ = _ from Hecke.embeddingParam_cusp_eq I (hf η) φ _ 0 (TotallyRealModularity.Ch.hf_apply_iE h hp φ)]
  simp [pz]
theorem cl2 (I : AutomorphicRepresentationsGL.T.LocInf) : ∀ (k : Fld) [NumberField k] (η η' : Hecke k) (a : (k →+* ℂ) → ℤ), LocalCoefficients.Alg η a →
    LocalCoefficients.Alg η' (fun τ => 1 - a τ) → (∀ τ, a τ = 0 ∨ a τ = 1) → (∀ τ, a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) = 1) →
    ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter {AutomorphicTensorProduct.cf (hf η).cusp one_pos, AutomorphicTensorProduct.cf (hf η').cusp one_pos} φ = {1 / 2, -1 / 2} := by
  intro k _ η η' a h h' h01 hp φ
  have hp' : ∀ τ, (1 - a τ) + (1 - a (conjugation₂ τ)) = 1 := fun τ => by linarith [hp τ]
  have e1 := inf_hf I h hp φ
  have e2 := inf_hf I h' hp' φ
  simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
  show (hf η).cusp.inf φ + (hf η').cusp.inf φ = _
  rw [e1, e2]
  have := hp φ
  rcases h01 φ with e | e <;> rcases h01 (conjugation₂ φ) with e' | e' <;> rw [e, e'] at this ⊢ <;> norm_num at this
  · norm_num
  · norm_num; exact Multiset.cons_swap _ _ _
end EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionArchimedean
end
end
section
open NumberField CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank
open AutomorphicRepresentationsGL AutomorphicTensorProduct
variable {k : Fld} [NumberField k]
theorem inf_abs (t : ℝ) (φ : k →+* ℂ) :
    ((Hecke.one k).cusp.twAbs (t * Complex.I)).inf φ = {(t : ℂ) * Complex.I} := by
  have h : ∀ z : ℂˣ, ((Hecke.abs k (t * Complex.I)).χ (iE φ z) : ℂ) = chC 0 (t * Complex.I) z := fun z => by
    have e : ((Hecke.abs k (t * Complex.I)).χ (iE φ z) : ℂ) =
      ((abI (iE φ z) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I) := rfl
    have n0 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simp
    rw [e, TotallyRealModularity.Ch.abI_iE_eq_norm_sq, chC, zpow_zero, one_mul, two_mul, Complex.cpow_add _ _ n0, sq, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  rw [Cusp.twAbs_eq, Hecke.one_tw, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, Hecke.embeddingParam_cusp_eq LocalCoefficients.locInf _ φ 0 _ h]
  simp [pz]
theorem no_abs {A : Isob k} (hi : ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) :
    ∀ π ∈ A, ∀ t, ¬ RankinSelbergTheory.Du π.f (Hecke.one k).cusp t := by
  rintro ⟨⟨n, π⟩, hn⟩ hm t ⟨h, e⟩
  obtain rfl : n = 1 := h
  let φ : k →+* ℂ := (Classical.arbitrary (InfinitePlace k)).embedding
  have e1 := inf_abs t φ
  rw [show (Hecke.one k).cusp.twAbs (t * Complex.I) = π.dual from e, UnitaryBaseChange.UClW.inf_dual LocalCoefficients.locInf] at e1
  obtain ⟨a, ha, ea⟩ := Multiset.map_eq_singleton.1 e1
  have m : a ∈ BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ := Multiset.mem_bind.2 ⟨_, hm, by show a ∈ π.inf φ; simp [ha]⟩
  have r : a.re = 0 := by have := congrArg Complex.re ea; simpa using this
  rw [hi] at m
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
  rcases m with rfl | rfl <;> norm_num at r
theorem euler {q : ℕ} (hq : 0 < q) {α β : ℂ} {a : ℤ} (h1 : α * β = 1) (h2 : ((√(q : ℝ) : ℝ) : ℂ) * (α + β) = a) (s : ℂ) :
    (({α, β} : Multiset ℂ).map fun z => 1 - z * (((q : ℝ) : ℂ)) ^ (1 / 2 - s)).prod =
      1 - a * (q : ℂ) ^ (-s) + (q : ℂ) ^ (1 - 2 * s) := by
  have c0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e0 : ((q : ℝ) : ℂ) = (q : ℂ) := by simp
  have e1 : (q : ℂ) ^ (1 / 2 - s) = ((√(q : ℝ) : ℝ) : ℂ) * (q : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ c0]
    congr 1
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]; simp
  have e2 : (q : ℂ) ^ (1 - 2 * s) = (q : ℂ) ^ (1 / 2 - s) * (q : ℂ) ^ (1 / 2 - s) := by
    rw [← Complex.cpow_add _ _ c0]; congr 1; ring
  rw [e0, e2]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  rw [← h2, e1]
  linear_combination (((√(q : ℝ) : ℝ) : ℂ) * (q : ℂ) ^ (-s)) ^ 2 * h1
end EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank
end
end
section
open NumberField CharactersWithLocalConditions IsDedekindDomain
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank
open AutomorphicRepresentationsGL AutomorphicTensorProduct
variable {K : Type} [Field K] [NumberField K] {k : Fld} [NumberField k]
theorem over_iff (σ : K ≃+* k) {u : HeightOneSpectrum (𝓞 k)} {v : HeightOneSpectrum (𝓞 K)}
    (hv : ∀ x, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* k) x ∈ u.asIdeal) {P : Ideal Zb}
    (ho : P.under (𝓞 k) = u.asIdeal) (x : 𝓞 K) (z : Zb)
    (hz : (z : Qb) = ((algebraMap k Qb).comp (σ : K →+* k)) x) : z ∈ P ↔ x ∈ v.asIdeal := by
  have e : z = algebraMap (𝓞 k) Zb (RingOfIntegers.mapRingHom (σ : K →+* k) x) := RingOfIntegers.ext hz
  rw [hv, ← ho, e]; rfl
theorem place_data (hBr : EllipticTateModule.T.MinimalModelComparison) (hG : EllipticTateModule.T.GoodReductionBasics) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) (σ : K ≃+* k) {A : Isob k}
    (hg : ∀ P hP a, GoodAt k (W.map ((algebraMap k Qb).comp (σ : K →+* k))) P a → AutomorphicTensorProduct.SphI A (PolarisedDeformation.pt k P hP).v ∧
      ∃ α β : ℂ, AutomorphicTensorProduct.satI A (PolarisedDeformation.pt k P hP).v = {α, β} ∧ α * β = 1 ∧ (√(normOfPlaceUnder k P) : ℝ) * (α + β) = a)
    {u : HeightOneSpectrum (𝓞 k)} {v : HeightOneSpectrum (𝓞 K)}
    (hv : ∀ x, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom (σ : K →+* k) x ∈ u.asIdeal) (hgd : TotallyRealModularity.Good W v) :
    AutomorphicTensorProduct.SphI A u ∧ (∃ α β : ℂ, AutomorphicTensorProduct.satI A u = {α, β} ∧ α * β = 1 ∧ (√(TotallyRealModularity.q v) : ℝ) * (α + β) = TotallyRealModularity.a W v) ∧
      |(TotallyRealModularity.a W v : ℝ)| ≤ 2 * √(TotallyRealModularity.q v) ∧ SymplecticTransfer.qv u = TotallyRealModularity.q v := by
  obtain ⟨P, hP, ho⟩ := WeilDeligneTheory.exists_over k u
  obtain ⟨hO, hq, h1, -⟩ := hBr K ((algebraMap k Qb).comp (σ : K →+* k)) k W v P
    (fun x => ⟨fun h => ⟨σ.symm ⟨x, h⟩, by simp⟩, by rintro ⟨y, rfl⟩; exact (σ y).2⟩) hΔ hP (over_iff σ hv ho)
  have hN : SymplecticTransfer.qv u = TotallyRealModularity.q v := by
    rw [← hq]
    show ((Ideal.absNorm u.asIdeal : ℕ) : ℝ) = ((Nat.card (𝓞 k ⧸ P.under (𝓞 k)) : ℕ) : ℝ)
    rw [ho, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have G := h1 hgd
  have b := ((hG k _ hO).2 P _ hP G).2.2.1
  obtain rfl : u = (PolarisedDeformation.pt k P hP).v := HeightOneSpectrum.ext ho.symm
  obtain ⟨s, α, β, e, ab, tr⟩ := hg P hP _ G
  rw [hq] at tr b
  refine ⟨s, ⟨α, β, e, ab, tr⟩, ?_, hN⟩
  have b' : (TotallyRealModularity.a W v : ℝ) ^ 2 ≤ 4 * (TotallyRealModularity.q v : ℝ) := by exact_mod_cast b
  calc |(TotallyRealModularity.a W v : ℝ)| ≤ √(4 * (TotallyRealModularity.q v : ℝ)) := Real.abs_le_sqrt b'
    _ = 2 * √(TotallyRealModularity.q v) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
end EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank
end
end
