import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.UniformizationSurjectivity
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.AdelicLemmas
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.Surjectivity
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.LatticeBasis
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.AnalyticData
section
open NumberField Matrix Complex
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
abbrev HSp (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F → RankFourIndex → ℂ
def frameComplexStructure (Z : Frame₃ F) : Module.End ℝ (HSp F) where
  toFun Y w := planeComplexStructure (Z w) *ᵥ Y w
  map_add' Y Y' := by funext w; simp [mulVec_add]
  map_smul' r Y := by funext w; simp [mulVec_smul]
theorem frameComplexStructure_apply (Z : Frame₃ F) (Y : HSp F) (w) : frameComplexStructure Z Y w = planeComplexStructure (Z w) *ᵥ Y w := rfl
theorem frameComplexStructure_sq {Z : Frame₃ F} (hZ : IsNeg Z) : frameComplexStructure Z * frameComplexStructure Z = -1 := by
  refine LinearMap.ext fun Y => funext fun w => ?_
  change planeComplexStructure (Z w) *ᵥ (planeComplexStructure (Z w) *ᵥ Y w) = -(Y w)
  rw [mulVec_mulVec, planeComplexStructure_sq (det_unit (hZ w)), neg_mulVec, one_mulVec]
def mulH (a : F) : Module.End ℝ (HSp F) where
  toFun Y w := w.embedding a • Y w
  map_add' Y Y' := by funext w; simp [smul_add]
  map_smul' r Y := by funext w; exact smul_comm (w.embedding a) r (Y w)
theorem archimedeanScalarMul_apply (a : F) (Y : HSp F) (w) : mulH a Y w = w.embedding a • Y w := rfl
theorem mulH_frameComplexStructure (a : F) (Z : Frame₃ F) (Y : HSp F) : mulH a (frameComplexStructure Z Y) = frameComplexStructure Z (mulH a Y) := by
  funext w; simp [archimedeanScalarMul_apply, frameComplexStructure_apply, mulVec_smul]
theorem emb_star (w : InfinitePlace F) (a : F) : w.embedding (star a) = conj (w.embedding a) :=
  IsCMField.complexEmbedding_complexConj F _ a
def localPairing₂ (ξ : ℂ) (y y' : RankFourIndex → ℂ) : ℝ := 2 * (ξ * (star y ⬝ᵥ (Sfm ℂ *ᵥ y'))).re
theorem localPairing_smul_left₂ (ξ : ℂ) (r : ℝ) (y y' : RankFourIndex → ℂ) : localPairing₂ ξ (r • y) y' = r * localPairing₂ ξ y y' := by
  unfold localPairing₂
  rw [star_smul, star_trivial, smul_dotProduct, mul_smul_comm, Complex.smul_re]; ring
theorem localPairing_smul_right (ξ : ℂ) (r : ℝ) (y y' : RankFourIndex → ℂ) : localPairing₂ ξ y (r • y') = r * localPairing₂ ξ y y' := by
  unfold localPairing₂
  rw [mulVec_smul, dotProduct_smul, mul_smul_comm, Complex.smul_re]; ring
theorem localPairing_add_left (ξ : ℂ) (y y'' y' : RankFourIndex → ℂ) : localPairing₂ ξ (y + y'') y' = localPairing₂ ξ y y' + localPairing₂ ξ y'' y' := by
  unfold localPairing₂
  rw [star_add, add_dotProduct, mul_add, Complex.add_re]; ring
theorem localPairing_add_right (ξ : ℂ) (y y' y'' : RankFourIndex → ℂ) : localPairing₂ ξ y (y' + y'') = localPairing₂ ξ y y' + localPairing₂ ξ y y'' := by
  unfold localPairing₂
  rw [mulVec_add, dotProduct_add, mul_add, Complex.add_re]; ring
def archimedeanRiemannForm (c : UnitarySimilitudeSetting F) : HSp F →ₗ[ℝ] HSp F →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun Y Y' => ∑ w, localPairing₂ (w.embedding c.ξ) (Y w) (Y' w))
    (fun Y Y'' Y' => by simp only [Pi.add_apply, localPairing_add_left, Finset.sum_add_distrib])
    (fun r Y Y' => by simp only [Pi.smul_apply, localPairing_smul_left₂, smul_eq_mul, Finset.mul_sum])
    (fun Y Y' Y'' => by simp only [Pi.add_apply, localPairing_add_right, Finset.sum_add_distrib])
    (fun r Y Y' => by simp only [Pi.smul_apply, localPairing_smul_right, smul_eq_mul, Finset.mul_sum])
theorem archimedeanRiemannForm_apply (c : UnitarySimilitudeSetting F) (Y Y' : HSp F) : archimedeanRiemannForm c Y Y' = ∑ w, localPairing₂ (w.embedding c.ξ) (Y w) (Y' w) := rfl
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix Complex
open scoped ComplexOrder ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem splitForm_mulVec₂ (y : RankFourIndex → ℂ) : Sfm ℂ *ᵥ y = Sum.elim (y ∘ Sum.inr) (y ∘ Sum.inl) := by
  rw [Sfm, fromBlocks_mulVec]; simp only [zero_mulVec, one_mulVec, zero_add, add_zero]
theorem splitForm_dotProduct (y y' : RankFourIndex → ℂ) :
    star y ⬝ᵥ (Sfm ℂ *ᵥ y') = ∑ i, (conj (y (Sum.inl i)) * y' (Sum.inr i) + conj (y (Sum.inr i)) * y' (Sum.inl i)) := by
  rw [splitForm_mulVec₂, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl
theorem splitForm_self_im (y : RankFourIndex → ℂ) : (star y ⬝ᵥ (Sfm ℂ *ᵥ y)).im = 0 := by
  rw [splitForm_dotProduct, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
theorem xi_re (c : UnitarySimilitudeSetting F) (w : InfinitePlace F) : (w.embedding c.ξ).re = 0 := by
  have h := congrArg Complex.re (emb_star w c.ξ)
  rw [c.ξ_star, map_neg, Complex.neg_re, Complex.conj_re] at h
  linarith
theorem archimedeanRiemannForm_self (c : UnitarySimilitudeSetting F) (Y : HSp F) : archimedeanRiemannForm c Y Y = 0 := by
  rw [archimedeanRiemannForm_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [localPairing₂, Complex.mul_re, xi_re, splitForm_self_im]; ring
theorem archimedeanRiemannForm_complexStructure {Z : Frame₃ F} (hZ : IsNeg Z) (c : UnitarySimilitudeSetting F) (Y Y' : HSp F) :
    archimedeanRiemannForm c (frameComplexStructure Z Y) (frameComplexStructure Z Y') = archimedeanRiemannForm c Y Y' := by
  simp only [archimedeanRiemannForm_apply, frameComplexStructure_apply, localPairing₂, form_planeComplexStructure_invariant (det_unit (hZ _))]
theorem archimedeanRiemannForm_pos {Z : Frame₃ F} (hZ : IsNeg Z) (c : UnitarySimilitudeSetting F) {Y : HSp F} (hY : Y ≠ 0) :
    0 < archimedeanRiemannForm c (-(frameComplexStructure Z Y)) Y := by
  have key : ∀ w, localPairing₂ (w.embedding c.ξ) ((-(frameComplexStructure Z Y)) w) (Y w) =
      2 * (w.embedding c.ξ).im * majorantNormSq₂ (Z w) (Y w) := fun w => by
    rw [localPairing₂, Pi.neg_apply, frameComplexStructure_apply, star_neg, neg_dotProduct, form_J, majorantNormSq₂]
    have e : w.embedding c.ξ = ((w.embedding c.ξ).im : ℂ) * I := by
      apply Complex.ext <;> simp [xi_re]
    rw [e]
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  obtain ⟨w₀, hw₀⟩ : ∃ w, Y w ≠ 0 := by
    by_contra hc; exact hY (funext fun w => not_not.1 fun h => hc ⟨w, h⟩)
  rw [archimedeanRiemannForm_apply]
  simp only [key]
  refine Finset.sum_pos' (fun w _ => ?_) ⟨w₀, Finset.mem_univ _, ?_⟩
  · exact mul_nonneg (mul_nonneg zero_le_two (c.ξ_im w).le) (majorant_nonneg₄ (Z w) (hZ w) _)
  · exact mul_pos (mul_pos two_pos (c.ξ_im w₀)) (majorant_pos₃ (Z w₀) (hZ w₀) hw₀)
theorem archimedeanRiemannForm_scalarMul (c : UnitarySimilitudeSetting F) (a : F) (Y Y' : HSp F) : archimedeanRiemannForm c (mulH a Y) Y' = archimedeanRiemannForm c Y (mulH (star a) Y') := by
  simp only [archimedeanRiemannForm_apply, archimedeanScalarMul_apply, localPairing₂, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, emb_star,
    smul_eq_mul, RCLike.star_def]
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix Complex Module
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {g : ℕ} {Z : Frame₃ F}
  (ι : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (hι : ∀ v, ι (frameComplexStructure Z v) = -(I • ι v))
include hι in
theorem iota_smul (l : ℂ) (Y : HSp F) : l • ι Y = ι (l.re • Y - l.im • frameComplexStructure Z Y) := by
  rw [map_sub, map_smul, map_smul, hι, smul_neg, sub_neg_eq_add, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
  congr 1
  simp [Complex.ext_iff]
def opT (a : F) : Module.End ℂ (Fin g → ℂ) where
  toFun z := ι (mulH a (ι.symm z))
  map_add' z z' := by simp
  map_smul' l z := by
    obtain ⟨Y, rfl⟩ := ι.surjective z
    rw [iota_smul ι hι, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, map_sub, map_smul, map_smul,
      mulH_frameComplexStructure, RingHom.id_apply, iota_smul ι hι]
theorem transportedScalarMul_apply (a : F) (Y : HSp F) : opT ι hι a (ι Y) = ι (mulH a Y) := by
  simp [opT]
theorem archimedeanScalarMul_one (Y : HSp F) : mulH (1 : F) Y = Y := by funext w; simp [archimedeanScalarMul_apply]
theorem archimedeanScalarMul_mul (a b : F) (Y : HSp F) : mulH (a * b) Y = mulH a (mulH b Y) := by
  funext w; simp [archimedeanScalarMul_apply, smul_smul]
theorem archimedeanScalarMul_add (a b : F) (Y : HSp F) : mulH (a + b) Y = mulH a Y + mulH b Y := by
  funext w; simp [archimedeanScalarMul_apply, add_smul]
def orderAction (c : UnitarySimilitudeSetting F) : c.D.O →+* Module.End ℂ (Fin g → ℂ) :=
  RingHom.mk' { toFun := fun b => opT ι hι ((c.eO b : 𝓞 F) : F)
                map_one' := LinearMap.ext fun z => by
                  obtain ⟨Y, rfl⟩ := ι.surjective z
                  simp [transportedScalarMul_apply, archimedeanScalarMul_one]
                map_mul' := fun a b => LinearMap.ext fun z => by
                  obtain ⟨Y, rfl⟩ := ι.surjective z
                  simp [transportedScalarMul_apply, archimedeanScalarMul_mul] }
    fun a b => LinearMap.ext fun z => by
      obtain ⟨Y, rfl⟩ := ι.surjective z
      simp [transportedScalarMul_apply, archimedeanScalarMul_add]
theorem orderAction_apply (c : UnitarySimilitudeSetting F) (b : c.D.O) (Y : HSp F) :
    orderAction ι hι c b (ι Y) = ι (mulH ((c.eO b : 𝓞 F) : F) Y) := transportedScalarMul_apply ι hι _ Y
theorem mem_ker_iff (a : F) (l : ℂ) (Y : HSp F) :
    ι Y ∈ LinearMap.ker (opT ι hι a - l • (1 : Module.End ℂ (Fin g → ℂ))) ↔
      ∀ w, w.embedding a • Y w = l.re • Y w - l.im • (planeComplexStructure (Z w) *ᵥ Y w) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero, transportedScalarMul_apply,
    iota_smul ι hι, ι.injective.eq_iff, funext_iff]
  rfl
end MiddleDegreeVanishing.UnIff
end
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
theorem val_gcd {A Γ : Type} [CommRing A] [LinearOrderedCommGroupWithZero Γ] (V : Valuation A Γ)
    (hint : ∀ z : ℤ, V (z : A) ≤ 1) {a a' r : A} {P : ℕ} {m : ℤ} (hP0 : V (P : A) ≠ 0) (hP : 0 < P)
    (h1 : V a ≤ 1) (h2 : V ((P : A) * a') ≤ 1) (haa : a * a' = 1) (hr : V r ≤ 1)
    (e : a - (m : A) = (P : A) ^ 2 * r) : V a = V ((Int.gcd m ((P : ℤ) ^ 2) : ℕ) : A) := by
  set g : ℕ := Int.gcd m ((P : ℤ) ^ 2) with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by positivity)
  obtain ⟨m', P', hm', hP', hco⟩ : ∃ m' P' : ℤ, m = g * m' ∧ (P : ℤ) ^ 2 = g * P' ∧ IsCoprime m' P' := by
    obtain ⟨m', P', hc, e1, e2⟩ := Int.exists_gcd_one hg0
    exact ⟨m', P', by rw [mul_comm]; exact e1, by rw [mul_comm]; exact e2, Int.isCoprime_iff_gcd_eq_one.2 hc⟩
  have vm : V (m : A) = V (g : A) * V (m' : A) := by
    rw [hm']; push_cast; rw [map_mul]
  have vP : V (P : A) ^ 2 = V (g : A) * V (P' : A) := by
    have : ((P : A)) ^ 2 = (g : A) * (P' : A) := by exact_mod_cast congrArg (Int.cast : ℤ → A) hP'
    rw [← map_pow, this, map_mul]
  have vg1 : V (g : A) ≤ 1 := by simpa using hint g
  have hva : V (P : A) ≤ V a := by
    have h3 : V (P : A) = V a * V ((P : A) * a') := by
      rw [← map_mul, mul_left_comm, haa, mul_one]
    rw [h3]; exact mul_le_of_le_one_right' h2
  have hco' : V (m' : A) = 1 ∨ V (P' : A) = 1 := by
    obtain ⟨s, t, hst⟩ := hco
    have e1 : (s : A) * m' + t * P' = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) hst
    have e2 : (1 : Γ) ≤ max (V ((s : A) * m')) (V ((t : A) * P')) := by
      have := V.map_add ((s : A) * m') (t * P')
      rwa [e1, map_one] at this
    rcases le_max_iff.1 e2 with h | h
    · rw [map_mul] at h
      exact Or.inl (le_antisymm (hint _) (h.trans (mul_le_of_le_one_left' (hint _))))
    · rw [map_mul] at h
      exact Or.inr (le_antisymm (hint _) (h.trans (mul_le_of_le_one_left' (hint _))))
  have hP1 : V (P : A) ≤ 1 := by simpa using hint P
  rcases hP1.lt_or_eq with hlt | heq
  · have hP2 : V (P : A) ^ 2 < V (P : A) := by
      rw [sq]; simpa using mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 hP0)
    have hlt2 : V ((P : A) ^ 2 * r) < V a := by
      refine lt_of_le_of_lt ?_ (hP2.trans_le hva)
      rw [map_mul, map_pow]; exact mul_le_of_le_one_right' hr
    have hm : V (m : A) = V a := by
      have : (m : A) = a - (P : A) ^ 2 * r := by rw [← e]; ring
      rw [this]; exact Valuation.map_sub_eq_of_lt_left V hlt2
    rcases hco' with h | h
    · rw [← hm, vm, h, mul_one]
    · exfalso
      rw [h, mul_one] at vP
      have : V a ≤ V (g : A) := by
        rw [← hm, vm]; exact mul_le_of_le_one_right' (hint _)
      exact absurd (vP ▸ hP2.trans_le hva) (not_lt.2 this)
  · have ha : V a = 1 := le_antisymm h1 (heq ▸ hva)
    rw [ha]
    have : (1 : Γ) = V (g : A) * V (P' : A) := by rw [← vP, heq, one_pow]
    exact (le_antisymm vg1 (this.le.trans (mul_le_of_le_one_right' (hint _)))).symm
variable {k : Type} [Field k] [NumberField k] [IsCMField k]
theorem ratCast_mem_rationalAdeles (r : ℚ) : algebraMap k (Ad k) (r : k) ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k :=
  Subring.le_topologicalClosure _ ⟨r, by simp⟩
def IsLimitOfIntegers (a : Ad k) : Prop := ∀ N : ℕ, 0 < N → ∃ m : ℤ, ∃ r ∈ finiteIntegralAdeles k, a - (m : Ad k) = (N : Ad k) * r
theorem nat_inv_mul {N : ℕ} (h : 0 < N) : algebraMap k (Ad k) ((N : k)⁻¹) * (N : Ad k) = 1 := by
  have : (N : Ad k) = algebraMap k (Ad k) (N : k) := by simp
  rw [this, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h.ne'), map_one]
theorem natCast_mem_integralAdeles (N : ℕ) : (N : Ad k) ∈ finiteIntegralAdeles k := natCast_mem _ N
theorem isLimitOfIntegers_of_valuation_le_one {a : Ad k} (ha : a ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (h : ∀ u, Valued.v (a u) ≤ 1) : IsLimitOfIntegers a := fun N hN => by
  have hU : IsOpen {x : Ad k | algebraMap k (Ad k) ((N : k)⁻¹) * (x - a) ∈ finiteIntegralAdeles k} :=
    (isOpen_finiteIntegralAdeles (E := k)).preimage (by fun_prop)
  have haU : a ∈ {x : Ad k | algebraMap k (Ad k) ((N : k)⁻¹) * (x - a) ∈ finiteIntegralAdeles k} := by
    simp [zero_mem]
  obtain ⟨x, hxU, r, rfl⟩ := mem_closure_iff.1 ha _ hU haU
  set t := algebraMap k (Ad k) ((N : k)⁻¹) *
    (((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r - a) with ht
  have e : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r - a = (N : Ad k) * t := by
    rw [ht, ← mul_assoc, mul_comm (N : Ad k), nat_inv_mul hN, one_mul]
  have hr : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r ∈ finiteIntegralAdeles k := by
    have : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r = (N : Ad k) * t + a := by rw [← e]; ring
    rw [this]
    exact add_mem (mul_mem (natCast_mem_integralAdeles N) hxU) h
  have hi : IsIntegral ℤ (algebraMap ℚ k r) := (algebraMap_mem_finiteIntegralAdeles_iff _).1 hr
  have hi' : IsIntegral ℤ r := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ k).injective).1 hi
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  refine ⟨m, -t, neg_mem hxU, ?_⟩
  have : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) (algebraMap ℤ ℚ m) = (m : Ad k) := by simp
  rw [this] at e
  rw [mul_neg, ← e]; ring
theorem IsLimitOfIntegers.neg {a : Ad k} (h : IsLimitOfIntegers a) : IsLimitOfIntegers (-a) := fun N hN => by
  obtain ⟨m, r, hr, e⟩ := h N hN
  refine ⟨-m, -r, neg_mem hr, ?_⟩
  rw [mul_neg, ← e]; push_cast; ring
def vU (u : Pl k) := (Valued.v : Valuation (Ew k u) _).comap (ev (E := k) u).toRingHom
theorem placeValuation_apply₂ (u : Pl k) (x : Ad k) : vU u x = Valued.v (x u) := rfl
theorem split_pos (n n' : Ad k) (hn : n ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (hn' : n' ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (h : n * n' = 1) :
    ∃ (q : ℚ) (ε ε' : Ad k), 0 < q ∧ IsLimitOfIntegers ε ∧ IsLimitOfIntegers ε' ∧ ε * ε' = 1 ∧ n = algebraMap k (Ad k) (q : k) * ε := by
  obtain ⟨M, hM, hMn⟩ := den_ad n
  set Mi : ℚ := (M : ℚ)⁻¹ with hMi
  have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  set a : Ad k := algebraMap k (Ad k) ((M : ℚ) : k) * n with ha
  set a' : Ad k := algebraMap k (Ad k) (Mi : k) * n' with ha'
  have haa : a * a' = 1 := by
    have : algebraMap k (Ad k) ((M : ℚ) : k) * algebraMap k (Ad k) (Mi : k) = 1 := by
      rw [← map_mul, ← Rat.cast_mul, hMi, mul_inv_cancel₀ hM0]; simp
    calc a * a' = (algebraMap k (Ad k) ((M : ℚ) : k) * algebraMap k (Ad k) (Mi : k)) * (n * n') := by
          rw [ha, ha']; ring
      _ = 1 := by rw [this, h, one_mul]
  have haQ : a ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k := mul_mem (ratCast_mem_rationalAdeles _) hn
  have haQ' : a' ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k := mul_mem (ratCast_mem_rationalAdeles _) hn'
  have hai : a ∈ finiteIntegralAdeles k := by
    have : a = M • n := by rw [ha, nsmul_eq_mul]; simp
    rw [this]; exact hMn
  obtain ⟨P, hP, hPa⟩ := den_ad a'
  obtain ⟨m, r, hr, e⟩ := isLimitOfIntegers_of_valuation_le_one haQ hai (P ^ 2) (by positivity)
  set g : ℕ := Int.gcd m ((P : ℤ) ^ 2) with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by positivity)
  have hg0' : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hg0.ne'
  have key : ∀ u : Pl k, vU u a = vU u (g : Ad k) := fun u =>
    val_gcd (vU u) (fun z => intCast_mem (finiteIntegralAdeles k) z u) (r := r) (a' := a') (P := P) (m := m)
      (by
        have e0 : (P : Ad k) u = (P : Ew k u) := map_natCast (ev (E := k) u) P
        rw [placeValuation_apply₂, Valuation.ne_zero_iff, e0]
        have : CharZero (Ew k u) := charZero_of_injective_algebraMap (algebraMap k (Ew k u)).injective
        exact Nat.cast_ne_zero.2 hP.ne') hP (hai u) (by rw [← nsmul_eq_mul]; exact hPa u) haa (hr u)
      (by rw [e]; push_cast; ring)
  have hgc : (g : Ad k) = algebraMap k (Ad k) ((g : ℚ) : k) := by simp
  have hgg : algebraMap k (Ad k) (((g : ℚ)⁻¹ : ℚ) : k) * algebraMap k (Ad k) ((g : ℚ) : k) = 1 := by
    rw [← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hg0']; simp
  set ε : Ad k := algebraMap k (Ad k) (((g : ℚ)⁻¹ : ℚ) : k) * a with hε
  set ε' : Ad k := algebraMap k (Ad k) ((g : ℚ) : k) * a' with hε'
  have h1 : ε * ε' = 1 := by
    calc ε * ε' = (algebraMap k (Ad k) (((g : ℚ)⁻¹ : ℚ) : k) * algebraMap k (Ad k) ((g : ℚ) : k)) * (a * a') := by
          rw [hε, hε']; ring
      _ = 1 := by rw [hgg, haa, one_mul]
  have v1 : ∀ u : Pl k, vU u ε = 1 := fun u => by
    rw [hε, map_mul, key, hgc, ← map_mul, hgg, map_one]
  have v2 : ∀ u : Pl k, vU u ε' = 1 := fun u => by
    have := congrArg (vU u) h1
    rwa [map_mul, v1, one_mul, map_one] at this
  refine ⟨g * Mi, ε, ε', by positivity, isLimitOfIntegers_of_valuation_le_one (mul_mem (ratCast_mem_rationalAdeles _) haQ) fun u => (v1 u).le,
    isLimitOfIntegers_of_valuation_le_one (mul_mem (ratCast_mem_rationalAdeles _) haQ') fun u => (v2 u).le, h1, ?_⟩
  have e1 : algebraMap k (Ad k) (((g * Mi : ℚ)) : k) * algebraMap k (Ad k) (((g : ℚ)⁻¹ : ℚ) : k) *
      algebraMap k (Ad k) ((M : ℚ) : k) = 1 := by
    rw [← map_mul, ← map_mul, ← Rat.cast_mul, ← Rat.cast_mul]
    have : (g : ℚ) * Mi * (g : ℚ)⁻¹ * (M : ℚ) = 1 := by rw [hMi]; field_simp
    rw [this]; simp
  calc n = (algebraMap k (Ad k) (((g * Mi : ℚ)) : k) * algebraMap k (Ad k) (((g : ℚ)⁻¹ : ℚ) : k) *
        algebraMap k (Ad k) ((M : ℚ) : k)) * n := by rw [e1, one_mul]
    _ = _ := by rw [hε, ha]; ring
theorem split (n n' : Ad k) (hn : n ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (hn' : n' ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (h : n * n' = 1) {e : ℝ} (he : e ≠ 0) :
    ∃ (q : ℚ) (ε ε' : Ad k), 0 < q * e ∧ IsLimitOfIntegers ε ∧ IsLimitOfIntegers ε' ∧ ε * ε' = 1 ∧ n = algebraMap k (Ad k) (q : k) * ε := by
  obtain ⟨q, ε, ε', hq, h1, h2, h3, h4⟩ := split_pos n n' hn hn' h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rcases he.lt_or_gt with c | c
  · refine ⟨-q, -ε, -ε', ?_, h1.neg, h2.neg, by rw [neg_mul_neg, h3], ?_⟩
    · push_cast; nlinarith
    · rw [h4]; push_cast; simp
  · exact ⟨q, ε, ε', by positivity, h1, h2, h3, h4⟩
end MiddleDegreeVanishing.UnIff
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open _root_.UnitaryShimuraModels.AbS
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem rationalToAdelicVector_add (a b : UnitaryLift.EvenUnitaryIndex 2 → F) : rationalToAdelicVector₂ (a + b) = rationalToAdelicVector₂ a + rationalToAdelicVector₂ b := by funext i; simp [rationalToAdelicVector₂]
theorem rationalToAdelicVector_zero : rationalToAdelicVector₂ (0 : UnitaryLift.EvenUnitaryIndex 2 → F) = 0 := by funext i; simp [rationalToAdelicVector₂]
theorem rationalToAdelicVector_smul (a : F) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : rationalToAdelicVector₂ (a • y) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a • rationalToAdelicVector₂ y := by
  funext i; simp [rationalToAdelicVector₂]
def thetaX (c : UnitarySimilitudeSetting F) (x : GUa F) : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ c.D.V where
  toFun y := c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y)
  map_zero' := by rw [rationalToAdelicVector_zero, Matrix.mulVec_zero, map_zero]
  map_add' a b := by rw [rationalToAdelicVector_add, Matrix.mulVec_add, map_add]
def skewHermitianForm (c : UnitarySimilitudeSetting F) (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : F := c.ξ * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ y'))
def archimedeanEmbeddingAddHom : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) where
  toFun := archimedeanEmbeddingVector₂
  map_zero' := by funext w i; simp [archimedeanEmbeddingVector₂]
  map_add' a b := by funext w i; simp [archimedeanEmbeddingVector₂]
theorem archimedeanEmbeddingAddHom_apply (y : UnitaryLift.EvenUnitaryIndex 2 → F) : archimedeanEmbeddingAddHom y = archimedeanEmbeddingVector₂ y := rfl
structure Torus (c : UnitarySimilitudeSetting F) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F) where
  jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)
  hJ : ∀ v, jR (fun w => FrameComplexStructure₄ Z w *ᵥ v w) = -(I • jR v)
  T : c.D.O →+* Module.End ℂ (Fin c.D.g → ℂ)
  Γ : Submodule ℤ (Fin c.D.g → ℂ)
  E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ
  q : ℚ
  u : _root_.UnitaryShimuraModels.RatModInt ≃+ _root_.UnitaryShimuraModels.RatModInt
  lat : UnitarySimilitudeShimura.IsLat Γ
  rf : UnitarySimilitudeShimura.RForm Γ E
  mem : ∀ y, jR (archimedeanEmbeddingVector₂ y) ∈ Γ ↔ thetaX c x y ∈ c.D.Λ
  all : ∀ z ∈ Γ, ∃ y, jR (archimedeanEmbeddingVector₂ y) = z
  FormEmbeddingEqTrace : ∀ y y', E (jR (archimedeanEmbeddingVector₂ y)) (jR (archimedeanEmbeddingVector₂ y')) = ((q * Algebra.trace ℚ F (skewHermitianForm c y y') : ℚ) : ℝ)
  ActionEmbeddingEqSmul : ∀ b y, T b (jR (archimedeanEmbeddingVector₂ y)) = jR (archimedeanEmbeddingVector₂ (((c.eO b : 𝓞 F) : F) • y))
  FormAdjoint : ∀ b z w, E (T b z) w = E z (T (star b) w)
  form : ∀ y y', c.D.ψ (thetaX c x y) (thetaX c x y') =
    u (((q * Algebra.trace ℚ F (skewHermitianForm c y y') : ℚ) : ℚ) : _root_.UnitaryShimuraModels.RatModInt)
  dn : ∀ z : c.D.V, ∃ y, z - thetaX c x y ∈ c.D.Λ
  kt : ∀ j : c.D.I, Module.finrank ℂ (LinearMap.ker (T c.D.α - c.sC (c.D.τ j c.D.α) • (1 : Module.End ℂ _))) = 2
variable {c : UnitarySimilitudeSetting F} {Z : UniformisedCompactification.Frame₃ F} {x : GUa F} (C : Torus c Z x)
def Torus.rationalSpaceToComplex : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (Fin c.D.g → ℂ) := C.jR.toLinearMap.toAddMonoidHom.comp archimedeanEmbeddingAddHom
theorem Torus.rationalSpaceToComplex_apply (y) : C.rationalSpaceToComplex y = C.jR (archimedeanEmbeddingVector₂ y) := rfl
theorem thetaX_lin (b : c.D.O) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : thetaX c x (((c.eO b : 𝓞 F) : F) • y) = b • thetaX c x y := by
  apply c.eV.injective
  rw [c.eV_lin]
  simp only [thetaX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply]
  rw [rationalToAdelicVector_smul, Matrix.mulVec_smul]
theorem T_mem (b : c.D.O) {z} (hz : z ∈ C.Γ) : C.T b z ∈ C.Γ := by
  obtain ⟨y, rfl⟩ := C.all z hz
  rw [C.ActionEmbeddingEqSmul, C.mem, thetaX_lin]
  exact c.D.Λ.smul_mem b ((C.mem y).1 hz)
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def adelicPointLattice (c : UnitarySimilitudeSetting F) (x : GUa F) : Submodule ℤ (UnitaryLift.EvenUnitaryIndex 2 → F) :=
  (c.D.Λ.toAddSubgroup.comap (thetaX c x)).toIntSubmodule
theorem mem_adelicPointLattice {c : UnitarySimilitudeSetting F} {x : GUa F} {y} : y ∈ adelicPointLattice c x ↔ thetaX c x y ∈ c.D.Λ := Iff.rfl
theorem torsion_exists_nsmul_mem_adelicPointLattice (c : UnitarySimilitudeSetting F) (x : GUa F) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : ∃ n : ℕ, 0 < n ∧ n • y ∈ adelicPointLattice c x := by
  obtain ⟨n, hn, h⟩ := c.D.tors (thetaX c x y)
  exact ⟨n, hn, by rw [mem_adelicPointLattice, map_nsmul]; exact h⟩
theorem rationalToAdelicVector_eq_mulVec (c : UnitarySimilitudeSetting F) (x : GUa F) (y : UnitaryLift.EvenUnitaryIndex 2 → F) :
    rationalToAdelicVector₂ y = (x : GUa F).1.val *ᵥ c.eV (thetaX c x y) := by
  simp only [thetaX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply, mulVec_mulVec]
  rw [show (x⁻¹ : GUa F).1 = (x : GUa F).1⁻¹ from rfl, Units.mul_inv, one_mulVec]
theorem denseRange_rationalToAdelicVector : DenseRange (rationalToAdelicVector₂ : (UnitaryLift.EvenUnitaryIndex 2 → F) → UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  DenseRange.piMap fun _ => AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := F)
theorem exists_sub_mem_lattice_of_isOpen (c : UnitarySimilitudeSetting F) (x : GUa F) (hop : IsOpen (c.eV '' c.D.Λ)) (z : c.D.V) :
    ∃ y, z - thetaX c x y ∈ c.D.Λ := by
  set M := (x⁻¹ : GUa F).1.val
  have hc : Continuous fun v : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F => c.eV z - M *ᵥ v :=
    continuous_const.sub (Continuous.matrix_mulVec continuous_const continuous_id)
  obtain ⟨y, hy⟩ := denseRange_rationalToAdelicVector.exists_mem_open (hop.preimage hc) ⟨(x : GUa F).1.val *ᵥ c.eV z, by
    refine ⟨0, c.D.Λ.zero_mem, ?_⟩
    show c.eV 0 = c.eV z - M *ᵥ ((x : GUa F).1.val *ᵥ c.eV z)
    rw [map_zero, mulVec_mulVec, show M = ((x : GUa F).1⁻¹).val from rfl, Units.inv_mul, one_mulVec, sub_self]⟩
  obtain ⟨l, hl, e⟩ := hy
  refine ⟨y, ?_⟩
  have : z - thetaX c x y = l := by
    apply c.eV.injective
    rw [e, map_sub]
    simp [thetaX, M]
  rw [this]; exact hl
def omH (F : Type) [Field F] [NumberField F] : AddSubgroup (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
  AddSubgroup.pi Set.univ fun _ => (DefiniteUnitaryGroup.finiteIntegralAdeles F).toAddSubgroup
theorem isOpen_integralAdelicVectors₃ : IsOpen (omH F : Set (UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
  rw [omH, AddSubgroup.coe_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ => DefiniteUnitaryGroup.isOpen_finiteIntegralAdeles
theorem exists_nsmul_mem_integralAdelicVectors₂ (v : UnitaryLift.EvenUnitaryIndex 2 → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ M : ℕ, 0 < M ∧ M • v ∈ omH F := by
  choose M h h' using fun i => DefiniteUnitaryGroup.den_ad (v i)
  refine ⟨∏ i, M i, Finset.prod_pos fun i _ => h i, fun i _ => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Pi.smul_apply, mul_smul]
  exact nsmul_mem (h' i) _
theorem adelicPointLattice_fg (c : UnitarySimilitudeSetting F) (x : GUa F) (hcp : IsCompact (c.eV '' c.D.Λ)) : (adelicPointLattice c x).FG := by
  obtain ⟨N, hN, hK⟩ := DefiniteUnitaryGroup.den_cpt (omH F) isOpen_integralAdelicVectors₃ exists_nsmul_mem_integralAdelicVectors₂
    (hcp.image (Continuous.matrix_mulVec (continuous_const (y := (x : GUa F).1.val)) continuous_id))
  have hint : ∀ y ∈ adelicPointLattice c x, ∀ i, IsIntegral ℤ ((N : F) * y i) := fun y hy i => by
    have := hK (rationalToAdelicVector₂ y) ⟨_, ⟨_, hy, rfl⟩, (rationalToAdelicVector_eq_mulVec c x y).symm⟩ i (Set.mem_univ _)
    rw [← DefiniteUnitaryGroup.algebraMap_mem_finiteIntegralAdeles_iff, map_mul, map_natCast, ← nsmul_eq_mul]
    exact this
  let f : adelicPointLattice c x →ₗ[ℤ] (UnitaryLift.EvenUnitaryIndex 2 → 𝓞 F) := AddMonoidHom.toIntLinearMap
    { toFun := fun y i => ⟨(N : F) * y.1 i, hint y.1 y.2 i⟩
      map_zero' := funext fun i => Subtype.ext (by simp; rfl)
      map_add' := fun a b => funext fun i => Subtype.ext (by simp [mul_add]; rfl) }
  have hN' : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hf : Function.Injective f := fun a b hab => Subtype.ext (funext fun i => by
    have := congrArg (fun v : UnitaryLift.EvenUnitaryIndex 2 → 𝓞 F => ((v i : 𝓞 F) : F)) hab
    exact mul_left_cancel₀ hN' this)
  exact Module.Finite.iff_fg.1 (Module.Finite.of_injective f hf)
end MiddleDegreeVanishing.UnIff
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {c : UnitarySimilitudeSetting F} {Z : UniformisedCompactification.Frame₃ F} {x : GUa F} (C : Torus c Z x)
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem hom_uniq {T : (Fin c.D.g → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ)} {u v : Hom X X} (hu : Un.Ind h h T u)
    (hv : Un.Ind h h T v) : u = v :=
  HeckeRelationCalculus.ptDet rigid_holds₂ u v fun x _ _ _ => by
    obtain ⟨z, rfl⟩ := Un.pt_surj h x
    rw [hu z, hv z]
theorem exists_i : ∃ i : c.D.O →+* End X, ∀ b, Un.Ind h h (C.T b) (End.h (i b)) := by
  choose φ hφ using fun b => Un.ex_hom h h (C.T b) (fun z hz => T_mem C b hz)
  have h1 : φ 1 = Hom.id X := hom_uniq C h (hφ 1) fun z => by
    rw [map_one]
    exact Subtype.ext (Category.comp_id _)
  have h2 : ∀ a b, φ (a * b) = Hom.comp (φ a) (φ b) := fun a b => hom_uniq C h (hφ _) fun z => by
    rw [Hom.comp_app, hφ b, hφ a, map_mul]; rfl
  have h3 : ∀ a b, φ (a + b) = φ a + φ b := fun a b => hom_uniq C h (hφ _) fun z => by
    rw [Hom.add_app, hφ a, hφ b, map_add, LinearMap.add_apply, map_add]
  exact ⟨RingHom.mk' { toFun := φ, map_one' := h1, map_mul' := h2 } h3, hφ⟩
abbrev rationalTraceFormValue (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : ℚ := C.q * Algebra.trace ℚ F (skewHermitianForm c y y')
theorem psi_val {y y' : c.D.V} {yB yB' : UnitaryLift.EvenUnitaryIndex 2 → F} (m : ℕ) (h1 : y - thetaX c x yB ∈ c.D.Λ)
    (h2 : y' - thetaX c x yB' ∈ c.D.Λ) (hy : m • y ∈ c.D.Λ) (hy' : m • y' ∈ c.D.Λ) :
    c.D.ψ (m • y) y' = C.u ((((m : ℚ) * rationalTraceFormValue C yB yB' : ℚ) : ℚ) : RatModInt) := by
  obtain ⟨l, rfl⟩ : ∃ l, y = thetaX c x yB + l := ⟨y - thetaX c x yB, by abel⟩
  obtain ⟨l', rfl⟩ : ∃ l', y' = thetaX c x yB' + l' := ⟨y' - thetaX c x yB', by abel⟩
  have h1' : l ∈ c.D.Λ := by simpa using h1
  have h2' : l' ∈ c.D.Λ := by simpa using h2
  have a1 : c.D.ψ (m • (thetaX c x yB + l)) l' = 0 := (c.D.perf _).1 hy _ h2'
  have a2 : m • thetaX c x yB' ∈ c.D.Λ := by
    have := c.D.Λ.sub_mem hy' (Submodule.smul_of_tower_mem _ m h2')
    rwa [smul_add, add_sub_cancel_right] at this
  have a3 : c.D.ψ l (m • thetaX c x yB') = 0 := (c.D.perf _).1 h1' _ a2
  have a4 : m • c.D.ψ l (thetaX c x yB') = 0 := by rw [← map_nsmul]; exact a3
  rw [map_add, a1, add_zero, smul_add, map_add, AddMonoidHom.add_apply, map_nsmul, AddMonoidHom.nsmul_apply,
    map_nsmul, AddMonoidHom.nsmul_apply, a4, add_zero, C.form, ← map_nsmul]
  congr 1
theorem point_eq_zero_iff_mem_lattice {y : UnitaryLift.EvenUnitaryIndex 2 → F} : Un.pt h (C.rationalSpaceToComplex y) = 0 ↔ thetaX c x y ∈ c.D.Λ := by
  rw [Un.pt_zero, Torus.rationalSpaceToComplex_apply, C.mem]
theorem exists_eta : ∃ η : c.D.V →+ X.P ℂ, ∀ y yB, y - thetaX c x yB ∈ c.D.Λ → η y = Un.pt h (C.rationalSpaceToComplex yB) := by
  choose lf hlf using C.dn
  have key : ∀ yB yB', thetaX c x yB - thetaX c x yB' ∈ c.D.Λ → Un.pt h (C.rationalSpaceToComplex yB) = Un.pt h (C.rationalSpaceToComplex yB') :=
    fun a b hab => by
      rw [← sub_eq_zero, ← map_sub, ← map_sub, point_eq_zero_iff_mem_lattice C h, map_sub]
      exact hab
  refine ⟨AddMonoidHom.mk' (fun y => Un.pt h (C.rationalSpaceToComplex (lf y))) fun a b => ?_, fun y yB hy => key _ _ ?_⟩
  · rw [← map_add, ← map_add]
    refine key _ _ ?_
    have := c.D.Λ.sub_mem (c.D.Λ.add_mem (hlf a) (hlf b)) (hlf (a + b))
    convert this using 1
    simp only [map_add]; abel
  · have := c.D.Λ.sub_mem hy (hlf y)
    convert this using 1
    abel
end MiddleDegreeVanishing.UnIff
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {c : UnitarySimilitudeSetting F} {Z : UniformisedCompactification.Frame₃ F} {x : GUa F} (C : Torus c Z x)
variable {X : AbS ℂ c.D.g} {e : _} (h : UnitarySimilitudeShimura.Unif X.f X.L c.D.g C.Γ e)
theorem exists_mark (sg : ℝ) (hsg : sg = 1 ∨ sg = -1) (i : c.D.O →+* End X)
    (hi : ∀ b, Un.Ind h h (C.T b) (End.h (i b))) {M : X.A.Modules} (hp : UnitarySimilitudeShimura.HasWeilPairingOfForm sg X.f X.L C.Γ e M C.E) :
    ∃ μ : MiddleDegreeVanishing.SG.Mark c.D X i M 1, ∀ y, μ.η (thetaX c x y) = Un.pt h (C.rationalSpaceToComplex y) := by
  obtain ⟨η, hη⟩ := exists_eta C h
  obtain ⟨ζ, ζi, hζ⟩ := UniformisationSurjectivity.exists_zeta C.u sg hsg
  have hj0 : ∀ y, η (thetaX c x y) = Un.pt h (C.rationalSpaceToComplex y) := fun y => hη _ y (by simp [c.D.Λ.zero_mem])
  refine ⟨⟨η, fun b y => ?_, fun y => ?_, fun x n hn hx => ?_, ζ, ζi, fun m y y' hm hy hy' => ?_⟩, hj0⟩
  · obtain ⟨yB, hB⟩ := C.dn y
    have h1 : b • y - thetaX c x (((c.eO b : 𝓞 F) : F) • yB) ∈ c.D.Λ := by
      rw [thetaX_lin, ← smul_sub]
      exact c.D.Λ.smul_mem b hB
    rw [hη _ _ h1, hη _ _ hB, orderActionOnPoints, hi b, Torus.rationalSpaceToComplex_apply, Torus.rationalSpaceToComplex_apply, C.ActionEmbeddingEqSmul]
  · obtain ⟨yB, hB⟩ := C.dn y
    rw [hη _ _ hB, point_eq_zero_iff_mem_lattice C h]
    constructor
    · intro hh
      have := c.D.Λ.add_mem hB hh
      simpa using this
    · intro hh
      have := c.D.Λ.sub_mem hh hB
      simpa using this
  · obtain ⟨a, ha, rfl⟩ := Un.tors_pt h hn hx
    obtain ⟨l, rfl⟩ := C.all a ha
    refine ⟨thetaX c x ((n : ℚ)⁻¹ • l), ?_⟩
    rw [hj0]
    congr 1
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have e1 : l = n • ((n : ℚ)⁻¹ • l) := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [Torus.rationalSpaceToComplex_apply]
    nth_rw 2 [e1]
    rw [← C.rationalSpaceToComplex_apply (n • ((n : ℚ)⁻¹ • l)), map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn', one_smul]
    rfl
  · rw [one_mul]
    obtain ⟨yB, hB⟩ := C.dn y
    obtain ⟨yB', hB'⟩ := C.dn y'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have mem : ∀ {y : c.D.V} {yB : UnitaryLift.EvenUnitaryIndex 2 → F}, y - thetaX c x yB ∈ c.D.Λ → m • y ∈ c.D.Λ →
        C.rationalSpaceToComplex (m • yB) ∈ C.Γ := fun {y yB} h1 h2 => by
      rw [Torus.rationalSpaceToComplex_apply, C.mem, map_nsmul]
      have := c.D.Λ.sub_mem h2 (Submodule.smul_of_tower_mem _ m h1)
      rwa [smul_sub, sub_sub_cancel] at this
    have pe : ∀ yB : UnitaryLift.EvenUnitaryIndex 2 → F, (m : ℂ)⁻¹ • C.rationalSpaceToComplex (m • yB) = C.rationalSpaceToComplex yB := fun yB => by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm', one_smul]
    have W := Un.pair_W h hp hm (mem hB hy) (mem hB' hy')
    rw [pe, pe] at W
    rw [hη _ _ hB, hη _ _ hB', psi_val C m hB hB' hy hy', hζ]
    have e2 : C.E (C.rationalSpaceToComplex (m • yB)) (C.rationalSpaceToComplex (m • yB')) = (m : ℝ) * (m : ℝ) * C.E (C.rationalSpaceToComplex yB) (C.rationalSpaceToComplex yB') := by
      have s1 : ∀ y : UnitaryLift.EvenUnitaryIndex 2 → F, C.rationalSpaceToComplex (m • y) = (m : ℝ) • C.rationalSpaceToComplex y := fun y => by
        rw [map_nsmul, Nat.cast_smul_eq_nsmul]
      simp only [s1, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have e3 : sg * C.E (C.rationalSpaceToComplex (m • yB)) (C.rationalSpaceToComplex (m • yB')) / (m : ℝ) =
        sg * ((((m : ℚ) * rationalTraceFormValue C yB yB' : ℚ) : ℚ) : ℝ) := by
      rw [e2, Torus.rationalSpaceToComplex_apply, Torus.rationalSpaceToComplex_apply, C.FormEmbeddingEqTrace]
      push_cast
      field_simp
    rw [e3] at W
    exact W
theorem kottwitz_condition (un0 : DifferentialInducesHom) {i : c.D.O →+* End X} (hi : ∀ b, Un.Ind h h (C.T b) (End.h (i b)))
    (d : X.Lie) (ℓ : d.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)) (hl : IsLieDifferentialOfUniformization d C.Γ e ℓ) : MiddleDegreeVanishing.SG.KottwitzCondition₃ c.D c.sC X i := by
  let Dv : c.D.O →+* Module.End ℂ d.V := RingHom.mk'
    { toFun := fun b => ℓ.symm.toLinearMap ∘ₗ (C.T b) ∘ₗ ℓ.toLinearMap
      map_one' := LinearMap.ext fun v => by simp
      map_mul' := fun a b => LinearMap.ext fun v => by simp }
    fun a b => LinearMap.ext fun v => by simp
  have hv : ∀ b v, ℓ (Dv b v) = C.T b (ℓ v) := fun b v => by
    change ℓ (ℓ.symm _) = _
    simp
  have hD : ∀ b, Lie.IsDifferentialOf d d (End.h (i b)) (Dv b) := fun b => by
    obtain ⟨D, hD, -⟩ := lieD_holds ℂ c.D.g c.D.g X X d d (End.h (i b))
    have ind := Un.ind_of h h un0 hl hl hD
    have e1 := Un.Ind.uniq ind (hi b)
    have e2 : D = Dv b := LinearMap.ext fun v => by
      apply ℓ.injective
      rw [hv, ← e1]
      simp
    rwa [← e2]
  refine ⟨d, Dv, hD, fun j 𝔭 => ?_⟩
  set K := Dv c.D.α - c.sC (c.D.τ j c.D.α) • (1 : Module.End ℂ d.V) with hK
  have hm : Submodule.map ℓ.toLinearMap (LinearMap.ker K) =
      LinearMap.ker (C.T c.D.α - c.sC (c.D.τ j c.D.α) • (1 : Module.End ℂ _)) := by
    ext z
    simp only [Submodule.mem_map, LinearMap.mem_ker, hK, LinearMap.sub_apply, LinearMap.smul_apply,
      Module.End.one_apply, sub_eq_zero]
    constructor
    · rintro ⟨v, hv', rfl⟩
      change C.T _ (ℓ v) = _ • ℓ v
      rw [← hv, hv', map_smul]
    · intro hz
      refine ⟨ℓ.symm z, ?_, by simp⟩
      apply ℓ.injective
      simp [hv, hz]
  rw [Module.rankAtStalk_eq_finrank_of_free]
  have h1 := LinearEquiv.finrank_map_eq ℓ (LinearMap.ker K)
  rw [← h1]
  change Module.finrank ℂ (Submodule.map ℓ.toLinearMap (LinearMap.ker K)) = _
  rw [hm, C.kt j]
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix Complex
open scoped ComplexOrder ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def IsChosen (φ : F →+* ℂ) : Prop := (InfinitePlace.mk φ).embedding = φ
theorem chosen_conj (φ : F →+* ℂ) : IsChosen (ComplexEmbedding.conjugate φ) ↔ ¬ IsChosen φ := by
  unfold IsChosen
  rw [InfinitePlace.mk_conjugate_eq]
  have hr : ComplexEmbedding.conjugate φ ≠ φ := fun h =>
    IsTotallyComplex.complexEmbedding_not_isReal φ h
  rcases InfinitePlace.embedding_mk_eq φ with h | h <;> rw [h]
  · exact ⟨fun e => absurd e.symm hr, fun e => absurd rfl e⟩
  · exact ⟨fun _ => hr, fun _ => rfl⟩
def chosenEquiv : {φ : F →+* ℂ // IsChosen φ} ≃ InfinitePlace F where
  toFun φ := InfinitePlace.mk φ.1
  invFun w := ⟨w.embedding, by unfold IsChosen; rw [InfinitePlace.mk_embedding]⟩
  left_inv φ := Subtype.ext φ.2
  right_inv w := InfinitePlace.mk_embedding w
theorem trace_places (t : F) : ((Algebra.trace ℚ F t : ℚ) : ℝ) = ∑ w : InfinitePlace F, 2 * (w.embedding t).re := by
  rw [_root_.UnitaryShimuraModels.UsS.trace_pair IsChosen chosen_conj t]
  exact Fintype.sum_equiv chosenEquiv _ _ fun φ => by
    change _ = 2 * ((InfinitePlace.mk φ.1).embedding t).re
    rw [φ.2]
theorem finrank_places : Module.finrank ℚ F = 2 * Fintype.card (InfinitePlace F) := by
  rw [_root_.UnitaryShimuraModels.UsS.card_pair IsChosen chosen_conj, Fintype.card_congr chosenEquiv]
theorem sh_map (w : InfinitePlace F) : (UnitaryLift.EvenFormMatrix 2 F).map w.embedding = Sfm ℂ := by
  rw [UnitaryLift.EvenFormMatrix, Sfm, fromBlocks_map]; simp
theorem emb_form (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) (w : InfinitePlace F) :
    star (archimedeanEmbeddingVector₂ y w) ⬝ᵥ (Sfm ℂ *ᵥ archimedeanEmbeddingVector₂ y' w) = w.embedding (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ y')) := by
  rw [RingHom.map_dotProduct]
  congr 1
  · funext i; simp [archimedeanEmbeddingVector₂, emb_star]
  · funext i; rw [Function.comp_apply, RingHom.map_mulVec, sh_map]; rfl
theorem archimedeanRiemannForm_embedding_eq_trace (c : UnitarySimilitudeSetting F) (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) :
    archimedeanRiemannForm c (archimedeanEmbeddingVector₂ y) (archimedeanEmbeddingVector₂ y') = ((Algebra.trace ℚ F (skewHermitianForm c y y') : ℚ) : ℝ) := by
  rw [archimedeanRiemannForm_apply, trace_places]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [localPairing₂, emb_form, ← map_mul]; rfl
theorem finrank_H : Module.finrank ℝ (HSp F) = 8 * Fintype.card (InfinitePlace F) := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Complex.finrank_real_complex]
  simp; ring
theorem g_eq (c : UnitarySimilitudeSetting F) : c.D.g = 4 * Fintype.card (InfinitePlace F) := by
  have h1 : Module.finrank ℤ c.D.O = Module.finrank ℤ (𝓞 F) :=
    LinearEquiv.finrank_eq c.eO.toAddEquiv.toIntLinearEquiv
  rw [← c.D.rk, h1, RingOfIntegers.rank, finrank_places]; ring
theorem finrank_H_g (c : UnitarySimilitudeSetting F) : Module.finrank ℝ (HSp F) = 2 * c.D.g := by
  rw [finrank_H, g_eq]; ring
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix Complex Module
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def mixedSpaceToPlaces₂ : mixedEmbedding.mixedSpace F →ₗ[ℝ] (InfinitePlace F → ℂ) where
  toFun p w := p.2 ⟨w, IsTotallyComplex.isComplex w⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem mixedSpaceToPlaces_surjective₂ : Function.Surjective (mixedSpaceToPlaces₂ (F := F)) := fun f => ⟨(0, fun w => f w.1), rfl⟩
theorem span_range_placeEmbeddings : Submodule.span ℝ (Set.range fun a : F => fun w : InfinitePlace F => w.embedding a) = ⊤ := by
  have h1 : Submodule.span ℝ (Set.range (mixedEmbedding F)) = ⊤ := by
    refine eq_top_iff.2 ((mixedEmbedding.latticeBasis F).span_eq.symm.le.trans (Submodule.span_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (mixedEmbedding.latticeBasis_apply F i).symm⟩
  have h2 := congrArg (Submodule.map mixedSpaceToPlaces₂) h1
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2 mixedSpaceToPlaces_surjective₂] at h2
  refine eq_top_iff.2 (h2.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a, funext fun w => by simp [mixedSpaceToPlaces₂]⟩
def insertCoord (i : RankFourIndex) : (InfinitePlace F → ℂ) →ₗ[ℝ] HSp F where
  toFun g w := Pi.single i (g w)
  map_add' g g' := by funext w j; by_cases h : j = i <;> simp [Pi.single_apply, h]
  map_smul' r g := by funext w j; by_cases h : j = i <;> simp [Pi.single_apply, h]
theorem insertCoord_emb (i : RankFourIndex) (a : F) : insertCoord i (fun w => w.embedding a) = archimedeanEmbeddingVector₂ (Pi.single i a) := by
  funext w j
  simp only [insertCoord, LinearMap.coe_mk, AddHom.coe_mk, archimedeanEmbeddingVector₂, Pi.single_apply]
  split_ifs <;> simp
theorem span_range_archimedeanEmbeddingVector : Submodule.span ℝ (Set.range (archimedeanEmbeddingVector₂ : (UnitaryLift.EvenUnitaryIndex 2 → F) → HSp F)) = ⊤ := by
  refine eq_top_iff.2 fun Y _ => ?_
  have hY : Y = ∑ i, insertCoord i (fun w => Y w i) := by
    funext w j; simp [insertCoord, Finset.sum_apply, Pi.single_apply]
  rw [hY]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h := congrArg (Submodule.map (insertCoord (F := F) i)) (span_range_placeEmbeddings (F := F))
  rw [Submodule.map_span, Submodule.map_top] at h
  have : insertCoord i (fun w => Y w i) ∈ LinearMap.range (insertCoord (F := F) i) := ⟨_, rfl⟩
  rw [← h] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨_, (insertCoord_emb i a).symm⟩
theorem archimedeanEmbeddingVector_map_add (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : archimedeanEmbeddingVector₂ (y + y') = archimedeanEmbeddingVector₂ y + archimedeanEmbeddingVector₂ y' := by funext w i; simp [archimedeanEmbeddingVector₂]
theorem archimedeanEmbeddingVector_smul (q : ℚ) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : archimedeanEmbeddingVector₂ (q • y) = (q : ℝ) • archimedeanEmbeddingVector₂ y := by
  funext w i; simp [archimedeanEmbeddingVector₂, Rat.smul_def]
theorem archimedeanEmbeddingVector_sum {ι : Type} (s : Finset ι) (f : ι → UnitaryLift.EvenUnitaryIndex 2 → F) : archimedeanEmbeddingVector₂ (∑ l ∈ s, f l) = ∑ l ∈ s, archimedeanEmbeddingVector₂ (f l) := by
  funext w i; simp [archimedeanEmbeddingVector₂, Finset.sum_apply]
theorem finrank_rat_eq_finrank_real : finrank ℚ (UnitaryLift.EvenUnitaryIndex 2 → F) = finrank ℝ (HSp F) := by
  rw [finrank_H, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, finrank_places]; simp; ring
theorem linearIndependent_archimedeanEmbeddingVector {ι : Type} [Fintype ι] (u : Basis ι ℚ (UnitaryLift.EvenUnitaryIndex 2 → F)) :
    LinearIndependent ℝ (fun l => archimedeanEmbeddingVector₂ (u l) : ι → HSp F) := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  · rw [← span_range_archimedeanEmbeddingVector]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, rfl⟩
    rw [← u.sum_repr y, archimedeanEmbeddingVector_sum]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [archimedeanEmbeddingVector_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rw [← finrank_rat_eq_finrank_real, finrank_eq_card_basis u]
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
variable {F : Type} [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F)
theorem chi_surj : Function.Surjective c.χ := fun x => by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hd : (Module.finrank ℚ F : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  refine ⟨algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (algebraMap ℚ F (r / Module.finrank ℚ F)), ?_⟩
  rw [c.χ_rat, Algebra.trace_algebraMap]
  simp only [nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hd]
theorem character_mul_eq_zero_of_isLimitOfIntegers {ε : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hε : IsLimitOfIntegers ε) {a : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (ha : c.χ a = 0) : c.χ (ε * a) = 0 := by
  obtain ⟨N, hN, hNa⟩ := DefiniteUnitaryGroup.den_ad a
  obtain ⟨m, r, hr, e⟩ := hε N hN
  have e1 : ε * a = m • a + r * (N • a) := by
    have : ε = (m : AutomorphicRepresentationsGL.FiniteAdeles₄ F) + (N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r := by rw [← e]; ring
    rw [this, zsmul_eq_mul, nsmul_eq_mul]; ring
  rw [e1, map_add, map_zsmul, ha, smul_zero, zero_add]
  exact c.χ_int _ (mul_mem hr hNa)
theorem exists_addMonoidHom_character_mul {ε : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hε : IsLimitOfIntegers ε) :
    ∃ G : _root_.UnitaryShimuraModels.RatModInt →+ _root_.UnitaryShimuraModels.RatModInt, ∀ a, G (c.χ a) = c.χ (ε * a) := by
  let s := Function.surjInv (chi_surj c)
  have hs : ∀ x, c.χ (s x) = x := Function.surjInv_eq _
  have h0 : ∀ a b, c.χ a = c.χ b → c.χ (ε * a) = c.χ (ε * b) := fun a b h => by
    have := character_mul_eq_zero_of_isLimitOfIntegers c hε (a := a - b) (by rw [map_sub, h, sub_self])
    rwa [mul_sub, map_sub, sub_eq_zero] at this
  refine ⟨AddMonoidHom.mk' (fun x => c.χ (ε * s x)) fun x y => ?_, fun a => h0 _ _ (hs _)⟩
  rw [← map_add, ← mul_add]
  exact h0 _ _ (by rw [map_add, hs, hs, hs])
theorem exists_addEquiv_character_mul₂ {ε ε' : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hε : IsLimitOfIntegers ε) (hε' : IsLimitOfIntegers ε') (h : ε * ε' = 1) :
    ∃ u : _root_.UnitaryShimuraModels.RatModInt ≃+ _root_.UnitaryShimuraModels.RatModInt, ∀ a, c.χ (ε * a) = u (c.χ a) := by
  obtain ⟨G, hG⟩ := exists_addMonoidHom_character_mul c hε
  obtain ⟨G', hG'⟩ := exists_addMonoidHom_character_mul c hε'
  refine ⟨{ toFun := G, invFun := G', left_inv := fun x => ?_, right_inv := fun x => ?_, map_add' := map_add G },
    fun a => (hG a).symm⟩
  · obtain ⟨a, rfl⟩ := chi_surj c x
    rw [hG, hG', ← mul_assoc, mul_comm ε', h, one_mul]
  · obtain ⟨a, rfl⟩ := chi_surj c x
    rw [hG', hG, ← mul_assoc, h, one_mul]
theorem star_algebraMap_finiteAdeles (a : F) : star (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star a) := (UnitaryLift.cA F).ext a
theorem rationalToAdelicVector_form (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : star (rationalToAdelicVector₂ y) ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ rationalToAdelicVector₂ y') =
    algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ y')) := by
  have hS : UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) = (UnitaryLift.EvenFormMatrix 2 F).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
    rw [UnitaryLift.EvenFormMatrix, UnitaryLift.EvenFormMatrix, fromBlocks_map]; simp
  rw [RingHom.map_dotProduct, hS]
  congr 1
  · funext i; simp [rationalToAdelicVector₂, star_algebraMap_finiteAdeles]
  · funext i; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
theorem form_split (x : GUa F) : ∃ (q : ℚ) (u : _root_.UnitaryShimuraModels.RatModInt ≃+ _root_.UnitaryShimuraModels.RatModInt), 0 < q ∧ ∀ y y',
    c.D.ψ (thetaX c x y) (thetaX c x y') = u (((q * Algebra.trace ℚ F (skewHermitianForm c y y') : ℚ) : ℚ) : _root_.UnitaryShimuraModels.RatModInt) := by
  obtain ⟨ν, hν⟩ := (x⁻¹ : GUa F).2
  obtain ⟨q, ε, ε', hq, h1, h2, h3, h4⟩ := MiddleDegreeVanishing.UnIff.split (k := F) ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F)
    (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ν : UnitarySimilitudeShimura.RationalFiniteAdeles F).2 (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F)).2
    (by rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Subring.coe_one]) one_ne_zero
  obtain ⟨u, hu⟩ := exists_addEquiv_character_mul₂ c h1 h2 h3
  refine ⟨q, u, by simpa using hq, fun y y' => ?_⟩
  set X := (x⁻¹ : GUa F).1.val
  have e1 : star (X *ᵥ rationalToAdelicVector₂ y) ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ (X *ᵥ rationalToAdelicVector₂ y')) =
      ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ y')) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hν, smul_mulVec,
      dotProduct_smul, smul_eq_mul, rationalToAdelicVector_form]
  rw [c.ψ_eq]
  simp only [thetaX, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.apply_symm_apply]
  rw [e1, h4, skewHermitianForm, show algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) c.ξ * (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : F) * ε *
      algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ y'))) = ε * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((q : F) * (c.ξ *
      (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ y')))) by rw [map_mul, map_mul]; ring, hu, c.χ_rat]
  congr 1
  rw [show ((q : F) * (c.ξ * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ y')))) = q • (c.ξ * (star y ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 F *ᵥ y'))) by
    rw [Rat.smul_def], map_smul, smul_eq_mul]
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix Complex Module
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem sep_emb (c : UnitarySimilitudeSetting F) {ψ ψ' : F →+* ℂ} (h : ψ ((c.eO c.D.α : 𝓞 F) : F) = ψ' ((c.eO c.D.α : 𝓞 F) : F)) :
    ψ = ψ' := by
  obtain ⟨j1, rfl⟩ := c.emb.surjective ψ
  obtain ⟨j2, rfl⟩ := c.emb.surjective ψ'
  rw [← c.emb_eq, ← c.emb_eq] at h
  rw [c.D.sep (c.sC_inj h)]
theorem emb_eq_iff (c : UnitarySimilitudeSetting F) (w : InfinitePlace F) (φ : F →+* ℂ) :
    w.embedding ((c.eO c.D.α : 𝓞 F) : F) = φ ((c.eO c.D.α : 𝓞 F) : F) ↔ w.embedding = φ :=
  ⟨sep_emb c, fun h => by rw [h]⟩
theorem place_eq {w : InfinitePlace F} {φ : F →+* ℂ} (h : w.embedding = φ ∨ w.embedding = ComplexEmbedding.conjugate φ) :
    w = InfinitePlace.mk φ := by
  rcases h with h | h
  · rw [← InfinitePlace.mk_embedding w, h]
  · rw [← InfinitePlace.mk_embedding w, h, InfinitePlace.mk_conjugate_eq]
theorem finrank_restrictScalars_real {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (N : Submodule ℂ M) :
    finrank ℝ (N.restrictScalars ℝ) = 2 * finrank ℂ N := by
  rw [← Complex.finrank_real_complex, Module.finrank_mul_finrank]; rfl
theorem range_sub_iff {P : Matrix RankFourIndex RankFourIndex ℂ} (hP : P * P = P) (y : RankFourIndex → ℂ) :
    y ∈ LinearMap.range (1 - P).toLin' ↔ P *ᵥ y = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [Matrix.toLin'_apply, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, zero_mulVec]
  · intro h; exact ⟨y, by rw [Matrix.toLin'_apply, sub_mulVec, one_mulVec, h, sub_zero]⟩
theorem range_iff {P : Matrix RankFourIndex RankFourIndex ℂ} (hP : P * P = P) (y : RankFourIndex → ℂ) :
    y ∈ LinearMap.range P.toLin' ↔ y - P *ᵥ y = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    rw [Matrix.toLin'_apply, mulVec_mulVec, hP, sub_self]
  · intro h; exact ⟨y, by rw [Matrix.toLin'_apply]; exact (sub_eq_zero.1 h).symm⟩
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix Complex Module
open scoped ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UnIff
open UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {Z : Frame₃ F}
theorem idem_sub {P : Matrix RankFourIndex RankFourIndex ℂ} (hP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]; abel
theorem ker_char (c : UnitarySimilitudeSetting F) (hZ : IsNeg Z) (j : c.D.I) : ∃ (w₀ : InfinitePlace F) (G : Matrix RankFourIndex RankFourIndex ℂ),
    G * G = G ∧ G.trace = 2 ∧ ∀ Y : HSp F, (∀ w, w.embedding ((c.eO c.D.α : 𝓞 F) : F) • Y w =
      (c.sC (c.D.τ j c.D.α)).re • Y w - (c.sC (c.D.τ j c.D.α)).im • (planeComplexStructure (Z w) *ᵥ Y w)) ↔
      (∀ w, w ≠ w₀ → Y w = 0) ∧ Y w₀ ∈ LinearMap.range G.toLin' := by
  set a := ((c.eO c.D.α : 𝓞 F) : F)
  set φ := c.emb j
  rw [c.emb_eq j c.D.α]
  have nr : ComplexEmbedding.conjugate φ ≠ φ := IsTotallyComplex.complexEmbedding_not_isReal φ
  have hc : ∀ w : InfinitePlace F, w.embedding a = conj (φ a) ↔ w.embedding = ComplexEmbedding.conjugate φ :=
    fun w => by rw [← ComplexEmbedding.conjugate_coe_eq]; exact emb_eq_iff c w _
  have hd : ∀ w : InfinitePlace F, w.embedding a = φ a ↔ w.embedding = φ := fun w => emb_eq_iff c w φ
  have hu : ∀ w, IsUnit ((Z w)ᴴ * Sfm ℂ * Z w).det := fun w => det_unit (hZ w)
  refine ⟨InfinitePlace.mk φ, ?_⟩
  rcases InfinitePlace.embedding_mk_eq φ with hA | hB
  · refine ⟨1 - planeOrthogonalProjection (Z (InfinitePlace.mk φ)), idem_sub (planeOrthogonalProjection_mul_self (hu _)), ?_, fun Y => ?_⟩
    · rw [Matrix.trace_sub, Matrix.trace_one, trace_planeOrthogonalProjection (hu _)]; simp; norm_num
    simp only [char_iff (hu _)]
    rw [range_sub_iff (planeOrthogonalProjection_mul_self (hu _))]
    have ne1 : ∀ w : InfinitePlace F, w.embedding a - conj (φ a) ≠ 0 := fun w e => by
      have h1 := (hc w).1 (sub_eq_zero.1 e)
      have h2 := place_eq (Or.inr h1)
      rw [h2, hA] at h1; exact nr h1.symm
    constructor
    · intro h
      refine ⟨fun w hw => ?_, (smul_eq_zero.1 (h _).1).resolve_left (ne1 _)⟩
      have ne2 : w.embedding a - φ a ≠ 0 := fun e => hw (place_eq (Or.inl ((hd w).1 (sub_eq_zero.1 e))))
      have h1 := (smul_eq_zero.1 (h w).1).resolve_left (ne1 w)
      have h2 := (smul_eq_zero.1 (h w).2).resolve_left ne2
      rw [h1, sub_zero] at h2; exact h2
    · rintro ⟨h0, hP⟩ w
      by_cases hw : w = InfinitePlace.mk φ
      · subst hw; exact ⟨by rw [hP, smul_zero], by rw [hA, sub_self, zero_smul]⟩
      · rw [h0 w hw]; simp
  · refine ⟨planeOrthogonalProjection (Z (InfinitePlace.mk φ)), planeOrthogonalProjection_mul_self (hu _), trace_planeOrthogonalProjection (hu _), fun Y => ?_⟩
    simp only [char_iff (hu _)]
    rw [range_iff (planeOrthogonalProjection_mul_self (hu _))]
    have ne1 : ∀ w : InfinitePlace F, w.embedding a - φ a ≠ 0 := fun w e => by
      have h1 := (hd w).1 (sub_eq_zero.1 e)
      have h2 := place_eq (Or.inl h1)
      rw [h2, hB] at h1; exact nr h1
    constructor
    · intro h
      refine ⟨fun w hw => ?_, (smul_eq_zero.1 (h _).2).resolve_left (ne1 _)⟩
      have ne2 : w.embedding a - conj (φ a) ≠ 0 := fun e => hw (place_eq (Or.inr ((hc w).1 (sub_eq_zero.1 e))))
      have h1 := (smul_eq_zero.1 (h w).1).resolve_left ne2
      have h2 := (smul_eq_zero.1 (h w).2).resolve_left (ne1 w)
      rw [h1, sub_zero] at h2; exact h2
    · rintro ⟨h0, hP⟩ w
      by_cases hw : w = InfinitePlace.mk φ
      · subst hw
        refine ⟨?_, by rw [hP, smul_zero]⟩
        rw [hB, ComplexEmbedding.conjugate_coe_eq, sub_self, zero_smul]
      · rw [h0 w hw]; simp
theorem finrank_ker_orderAction_kottwitz {g : ℕ} (ι : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (hι : ∀ v, ι (frameComplexStructure Z v) = -(I • ι v)) (c : UnitarySimilitudeSetting F)
    (hZ : IsNeg Z) (j : c.D.I) :
    finrank ℂ (LinearMap.ker (orderAction ι hι c c.D.α - c.sC (c.D.τ j c.D.α) • (1 : Module.End ℂ _))) = 2 := by
  obtain ⟨w₀, G, hG, hGt, hchar⟩ := ker_char c hZ j
  set K := LinearMap.ker (orderAction ι hι c c.D.α - c.sC (c.D.τ j c.D.α) • (1 : Module.End ℂ (Fin g → ℂ)))
  set f : (RankFourIndex → ℂ) →ₗ[ℝ] (Fin g → ℂ) := ι.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ : InfinitePlace F => RankFourIndex → ℂ) w₀
  have hf : Function.Injective f := ι.injective.comp fun u v h => by
    simpa using congrFun (show Pi.single (M := fun _ : InfinitePlace F => RankFourIndex → ℂ) w₀ u = Pi.single w₀ v from h) w₀
  have hK : K.restrictScalars ℝ = ((LinearMap.range G.toLin').restrictScalars ℝ).map f := by
    ext z
    obtain ⟨Y, rfl⟩ := ι.surjective z
    rw [Submodule.restrictScalars_mem]
    change ι Y ∈ LinearMap.ker (opT ι hι ((c.eO c.D.α : 𝓞 F) : F) - _ • 1) ↔ _
    rw [mem_ker_iff, hchar, Submodule.mem_map]
    constructor
    · rintro ⟨h0, hq⟩
      refine ⟨Y w₀, hq, ?_⟩
      change ι (Pi.single w₀ (Y w₀)) = ι Y
      congr 1; funext w
      by_cases hw : w = w₀
      · subst hw; simp
      · rw [Pi.single_eq_of_ne hw, h0 w hw]
    · rintro ⟨q, hq, e⟩
      have hY : Y = Pi.single (M := fun _ : InfinitePlace F => RankFourIndex → ℂ) w₀ q := ι.injective e.symm
      subst hY
      exact ⟨fun w hw => Pi.single_eq_of_ne hw _, by simpa using hq⟩
  have h1 := finrank_restrictScalars_real K
  rw [hK, (Submodule.equivMapOfInjective f hf _).finrank_eq.symm, finrank_restrictScalars_real, finrank_range_idem G hG hGt] at h1
  omega
end MiddleDegreeVanishing.UnIff
end
end
section
open NumberField Matrix Complex Module
open scoped ComplexOrder ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.TorusRiemannForm
open MiddleDegreeVanishing MiddleDegreeVanishing.UnIff UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def mulC (c : InfinitePlace F → ℂ) : Module.End ℝ (HSp F) where
  toFun Y w := c w • Y w
  map_add' Y Y' := by funext w; simp [smul_add]
  map_smul' r Y := by funext w; exact smul_comm (c w) r (Y w)
theorem mulC_apply (c : InfinitePlace F → ℂ) (Y : HSp F) (w) : mulC c Y w = c w • Y w := rfl
theorem mulC_add (c c' : InfinitePlace F → ℂ) (Y : HSp F) : mulC (c + c') Y = mulC c Y + mulC c' Y := by
  funext w; simp [mulC_apply, add_smul]
theorem mulC_smul (r : ℝ) (c : InfinitePlace F → ℂ) (Y : HSp F) : mulC (r • c) Y = r • mulC c Y := by
  funext w i; simp only [mulC_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring
theorem comm_all {J : Module.End ℝ (HSp F)} (h : ∀ (a : F) Y, J (mulH a Y) = mulH a (J Y))
    (c : InfinitePlace F → ℂ) (Y : HSp F) : J (mulC c Y) = mulC c (J Y) := by
  have hm : c ∈ Submodule.span ℝ (Set.range fun a : F => fun w : InfinitePlace F => w.embedding a) :=
    span_range_placeEmbeddings (F := F) ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h a Y
  | zero =>
    have e : ∀ Y : HSp F, mulC 0 Y = 0 := fun Y => by funext w; simp [mulC_apply]
    rw [e, e, map_zero]
  | add x y _ _ hx hy => rw [mulC_add, map_add, hx, hy, mulC_add]
  | smul r x _ hx => rw [mulC_smul, map_smul, hx, mulC_smul]
theorem mulC_single (w : InfinitePlace F) (Y : HSp F) : mulC (Pi.single w 1) Y = Pi.single w (Y w) := by
  funext u
  by_cases h : u = w
  · subst h; simp [mulC_apply]
  · simp [mulC_apply, h]
theorem mulC_const (w : InfinitePlace F) (c : ℂ) (v : RankFourIndex → ℂ) :
    mulC (fun _ => c) (Pi.single w v : HSp F) = Pi.single w (c • v) := by
  funext u
  by_cases h : u = w
  · subst h; simp [mulC_apply]
  · simp [mulC_apply, h]
def Tm (J : Module.End ℝ (HSp F)) (h : ∀ (a : F) Y, J (mulH a Y) = mulH a (J Y)) (w : InfinitePlace F) :
    (RankFourIndex → ℂ) →ₗ[ℂ] (RankFourIndex → ℂ) where
  toFun v := J (Pi.single w v) w
  map_add' v v' := by rw [Pi.single_add, map_add]; rfl
  map_smul' c v := by
    rw [← mulC_const, comm_all h]; rfl
theorem placeComponent_apply₂ (J : Module.End ℝ (HSp F)) (h) (w : InfinitePlace F) (v) : Tm J h w v = J (Pi.single w v) w := rfl
theorem J_at {J : Module.End ℝ (HSp F)} (h) (Y : HSp F) (w) : J Y w = Tm J h w (Y w) := by
  rw [placeComponent_apply₂, ← mulC_single, comm_all h, mulC_apply]; simp
theorem J_single {J : Module.End ℝ (HSp F)} (h) (w) (v : RankFourIndex → ℂ) :
    J (Pi.single w v : HSp F) = Pi.single w (Tm J h w v) := by
  funext u
  by_cases e : u = w
  · subst e; simp [placeComponent_apply₂]
  · rw [J_at h]; simp [e]
theorem placeComponent_sq {J : Module.End ℝ (HSp F)} (h) (hJ : ∀ Y, J (J Y) = -Y) (w) (v : RankFourIndex → ℂ) :
    Tm J h w (Tm J h w v) = -v := by
  have := congrFun (hJ (Pi.single w v)) w
  rw [J_at h, J_at h] at this
  simpa using this
def TransportedComplexStructure₂ {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) : Module.End ℝ (HSp F) where
  toFun Y := jR.symm (I • jR Y)
  map_add' Y Y' := by simp [smul_add]
  map_smul' r Y := by simp [smul_comm I r]
theorem map_transportedComplexStructure₂ {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (Y) : jR (TransportedComplexStructure₂ jR Y) = I • jR Y := by simp [TransportedComplexStructure₂]
theorem transportedComplexStructure_sq {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (Y) : TransportedComplexStructure₂ jR (TransportedComplexStructure₂ jR Y) = -Y := by
  apply jR.injective
  rw [map_transportedComplexStructure₂, map_transportedComplexStructure₂, smul_smul, I_mul_I]; simp
theorem rho_lin {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (ρ : F →+* Module.End ℂ (Fin g → ℂ))
    (hl : ∀ (a : F) y, jR (archimedeanEmbeddingVector₂ (a • y)) = ρ a (jR (archimedeanEmbeddingVector₂ y))) (a : F) (Y : HSp F) : jR (mulH a Y) = ρ a (jR Y) := by
  have hm : Y ∈ Submodule.span ℝ (Set.range (archimedeanEmbeddingVector₂ : (UnitaryLift.EvenUnitaryIndex 2 → F) → HSp F)) := span_range_archimedeanEmbeddingVector (F := F) ▸ Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    rw [← hl]; congr 1; funext w i; simp [archimedeanScalarMul_apply, archimedeanEmbeddingVector₂]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, map_smul, hx, map_smul jR, LinearMap.map_smul_of_tower]
theorem transportedComplexStructure_scalarMul {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (ρ : F →+* Module.End ℂ (Fin g → ℂ))
    (hl : ∀ (a : F) y, jR (archimedeanEmbeddingVector₂ (a • y)) = ρ a (jR (archimedeanEmbeddingVector₂ y))) (a : F) (Y : HSp F) :
    TransportedComplexStructure₂ jR (mulH a Y) = mulH a (TransportedComplexStructure₂ jR Y) := by
  apply jR.injective
  rw [map_transportedComplexStructure₂, rho_lin jR ρ hl, rho_lin jR ρ hl, map_transportedComplexStructure₂, map_smul]
end DerivedPatching.TorusRiemannForm
end
end
section
open NumberField Matrix Complex Module
open scoped ComplexOrder ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.TorusRiemannForm
open MiddleDegreeVanishing MiddleDegreeVanishing.UnIff UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem fin_le {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N] [Module ℝ M] [Module ℝ N]
    [IsScalarTower ℝ ℂ M] [IsScalarTower ℝ ℂ N] [Module.Finite ℝ N] (A : Submodule ℂ M) (B : Submodule ℂ N)
    (f : M →ₗ[ℝ] N) (hf : Function.Injective f) (h : ∀ v ∈ A, f v ∈ B) : finrank ℂ A ≤ finrank ℂ B := by
  let f' : A.restrictScalars ℝ →ₗ[ℝ] B.restrictScalars ℝ := (f.domRestrict _).codRestrict _ fun v => h v v.2
  have hi : Function.Injective f' := fun x y e => Subtype.ext (hf (congrArg Subtype.val e))
  have h0 := LinearMap.finrank_le_finrank_of_injective hi
  have e1 : finrank ℝ ℂ * finrank ℂ A = finrank ℝ (A.restrictScalars ℝ) := Module.finrank_mul_finrank ℝ ℂ A
  have e2 : finrank ℝ ℂ * finrank ℂ B = finrank ℝ (B.restrictScalars ℝ) := Module.finrank_mul_finrank ℝ ℂ B
  rw [← e1, ← e2, Complex.finrank_real_complex] at h0
  omega
def ImaginaryEigenspace₂ (T : (RankFourIndex → ℂ) →ₗ[ℂ] (RankFourIndex → ℂ)) (ε : ℝ) : Submodule ℂ (RankFourIndex → ℂ) :=
  LinearMap.ker (T - ((ε : ℂ) * I) • LinearMap.id)
theorem mem_imaginaryEigenspace_iff₂ {T : (RankFourIndex → ℂ) →ₗ[ℂ] (RankFourIndex → ℂ)} {ε : ℝ} {v} : v ∈ ImaginaryEigenspace₂ T ε ↔ T v = ((ε : ℂ) * I) • v := by
  simp [ImaginaryEigenspace₂, sub_eq_zero]
theorem sum_ge {T : (RankFourIndex → ℂ) →ₗ[ℂ] (RankFourIndex → ℂ)} (hT : ∀ v, T (T v) = -v) : 4 ≤ finrank ℂ (ImaginaryEigenspace₂ T 1) + finrank ℂ (ImaginaryEigenspace₂ T (-1)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (T - (((-1 : ℝ) : ℂ) * I) • LinearMap.id)
  have h4 : finrank ℂ (RankFourIndex → ℂ) = 4 := by simp [RankFourIndex]
  have hle : LinearMap.range (T - (((-1 : ℝ) : ℂ) * I) • LinearMap.id) ≤ ImaginaryEigenspace₂ T 1 := by
    rintro _ ⟨v, rfl⟩
    rw [mem_imaginaryEigenspace_iff₂]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, hT]
    ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; push_cast
    linear_combination (-(v i)) * I_mul_I
  have := Submodule.finrank_mono hle
  rw [h4] at h
  unfold ImaginaryEigenspace₂ at *
  omega
theorem dec {T : (RankFourIndex → ℂ) →ₗ[ℂ] (RankFourIndex → ℂ)} (hT : ∀ v, T (T v) = -v) (v) : ∃ p ∈ ImaginaryEigenspace₂ T 1, ∃ m ∈ ImaginaryEigenspace₂ T (-1), v = p + m := by
  refine ⟨(1 / 2 : ℂ) • (v - I • T v), mem_imaginaryEigenspace_iff₂.2 ?_, (1 / 2 : ℂ) • (v + I • T v), mem_imaginaryEigenspace_iff₂.2 ?_, ?_⟩
  · simp only [map_smul, map_sub, hT]
    ext i; simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; push_cast
    linear_combination ((1 / 2 : ℂ) * T v i) * I_mul_I
  · simp only [map_smul, map_add, hT]
    ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; push_cast
    linear_combination ((1 / 2 : ℂ) * T v i) * I_mul_I
  · ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
section
variable {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (ρ : F →+* Module.End ℂ (Fin g → ℂ))
  (hl : ∀ (a : F) y, jR (archimedeanEmbeddingVector₂ (a • y)) = ρ a (jR (archimedeanEmbeddingVector₂ y)))
include hl
theorem j_smul (w : InfinitePlace F) {ε : ℝ} (hε : ε * ε = 1) {v : RankFourIndex → ℂ}
    (hv : v ∈ ImaginaryEigenspace₂ (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w) ε) (c : ℂ) :
    jR (Pi.single w (c • v)) = ((c.re : ℂ) + c.im * ε * I) • jR (Pi.single w v) := by
  have hc : ((ε : ℂ) * ε) = 1 := by exact_mod_cast hε
  have e : (Pi.single w (c • v) : HSp F) = c.re • (Pi.single w v : HSp F) + (c.im * ε) • TransportedComplexStructure₂ jR (Pi.single w v) := by
    rw [J_single (transportedComplexStructure_scalarMul jR ρ hl), mem_imaginaryEigenspace_iff₂.1 hv]
    funext u i
    by_cases h : u = w
    · subst h
      simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      push_cast
      nth_rw 1 [← re_add_im c]
      linear_combination (-(c.im : ℂ) * I * v i) * hc
    · simp [h]
  rw [e, map_add, map_smul, map_smul, map_transportedComplexStructure₂]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring
theorem eig_mem (w : InfinitePlace F) {ε : ℝ} (hε : ε * ε = 1) (φ : F →+* ℂ)
    (hφ : ∀ a, φ a = ((w.embedding a).re : ℂ) + (w.embedding a).im * ε * I) {v : RankFourIndex → ℂ}
    (hv : v ∈ ImaginaryEigenspace₂ (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w) ε) : jR (Pi.single w v) ∈ UniformisationExists₃.Eig ρ φ := by
  refine Submodule.mem_iInf _ |>.2 fun a => ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero,
    ← rho_lin jR ρ hl, hφ, ← j_smul jR ρ hl w hε hv]
  congr 1
  funext u
  by_cases h : u = w
  · subst h; simp [archimedeanScalarMul_apply]
  · simp [archimedeanScalarMul_apply, h]
theorem rank_le (w : InfinitePlace F) {ε : ℝ} (hε : ε * ε = 1) (φ : F →+* ℂ)
    (hφ : ∀ a, φ a = ((w.embedding a).re : ℂ) + (w.embedding a).im * ε * I) :
    finrank ℂ (ImaginaryEigenspace₂ (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w) ε) ≤ finrank ℂ (UniformisationExists₃.Eig ρ φ) :=
  fin_le _ _ (jR.toLinearMap ∘ₗ LinearMap.single ℝ (fun _ => RankFourIndex → ℂ) w)
    (fun _ _ e => Pi.single_injective w (jR.injective e)) fun _ hv => eig_mem jR ρ hl w hε φ hφ hv
theorem rank_two (hk : ∀ φ : F →+* ℂ, finrank ℂ (UniformisationExists₃.Eig ρ φ) = 2) (w : InfinitePlace F) :
    finrank ℂ (ImaginaryEigenspace₂ (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w) 1) = 2 ∧
    finrank ℂ (ImaginaryEigenspace₂ (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w) (-1)) = 2 := by
  have h1 := rank_le jR ρ hl w (ε := 1) (by norm_num) w.embedding fun a => by
    simp [re_add_im]
  have h2 := rank_le jR ρ hl w (ε := -1) (by norm_num) (ComplexEmbedding.conjugate w.embedding) fun a => by
    apply Complex.ext <;> simp [ComplexEmbedding.conjugate_coe_eq]
  rw [hk] at h1 h2
  have := sum_ge (placeComponent_sq (transportedComplexStructure_scalarMul jR ρ hl) (transportedComplexStructure_sq jR) w)
  omega
end
end DerivedPatching.TorusRiemannForm
end
end
section
open NumberField Matrix Complex Module
open scoped ComplexOrder ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.TorusRiemannForm
open MiddleDegreeVanishing MiddleDegreeVanishing.UnIff UniformisedCompactification
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def tB (c : ℂ) (B : Matrix RankFourIndex RankFourIndex ℂ) (v v' : RankFourIndex → ℂ) : ℝ := 2 * (c * (star v ⬝ᵥ (B *ᵥ v'))).re
theorem dp_smul_left (B : Matrix RankFourIndex RankFourIndex ℂ) (a : ℂ) (v v' : RankFourIndex → ℂ) :
    star (a • v) ⬝ᵥ (B *ᵥ v') = conj a * (star v ⬝ᵥ (B *ᵥ v')) := by
  rw [star_smul, smul_dotProduct]; rfl
theorem dp_smul_right (B : Matrix RankFourIndex RankFourIndex ℂ) (a : ℂ) (v v' : RankFourIndex → ℂ) :
    star v ⬝ᵥ (B *ᵥ (a • v')) = a * (star v ⬝ᵥ (B *ᵥ v')) := by
  rw [mulVec_smul, dotProduct_smul]; rfl
def ArchimedeanTraceForm₂ (ξ : F) (β : Matrix RankFourIndex RankFourIndex F) : HSp F →ₗ[ℝ] HSp F →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x x' => ∑ w, tB (w.embedding ξ) (β.map w.embedding) (x w) (x' w))
    (fun x x' z => by
      simp only [tB, Pi.add_apply, star_add, add_dotProduct, mul_add, Complex.add_re, ← Finset.sum_add_distrib])
    (fun r x z => by
      simp only [tB, Pi.smul_apply, smul_eq_mul, ← Complex.coe_smul, dp_smul_left, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_left_comm _ (r : ℂ), Complex.re_ofReal_mul]; ring)
    (fun x z z' => by
      simp only [tB, Pi.add_apply, mulVec_add, dotProduct_add, mul_add, Complex.add_re, ← Finset.sum_add_distrib])
    (fun r x z => by
      simp only [tB, Pi.smul_apply, smul_eq_mul, ← Complex.coe_smul, dp_smul_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_left_comm _ (r : ℂ), Complex.re_ofReal_mul]; ring)
theorem archimedeanTraceForm_apply₂ (ξ : F) (β : Matrix RankFourIndex RankFourIndex F) (x x' : HSp F) :
    ArchimedeanTraceForm₂ ξ β x x' = ∑ w, tB (w.embedding ξ) (β.map w.embedding) (x w) (x' w) := rfl
theorem archimedeanTraceForm_single₂ (ξ : F) (β : Matrix RankFourIndex RankFourIndex F) (w) (v v' : RankFourIndex → ℂ) :
    ArchimedeanTraceForm₂ ξ β (Pi.single w v) (Pi.single w v') = tB (w.embedding ξ) (β.map w.embedding) v v' := by
  rw [archimedeanTraceForm_apply₂, Finset.sum_eq_single w (fun u _ h => by simp [tB, h]) (by simp)]
  simp
theorem archimedeanTraceForm_embedding (ξ : F) (β : Matrix RankFourIndex RankFourIndex F) (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) :
    ArchimedeanTraceForm₂ ξ β (archimedeanEmbeddingVector₂ y) (archimedeanEmbeddingVector₂ y') = (UniformisationExists₃.trF ξ β y y' : ℝ) := by
  rw [archimedeanTraceForm_apply₂, UniformisationExists₃.trF, trace_places]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [tB, map_mul, RingHom.map_dotProduct]
  congr 4
  · funext i; simp [archimedeanEmbeddingVector₂, UniformisationExists₃.emb_star]
  · funext i; rw [Function.comp_apply, RingHom.map_mulVec]; rfl
theorem E_eq {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ) (ξ : F)
    (β : Matrix RankFourIndex RankFourIndex F) (hE : ∀ y y', E (jR (archimedeanEmbeddingVector₂ y)) (jR (archimedeanEmbeddingVector₂ y')) = (UniformisationExists₃.trF ξ β y y' : ℝ)) (x x' : HSp F) :
    E (jR x) (jR x') = ArchimedeanTraceForm₂ ξ β x x' := by
  have h : E.compl₁₂ jR.toLinearMap jR.toLinearMap = ArchimedeanTraceForm₂ ξ β := by
    refine LinearMap.ext_on (span_range_archimedeanEmbeddingVector (F := F)) ?_
    rintro _ ⟨y, rfl⟩
    refine LinearMap.ext_on (span_range_archimedeanEmbeddingVector (F := F)) ?_
    rintro _ ⟨y', rfl⟩
    simpa [archimedeanTraceForm_embedding] using hE y y'
  exact congrArg (fun L => L x x') h
theorem localTraceForm_eq_im {c : ℂ} (hc : c.re = 0) (B) (v v') : tB c B v v' = -2 * c.im * (star v ⬝ᵥ (B *ᵥ v')).im := by
  simp [tB, Complex.mul_re, hc]; ring
theorem herm_swap {B : Matrix RankFourIndex RankFourIndex ℂ} (hB : Bᴴ = B) (v v' : RankFourIndex → ℂ) :
    star (star v ⬝ᵥ (B *ᵥ v')) = star v' ⬝ᵥ (B *ᵥ v) := by
  rw [← star_dotProduct_star, star_mulVec, star_star, hB, ← dotProduct_mulVec]
theorem herm_im {B : Matrix RankFourIndex RankFourIndex ℂ} (hB : Bᴴ = B) (v : RankFourIndex → ℂ) : (star v ⬝ᵥ (B *ᵥ v)).im = 0 :=
  Complex.conj_eq_iff_im.1 (herm_swap hB v v)
theorem xi_re (c : UnitarySimilitudeSetting F) (w : InfinitePlace F) : (w.embedding c.ξ).re = 0 := by
  have h := UniformisationExists₃.emb_star w.embedding c.ξ
  rw [c.ξ_star, map_neg] at h
  have := congrArg Complex.re h
  simp at this
  linarith
section
variable {g : ℕ} (jR : HSp F ≃ₗ[ℝ] (Fin g → ℂ)) (E : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ)
  (ρ : F →+* Module.End ℂ (Fin g → ℂ)) (hl : ∀ (a : F) y, jR (archimedeanEmbeddingVector₂ (a • y)) = ρ a (jR (archimedeanEmbeddingVector₂ y)))
  (c : UnitarySimilitudeSetting F) (β : Matrix RankFourIndex RankFourIndex F)
  (hE : ∀ y y', E (jR (archimedeanEmbeddingVector₂ y)) (jR (archimedeanEmbeddingVector₂ y')) = (UniformisationExists₃.trF c.ξ β y y' : ℝ))
include hE
theorem E_I (w : InfinitePlace F) (v v' : RankFourIndex → ℂ) : E (I • jR (Pi.single w v)) (jR (Pi.single w v')) =
    tB (w.embedding c.ξ) (β.map w.embedding) (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w v) v' := by
  rw [← map_transportedComplexStructure₂, J_single (transportedComplexStructure_scalarMul jR ρ hl), E_eq jR E c.ξ β hE, archimedeanTraceForm_single₂]
theorem localTraceForm_complexStructure (w : InfinitePlace F) (v v' : RankFourIndex → ℂ) : E (I • jR (Pi.single w v)) (I • jR (Pi.single w v')) =
    tB (w.embedding c.ξ) (β.map w.embedding) (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w v) (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w v') := by
  rw [← map_transportedComplexStructure₂, ← map_transportedComplexStructure₂, J_single (transportedComplexStructure_scalarMul jR ρ hl), J_single (transportedComplexStructure_scalarMul jR ρ hl), E_eq jR E c.ξ β hE, archimedeanTraceForm_single₂]
theorem sign_of (hP : ∀ z, z ≠ 0 → 0 < E (I • z) z) {w : InfinitePlace F} (hB : (β.map w.embedding)ᴴ = β.map w.embedding) {ε : ℝ}
    {v : RankFourIndex → ℂ} (hv : v ∈ ImaginaryEigenspace₂ (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w) ε) (h0 : v ≠ 0) :
    0 < ε * (star v ⬝ᵥ (β.map w.embedding *ᵥ v)).re := by
  have hs : jR (Pi.single w v) ≠ 0 := fun e => h0 (by simpa using jR.injective (e.trans jR.map_zero.symm))
  have h := hP _ hs
  rw [E_I jR E ρ hl c β hE, mem_imaginaryEigenspace_iff₂.1 hv, localTraceForm_eq_im (xi_re c w), dp_smul_left] at h
  have ht := c.ξ_im w
  have e : (conj ((ε : ℂ) * I) * (star v ⬝ᵥ (β.map w.embedding *ᵥ v))).im = -(ε * (star v ⬝ᵥ (β.map w.embedding *ᵥ v)).re) := by
    simp [Complex.mul_im, herm_im hB]
  rw [e] at h
  nlinarith
theorem orth (hJ : ∀ a b, E (I • a) (I • b) = E a b) (w : InfinitePlace F) {z v : RankFourIndex → ℂ}
    (hz : z ∈ ImaginaryEigenspace₂ (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w) (-1)) (hv : v ∈ ImaginaryEigenspace₂ (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w) 1) :
    star z ⬝ᵥ (β.map w.embedding *ᵥ v) = 0 := by
  have ht := (c.ξ_im w).ne'
  have key : ∀ v' ∈ ImaginaryEigenspace₂ (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR ρ hl) w) 1, (star z ⬝ᵥ (β.map w.embedding *ᵥ v')).im = 0 := fun v' hv' => by
    have h := hJ (jR (Pi.single w z)) (jR (Pi.single w v'))
    rw [localTraceForm_complexStructure jR E ρ hl c β hE, mem_imaginaryEigenspace_iff₂.1 hz, mem_imaginaryEigenspace_iff₂.1 hv', E_eq jR E c.ξ β hE, archimedeanTraceForm_single₂, localTraceForm_eq_im (xi_re c w),
      localTraceForm_eq_im (xi_re c w), dp_smul_left, dp_smul_right] at h
    have e : (conj (((-1 : ℝ) : ℂ) * I) * ((((1 : ℝ) : ℂ) * I) * (star z ⬝ᵥ (β.map w.embedding *ᵥ v')))).im =
        -(star z ⬝ᵥ (β.map w.embedding *ᵥ v')).im := by
      simp [Complex.mul_im, Complex.mul_re]
    rw [e] at h
    have : (w.embedding c.ξ).im * (star z ⬝ᵥ (β.map w.embedding *ᵥ v')).im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ht
  have h1 := key v hv
  have h2 := key (I • v) ((ImaginaryEigenspace₂ _ 1).smul_mem I hv)
  rw [dp_smul_right] at h2
  apply Complex.ext
  · simpa [Complex.mul_im, h1] using h2
  · simpa using h1
include hl in
theorem det_ne (hP : ∀ z, z ≠ 0 → 0 < E (I • z) z) (w : InfinitePlace F) : β.det ≠ 0 := by
  intro h0
  have hd : (β.map w.embedding).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have hs : jR (Pi.single w v) ≠ 0 := fun e => hv (by simpa using jR.injective (e.trans jR.map_zero.symm))
  have h := hP _ hs
  rw [E_I jR E ρ hl c β hE, tB, hBv] at h
  simp at h
end
end DerivedPatching.TorusRiemannForm
end
end
section
open NumberField Matrix Complex Module
open scoped ComplexOrder ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.TorusRiemannForm
open MiddleDegreeVanishing MiddleDegreeVanishing.UnIff UniformisedCompactification
theorem frame {B : Matrix RankFourIndex RankFourIndex ℂ} (hB : Bᴴ = B) {T : (RankFourIndex → ℂ) →ₗ[ℂ] (RankFourIndex → ℂ)} (hT : ∀ v, T (T v) = -v)
    (hneg : ∀ v ∈ ImaginaryEigenspace₂ T (-1), v ≠ 0 → (star v ⬝ᵥ (B *ᵥ v)).re < 0)
    (hort : ∀ z ∈ ImaginaryEigenspace₂ T (-1), ∀ v ∈ ImaginaryEigenspace₂ T 1, star z ⬝ᵥ (B *ᵥ v) = 0) (hr : finrank ℂ (ImaginaryEigenspace₂ T (-1)) = 2) :
    ∃ Z : Matrix RankFourIndex (Fin 2) ℂ, (-(Zᴴ * B * Z)).PosDef ∧ ∀ v, UniformisationExists₃.HermitianFrameComplexStructure B Z *ᵥ v = -(T v) := by
  let b := Module.finBasisOfFinrankEq ℂ (ImaginaryEigenspace₂ T (-1)) hr
  let Z : Matrix RankFourIndex (Fin 2) ℂ := Matrix.of fun i k => (b k : RankFourIndex → ℂ) i
  have hZc : ∀ c, Z *ᵥ c = ((b.equivFun.symm c : ImaginaryEigenspace₂ T (-1)) : RankFourIndex → ℂ) := fun c => by
    ext i
    simp [Z, mulVec, dotProduct, Basis.equivFun_symm_apply, mul_comm]
  have hmem : ∀ c, Z *ᵥ c ∈ ImaginaryEigenspace₂ T (-1) := fun c => by rw [hZc]; exact Subtype.property _
  have hne : ∀ c, c ≠ 0 → Z *ᵥ c ≠ 0 := fun c hc e => hc <| by
    rw [hZc] at e
    exact b.equivFun.symm.injective (by rw [map_zero]; exact Subtype.ext e)
  have hsur : ∀ v ∈ ImaginaryEigenspace₂ T (-1), ∃ c, Z *ᵥ c = v := fun v hv => ⟨b.equivFun ⟨v, hv⟩, by rw [hZc]; simp⟩
  have hform : ∀ c, star c ⬝ᵥ ((Zᴴ * B * Z) *ᵥ c) = star (Z *ᵥ c) ⬝ᵥ (B *ᵥ (Z *ᵥ c)) := fun c => by
    rw [star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star c) Zᴴ]
  have hpd : (-(Zᴴ * B * Z)).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun c hc => ?_⟩
    · simp [IsHermitian, conjTranspose_mul, hB, Matrix.mul_assoc]
    · rw [neg_mulVec, dotProduct_neg, hform, Complex.lt_def]
      have := hneg _ (hmem c) (hne c hc)
      have h2 := herm_im hB (Z *ᵥ c)
      exact ⟨by simpa only [Complex.zero_re, Complex.neg_re, Left.neg_pos_iff] using this,
        by simp only [Complex.zero_im, Complex.neg_im, h2, neg_zero]⟩
  refine ⟨Z, hpd, ?_⟩
  have hdet : IsUnit (Zᴴ * B * Z).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.neg_iff _ |>.1 hpd.isUnit)
  have hZZ : Z * (Zᴴ * B * Z)⁻¹ * Zᴴ * B * Z = Z := by
    calc _ = Z * ((Zᴴ * B * Z)⁻¹ * (Zᴴ * B * Z)) := by simp only [Matrix.mul_assoc]
      _ = Z := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hm : ∀ v ∈ ImaginaryEigenspace₂ T (-1), UniformisationExists₃.HermitianFrameComplexStructure B Z *ᵥ v = -(T v) := fun v hv => by
    obtain ⟨c, rfl⟩ := hsur v hv
    have e : (Z * (Zᴴ * B * Z)⁻¹ * Zᴴ * B) *ᵥ (Z *ᵥ c) = Z *ᵥ c := by rw [mulVec_mulVec, hZZ]
    rw [mem_imaginaryEigenspace_iff₂.1 (hmem c), UniformisationExists₃.HermitianFrameComplexStructure, smul_mulVec, sub_mulVec, smul_mulVec, e, one_mulVec]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]; push_cast; ring
  have hp : ∀ v ∈ ImaginaryEigenspace₂ T 1, UniformisationExists₃.HermitianFrameComplexStructure B Z *ᵥ v = -(T v) := fun v hv => by
    have e0 : Zᴴ *ᵥ (B *ᵥ v) = 0 := by
      funext k
      have := hort _ (b k).2 v hv
      simpa [Z, mulVec, dotProduct, conjTranspose_apply] using this
    have e : (Z * (Zᴴ * B * Z)⁻¹ * Zᴴ * B) *ᵥ v = 0 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, e0, mulVec_zero]
    rw [mem_imaginaryEigenspace_iff₂.1 hv, UniformisationExists₃.HermitianFrameComplexStructure, smul_mulVec, sub_mulVec, smul_mulVec, e, one_mulVec]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]; push_cast; ring
  intro v
  obtain ⟨p, hp', m, hm', rfl⟩ := dec hT v
  rw [mulVec_add, hm m hm', hp p hp', map_add]; abel
def conjugateSubspace₄ (A : Submodule ℂ (RankFourIndex → ℂ)) : Submodule ℂ (RankFourIndex → ℂ) where
  carrier := {v | star v ∈ A}
  add_mem' {a b} ha hb := by simpa [star_add] using A.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c v hv := by
    simpa [star_smul] using A.smul_mem (star c) hv
def starRealLinear : (RankFourIndex → ℂ) →ₗ[ℝ] (RankFourIndex → ℂ) where
  toFun v := star v
  map_add' := star_add
  map_smul' r v := by simp [star_smul]
theorem starRealLinear_injective : Function.Injective starRealLinear := fun _ _ e => star_injective e
theorem finrank_conjugateSubspace₃ (A : Submodule ℂ (RankFourIndex → ℂ)) : finrank ℂ (conjugateSubspace₄ A) = finrank ℂ A :=
  le_antisymm (fin_le _ _ starRealLinear starRealLinear_injective fun _ h => h)
    (fin_le _ _ starRealLinear starRealLinear_injective fun v h => by simpa [conjugateSubspace₄, starRealLinear] using h)
theorem conj_form (B : Matrix RankFourIndex RankFourIndex ℂ) (v : RankFourIndex → ℂ) :
    (star v ⬝ᵥ (B.map (starRingEnd ℂ) *ᵥ v)).re = (v ⬝ᵥ (B *ᵥ star v)).re := by
  have : star v ⬝ᵥ (B.map (starRingEnd ℂ) *ᵥ v) = conj (v ⬝ᵥ (B *ᵥ star v)) := by
    simp [dotProduct, mulVec, map_mul]
  rw [this, Complex.conj_re]
end DerivedPatching.TorusRiemannForm
end
end
section
open NumberField Matrix Complex Module
open scoped ComplexOrder ComplexConjugate Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.UniformisationExists₃
open DerivedPatching.TorusRiemannForm MiddleDegreeVanishing.UnIff UniformisedCompactification
theorem kottwitzRiemannSignature_holds : MiddleDegreeVanishing.UniformisationExists₃.KottwitzRiemannSignature := by
  intro F _ _ _ c p u β jR hβ hE hj
  have hl : ∀ (a : F) y, jR (archimedeanEmbeddingVector₂ (a • y)) = u.ρ a (jR (archimedeanEmbeddingVector₂ y)) := fun a y => by rw [hj, hj, u.j_smul₂]
  have hE' : ∀ y y', u.E (jR (archimedeanEmbeddingVector₂ y)) (jR (archimedeanEmbeddingVector₂ y')) = (trF c.ξ β y y' : ℝ) := fun y y' => by rw [hj, hj, hE]
  have hP := u.rf.2
  have hB : ∀ w : InfinitePlace F, (β.map w.embedding)ᴴ = β.map w.embedding := fun w => by
    rw [← conjTranspose_map (A := β) w.embedding fun a => emb_star w.embedding a, hβ]
  have hr := rank_two jR u.ρ hl u.kott
  have hpos : ∀ w, ∀ v ∈ ImaginaryEigenspace₂ (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR u.ρ hl) w) 1, v ≠ 0 → 0 < (star v ⬝ᵥ (β.map w.embedding *ᵥ v)).re :=
    fun w v hv h0 => by simpa using sign_of jR u.E u.ρ hl c β hE' hP (hB w) hv h0
  have hneg : ∀ w, ∀ v ∈ ImaginaryEigenspace₂ (Tm (TransportedComplexStructure₂ jR) (transportedComplexStructure_scalarMul jR u.ρ hl) w) (-1), v ≠ 0 → (star v ⬝ᵥ (β.map w.embedding *ᵥ v)).re < 0 :=
    fun w v hv h0 => by simpa using sign_of jR u.E u.ρ hl c β hE' hP (hB w) hv h0
  refine ⟨det_ne jR u.E u.ρ hl c β hE' hP (Classical.arbitrary _), fun φ => ?_, ?_⟩
  · rcases InfinitePlace.embedding_mk_eq φ with e | e
    · rw [← e]
      exact ⟨_, _, (hr _).1, (hr _).2, hpos _, hneg _⟩
    · obtain ⟨w, hw⟩ : ∃ w : InfinitePlace F, w.embedding = ComplexEmbedding.conjugate φ := ⟨_, e⟩
      have hφ : β.map φ = (β.map w.embedding).map (starRingEnd ℂ) := by
        ext i j; simp [hw, ComplexEmbedding.conjugate_coe_eq]
      have hc : ∀ v, (star v ⬝ᵥ (β.map φ *ᵥ v)).re = (star (star v) ⬝ᵥ (β.map w.embedding *ᵥ star v)).re := fun v => by
        rw [hφ, conj_form, star_star]
      refine ⟨conjugateSubspace₄ _, conjugateSubspace₄ _, (finrank_conjugateSubspace₃ _).trans (hr w).1, (finrank_conjugateSubspace₃ _).trans (hr w).2, fun v hv h0 => ?_,
        fun v hv h0 => ?_⟩
      · rw [hc]; exact hpos w _ hv (by simpa using h0)
      · rw [hc]; exact hneg w _ hv (by simpa using h0)
  · have hT := fun w => placeComponent_sq (transportedComplexStructure_scalarMul jR u.ρ hl) (transportedComplexStructure_sq jR) w
    choose Z hZ hJ using fun w => frame (hB w) (hT w) (hneg w)
      (fun z hz v hv => orth jR u.E u.ρ hl c β hE' u.rf.1.J w hz hv) (hr w).2
    refine ⟨Z, hZ, fun v => ?_⟩
    have e : (fun w => HermitianFrameComplexStructure (β.map w.embedding) (Z w) *ᵥ v w) = -(TransportedComplexStructure₂ jR v) := by
      funext w
      rw [hJ, Pi.neg_apply, J_at (transportedComplexStructure_scalarMul jR u.ρ hl)]
    rw [e, map_neg, map_transportedComplexStructure₂]
end MiddleDegreeVanishing.UniformisationExists₃
end
end
