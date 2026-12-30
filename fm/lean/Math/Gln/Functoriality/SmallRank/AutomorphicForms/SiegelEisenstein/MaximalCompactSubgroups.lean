import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.CuspidalAdmissibility
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem residueCard_conjugatePlace₂ (w : Pl E) : SymplecticTransfer.qv (cP w) = SymplecticTransfer.qv w := by
  unfold SymplecticTransfer.qv
  congr 1
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
    (Ideal.map_comap_of_surjective _ (IsCMField.ringOfIntegersComplexConj E).surjective _).symm).toEquiv
theorem norm_cL {w u : Pl E} (h : cP w = u) (x : Fv E w) : ‖cL h x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have e := (WithZero.exp_log ((Valuation.ne_zero_iff Valued.v).2 hx)).symm
    rw [SymplecticTransfer.norm_of_val w e, SymplecticTransfer.norm_of_val u (x := cL h x) ((DefiniteUnitaryGroup.valuation_localConj _ h x).trans e), ← h, residueCard_conjugatePlace₂]
theorem ev_star (v : Pl E) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : AutomorphicRepresentationsGL.ev v (star x) = cL (AutomorphyLiftingStatement.cPl_cPl v) (AutomorphicRepresentationsGL.ev (cP v) x) :=
  DefiniteUnitaryGroup.c_apply (cA E) (AutomorphyLiftingStatement.cPl_cPl v) x
theorem norm_eV_star (v : Pl E) (x : AdeleRingProduct E) : ‖eV v (star x)‖ = ‖eV (cP v) x‖ := by
  have e1 : eV v (star x) = AutomorphicRepresentationsGL.ev v (star x.2) := rfl
  have e2 : eV (cP v) x = AutomorphicRepresentationsGL.ev (cP v) x.2 := rfl
  rw [e1, e2, ev_star, norm_cL]
theorem mem_KK_iff_unitary_and_integral {k : GL ι (AdeleRingProduct E)} : k ∈ AdelicMaximalCompact₂ E ι ↔ (∀ w : AutomorphicRepresentationsGL.CP E, (k⁻¹).val.map (eC w) = (k.val.map (eC w))ᴴ) ∧
    ∀ v : Pl E, (∀ i j, ‖eV v (k.val i j)‖ ≤ 1) ∧ ∀ i j, ‖eV v ((k⁻¹).val i j)‖ ≤ 1 := by
  have a : ∀ v, GeneralLinearGroup.map (eV v) k ∈ SymplecticTransfer.IntegralGLSubgroup v ι ↔
      (∀ i j, ‖eV v (k.val i j)‖ ≤ 1) ∧ ∀ i j, ‖eV v ((k⁻¹).val i j)‖ ≤ 1 := fun v => by
    rw [SymplecticTransfer.mem_integralGLSubgroup, ← map_inv]; exact Iff.rfl
  rw [mem_adelicMaximalCompact_iff]
  refine ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨fun w => ?_, fun v => (a v).1 (h3 v)⟩,
    fun ⟨h2, h3⟩ => ⟨⟨fun w => isEmptyElim w, fun w => ?_⟩, fun v => (a v).2 (h3 v)⟩⟩
  · have h : (k.val.map (eC w)) * (k.val.map (eC w))ᴴ = 1 := h2 w
    have e : (k⁻¹).val.map (eC w) * k.val.map (eC w) = 1 := by
      rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    calc (k⁻¹).val.map (eC w) = (k⁻¹).val.map (eC w) * (k.val.map (eC w) * (k.val.map (eC w))ᴴ) := by
          rw [h, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  · show (k.val.map (eC w)) * (k.val.map (eC w))ᴴ = 1
    rw [← h2 w, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
theorem jG_mem_KK {κ : AutomorphicRepresentationsGL.GA E (Fin n)} (h : κ ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n) : jG κ ∈ AdelicMaximalCompact₂ E (Fin n) := by
  obtain ⟨-, h2, h3⟩ := AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.1 h
  refine mem_adelicMaximalCompact_iff.2 ⟨⟨fun w => isEmptyElim w, fun w => ?_⟩, fun v => ?_⟩
  · have := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 (h2 w)
    show (κ.1.2 w).val * (κ.1.2 w).valᴴ = 1
    exact mul_eq_one_comm.1 this
  · exact AutomorphicRepresentationsGL.Loc.mem_Kf.1 h3 v
end UnitaryWhittaker.CuspidalAdmissibility

namespace UnitaryWhittaker.CuspidalAdmissibility
open UnitaryLift SymplecticTransfer
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG jG_tG_eq_self tG_jG_eq_self AdelicMaximalCompact₂ mem_adelicMaximalCompact_iff eC eV eR)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem mH_mem_KK {k : GL (Fin n) (AdeleRingProduct E)} (h : k ∈ AdelicMaximalCompact₂ E (Fin n)) : (mH k).1 ∈ AdelicMaximalCompact₂ E (EvenUnitaryIndex n) := by
  obtain ⟨h2, h3⟩ := mem_KK_iff_unitary_and_integral.1 h
  have e : (mH k).1⁻¹ = (mH k⁻¹).1 := by rw [← Subgroup.coe_inv, ← map_inv]
  have v1 : (mH k).1.val = fromBlocks k.val 0 0 (k⁻¹).valᴴ := UnitaryWhittaker.mat_siegelLevi_adelic k
  have v2 : ((mH k).1⁻¹).val = fromBlocks (k⁻¹).val 0 0 k.valᴴ := by
    rw [e]; have := UnitaryWhittaker.mat_siegelLevi_adelic (E := E) k⁻¹; rw [inv_inv] at this; exact this
  refine mem_KK_iff_unitary_and_integral.2 ⟨fun w => ?_, fun v => ⟨?_, ?_⟩⟩
  · have hc : ∀ i j, eC w ((k⁻¹).val i j) = star (eC w (k.val j i)) := fun i j => congrFun (congrFun (h2 w) i) j
    rw [v1, v2]
    ext (i | i) (j | j) <;> simp only [Matrix.map_apply, conjTranspose_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, hc, eC_map_star, star_star, map_zero, star_zero]
  · rw [v1]; rintro (i | i) (j | j)
    · simpa using (h3 v).1 i j
    · simp
    · simp
    · simpa [norm_eV_star] using (h3 (cP v)).2 j i
  · rw [v2]; rintro (i | i) (j | j)
    · simpa using (h3 v).2 i j
    · simp
    · simp
    · simpa [norm_eV_star] using (h3 (cP v)).1 j i
theorem starUnit_inv (g : GL (Fin n) (AdeleRingProduct E)) : stU g⁻¹ = (stU g)⁻¹ := by
  simp only [stU, starGL_inv, map_inv]
theorem starUnit_starUnit (g : GL (Fin n) (AdeleRingProduct E)) : stU (stU g) = g := Units.ext (by
  refine Matrix.ext fun i j => ?_
  have e1 : ∀ (a : GL (Fin n) (AdeleRingProduct E)) i j, (stU a).val i j = star ((a⁻¹).val j.rev i.rev) := fun a i j => rfl
  rw [e1, ← starUnit_inv, e1, star_star, inv_inv]
  simp)
theorem starUnit_mem_maximalCompact {k : GL (Fin n) (AdeleRingProduct E)} (h : k ∈ AdelicMaximalCompact₂ E (Fin n)) : stU k ∈ AdelicMaximalCompact₂ E (Fin n) := by
  obtain ⟨h2, h3⟩ := mem_KK_iff_unitary_and_integral.1 h
  have v1 : ∀ i j, (stU k).val i j = star ((k⁻¹).val j.rev i.rev) := fun i j => rfl
  have v2 : ∀ i j, ((stU k)⁻¹).val i j = star (k.val j.rev i.rev) := fun i j => by
    rw [← starUnit_inv]; exact (congrArg (fun x : GL (Fin n) (AdeleRingProduct E) => star (x.val j.rev i.rev)) (inv_inv k))
  refine mem_KK_iff_unitary_and_integral.2 ⟨fun w => ?_, fun v => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · have hc : ∀ i j, eC w ((k⁻¹).val i j) = star (eC w (k.val j i)) := fun i j => congrFun (congrFun (h2 w) i) j
    ext i j
    simp only [Matrix.map_apply, conjTranspose_apply, v1, v2, eC_map_star, star_star, hc]
  · rw [v1, norm_eV_star]; exact (h3 (cP v)).2 _ _
  · rw [v2, norm_eV_star]; exact (h3 (cP v)).1 _ _
theorem mA_mem_adelicMaximalCompact {κ : LA E n} (h : κ ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n) : mA κ ∈ AdelicMaximalCompactH E n := UnitaryWhittaker.mem_unitaryAdelicMaximalCompact_iff.2 (mH_mem_KK (jG_mem_KK h))
theorem toLevi_mul (x y : GL (Fin n) (AdeleRingProduct E)) : tG (x * y) = tG x * tG y := by
  conv_lhs => rw [← jG_tG_eq_self x, ← jG_tG_eq_self y, ← map_mul, tG_jG_eq_self]
theorem leviInvolution_mul (a b : LA E n) : stA (a * b) = stA a * stA b := by
  simp only [stA, map_mul, stU, starGL_mul, toLevi_mul]
theorem leviInvolution_involutive (a : LA E n) : stA (stA a) = a := by
  simp only [stA, jG_tG_eq_self, starUnit_starUnit, tG_jG_eq_self]
theorem mA_stA_mem_adelicMaximalCompact {κ : LA E n} (h : κ ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n) : mA (stA κ) ∈ AdelicMaximalCompactH E n := by
  refine UnitaryWhittaker.mem_unitaryAdelicMaximalCompact_iff.2 ?_
  show (mH (jG (tG (stU (jG κ))))).1 ∈ _
  rw [jG_tG_eq_self]
  exact mH_mem_KK (starUnit_mem_maximalCompact (jG_mem_KK h))
def sg (du : Bool) (a : LA E n) : LA E n := if du then stA a else a
theorem leviAuxMap_mul (du : Bool) (a b : LA E n) : sg du (a * b) = sg du a * sg du b := by
  cases du <;> simp [sg, leviInvolution_mul]
theorem leviTwist_leviTwist (du : Bool) (a : LA E n) : sg du (sg du a) = a := by
  cases du <;> simp [sg, leviInvolution_involutive]
theorem levi_leviTwist_mem_adelicMaximalCompact (du : Bool) {κ : LA E n} (h : κ ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n) : mA (sg du κ) ∈ AdelicMaximalCompactH E n := by
  cases du
  · exact mA_mem_adelicMaximalCompact h
  · exact mA_stA_mem_adelicMaximalCompact h
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂)
section alg
variable {H : Type} [Group H] (K : Subgroup H)
def translateOnCompact (φ : H → ℂ) (x : H) : K → ℂ := fun k => φ (x * k.1)
def CompactRestrictionSpan (f : H → ℂ) : Submodule ℂ (K → ℂ) :=
  Submodule.span ℂ (Set.range fun p : H × K => translateOnCompact K (rt p.2.1 f) p.1)
variable {K} {f : H → ℂ}
theorem T_fin (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) : ∃ s : Set (H × H), s.Finite ∧
    CompactRestrictionSpan K f ≤ Submodule.span ℂ ((fun p => translateOnCompact K (rt p.2 f) p.1) '' s) := by
  have e : Set.range (fun k : K => rt k.1 f) = (fun k => rt k f) '' (K : Set H) := by
    ext; simp
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => rt k.1 f)) := by
    rw [e]; exact hf
  obtain ⟨m, t, c, hc⟩ := E4.exists_lagrange_dual_expansion (fun k : K => rt k.1 f)
  have hk : ∀ k : K, rt k.1 f = ∑ j, ((c j).sum fun x a => a * rt k.1 f x) • rt (t j).1 f :=
    fun k => hc _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨(⋃ j, ((c j).support : Set H)) ×ˢ Set.range fun j => (t j).1,
    (Set.finite_iUnion fun j => Finset.finite_toSet _).prod (Set.finite_range _), Submodule.span_le.2 ?_⟩
  rintro _ ⟨⟨x, k2⟩, rfl⟩
  have : translateOnCompact K (rt k2.1 f) x = ∑ i, ((c i).sum fun y a => a * rt k2.1 f y) •
      ∑ j, f (x * (t j).1) • ∑ y ∈ (c j).support, c j y • translateOnCompact K (rt (t i).1 f) y := funext fun k => by
    have e1 := congrFun (hk k2) (x * k.1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1 ⊢
    refine e1.trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    have e2 := congrFun (hk (k * t i)) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rt, Finsupp.sum, ← mul_assoc,
      Subgroup.coe_mul] at e2
    simp only [rt, translateOnCompact, e2, mul_comm (f (x * _))]
  dsimp only
  rw [this]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (sum_mem fun j _ => Submodule.smul_mem _ _ (sum_mem fun y hy =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(y, (t i).1), ⟨Set.mem_iUnion.2 ⟨j, hy⟩, i, rfl⟩, rfl⟩)))
theorem T_fd (hf : AutomorphicRepresentationsGL.IsRightTranslationFinite (K : Set H) f) : FiniteDimensional ℂ (CompactRestrictionSpan K f) := by
  obtain ⟨s, hs, h⟩ := T_fin hf
  have := FiniteDimensional.span_of_finite ℂ (hs.image fun p => translateOnCompact K (rt p.2 f) p.1)
  exact Submodule.finiteDimensional_of_le h
theorem pts {X : Type} (T : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ T] :
    ∃ P : Finset X, ∀ F ∈ T, (∀ x ∈ P, F x = 0) → F = 0 := by
  classical
  have e : Submodule.span ℂ (Set.range fun F : T => F.1) = T := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun F hF => Submodule.subset_span ⟨⟨F, hF⟩, rfl⟩
    rintro _ ⟨F, rfl⟩; exact F.2
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun F : T => F.1)) := by rw [e]; infer_instance
  obtain ⟨m, t, c, h⟩ := E4.exists_lagrange_dual_expansion (fun F : T => F.1)
  refine ⟨Finset.univ.biUnion fun j => (c j).support, fun F hF h0 => ?_⟩
  rw [h F (by rw [e]; exact hF)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finsupp.sum, Finset.sum_eq_zero fun x hx => by
    rw [h0 x (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩), mul_zero], zero_smul]
end alg
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def LeviCompactRestriction (du : Bool) (k : AdelicMaximalCompactH E n) : (AdelicMaximalCompactH E n → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n → ℂ) where
  toFun F κ := (adL (sg du κ.1) ^ (-((n : ℝ) / 2)) : ℝ) * F (⟨mA (sg du κ.1), levi_leviTwist_mem_adelicMaximalCompact du κ.2⟩ * k)
  map_add' F F' := funext fun κ => mul_add _ _ _
  map_smul' c F := funext fun κ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
def DeterminantTwistMap (du : Bool) : (LA E n → ℂ) →ₗ[ℂ] (LA E n → ℂ) where
  toFun φ a := (adL a ^ ((n : ℝ) / 2) : ℝ) * φ (sg du a)
  map_add' F F' := funext fun a => mul_add _ _ _
  map_smul' c F := funext fun a => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
def Zs (f : AdelicUnitaryNN E n → ℂ) : Submodule ℂ (AdelicUnitaryNN E n → ℂ) where
  carrier := {w | HasCompactTypeInTranslateSpan f w ∧ ∀ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∀ x, w (u * x) = w x}
  zero_mem' := ⟨fun x => zero_mem _, fun _ _ _ => rfl⟩
  add_mem' a b := ⟨fun x => add_mem (a.1 x) (b.1 x), fun u hu x => by simp [a.2 u hu x, b.2 u hu x]⟩
  smul_mem' c w a := ⟨fun x => Submodule.smul_mem _ c (a.1 x), fun u hu x => by simp [a.2 u hu x]⟩
def Λ (P : Finset (AdelicMaximalCompactH E n)) : (AdelicUnitaryNN E n → ℂ) →ₗ[ℂ] (P → LA E n → ℂ) where
  toFun w k a := w (mA a * k.1.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem W_fd (hI : ∀ g : AdelicUnitaryNN E n, ∃ a, ∃ u ∈ SiegelUnipotentRadical n (AdeleRingProduct E), ∃ k ∈ AdelicMaximalCompactH E n, g = mA a * u * k)
    (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) {f : AdelicUnitaryNN E n → ℂ} (hT : FiniteDimensional ℂ (𝒯 f)) (du : Bool) :
    FiniteDimensional ℂ (𝒲 π f du) := by
  classical
  obtain ⟨P, hP⟩ := pts (𝒯 f)
  choose W hW1 hW2 using fun k : P => cuspidal_representation_admissible π ((𝒯 f).map (LeviCompactRestriction du k.1))
  let Y : Submodule ℂ (P → LA E n → ℂ) := Submodule.pi Set.univ fun k => (W k).map (DeterminantTwistMap du)
  have hY : FiniteDimensional ℂ Y := (Submodule.fg_iff_finiteDimensional _).1
    (Submodule.fg_pi fun k => (Submodule.fg_iff_finiteDimensional _).2 (by have := hW1 k; infer_instance))
  have inj : ∀ w ∈ Zs f, Λ P w = 0 → w = 0 := fun w hw h0 => by
    have h1 : ∀ a, ∀ k ∈ AdelicMaximalCompactH E n, w (mA a * k) = 0 := fun a k hk => by
      have := hP _ (hw.1 (mA a)) fun k' hk' => congrFun (congrFun h0 ⟨k', hk'⟩) a
      exact congrFun this ⟨k, hk⟩
    funext g
    obtain ⟨a, u, hu, k, hk, rfl⟩ := hI g
    have := hw.2 _ (Hh.mA_conj_mem_UH a hu) (mA a * k)
    rw [show mA a * u * (mA a)⁻¹ * (mA a * k) = mA a * u * k by group] at this
    rw [this]; exact h1 a k hk
  have S_le : 𝒲 π f du ≤ Zs f ⊓ Y.comap (Λ P) := Submodule.span_le.2 fun w hw => ⟨⟨hw.2, hw.1.2.2.1⟩, fun k _ => by
    obtain ⟨φ, hφ, e⟩ := hw.1.2.2.2 k.1.1
    refine ⟨φ, hW2 k φ ⟨hφ, fun b => ?_⟩, funext fun a => (e a).symm⟩
    have key : (fun κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n => φ (b * κ.1)) =
        ((adL (sg du b) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) • LeviCompactRestriction du k.1 (onK w (mA (sg du b))) := funext fun κ => by
      have e1 : w (mA (sg du (b * κ.1)) * k.1.1) =
          (adL (sg du (b * κ.1)) ^ ((n : ℝ) / 2) : ℝ) * φ (sg du (sg du (b * κ.1))) := e _
      rw [leviTwist_leviTwist, leviAuxMap_mul, map_mul, Hh.leviAbsDet_mul, Real.mul_rpow (Hh.leviAbsDet_pos _).le (Hh.leviAbsDet_pos _).le] at e1
      show φ (b * κ.1) = ((adL (sg du b) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
        (((adL (sg du κ.1) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * w (mA (sg du b) * (mA (sg du κ.1) * k.1.1)))
      have p1 := Real.rpow_pos_of_pos (Hh.leviAbsDet_pos (sg du b)) ((n : ℝ) / 2)
      have p2 := Real.rpow_pos_of_pos (Hh.leviAbsDet_pos (sg du κ.1)) ((n : ℝ) / 2)
      rw [← mul_assoc (mA (sg du b)), e1, Real.rpow_neg (Hh.leviAbsDet_pos _).le, Real.rpow_neg (Hh.leviAbsDet_pos _).le]
      have q1 : ((adL (sg du b) ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
      have q2 : ((adL (sg du κ.1) ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p2.ne'
      push_cast
      field_simp
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (hw.2 _))⟩
  have : FiniteDimensional ℂ ↥(Zs f ⊓ Y.comap (Λ P)) := Module.Finite.of_injective
    (((Λ P).comp (Zs f ⊓ Y.comap (Λ P)).subtype).codRestrict Y fun x => x.2.2) fun x y hxy => by
      have h : Λ P x.1 = Λ P y.1 := congrArg Subtype.val hxy
      have : x.1 - y.1 = 0 := inj _ (sub_mem x.2.1 y.2.1) (by rw [map_sub, h, sub_self])
      exact Subtype.ext (sub_eq_zero.1 this)
  exact Submodule.finiteDimensional_of_le S_le
end UnitaryWhittaker.CuspidalAdmissibility
namespace UnitaryWhittaker
theorem tAdmL : SiegelSectionAdmissibility := by
  intro hB E _ _ _ n hU hn hSt π S du f hf
  have hT : FiniteDimensional ℂ (𝒯 f) := CuspidalAdmissibility.T_fd hf.2.1
  have h1 := CuspidalAdmissibility.W_fd hSt.2.2.1 π hT false
  have h2 := CuspidalAdmissibility.W_fd hSt.2.2.1 π hT true
  show FiniteDimensional ℂ ↥(𝒲 π f false ⊔ 𝒲 π f true)
  infer_instance
end UnitaryWhittaker
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem section_levi_mul_compact_eq {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {f : AdelicUnitaryNN E n → ℂ} {du : Bool} {w : AdelicUnitaryNN E n → ℂ} (hw : Sec π du w)
    (he : HasCompactTypeInTranslateSpan f w) (k : AdelicMaximalCompactH E n) : ∃ φ ∈ VectorsWithPrescribedKTypes π ((𝒯 f).map (LeviCompactRestriction du k)),
      ∀ a, w (mA a * k.1) = (adL a ^ ((n : ℝ) / 2) : ℝ) * φ (sg du a) := by
  obtain ⟨φ, hφ, e⟩ := hw.2.2.2 k.1
  refine ⟨φ, ⟨hφ, fun b => ?_⟩, e⟩
  have key : (fun κ : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E n => φ (b * κ.1)) =
      ((adL (sg du b) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) • LeviCompactRestriction du k (onK w (mA (sg du b))) := funext fun κ => by
    have e1 : w (mA (sg du (b * κ.1)) * k.1) =
        (adL (sg du (b * κ.1)) ^ ((n : ℝ) / 2) : ℝ) * φ (sg du (sg du (b * κ.1))) := e _
    rw [leviTwist_leviTwist, leviAuxMap_mul, map_mul, Hh.leviAbsDet_mul, Real.mul_rpow (Hh.leviAbsDet_pos _).le (Hh.leviAbsDet_pos _).le] at e1
    show φ (b * κ.1) = ((adL (sg du b) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) *
      (((adL (sg du κ.1) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * w (mA (sg du b) * (mA (sg du κ.1) * k.1)))
    have p1 := Real.rpow_pos_of_pos (Hh.leviAbsDet_pos (sg du b)) ((n : ℝ) / 2)
    have p2 := Real.rpow_pos_of_pos (Hh.leviAbsDet_pos (sg du κ.1)) ((n : ℝ) / 2)
    rw [← mul_assoc (mA (sg du b)), e1, Real.rpow_neg (Hh.leviAbsDet_pos _).le, Real.rpow_neg (Hh.leviAbsDet_pos _).le]
    have q1 : ((adL (sg du b) ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
    have q2 : ((adL (sg du κ.1) ^ ((n : ℝ) / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p2.ne'
    push_cast
    field_simp
  rw [key]
  exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (he _))
theorem hH_iwasawa_eq_adL (hSt : SiegelHeightProperties E n) (a : LA E n) {u k : AdelicUnitaryNN E n} (hu : u ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) (hk : k ∈ AdelicMaximalCompactH E n) :
    hH (mA a * u * k) = adL a := by
  rw [hSt.2.2.2.1 a u hu k, show k = 1 * k by simp, hSt.2.2.2.2.1 1 k hk, hSt.2.2.2.2.2.1, mul_one]
theorem sec_bd (hSt : SiegelHeightProperties E n) (hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n))) {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (descentField1 : AutomorphicRepresentationsGL.Cen π.1 0)
    {f : AdelicUnitaryNN E n → ℂ} (hf : Continuous f) (hT : FiniteDimensional ℂ (𝒯 f)) {du : Bool} {w : AdelicUnitaryNN E n → ℂ}
    (hw : Sec π du w) (he : HasCompactTypeInTranslateSpan f w) : ∃ B, ∀ x, ‖w x‖ ≤ B * hH x ^ ((n : ℝ) / 2) := by
  classical
  have : CompactSpace (AdelicMaximalCompactH E n) := isCompact_iff_compactSpace.1 hK
  obtain ⟨m, t, c, hl⟩ := @E4.exists_lagrange_dual_expansion _ _ (fun p : AdelicUnitaryNN E n × AdelicMaximalCompactH E n => onK (rt p.2.1 f) p.1) hT
  have hG : ∀ j, ∃ G, ∀ k : AdelicMaximalCompactH E n, ‖onK (rt (t j).2.1 f) (t j).1 k‖ ≤ G := fun j => by
    have cj : Continuous (onK (rt (t j).2.1 f) (t j).1) :=
      hf.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    obtain ⟨G, hG⟩ := (isCompact_range cj).isBounded.exists_norm_le
    exact ⟨G, fun k => hG _ ⟨k, rfl⟩⟩
  choose G hG using hG
  have hq : ∀ q : AdelicMaximalCompactH E n, ∃ B, ∀ a, ‖w (mA a * q.1)‖ ≤ B * adL a ^ ((n : ℝ) / 2) := fun q => by
    obtain ⟨φ, hφ, e⟩ := section_levi_mul_compact_eq hw he q
    have : FiniteDimensional ℂ ((𝒯 f).map (LeviCompactRestriction du q)) := inferInstance
    obtain ⟨B, hB⟩ := kFinite_cuspForm_bounded π descentField1 _ hφ
    refine ⟨B, fun a => ?_⟩
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (Hh.leviAbsDet_pos a).le _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hB _) (Real.rpow_nonneg (Hh.leviAbsDet_pos a).le _)
  choose Bq hBq using hq
  refine ⟨∑ j, (∑ q ∈ (c j).support, ‖c j q‖ * Bq q) * G j, fun x => ?_⟩
  obtain ⟨a, u, hu, k, hk, rfl⟩ := hSt.2.2.1 x
  rw [hH_iwasawa_eq_adL hSt a hu hk]
  have hw1 : w (mA a * u * k) = w (mA a * k) := by
    have := hw.2.2.1 _ (Hh.mA_conj_mem_UH a hu) (mA a * k)
    rwa [show mA a * u * (mA a)⁻¹ * (mA a * k) = mA a * u * k by group] at this
  rw [hw1]
  have := congrFun (hl (onK w (mA a)) (he (mA a))) ⟨k, hk⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  change w (mA a * k) = _ at this
  rw [this, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, show (∑ q ∈ (c j).support, ‖c j q‖ * Bq q) * G j * adL a ^ ((n : ℝ) / 2) =
    ((∑ q ∈ (c j).support, ‖c j q‖ * Bq q) * adL a ^ ((n : ℝ) / 2)) * G j by ring]
  have h1 : ‖(c j).sum fun x z => z * onK w (mA a) x‖ ≤ (∑ q ∈ (c j).support, ‖c j q‖ * Bq q) * adL a ^ ((n : ℝ) / 2) := by
    rw [Finsupp.sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBq q a) (norm_nonneg _)
  exact mul_le_mul h1 (hG j _) (norm_nonneg _) ((norm_nonneg _).trans h1)
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC jG_tG_eq_self tG_jG_eq_self)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def realScalarLeviElement (n : ℕ) (τ : ℝ) : LA E n := AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI τ)
def tt (E : Type) [Field E] [NumberField E] (τ : ℝ) : AdeleRingProduct E := LocalHarmonicAnalysis.FlathNumberField.ideleToAdele (AutomorphicRepresentationsGL.aI τ)
theorem complexEval_tt_eq_exp (τ : ℝ) (w) : eC w (tt E τ) = (Real.exp τ : ℂ) := (Complex.ofReal_exp τ).symm
theorem tt_star (τ : ℝ) : star (tt E τ) = tt E τ :=
  LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => isEmptyElim w) (fun w => by
    rw [eC_map_star, complexEval_tt_eq_exp]; exact Complex.conj_ofReal _) (by
      show star (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) = 1
      exact star_one _)
theorem leviCentral_val_eq_diagonal (τ : ℝ) : (jG (realScalarLeviElement n τ : LA E n)).val = diagonal fun _ => tt E τ := by
  refine Matrix.ext fun i j => LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => isEmptyElim w) (fun w => ?_) ?_
  · by_cases h : i = j
    · subst h
      simp [realScalarLeviElement, AutomorphicRepresentationsGL.scA, jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, eC, GeneralLinearGroup.scalar, tt, LocalHarmonicAnalysis.FlathNumberField.ideleToAdele]
    · simp [realScalarLeviElement, AutomorphicRepresentationsGL.scA, jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, eC, GeneralLinearGroup.scalar, h]
  · by_cases h : i = j
    · subst h
      simp [realScalarLeviElement, AutomorphicRepresentationsGL.scA, jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, GeneralLinearGroup.scalar, tt, LocalHarmonicAnalysis.FlathNumberField.ideleToAdele, AutomorphicRepresentationsGL.aI]
    · simp [realScalarLeviElement, AutomorphicRepresentationsGL.scA, jG, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂, GeneralLinearGroup.scalar, h]
theorem leviCentral_add (s t : ℝ) : (realScalarLeviElement n (s + t) : LA E n) = realScalarLeviElement n s * realScalarLeviElement n t := by
  rw [realScalarLeviElement, AutomorphicRepresentationsGL.archimedeanScalarIdele_add, AutomorphicRepresentationsGL.adelicScalar_mul]; rfl
theorem leviCentral_zero : (realScalarLeviElement n 0 : LA E n) = 1 := by rw [realScalarLeviElement, AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]
theorem leviCentral_inv (τ : ℝ) : (realScalarLeviElement n τ : LA E n)⁻¹ = realScalarLeviElement n (-τ) :=
  inv_eq_of_mul_eq_one_left (by rw [← leviCentral_add, neg_add_cancel, leviCentral_zero])
theorem leviInvolution_leviCentral (τ : ℝ) : stA (realScalarLeviElement n τ : LA E n) = realScalarLeviElement n (-τ) := by
  have : stU (jG (realScalarLeviElement n τ : LA E n)) = jG (realScalarLeviElement n (-τ)) := Units.ext (by
    refine Matrix.ext fun i j => ?_
    have e1 : (stU (jG (realScalarLeviElement n τ : LA E n))).val i j = star (((jG (realScalarLeviElement n τ : LA E n))⁻¹).val j.rev i.rev) := rfl
    rw [e1, ← map_inv, leviCentral_inv, leviCentral_val_eq_diagonal]
    by_cases h : i = j
    · subst h; simp [tt_star]
    · have h' : j.rev ≠ i.rev := fun e => h (Fin.rev_injective e).symm
      simp [h, h'])
  rw [stA, this, tG_jG_eq_self]
theorem leviTwist_one (du : Bool) : sg du (1 : LA E n) = 1 := by
  have := leviAuxMap_mul du (1 : LA E n) 1
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)
theorem exists_sg_zL_eq_zL (du : Bool) (τ : ℝ) : ∃ τ', sg du (realScalarLeviElement n τ : LA E n) = realScalarLeviElement n τ' := by
  cases du
  · exact ⟨τ, rfl⟩
  · exact ⟨-τ, leviInvolution_leviCentral τ⟩
theorem degree_eq_finrank_rat : (AutomorphicRepresentationsGL.dK E : ℝ) = Module.finrank ℚ E := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank E
  have h2 : AutomorphicRepresentationsGL.dK E = Module.finrank ℚ E := by
    rw [← h, AutomorphicRepresentationsGL.dK]; simp only [InfinitePlace.nrRealPlaces, InfinitePlace.nrComplexPlaces, Fintype.card_eq_nat_card]
  exact_mod_cast h2
theorem leviAbsDet_leviCentral (τ : ℝ) : adL (realScalarLeviElement n τ : LA E n) = Real.exp (n * AutomorphicRepresentationsGL.dK E * τ) := by
  rw [adL, realScalarLeviElement, AutomorphicRepresentationsGL.adelicDet_adelicScalar, Fintype.card_fin, AutomorphicRepresentationsGL.idelicNorm_pow, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar, ← Real.exp_nat_mul]; ring_nf
theorem zH_eq_mA_zL (t : ℝ) : (siegelSplitCentreElement t : AdelicUnitaryNN E n) = mA (realScalarLeviElement n (t / (n * Module.finrank ℚ E))) := rfl
theorem sec_z (hn : 1 ≤ n) {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (descentField1 : AutomorphicRepresentationsGL.Cen π.1 0) {du : Bool} {w : AdelicUnitaryNN E n → ℂ}
    (hw : Sec π du w) (t : ℝ) (x : AdelicUnitaryNN E n) : w (siegelSplitCentreElement t * x) = (Real.exp ((n : ℝ) / 2 * t) : ℝ) * w x := by
  obtain ⟨φ, hφ, e⟩ := hw.2.2.2 x
  have hz : ∀ τ, φ (realScalarLeviElement n τ) = φ 1 := fun τ => by
    have := descentField1 φ hφ τ 1
    rw [mul_one, zero_mul, Complex.exp_zero, one_mul] at this
    exact this
  obtain ⟨τ', h'⟩ := exists_sg_zL_eq_zL (n := n) (E := E) du (t / (n * Module.finrank ℚ E))
  have e1 := e (realScalarLeviElement n (t / (n * Module.finrank ℚ E)))
  have e0 := e 1
  rw [map_one, one_mul, Hh.leviAbsDet_one, Real.one_rpow, Complex.ofReal_one, one_mul] at e0
  change w (siegelSplitCentreElement t * x) = _ * φ (sg du _) at e1
  change w x = φ (sg du 1) at e0
  rw [e1, e0, h', hz, leviTwist_one, leviAbsDet_leviCentral, degree_eq_finrank_rat]
  congr 1
  rw [← Real.exp_mul]
  congr 1
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp
theorem W_ind {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {f : AdelicUnitaryNN E n → ℂ} {P : (AdelicUnitaryNN E n → ℂ) → Prop} (h0 : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (c : ℂ) a, P a → P (c • a))
    (hS : ∀ du w, Sec π du w → HasCompactTypeInTranslateSpan f w → P w) : ∀ w ∈ 𝒲 π f false ⊔ 𝒲 π f true, P w := by
  have h1 : ∀ du, ∀ w ∈ 𝒲 π f du, P w := fun du w hw =>
    Submodule.span_induction (fun x hx => hS du x hx.1 hx.2) h0 (fun x y _ _ a b => hadd x y a b)
      (fun c x _ a => hsmul c x a) hw
  intro w hw
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
  exact hadd _ _ (h1 _ y hy) (h1 _ z hz)
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem quotientNorm_le_height (hT : StHt E (EvenUnitaryIndex n)) (g : AdelicUnitaryNN E n) : unitaryQuotientHeight g ≤ ht g.1 := by
  unfold unitaryQuotientHeight
  refine (ciInf_le ⟨1, ?_⟩ (1 : ΓH E n)).trans_eq ?_
  · rintro _ ⟨γ, rfl⟩; exact hT.1 _
  · simp
theorem one_le_quotientNorm (hT : StHt E (EvenUnitaryIndex n)) (g : AdelicUnitaryNN E n) : 1 ≤ unitaryQuotientHeight g := le_ciInf fun γ => hT.1 _
theorem quotientNorm_rational_mul (γ : ΓH E n) (g : AdelicUnitaryNN E n) : unitaryQuotientHeight (γ.1 * g) = unitaryQuotientHeight g := by
  unfold unitaryQuotientHeight
  exact (Equiv.mulRight γ).iInf_congr fun γ' => by simp [mul_assoc]
theorem measurable_quotientNorm (hT : StHt E (EvenUnitaryIndex n)) : Measurable (unitaryQuotientHeight (E := E) (n := n)) :=
  Measurable.iInf fun γ => (hT.2.2.1.comp (continuous_subtype_val.comp (continuous_const.mul continuous_id))).measurable
theorem C_inj (μ : Measure (AdelicUnitaryNN E n)) [μ.IsHaarMeasure] {D : Set (AdelicUnitaryNN E n)} (hD : IsSubgroupFundamentalDomain (ΓH E n) D μ) {f : AdelicUnitaryNN E n → ℂ}
    {φ : AdelicUnitaryNN E n → ℂ} (hφ : φ ∈ 𝒞 f) (h0 : (fun y => φ y) =ᵐ[μ.restrict D] 0) : φ = 0 := by
  have hc : Continuous φ := hφ.1.1
  let t : Set (AdelicUnitaryNN E n) := {x | φ x ≠ 0}
  have ho : IsOpen t := isOpen_ne_fun hc continuous_const
  have hinv : ∀ γ : ΓH E n, γ • t = t := fun γ => Set.ext fun x => by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    show φ ((γ⁻¹ : ΓH E n).1 * x) ≠ 0 ↔ φ x ≠ 0
    rw [hφ.2 _ (γ⁻¹).2]
  have hts : μ (t ∩ D) = 0 := by
    rw [← Measure.restrict_apply ho.measurableSet]
    exact h0
  have : SMulInvariantMeasure (ΓH E n) (AdelicUnitaryNN E n) μ := ⟨fun γ s hs => measure_preimage_mul μ γ.1 s⟩
  have := hD.measure_zero_of_invariant t hinv hts
  have e := (ho.measure_eq_zero_iff μ).1 this
  funext x
  by_contra hx
  exact (Set.eq_empty_iff_forall_notMem.1 e x) hx
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem C_closed (hT : StHt E (EvenUnitaryIndex n)) {f : AdelicUnitaryNN E n → ℂ} (hTf : FiniteDimensional ℂ (𝒯 f)) (φ : AdelicUnitaryNN E n → ℂ) (r : ℝ)
    (h : ∀ δ > (0 : ℝ), ∃ φ' ∈ 𝒞 f, ∀ x, ‖(φ - φ') x‖ ≤ δ * unitaryQuotientHeight x ^ r) : φ ∈ 𝒞 f := by
  let M : AdelicUnitaryNN E n → ℝ := fun x => max 1 (ht x.1 ^ r)
  have hM : Continuous M := continuous_const.max ((hT.2.2.1.comp continuous_subtype_val).rpow_const fun x =>
    Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (hT.1 x.1))))
  have hle : ∀ x, unitaryQuotientHeight x ^ r ≤ M x := fun x => by
    rcases le_total 0 r with hr | hr
    · exact (Real.rpow_le_rpow (by linarith [one_le_quotientNorm hT x]) (quotientNorm_le_height hT x) hr).trans (le_max_right _ _)
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (one_le_quotientNorm hT x) hr).trans (le_max_left _ _)
  choose φs hφs hb using fun m : ℕ => h (1 / ((m : ℝ) + 1)) (by positivity)
  have hb' : ∀ m x, ‖φs m x - φ x‖ ≤ 1 / ((m : ℝ) + 1) * M x := fun m x => by
    rw [norm_sub_rev]
    exact (hb m x).trans (mul_le_mul_of_nonneg_left (hle x) (by positivity))
  have t0 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pt : ∀ x, Tendsto (fun m => φs m x) atTop (𝓝 (φ x)) := fun x => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg _) (fun m => hb' m x) ?_
    simpa using t0.mul_const (M x)
  have cφ : Continuous φ := by
    refine TendstoLocallyUniformly.continuous (F := φs) (p := atTop) ?_
      (Frequently.of_forall fun m => (hφs m).1.1)
    refine tendstoLocallyUniformly_iff_forall_isCompact.2 fun K hK => ?_
    obtain ⟨C, hC⟩ := (hK.image hM).isBounded.exists_norm_le
    refine Metric.tendstoUniformlyOn_iff.2 fun ε ε0 => ?_
    have := (t0.mul_const (|C| + 1)).eventually (gt_mem_nhds (show (0 : ℝ) * (|C| + 1) < ε by simpa using ε0))
    filter_upwards [this] with m hm x hx
    rw [dist_eq_norm, norm_sub_rev]
    refine (hb' m x).trans_lt (lt_of_le_of_lt ?_ hm)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := hC _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ this).trans (by linarith [le_abs_self C]))
  refine ⟨⟨cφ, fun x => ?_⟩, fun γ hγ x => ?_⟩
  · have hc : IsClosed (𝒯 f : Set (AdelicMaximalCompactH E n → ℂ)) := Submodule.closed_of_finiteDimensional _
    refine hc.mem_of_tendsto (tendsto_pi_nhds.2 fun k => pt (x * k.1)) (Eventually.of_forall fun m => (hφs m).1.2 x)
  · exact tendsto_nhds_unique ((pt (γ * x)).congr fun m => (hφs m).2 γ hγ x) (pt x)
theorem comp_log_siegelHeight_mul_mem (hSt : SiegelHeightProperties E n) {b : ℝ → ℂ} (hb : Continuous b) {f φ : AdelicUnitaryNN E n → ℂ} (h : φ ∈ 𝒢 f) :
    (fun x => b (Real.log (hH x)) * φ x) ∈ 𝒢 f := by
  refine ⟨(hb.comp (hSt.1.log fun x => (hSt.2.1 x).ne')).mul h.1, fun x => ?_⟩
  have : onK (fun x => b (Real.log (hH x)) * φ x) x = b (Real.log (hH x)) • onK φ x := funext fun k => by
    simp only [onK, Pi.smul_apply, smul_eq_mul, hSt.2.2.2.2.1 x k.1 k.2]
  rw [this]; exact Submodule.smul_mem _ _ (h.2 x)
section ct
variable {wt : EvenUnitaryIndex n → ℤ} {ν : Measure (unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) wt)} {F : Set (unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) wt)}
theorem integrable_constantTerm_integrand (hq : IsQ (ΓH E n) (unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) wt) ν F) {φ : AdelicUnitaryNN E n → ℂ} (hφ : Continuous φ) (x : AdelicUnitaryNN E n) :
    Integrable (fun u : unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) wt => 1 * φ (u.1 * x)) (ν.restrict F) := by
  have := hq.1
  obtain ⟨K, hK, hFK⟩ := hq.2.2.2
  exact ((continuous_const.mul (hφ.comp (continuous_subtype_val.mul continuous_const))).continuousOn.integrableOn_compact
    hK).mono_set hFK
set_option synthInstance.maxHeartbeats 400000 in
theorem constantTerm_mem_of_finiteDimensional (hq : IsQ (ΓH E n) (unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) wt) ν F) {f φ : AdelicUnitaryNN E n → ℂ} (h : φ ∈ 𝒢 f)
    (hTf : FiniteDimensional ℂ (𝒯 f)) :
    (fun x => ∫ u, 1 * φ (u.1 * x) ∂(ν.restrict F)) ∈ 𝒢 f := by
  have := hq.1
  have hφ := h.1
  obtain ⟨K, hK, hFK⟩ := hq.2.2.2
  have fin : IsFiniteMeasure (ν.restrict F) := ⟨by rw [Measure.restrict_apply_univ, hq.2.2.1]; exact ENNReal.one_lt_top⟩
  have hF0 : NullMeasurableSet F ν := hq.2.1.nullMeasurableSet
  refine ⟨continuous_iff_continuousAt.2 fun x0 => ?_, fun x => ?_⟩
  · obtain ⟨L, hL, hx0⟩ := exists_compact_mem_nhds x0
    have hKL : IsCompact ((Subtype.val '' K) * L) := (hK.image continuous_subtype_val).mul hL
    obtain ⟨C, hC⟩ := (hKL.image hφ).isBounded.exists_norm_le
    refine continuousAt_of_dominated (bound := fun _ => C) (.of_forall fun x =>
      (continuous_const.mul (hφ.comp (continuous_subtype_val.mul continuous_const))).aestronglyMeasurable) ?_
      (integrable_const C) (.of_forall fun u => (continuous_const.mul (hφ.comp (continuous_const.mul
        continuous_id))).continuousAt)
    filter_upwards [hx0] with x hx
    filter_upwards [ae_restrict_mem₀ hF0] with u hu
    rw [one_mul]
    exact hC _ ⟨_, ⟨u.1, ⟨u, hFK hu, rfl⟩, x, hx, rfl⟩, rfl⟩
  · have : onK (fun x => ∫ u, 1 * φ (u.1 * x) ∂(ν.restrict F)) x =
        fun k => ∫ u, (fun u : unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) wt => onK φ (u.1 * x)) u k ∂(ν.restrict F) := funext fun k => by
      simp only [onK, one_mul, mul_assoc]
    rw [this]
    exact T_int' (𝒯 f) (fun u => h.2 _) fun k => by
      simpa [onK, mul_assoc] using integrable_constantTerm_integrand hq hφ (x * k.1)
end ct
theorem leviAbsDet_leviCentral_div (hn : 1 ≤ n) (t : ℝ) : adL (realScalarLeviElement n (t / (n * Module.finrank ℚ E)) : LA E n) = Real.exp t := by
  rw [leviAbsDet_leviCentral, degree_eq_finrank_rat]
  congr 1
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : (Module.finrank ℚ E : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp
theorem H_z (hSt : SiegelHeightProperties E n) (hn : 1 ≤ n) (t : ℝ) (x : AdelicUnitaryNN E n) :
    Real.log (hH (siegelSplitCentreElement t * x)) = t + Real.log (hH x) := by
  have := hSt.2.2.2.1 (realScalarLeviElement n (t / (n * Module.finrank ℚ E))) 1 (one_mem _) x
  rw [mul_one, leviAbsDet_leviCentral_div hn] at this
  rw [zH_eq_mA_zL, this, Real.log_mul (Real.exp_ne_zero _) (hSt.2.1 x).ne', Real.log_exp]
theorem H_m (hSt : SiegelHeightProperties E n) (a : L1 E n) (x : AdelicUnitaryNN E n) : Real.log (hH (mA a.1 * x)) = Real.log (hH x) := by
  have := hSt.2.2.2.1 a.1 1 (one_mem _) x
  rw [mul_one, show adL a.1 = 1 from AutomorphicRepresentationsGL.mem_normOneSubgroup.1 a.2, one_mul] at this
  rw [this]
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem leviAbsDet_eq_one_of_det_rational {a : LA E n} {d : E} (hd : d ≠ 0) (h : (jG a).val.det = φK E d) : adL a = 1 := by
  have : LocalHarmonicAnalysis.FlathNumberField.ideleToAdele (AutomorphicRepresentationsGL.adelicDet a) = LocalHarmonicAnalysis.FlathNumberField.ideleToAdele (AutomorphicRepresentationsGL.principalIdele₂ E (Units.mk0 d hd)) := by
    rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, h, LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq]; rfl
  rw [adL, LocalHarmonicAnalysis.FlathNumberField.injective_vI this, AutomorphicRepresentationsGL.ideleNorm_principal_eq_one]
theorem hH_mul_left_of_lowerLeftBlock_eq_zero (hSt : SiegelHeightProperties E n) {γ : ΓH E n} (hb : (UnitaryLift.mat γ.1).toBlocks₂₁ = 0) (y : AdelicUnitaryNN E n) :
    hH (γ.1 * y) = hH y := by
  obtain ⟨a, u, hu, e⟩ := Hh.par hb
  obtain ⟨γ0, hγ0⟩ := mem_ΓU.1 γ.2
  have hm : UnitaryLift.mat γ.1 = γ0.val.map (φK E) := by show γ.1.1.val = _; rw [← hγ0]; rfl
  obtain ⟨B, hB⟩ := Hh.mat_mA_mul_eq_fromBlocks a hu
  have h11 : (jG a).val = (γ0.val.toBlocks₁₁).map (φK E) := by
    have := congrArg Matrix.toBlocks₁₁ hB
    rw [← e, hm, toBlocks_fromBlocks₁₁] at this
    rw [← this]; rfl
  have hdet : (jG a).val.det = φK E (γ0.val.toBlocks₁₁.det) := by
    rw [h11, RingHom.map_det]; rfl
  have hd : γ0.val.toBlocks₁₁.det ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hdet
    exact ((jG a).isUnit.map (Matrix.detMonoidHom)).ne_zero hdet
  rw [e, hSt.2.2.2.1 a u hu y, leviAbsDet_eq_one_of_det_rational hd hdet, one_mul]
theorem siegelHeight_rational_parabolic_mul (hSt : SiegelHeightProperties E n) {p : ΓH E n} (hp : p ∈ PΓ E n) (y : AdelicUnitaryNN E n) : hH (p.1 * y) = hH y := by
  induction hp using Subgroup.closure_induction generalizing y with
  | mem x hx => exact hH_mul_left_of_lowerLeftBlock_eq_zero hSt hx y
  | one => simp
  | mul x z _ _ hx hz => rw [Subgroup.coe_mul, mul_assoc, hx, hz]
  | inv x _ hx =>
    have := hx ((x⁻¹).1 * y)
    rw [← mul_assoc, show x.1 * (x⁻¹).1 = 1 by simp, one_mul] at this
    exact this.symm
def ρq (γ : ΓH E n) (q : RationalSiegelCosets E n) : RationalSiegelCosets E n := Quotient.mk _ (q.out * γ⁻¹)
theorem ρq_inj (γ : ΓH E n) : Function.Injective (ρq γ) := fun q1 q2 h => by
  have h' : q2.out * γ⁻¹ * (q1.out * γ⁻¹)⁻¹ ∈ PΓ E n := QuotientGroup.rightRel_apply.1 (Quotient.exact h)
  rw [← Quotient.out_eq q1, ← Quotient.out_eq q2]
  refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
  simpa [mul_assoc] using h'
theorem hH_out_mul_eq_hH_translate_out_mul (hSt : SiegelHeightProperties E n) (γ : ΓH E n) (q : RationalSiegelCosets E n) (g : AdelicUnitaryNN E n) :
    hH (q.out.1 * g) = hH ((ρq γ q).out.1 * (γ.1 * g)) := by
  have h0 : (Quotient.mk _ (ρq γ q).out : RationalSiegelCosets E n) = Quotient.mk _ (q.out * γ⁻¹) := by
    rw [Quotient.out_eq]; rfl
  have h1 : q.out * γ⁻¹ * ((ρq γ q).out)⁻¹ ∈ PΓ E n := QuotientGroup.rightRel_apply.1 (Quotient.exact h0)
  have e : q.out.1 * g = (q.out * γ⁻¹ * ((ρq γ q).out)⁻¹).1 * ((ρq γ q).out.1 * (γ.1 * g)) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  rw [e, siegelHeight_rational_parabolic_mul hSt h1]
theorem godement_sum_siegelHeight_rpow_le (hSt : SiegelHeightProperties E n) (hT : StHt E (EvenUnitaryIndex n)) {x : ℝ} (hx : (n : ℝ) < x) :
    ∃ B r : ℝ, ∀ g : AdelicUnitaryNN E n, ∀ s : Finset (RationalSiegelCosets E n), ∑ q ∈ s, hH (q.out.1 * g) ^ x ≤ B * unitaryQuotientHeight g ^ r := by
  classical
  obtain ⟨B, r, hg⟩ := hSt.2.2.2.2.2.2.1 x hx
  refine ⟨max B 0, |r|, fun g s => ?_⟩
  have step : ∀ γ : ΓH E n, ∑ q ∈ s, hH (q.out.1 * g) ^ x ≤ max B 0 * max (ht (γ.1 * g).1) 1 ^ |r| := fun γ => by
    have e : ∑ q ∈ s, hH (q.out.1 * g) ^ x = ∑ q ∈ s.image (ρq γ), hH (q.out.1 * (γ.1 * g)) ^ x := by
      rw [Finset.sum_image fun a _ b _ h => ρq_inj γ h]
      exact Finset.sum_congr rfl fun q _ => by rw [hH_out_mul_eq_hH_translate_out_mul hSt γ q g]
    rw [e]
    have h1 : 1 ≤ ht (γ.1 * g).1 := hT.1 _
    refine (hg _ _).trans ?_
    rw [max_eq_left h1]
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self r))
      (by positivity) (le_max_right _ _)
  let φ : ℝ → ℝ := fun t => max B 0 * max t 1 ^ |r|
  have mono : Monotone φ := fun a b hab =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (max_le_max hab le_rfl) (abs_nonneg _))
      (le_max_right _ _)
  have cont : Continuous φ := continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun t =>
    Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (le_max_right _ _))))
  have e := Monotone.map_ciInf_of_continuousAt (f := φ) (g := fun γ : ΓH E n => ht (γ.1 * g).1)
    cont.continuousAt mono ⟨1, by rintro _ ⟨γ, rfl⟩; exact hT.1 _⟩
  have : φ (unitaryQuotientHeight g) = max B 0 * unitaryQuotientHeight g ^ |r| := by simp only [φ, max_eq_left (one_le_quotientNorm hT g)]
  rw [← this, unitaryQuotientHeight, e]
  exact le_ciInf step
theorem ineq (hSt : SiegelHeightProperties E n) (u : SiegelUnipotentRadical n (AdeleRingProduct E)) (x : AdelicUnitaryNN E n) :
    Real.log (hH ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x)) ≤ -Real.log (hH x) := by
  have h := hSt.2.2.2.2.2.2.2 u.1 u.2 x
  have p1 := hSt.2.1 ((w0 n (AdeleRingProduct E))⁻¹ * u.1 * x)
  have p2 := hSt.2.1 x
  have := Real.log_le_log (mul_pos p1 p2) h
  rw [Real.log_mul p1.ne' p2.ne', Real.log_one] at this
  linarith
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
section seq
variable (x : ℕ → ℝ) (n : ℕ) (C : ℝ)
def gp (j : ℕ) : ℝ := if j < n then x (j - 1) - x j else 2 * x (j - 1)
variable {x n C} (hC : 0 ≤ C) (hA : ∀ k, 1 ≤ k → k < n → -C ≤ x (k - 1) - x k) (hB : -C ≤ 2 * x (n - 1))
include hA hB in
theorem neg_le_gp {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) : -C ≤ gp x n j := by
  unfold gp; split_ifs with h
  · exact hA j h1 h
  · have : j = n := by omega
    subst this; exact hB
include hA in
theorem diff_ge {i i' : ℕ} (h : i ≤ i') (h' : i' < n) : -(((i' - i : ℕ) : ℝ)) * C ≤ x i - x i' := by
  induction i', h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have e := hA (m + 1) (by omega) h'
    simp only [Nat.add_sub_cancel] at e
    have := ih (by omega)
    rw [show m + 1 - i = (m - i) + 1 by omega]
    push_cast
    linarith
include hA hC in
theorem diff_ge' {i i' j : ℕ} {G : ℝ} (hG : gp x n j = G) (h1 : i < j) (h2 : j ≤ i') (h' : i' < n) :
    G - n * C ≤ x i - x i' := by
  have hj : j < n := by omega
  have eG : G = x (j - 1) - x j := by rw [← hG, gp, if_pos hj]
  have a := diff_ge hA (i := i) (i' := j - 1) (by omega) (by omega)
  have b := diff_ge hA (i := j) (i' := i') h2 h'
  have c1 : ((j - 1 - i : ℕ) : ℝ) + ((i' - j : ℕ) : ℝ) ≤ n := by
    have : (j - 1 - i) + (i' - j) ≤ n := by omega
    exact_mod_cast this
  nlinarith
include hA hB hC in
theorem x_ge {i : ℕ} (hi : i < n) : -(n : ℝ) * C ≤ x i := by
  have a := diff_ge hA (i := i) (i' := n - 1) (by omega) (by omega)
  have c1 : ((n - 1 - i : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have : n - 1 - i ≤ n - 1 := by omega
    have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← h2]; exact_mod_cast this
  have c2 := mul_le_mul_of_nonneg_right c1 hC
  linarith
include hA hB in
theorem x_le {G : ℝ} (hG : ∀ j, 1 ≤ j → j ≤ n → gp x n j ≤ G) {i : ℕ} (hi : i < n) :
    x i ≤ ((n - i : ℕ) : ℝ) * max G 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = n - 1 - m := ⟨n - 1 - i, by omega⟩
  induction m with
  | zero =>
    have e := hG n (by omega) le_rfl
    rw [gp, if_neg (lt_irrefl n)] at e
    simp only [Nat.sub_zero] at *
    rw [show n - (n - 1) = 1 by omega]
    push_cast
    rcases le_total G 0 with g | g
    · rw [max_eq_right g]; linarith
    · rw [max_eq_left g]; linarith
  | succ m ih =>
    by_cases hm : n - 1 - m = 0
    · have : n - 1 - (m + 1) = 0 := by omega
      rw [this]
      have := ih (by omega)
      rw [hm] at this; exact this
    · have e := hG (n - 1 - m) (by omega) (by omega)
      rw [gp, if_pos (by omega), show n - 1 - m - 1 = n - 1 - (m + 1) by omega] at e
      have := ih (by omega)
      rw [show n - (n - 1 - (m + 1)) = (n - (n - 1 - m)) + 1 by omega]
      push_cast
      have : G ≤ max G 0 := le_max_left _ _
      linarith
end seq
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC)
section seq
variable {x : ℕ → ℝ} {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (hA : ∀ k, 1 ≤ k → k < n → -C ≤ x (k - 1) - x k)
  (hB : -C ≤ 2 * x (n - 1))
include hA hB hC in
theorem two_x {j : ℕ} {G : ℝ} (h1 : 1 ≤ j) (h2 : j ≤ n) (hG : gp x n j = G) :
    G - (2 * n + 1) * C ≤ 2 * x (j - 1) := by
  have g := neg_le_gp hA hB h1 h2
  rw [hG] at g
  by_cases hj : j < n
  · have eG : G = x (j - 1) - x j := by rw [← hG, gp, if_pos hj]
    have := x_ge hC hA hB hj
    nlinarith
  · have eG : G = 2 * x (j - 1) := by rw [← hG, gp, if_neg hj]
    have : (0 : ℝ) ≤ (2 * n + 1) * C := by positivity
    linarith
end seq
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem complexEval_expAdele (τ : ℝ) (w : AutomorphicRepresentationsGL.CP E) : eC w (LocalHarmonicAnalysis.FlathNumberField.eA τ : AdeleRingProduct E) = (Real.exp τ : ℂ) := by
  rw [← LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA]; exact complexEval_tt_eq_exp τ w
theorem sieg_inr' {a : UG (EvenFormMatrix n (AdeleRingProduct E))} {t : EvenUnitaryIndex n → ℝ} (ha : a.1.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i))
    (i : Fin n) : t (.inr i) = -t (.inl i) := by
  have h : mat a * EvenFormMatrix n (AdeleRingProduct E) * (mat a)ᴴ = EvenFormMatrix n (AdeleRingProduct E) := a.2
  have e := congrFun (congrFun h (.inl i)) (.inr i)
  rw [show mat a = a.1.val from rfl, ha, diagonal_conjTranspose, mul_diagonal, diagonal_mul] at e
  simp only [EvenFormMatrix, fromBlocks_apply₁₂, one_apply_eq, mul_one, Pi.star_apply] at e
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  have e2 := congrArg (eC ⟨w, IsTotallyComplex.isComplex w⟩) e
  rw [map_mul, eC_map_star, complexEval_expAdele, complexEval_expAdele, map_one, show star ((Real.exp (t (.inr i)) : ℝ) : ℂ) = ((Real.exp (t (.inr i)) : ℝ) : ℂ) from Complex.conj_ofReal _, ← Complex.ofReal_mul, ← Real.exp_add] at e2
  have := Real.exp_eq_one_iff _ |>.1 (Complex.ofReal_eq_one.1 e2)
  linarith
theorem sieg_A {Ω : Set (AdelicUnitaryNN E n)} {c : ℝ} {y : AdelicUnitaryNN E n} {t : EvenUnitaryIndex n → ℝ} (h : (unitaryDatumH E n).Sieg Ω c y t) :
    ∀ k, 1 ≤ k → k < n → -|c| ≤ tx t (k - 1) - tx t k := fun k h1 h2 => by
  obtain ⟨-, -, -, -, -, -, -, hs⟩ := h
  have := hs (.inl ⟨k - 1, by omega⟩) (.inl ⟨k, h2⟩) (by simp only [unitaryDatumH, wtB, Sum.elim_inl]; push_cast; omega)
  simp only [tx, dif_pos h2, dif_pos (show k - 1 < n by omega)]
  linarith [le_abs_self c]
theorem sieg_B (hn : 1 ≤ n) {Ω : Set (AdelicUnitaryNN E n)} {c : ℝ} {y : AdelicUnitaryNN E n} {t : EvenUnitaryIndex n → ℝ} (h : (unitaryDatumH E n).Sieg Ω c y t) :
    -|c| ≤ 2 * tx t (n - 1) := by
  obtain ⟨-, -, a, -, -, -, ha, hs⟩ := h
  have := hs (.inl ⟨n - 1, by omega⟩) (.inr ⟨n - 1, by omega⟩) (by simp only [unitaryDatumH, wtB, Sum.elim_inl, Sum.elim_inr]; push_cast; omega)
  have e := sieg_inr' ha ⟨n - 1, by omega⟩
  simp only [tx, dif_pos (show n - 1 < n by omega)]
  linarith [le_abs_self c]
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem tx_eq_apply_inl (t : EvenUnitaryIndex n → ℝ) (i : Fin n) : tx t i = t (.inl i) := by simp [tx, i.2]
theorem sieg_inr {Ω : Set (AdelicUnitaryNN E n)} {c : ℝ} {y : AdelicUnitaryNN E n} {t : EvenUnitaryIndex n → ℝ} (h : (unitaryDatumH E n).Sieg Ω c y t) (i : Fin n) :
    t (.inr i) = -t (.inl i) := by
  obtain ⟨-, -, a, -, -, -, ha, -⟩ := h
  exact sieg_inr' ha i
theorem root_ge (hn : 1 ≤ n) {Ω : Set (AdelicUnitaryNN E n)} {c : ℝ} {y : AdelicUnitaryNN E n} {t : EvenUnitaryIndex n → ℝ} (h : (unitaryDatumH E n).Sieg Ω c y t)
    {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ n) :
    ∀ a b : EvenUnitaryIndex n, maximalParabolicWeight n j b < maximalParabolicWeight n j a → gap t j - (4 * n + 1) * |c| ≤ t a - t b := by
  set C := |c|
  set x := tx t
  have hC : 0 ≤ C := abs_nonneg c
  have hA := sieg_A h
  have hB := sieg_B hn h
  have hinr := sieg_inr h
  set G := gap t j with hGdef
  have hG : gp x n j = G := rfl
  have N1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : ∀ i i', i ≤ i' → i' < n → -(n : ℝ) * C ≤ x i - x i' := fun i i' hi hi' => by
    have a := diff_ge hA (C := C) hi hi'
    have b : ((i' - i : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : i' - i ≤ n)
    nlinarith
  have hd' : ∀ i i', i < j → j ≤ i' → i' < n → G - n * C ≤ x i - x i' := fun i i' a b c' =>
    diff_ge' hC hA hG a b c'
  have hx : ∀ i, i < n → -(n : ℝ) * C ≤ x i := fun i hi => x_ge hC hA hB hi
  have h2x : G - (2 * n + 1) * C ≤ 2 * x (j - 1) := two_x hC hA hB h1 h2 hG
  have hnC : 0 ≤ (n : ℝ) * C := by positivity
  rintro (a | a) (b | b) hlt
  · simp only [maximalParabolicWeight, Sum.elim_inl] at hlt
    rw [← tx_eq_apply_inl t a, ← tx_eq_apply_inl t b]
    split_ifs at hlt <;> norm_num at hlt
    have := hd' a b (by omega) (by omega) b.2
    nlinarith
  · simp only [maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr] at hlt
    rw [hinr, ← tx_eq_apply_inl t a, ← tx_eq_apply_inl t b]
    split_ifs at hlt <;> norm_num at hlt <;> first
      | (have e1 := hd a (j - 1) (by omega) (by omega); have e2 := hd b (j - 1) (by omega) (by omega); nlinarith)
      | (have e1 := hd' a b (by omega) (by omega) b.2; have e2 := hx b b.2; nlinarith)
      | (have e1 := hd' b a (by omega) (by omega) a.2; have e2 := hx a a.2; nlinarith)
  · simp only [maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr] at hlt
    split_ifs at hlt <;> norm_num at hlt
  · simp only [maximalParabolicWeight, Sum.elim_inr] at hlt
    rw [hinr, hinr, ← tx_eq_apply_inl t a, ← tx_eq_apply_inl t b]
    split_ifs at hlt <;> norm_num at hlt
    have e1 := hd' b a (by omega) (by omega) a.2
    nlinarith
theorem t_norm (hn : 1 ≤ n) {Ω : Set (AdelicUnitaryNN E n)} {c : ℝ} {y : AdelicUnitaryNN E n} {t : EvenUnitaryIndex n → ℝ} (h : (unitaryDatumH E n).Sieg Ω c y t)
    {j : ℕ} (hmax : ∀ i : PositiveIndexUpTo n, gap t i.1 ≤ gap t j) : ‖t‖ ≤ n * (max (gap t j) 0 + |c|) := by
  have hC : 0 ≤ |c| := abs_nonneg c
  have hA := sieg_A h
  have hB := sieg_B hn h
  have hinr := sieg_inr h
  have hG : ∀ j', 1 ≤ j' → j' ≤ n → gp (tx t) n j' ≤ gap t j := fun j' a b => hmax ⟨j', a, b⟩
  have bd : ∀ i : Fin n, |t (.inl i)| ≤ n * (max (gap t j) 0 + |c|) := fun i => by
    rw [← tx_eq_apply_inl t i]
    have u := x_le hA hB hG i.2
    have l := x_ge hC hA hB i.2
    have c1 : ((n - i : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - i ≤ n)
    have m0 : 0 ≤ max (gap t j) 0 := le_max_right _ _
    rw [abs_le]; constructor <;> nlinarith
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rcases a with i | i
  · rw [Real.norm_eq_abs]; exact bd i
  · rw [Real.norm_eq_abs, hinr, abs_neg]; exact bd i
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC eA)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem prod_expAdele_eq_expAdele_sum (s : Finset (Fin n)) (f : Fin n → ℝ) : ∏ i ∈ s, (eA (f i) : AdeleRingProduct E) = eA (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LocalHarmonicAnalysis.FlathNumberField.e_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, LocalHarmonicAnalysis.FlathNumberField.e_add]
theorem leviAbsDet_of_diagonal {aL : LA E n} {f : Fin n → ℝ} (h : (jG aL).val = diagonal fun i => (eA (f i) : AdeleRingProduct E)) :
    adL aL = Real.exp (AutomorphicRepresentationsGL.dK E * ∑ i, f i) := by
  have e : LocalHarmonicAnalysis.FlathNumberField.ideleToAdele (AutomorphicRepresentationsGL.adelicDet aL) = LocalHarmonicAnalysis.FlathNumberField.ideleToAdele (AutomorphicRepresentationsGL.aI (∑ i, f i)) := by
    rw [← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, h, det_diagonal, prod_expAdele_eq_expAdele_sum, LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA]
  rw [adL, LocalHarmonicAnalysis.FlathNumberField.injective_vI e, AutomorphicRepresentationsGL.ideleNorm_archimedeanScalar]
theorem hH_eq_mul_exp_of_mem_siegelSet (hSt : SiegelHeightProperties E n) {Ω : Set (AdelicUnitaryNN E n)} {c : ℝ} {y : AdelicUnitaryNN E n} {t : EvenUnitaryIndex n → ℝ} (hΩ : (unitaryDatumH E n).IsΩ Ω)
    (h : (unitaryDatumH E n).Sieg Ω c y t) : ∃ ω ∈ Ω, hH y = hH ω * Real.exp (AutomorphicRepresentationsGL.dK E * ∑ i : Fin n, t (.inl i)) := by
  obtain ⟨ω, hω, a, k, hk, rfl, ha, -⟩ := h
  refine ⟨ω, hω, ?_⟩
  rw [hSt.2.2.2.2.1 _ k hk]
  obtain ⟨b, u, hu, hb⟩ := Hh.par (Hh.up_block (hΩ.2 ω hω))
  have ha21 : (mat a).toBlocks₂₁ = 0 := by
    rw [show mat a = a.1.val from rfl, ha]; exact Matrix.ext fun i j => by simp [toBlocks₂₁, diagonal]
  obtain ⟨aL, ua, hua, haL⟩ := Hh.par ha21
  have e : ω * a = mA (b * aL) * (mA aL⁻¹ * u * (mA aL⁻¹)⁻¹ * ua) := by
    rw [hb, haL, map_mul, map_inv]; group
  have hu' : mA aL⁻¹ * u * (mA aL⁻¹)⁻¹ * ua ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := mul_mem (Hh.mA_conj_mem_UH aL⁻¹ hu) hua
  have h1 : ∀ x : LA E n, ∀ v ∈ SiegelUnipotentRadical n (AdeleRingProduct E), hH (mA x * v) = adL x := fun x v hv => by
    have := hSt.2.2.2.1 x v hv 1
    rwa [mul_one, hSt.2.2.2.2.2.1, mul_one] at this
  rw [e, h1 _ _ hu', hb, h1 _ _ hu, Hh.leviAbsDet_mul]
  congr 1
  obtain ⟨B, hB⟩ := Hh.mat_mA_mul_eq_fromBlocks aL hua
  have h11 : (jG aL).val = diagonal fun i : Fin n => (eA (t (.inl i)) : AdeleRingProduct E) := by
    have := congrArg Matrix.toBlocks₁₁ hB
    rw [← haL, show mat a = a.1.val from rfl, ha, toBlocks_fromBlocks₁₁] at this
    rw [← this]; exact Matrix.ext fun i j => by simp [toBlocks₁₁, diagonal]
  exact leviAbsDet_of_diagonal h11
theorem ht_diag {a : UG (EvenFormMatrix n (AdeleRingProduct E))} {t : EvenUnitaryIndex n → ℝ} (ha : a.1.val = diagonal fun i => (eA (t i) : AdeleRingProduct E)) :
    ht a.1 ≤ 1 + 2 * n * Real.exp ‖t‖ := by
  have fin : ∀ w : AdelicSymplecticBasics.Pl E, max 1 ‖fun i j => AutomorphicRepresentationsGL.ev w (a.1.val i j).2‖ = 1 := fun w => by
    refine max_eq_left ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2
      fun j => ?_)
    rw [ha]
    by_cases h : i = j
    · subst h; simp [diagonal, LocalHarmonicAnalysis.FlathNumberField.eA]
    · simp [diagonal, h]
  rw [ht, finprod_congr fin, finprod_one, mul_one]
  have : ∀ i j, ‖((a.1.val i j).1 : ArchimedeanCompletionProduct E)‖ = if i = j then Real.exp (t i) else 0 := fun i j => by
    rw [ha]
    by_cases h : i = j
    · subst h
      have := LocalHarmonicAnalysis.FlathNumberField.e_norm (R := ArchimedeanCompletionProduct E) (B := AutomorphicRepresentationsGL.FiniteAdeles₄ E) (t i) 1
      simpa [diagonal] using this
    · simp [diagonal, h]
  simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hs : ∑ i : EvenUnitaryIndex n, Real.exp (t i) ≤ ∑ _i : EvenUnitaryIndex n, Real.exp ‖t‖ :=
    Finset.sum_le_sum fun i _ => Real.exp_le_exp.2 ((le_abs_self _).trans (norm_le_pi_norm t i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  linarith
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem sum_ge (hn : 1 ≤ n) {Ω : Set (AdelicUnitaryNN E n)} {c : ℝ} {y : AdelicUnitaryNN E n} {t : EvenUnitaryIndex n → ℝ} (h : (unitaryDatumH E n).Sieg Ω c y t) :
    -(n : ℝ) * (n * |c|) ≤ ∑ i : Fin n, t (.inl i) := by
  have := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ =>
    (show -(n : ℝ) * |c| ≤ t (.inl i) by rw [← tx_eq_apply_inl t i]; exact x_ge (abs_nonneg c) (sieg_A h) (sieg_B hn h) i.2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith
theorem sum_ge' (hn : 1 ≤ n) {Ω : Set (AdelicUnitaryNN E n)} {c : ℝ} {y : AdelicUnitaryNN E n} {t : EvenUnitaryIndex n → ℝ} (h : (unitaryDatumH E n).Sieg Ω c y t) :
    n * (tx t (n - 1) - n * |c|) ≤ ∑ i : Fin n, t (.inl i) := by
  have := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ =>
    (show tx t (n - 1) - n * |c| ≤ t (.inl i) by
      rw [← tx_eq_apply_inl t i]
      have a := diff_ge (sieg_A h) (C := |c|) (i := i) (i' := n - 1) (by omega) (by omega)
      have b : ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - 1 - i ≤ n)
      have := abs_nonneg c
      nlinarith)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith
theorem siegel (hB : Base) (hU : Unr E) (hn : 1 ≤ n) (hSt : SiegelHeightProperties E n) {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (S : Setup π)
    (f : AdelicUnitaryNN E n → ℂ) : (S.data f).Siegel := by
  have hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) := (hB.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU).1
  have hT : StHt E (EvenUnitaryIndex n) := hB.2.2.1 E (EvenUnitaryIndex n)
  have hΩ := S.hΩ
  have dpos : (0 : ℝ) < AutomorphicRepresentationsGL.dK E := by exact_mod_cast AutomorphicRepresentationsGL.dK_pos
  obtain ⟨M, hM⟩ := hΩ.1.exists_bound_of_continuousOn (f := fun ω => Real.log (hH ω))
    (hSt.1.log fun x => (hSt.2.1 x).ne').continuousOn
  have logy : ∀ {y t}, (unitaryDatumH E n).Sieg S.Ω S.c y t →
      -M + AutomorphicRepresentationsGL.dK E * ∑ i : Fin n, t (.inl i) ≤ Real.log (hH y) := fun {y t} ht => by
    obtain ⟨ω, hω, e⟩ := hH_eq_mul_exp_of_mem_siegelSet hSt hΩ ht
    rw [e, Real.log_mul (hSt.2.1 ω).ne' (Real.exp_ne_zero _), Real.log_exp]
    have := hM ω hω
    rw [Real.norm_eq_abs, abs_le] at this
    linarith
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨γ, hγ, t, ht⟩ := S.cover x
    obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n) (fun j => gap t j)
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩
    have hj := Finset.mem_Icc.1 hj0
    exact ⟨γ * x, ⟨j0, hj⟩, Real.exp (gap t j0), ⟨t, ht, rfl, fun i => hmax i.1 (Finset.mem_Icc.2 i.2)⟩,
      quotientNorm_rational_mul ⟨γ, hγ⟩ x, fun φ hφ => by rw [hφ.2 γ hγ x]⟩
  · refine ⟨Real.exp (-|S.c|), Real.exp_pos _, fun y j a ⟨t, ht, ha, hmax⟩ => ?_⟩
    rw [ha]
    exact Real.exp_le_exp.2 ((neg_le_gp (sieg_A ht) (sieg_B hn ht) hn le_rfl).trans (hmax ⟨n, hn, le_rfl⟩))
  · refine ⟨M + AutomorphicRepresentationsGL.dK E * (n * (n * |S.c|)), fun y j a ⟨t, ht, _, _⟩ => ?_⟩
    have h1 := logy ht
    have h2 := sum_ge hn ht
    show -(M + AutomorphicRepresentationsGL.dK E * (n * (n * |S.c|))) ≤ Real.log (hH y)
    nlinarith
  · obtain ⟨Cω, hCω⟩ := hΩ.1.exists_bound_of_continuousOn (f := fun ω => ht ω.1)
      (hT.2.2.1.comp continuous_subtype_val).continuousOn
    obtain ⟨Ck, hCk⟩ := hK.exists_bound_of_continuousOn (f := fun ω => ht ω.1)
      (hT.2.2.1.comp continuous_subtype_val).continuousOn
    set C := |S.c|
    have hC : 0 ≤ C := abs_nonneg _
    have nn : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨|Cω| * |Ck| * (1 + 2 * n) * Real.exp (2 * n * C), n, by exact_mod_cast hn,
      fun y j a ⟨t, ht, ha, hmax⟩ => ?_⟩
    have htn := t_norm hn ht hmax
    have hG := (neg_le_gp (sieg_A ht) (sieg_B hn ht) hn le_rfl).trans (hmax ⟨n, hn, le_rfl⟩)
    change -C ≤ gap t j.1 at hG
    set G := gap t j.1
    obtain ⟨ω, hω, a', k, hk, rfl, ha', -⟩ := ht
    have h1 := quotientNorm_le_height hT (ω * a' * k)
    have h2 : ht (ω * a' * k).1 ≤ ht ω.1 * ht a'.1 * ht k.1 := by
      show ht (ω.1 * a'.1 * k.1) ≤ _
      exact (hT.2.1 _ _).trans (mul_le_mul_of_nonneg_right (hT.2.1 _ _) (by linarith [hT.1 k.1]))
    have h3 := ht_diag ha'
    have bω : ht ω.1 ≤ |Cω| := ((Real.norm_eq_abs _ ▸ hCω ω hω).trans (le_abs_self _)).trans' (le_abs_self _)
    have bk : ht k.1 ≤ |Ck| := ((Real.norm_eq_abs _ ▸ hCk k hk).trans (le_abs_self _)).trans' (le_abs_self _)
    have eA' : Real.exp G ^ (n : ℝ) = Real.exp (n * G) := by rw [← Real.exp_mul]; ring_nf
    set A := Real.exp G ^ (n : ℝ)
    have hmx : max G 0 ≤ G + C := max_le (by linarith) (by linarith)
    have e1 : Real.exp ‖t‖ ≤ Real.exp (2 * n * C) * A := by
      rw [eA', ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have e2 : 1 ≤ Real.exp (2 * n * C) * A := by
      rw [eA', ← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hω1 : 1 ≤ ht ω.1 := hT.1 _
    have hk1 : 1 ≤ ht k.1 := hT.1 _
    have hA1 : 0 ≤ 1 + 2 * n * Real.exp ‖t‖ := by positivity
    have e3 : 1 + 2 * n * Real.exp ‖t‖ ≤ (1 + 2 * n) * (Real.exp (2 * n * C) * A) := by nlinarith
    calc (S.data f).nrm (ω * a' * k) = unitaryQuotientHeight (ω * a' * k) := rfl
      _ ≤ ht ω.1 * ht a'.1 * ht k.1 := h1.trans h2
      _ ≤ |Cω| * ((1 + 2 * n) * (Real.exp (2 * n * C) * A)) * |Ck| := by
          refine mul_le_mul (mul_le_mul bω (h3.trans e3) (by linarith [hT.1 a'.1]) (by linarith)) bk (by linarith)
            (by positivity)
      _ = |Cω| * |Ck| * (1 + 2 * n) * Real.exp (2 * n * C) * a ^ (n : ℝ) := by rw [ha]; ring
  · intro T
    set C := |S.c|
    have hC : 0 ≤ C := abs_nonneg _
    have nn : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set Q := (|T| + |M| + AutomorphicRepresentationsGL.dK E * (n * (n * C))) / (AutomorphicRepresentationsGL.dK E * n)
    refine ⟨Real.exp (2 * Q), fun y a ⟨t, ht, ha, _⟩ hlt => ?_⟩
    have hX : gap t n = 2 * tx t (n - 1) := by simp [gap]
    change a = Real.exp (gap t n) at ha
    rw [ha, hX, Real.exp_lt_exp] at hlt
    have hQ : Q < tx t (n - 1) := by linarith
    have dn : 0 < AutomorphicRepresentationsGL.dK E * (n : ℝ) := by positivity
    have h4 : AutomorphicRepresentationsGL.dK E * n * Q = |T| + |M| + AutomorphicRepresentationsGL.dK E * (n * (n * C)) := by
      simp only [Q]; field_simp
    have h5 : AutomorphicRepresentationsGL.dK E * n * Q < AutomorphicRepresentationsGL.dK E * n * tx t (n - 1) := mul_lt_mul_of_pos_left hQ dn
    have h1 := logy ht
    have h2 := sum_ge' hn ht
    have h6 : AutomorphicRepresentationsGL.dK E * (n * (tx t (n - 1) - n * C)) ≤ AutomorphicRepresentationsGL.dK E * ∑ i : Fin n, t (.inl i) :=
      mul_le_mul_of_nonneg_left h2 dpos.le
    show T < Real.log (hH y)
    nlinarith [le_abs_self T, le_abs_self M, neg_abs_le M]
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem continuous_quotientNorm (hT : StHt E (EvenUnitaryIndex n)) (hinv : ∀ g : AdelicUnitaryNN E n, ht g.1⁻¹ = ht g.1) :
    Continuous (unitaryQuotientHeight (E := E) (n := n)) := by
  classical
  refine continuous_iff_continuousAt.2 fun g0 => ?_
  obtain ⟨L, hL, hg0⟩ := exists_compact_mem_nhds g0
  obtain ⟨R0, hR0⟩ := hL.exists_bound_of_continuousOn (f := fun g : AdelicUnitaryNN E n => ht g.1)
    (hT.2.2.1.comp continuous_subtype_val).continuousOn
  set R := max R0 1
  have hR : ∀ g ∈ L, ht g.1 ≤ R := fun g hg =>
    ((Real.norm_eq_abs _ ▸ hR0 g hg).trans' (le_abs_self _)).trans (le_max_left _ _)
  have R1 : 1 ≤ R := le_max_right _ _
  have low : ∀ g ∈ L, ∀ γ : ΓH E n, ht γ.1.1 ≤ ht (γ.1 * g).1 * R := fun g hg γ => by
    have e : γ.1.1 = (γ.1 * g).1 * g⁻¹.1 := by simp
    rw [e]
    refine (hT.2.1 _ _).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [hT.1 (γ.1 * g).1]))
    rw [Subgroup.coe_inv, hinv]; exact hR g hg
  have hfin : {γ : ΓH E n | ht γ.1.1 ≤ R * R}.Finite := by
    choose f hf using fun γ : ΓH E n => mem_ΓU.1 γ.2
    have finj : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext (by rw [← hf a, ← hf b, h]))
    obtain ⟨-, -, -, -, C, r, hc⟩ := hT
    refine ((hc (R * R) (by nlinarith)).1.preimage finj.injOn).subset fun γ hγ => ?_
    show ht (GeneralLinearGroup.map (φK E) (f γ)) ≤ R * R
    rw [hf γ]; exact hγ
  set s := hfin.toFinset
  have h1s : (1 : ΓH E n) ∈ s := by
    rw [Set.Finite.mem_toFinset]
    show ht (1 : GL (EvenUnitaryIndex n) (AdeleRingProduct E)) ≤ R * R
    have := low g0 (mem_of_mem_nhds hg0) 1
    simp only [OneMemClass.coe_one, one_mul] at this
    nlinarith [hR g0 (mem_of_mem_nhds hg0), hT.1 g0.1]
  have bdd : ∀ g : AdelicUnitaryNN E n, BddBelow (Set.range fun γ : ΓH E n => ht (γ.1 * g).1) :=
    fun g => ⟨1, by rintro _ ⟨γ, rfl⟩; exact hT.1 _⟩
  have eq : ∀ g ∈ L, s.inf' ⟨1, h1s⟩ (fun γ => ht (γ.1 * g).1) = unitaryQuotientHeight g := fun g hg => by
    refine le_antisymm (le_ciInf fun γ => ?_) (Finset.le_inf' _ _ fun γ _ => ciInf_le (bdd g) γ)
    by_cases hγ : γ ∈ s
    · exact Finset.inf'_le _ hγ
    · have a := Finset.inf'_le (fun γ : ΓH E n => ht (γ.1 * g).1) h1s
      simp only [OneMemClass.coe_one, one_mul] at a
      rw [Set.Finite.mem_toFinset] at hγ
      have b := low g hg γ
      have c := hR g hg
      simp only [Set.mem_setOf_eq, not_le] at hγ
      have : R < ht (γ.1 * g).1 := by nlinarith
      linarith
  have c : Continuous fun g : AdelicUnitaryNN E n => s.inf' ⟨1, h1s⟩ fun γ => ht (γ.1 * g).1 :=
    Continuous.finset_inf'_apply _ fun γ _ => hT.2.2.1.comp (continuous_subtype_val.comp
      (continuous_const.mul continuous_id))
  exact c.continuousAt.congr (eventually_of_mem hg0 fun g hg => eq g hg)
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem locallyBounded_of_weighted (hT : StHt E (EvenUnitaryIndex n)) {μ : Measure (AdelicUnitaryNN E n)} {K2 : Set (AdelicUnitaryNN E n)} (hK2 : IsCompact K2) (r : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ (φ : AdelicUnitaryNN E n → ℂ) (B rd : ℝ), 0 ≤ B →
      LocBd μ K2 B rd (fun y => φ y * ((unitaryQuotientHeight y ^ (-r) : ℝ) : ℂ)) → LocBd μ K2 (W * B) (rd + |r|) φ := by
  obtain ⟨Cx, hCx⟩ := hK2.exists_bound_of_continuousOn (f := fun g : AdelicUnitaryNN E n => ht g.1)
    (hT.2.2.1.comp continuous_subtype_val).continuousOn
  set X := max Cx 1
  have hX : ∀ x ∈ K2, ht x.1 ≤ X := fun x hx =>
    ((Real.norm_eq_abs _ ▸ hCx x hx).trans' (le_abs_self _)).trans (le_max_left _ _)
  have X1 : 1 ≤ X := le_max_right _ _
  refine ⟨X ^ |r|, by positivity, fun φ B rd hB0 h g => ?_⟩
  have hg1 : 1 ≤ ht g.1 := hT.1 _
  have pw : ∀ x ∈ K2, ‖φ (g * x)‖ₑ ≤ ENNReal.ofReal (X ^ |r| * ht g.1 ^ |r|) *
      ‖φ (g * x) * ((unitaryQuotientHeight (g * x) ^ (-r) : ℝ) : ℂ)‖ₑ := fun x hx => by
    have p := lt_of_lt_of_le one_pos (one_le_quotientNorm hT (g * x))
    have e : ‖φ (g * x)‖ = ‖φ (g * x) * ((unitaryQuotientHeight (g * x) ^ (-r) : ℝ) : ℂ)‖ * unitaryQuotientHeight (g * x) ^ r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg p.le _), mul_assoc,
        ← Real.rpow_add p, neg_add_cancel, Real.rpow_zero, mul_one]
    have b : unitaryQuotientHeight (g * x) ^ r ≤ X ^ |r| * ht g.1 ^ |r| := by
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr]
        calc unitaryQuotientHeight (g * x) ^ r ≤ ht (g * x).1 ^ r := Real.rpow_le_rpow p.le (quotientNorm_le_height hT _) hr
          _ ≤ (ht g.1 * ht x.1) ^ r := Real.rpow_le_rpow (by linarith [hT.1 (g * x).1]) (hT.2.1 _ _) hr
          _ = ht g.1 ^ r * ht x.1 ^ r := Real.mul_rpow (by linarith) (by linarith [hT.1 x.1])
          _ ≤ X ^ r * ht g.1 ^ r := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by linarith [hT.1 x.1]) (hX x hx) hr) (by positivity)
      · have : unitaryQuotientHeight (g * x) ^ r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_quotientNorm hT _) hr
        have : 1 ≤ X ^ |r| * ht g.1 ^ |r| :=
          one_le_mul_of_one_le_of_one_le (Real.one_le_rpow X1 (abs_nonneg _)) (Real.one_le_rpow hg1 (abs_nonneg _))
        linarith
    rw [← ofReal_norm (φ (g * x)), ← ofReal_norm (φ (g * x) * ((unitaryQuotientHeight (g * x) ^ (-r) : ℝ) : ℂ)),
      ← ENNReal.ofReal_mul (by positivity), e]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right b (norm_nonneg (φ (g * x) * ((unitaryQuotientHeight (g * x) ^ (-r) : ℝ) : ℂ)))
  calc ∫⁻ x in K2, ‖φ (g * x)‖ₑ ∂μ
      ≤ ∫⁻ x in K2, ENNReal.ofReal (X ^ |r| * ht g.1 ^ |r|) *
          ‖φ (g * x) * ((unitaryQuotientHeight (g * x) ^ (-r) : ℝ) : ℂ)‖ₑ ∂μ :=
        lintegral_mono_ae ((ae_restrict_iff' hK2.isClosed.measurableSet).2 (.of_forall pw))
    _ = ENNReal.ofReal (X ^ |r| * ht g.1 ^ |r|) * ∫⁻ x in K2, ‖φ (g * x) * ((unitaryQuotientHeight (g * x) ^ (-r) : ℝ) : ℂ)‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (X ^ |r| * ht g.1 ^ |r|) * ENNReal.ofReal (B * ht g.1 ^ rd) := by gcongr; exact h g
    _ = ENNReal.ofReal (X ^ |r| * B * ht g.1 ^ (rd + |r|)) := by
        rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add (by linarith)]; ring_nf
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem decay (hB : Base) (hU : Unr E) (hn : 1 ≤ n) {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (S : Setup π)
    (f : AdelicUnitaryNN E n → ℂ) : (S.data f).Decay := by
  intro h r M
  have hD4 := hB.2.2.2.2.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  have hDec := hB.2.2.2.2.2 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  have hMe := hB.2.2.2.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  have hT := hB.2.2.1 E (EvenUnitaryIndex n)
  have := S.haar
  obtain ⟨K2, hK2, hd4⟩ := hD4 S.μ S.haar h.1 h.2.1
  obtain ⟨Cd, rd, Cd0, hloc⟩ := (hDec S.μ S.haar).2.1 S.D S.fd K2 hK2
  obtain ⟨W, W0, hW⟩ := locallyBounded_of_weighted hT (μ := S.μ) hK2 r
  obtain ⟨r', hr'⟩ := hd4 S.Ω S.c (rd + |r|) S.hΩ
  set c0 := |S.c|
  have hc0 : 0 ≤ c0 := abs_nonneg _
  set M' := |M| + |r'| * n
  obtain ⟨C, hC⟩ := hr' M' (by positivity)
  refine ⟨|C| * W * Cd * Real.exp (|r'| * n * (2 * c0) + M' * ((4 * n + 1) * c0) + 2 * |M| * c0),
    fun φ hφ y j a ⟨t, ht, ha, hmax⟩ => ?_⟩
  set nE := (S.data f).weightedL2Norm r φ
  have nE0 : 0 ≤ nE := ENNReal.toReal_nonneg
  have cN := continuous_quotientNorm hT hMe.1
  have cψ : Aut (fun y => φ y * ((unitaryQuotientHeight y ^ (-r) : ℝ) : ℂ)) := ⟨hφ.1.1.1.mul (Complex.continuous_ofReal.comp
    (cN.rpow_const fun x => Or.inl (lt_of_lt_of_le one_pos (one_le_quotientNorm hT x)).ne')), fun γ hγ g => by
      simp only [hφ.1.2 γ hγ g, quotientNorm_rational_mul ⟨γ, hγ⟩ g]⟩
  have hl := hloc _ cψ hφ.2
  have hl2 := hW φ _ rd (by positivity) hl
  have hAut : Aut φ := ⟨hφ.1.1.1, fun γ hγ g => hφ.1.2 γ hγ g⟩
  have hC' := hC φ _ (by positivity) hAut hl2 j.1
  rw [unitaryDatumH_wQ n j.1 j.2.2] at hC'
  have key := hC' (S.ν j) (S.F j) j.2.1 j.2.2 (S.q j) y t (gap t j.1 - (4 * n + 1) * c0) ht
    (root_ge hn ht j.2.1 j.2.2)
  have hG : -c0 ≤ gap t j.1 := (neg_le_gp (sieg_A ht) (sieg_B hn ht) hn le_rfl).trans (hmax ⟨n, hn, le_rfl⟩)
  have htn := t_norm hn ht hmax
  show ‖LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 φ y - ∫ u, 1 * LocalHarmonicAnalysis.CuspFormDecay.cv S.μ h.1 φ (u.1 * y) ∂((S.ν j).restrict (S.F j))‖ ≤ _
  simp only [one_mul]
  refine key.trans ?_
  set G := gap t j.1
  have nn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmx : max G 0 ≤ G + c0 := max_le (by linarith) (by linarith)
  have e1 : r' * ‖t‖ ≤ |r'| * n * (G + 2 * c0) := by
    calc r' * ‖t‖ ≤ |r'| * ‖t‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |r'| * (n * (max G 0 + c0)) := mul_le_mul_of_nonneg_left htn (abs_nonneg _)
      _ ≤ |r'| * n * (G + 2 * c0) := by
          have : n * (max G 0 + c0) ≤ n * (G + 2 * c0) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          nlinarith [abs_nonneg r']
  have e2 : -|M| * G ≤ -M * G + 2 * |M| * c0 := by
    rcases le_total 0 G with g0 | g0
    · nlinarith [le_abs_self M, abs_nonneg M]
    · nlinarith [neg_abs_le M, abs_nonneg M]
  have e3 : r' * ‖t‖ - M' * (G - (4 * n + 1) * c0) ≤
      (|r'| * n * (2 * c0) + M' * ((4 * n + 1) * c0) + 2 * |M| * c0) + -M * G := by
    simp only [M'] at *
    nlinarith
  have e4 : Real.exp (r' * ‖t‖ - M' * (G - (4 * n + 1) * c0)) ≤
      Real.exp (|r'| * n * (2 * c0) + M' * ((4 * n + 1) * c0) + 2 * |M| * c0) * a ^ (-M) := by
    rw [ha, ← Real.exp_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  calc C * (W * (Cd * nE)) * Real.exp (r' * ‖t‖ - M' * (G - (4 * n + 1) * c0))
      ≤ |C| * (W * (Cd * nE)) * Real.exp (r' * ‖t‖ - M' * (G - (4 * n + 1) * c0)) := by
        gcongr; exact le_abs_self _
    _ ≤ |C| * (W * (Cd * nE)) * (Real.exp (|r'| * n * (2 * c0) + M' * ((4 * n + 1) * c0) + 2 * |M| * c0) *
          a ^ (-M)) := by gcongr
    _ = _ := by ring
end UnitaryWhittaker.CuspidalAdmissibility
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.CuspidalAdmissibility
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG AdelicMaximalCompact₂ eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem basic (hB : Base) (hU : Unr E) (hn : 1 ≤ n) (hSt : SiegelHeightProperties E n) {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (S : Setup π)
    {du : Bool} {f : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f) : (S.data f).Basic := by
  have hT : StHt E (EvenUnitaryIndex n) := hB.2.2.1 E (EvenUnitaryIndex n)
  have hMe := hB.2.2.2.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU
  have hTf : FiniteDimensional ℂ (𝒯 f) := T_fd hf.2.1
  have := S.haar
  refine ⟨fun x => one_le_quotientNorm hT x, by show (0 : ℝ) ≤ (n : ℝ) / 2; positivity,
    isFiniteMeasure_restrict.2 ((hMe.2.2.2.1 S.μ S.haar).2.2 S.D S.fd).ne,
    fun φ hφ => hφ.1.1.aestronglyMeasurable, (measurable_quotientNorm hT).aemeasurable,
    fun φ hφ h => C_inj S.μ S.fd hφ h, fun _ h => h.1,
    sup_le (Submodule.span_le.2 fun w hw => ⟨hw.1.1, hw.2⟩) (Submodule.span_le.2 fun w hw => ⟨hw.1.1, hw.2⟩),
    fun φ r h => C_closed hT hTf φ r h, fun b hb φ h => comp_log_siegelHeight_mul_mem hSt hb h,
    fun j => ⟨by show ((S.ν j).restrict (S.F j)) Set.univ = 1; rw [Measure.restrict_apply_univ]; exact (S.q j).2.2.1⟩, fun _ _ => by simp [Setup.data],
    fun j φ hφ x => integrable_constantTerm_integrand (S.q j) hφ.1.1 x, fun j x => ?_, fun j φ hφ => constantTerm_mem_of_finiteDimensional (S.q j) hφ.1 hTf,
    fun _ => by simp [Setup.data], fun t x => H_z hSt hn t x, fun a x => H_m hSt a x⟩
  have := (S.q j).1
  obtain ⟨K, hK, hFK⟩ := (S.q j).2.2.2
  obtain ⟨Cu, hCu⟩ := hK.exists_bound_of_continuousOn (f := fun u : unitaryUnipotentRadical (EvenFormMatrix n (AdeleRingProduct E)) (maximalParabolicWeight n j.1) => ht u.1.1)
    (hT.2.2.1.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousOn
  refine ⟨|Cu| * ht x.1, ?_⟩
  filter_upwards [ae_restrict_mem₀ (S.q j).2.1.nullMeasurableSet] with u hu
  show unitaryQuotientHeight (u.1 * x) ≤ _
  refine (quotientNorm_le_height hT _).trans ((hT.2.1 u.1.1 x.1).trans (mul_le_mul_of_nonneg_right ?_ (by linarith [hT.1 x.1])))
  exact ((Real.norm_eq_abs _ ▸ hCu u (hFK hu)).trans (le_abs_self _)).trans' (le_abs_self _)
theorem sections (hB : Base) (hU : Unr E) (hn : 1 ≤ n) (hSt : SiegelHeightProperties E n) {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (S : Setup π)
    {du : Bool} {f : AdelicUnitaryNN E n → ℂ} (hf : Sec π du f) (hfd : FiniteDimensional ℂ (S.data f).𝒲) :
    (S.data f).Sections := by
  have hK : IsCompact (AdelicMaximalCompactH E n : Set (AdelicUnitaryNN E n)) := (hB.1 E (EvenUnitaryIndex n) (EvenFormMatrix n (AdeleRingProduct E)) (unitaryDatumH E n) hU).1
  have hTf : FiniteDimensional ℂ (𝒯 f) := T_fd hf.2.1
  refine ⟨hfd, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨B, hB'⟩ := W_ind (π := π) (f := f) (P := fun w => ∃ B, ∀ x, ‖w x‖ ≤ B * hH x ^ ((n : ℝ) / 2))
      ⟨0, fun x => by simp⟩
      (fun a b ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨B + B', fun x => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hB x) (hB' x))⟩)
      (fun c a ⟨B, hB⟩ => ⟨‖c‖ * B, fun x => by
        rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)⟩)
      (fun du w hw he => sec_bd hSt hK S.cen hf.1 hTf hw he) w hw
    refine ⟨B, fun x => (hB' x).trans_eq ?_⟩
    show B * hH x ^ ((n : ℝ) / 2) = B * Real.exp ((n : ℝ) / 2 * Real.log (hH x))
    rw [Real.rpow_def_of_pos (hSt.2.1 x), mul_comm (Real.log _)]
  · exact W_ind (π := π) (f := f) (P := fun w => ∀ t x, w (siegelSplitCentreElement t * x) = (Real.exp ((n : ℝ) / 2 * t) : ℝ) * w x)
      (fun t x => by simp) (fun a b ha hb t x => by simp only [Pi.add_apply, ha t x, hb t x]; ring)
      (fun c a ha t x => by simp only [Pi.smul_apply, smul_eq_mul, ha t x]; ring)
      (fun du w hw he => sec_z hn S.cen hw) w hw
theorem godement_bound_data (hB : Base) (hSt : SiegelHeightProperties E n) {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} (S : Setup π) (f : AdelicUnitaryNN E n → ℂ) :
    (S.data f).GodementBound₂ := by
  have hT : StHt E (EvenUnitaryIndex n) := hB.2.2.1 E (EvenUnitaryIndex n)
  intro x hx
  change (n : ℝ) / 2 < x at hx
  obtain ⟨B, r, h⟩ := godement_sum_siegelHeight_rpow_le hSt hT (x := x + (n : ℝ) / 2) (by linarith)
  refine ⟨B, r, fun g s => (le_of_eq ?_).trans (h g s)⟩
  refine Finset.sum_congr rfl fun q _ => ?_
  show Real.exp ((x + (n : ℝ) / 2) * Real.log (hH (q.out.1 * g))) = _
  rw [Real.rpow_def_of_pos (hSt.2.1 _), mul_comm]
end UnitaryWhittaker.CuspidalAdmissibility
namespace UnitaryWhittaker
theorem tBasic : TBasic := by
  intro hB E _ _ _ n hU hn hSt π S du f hf hfd
  exact ⟨CuspidalAdmissibility.basic hB hU hn hSt S hf, CuspidalAdmissibility.sections hB hU hn hSt S hf hfd, CuspidalAdmissibility.godement_bound_data hB hSt S f,
    fun u x => CuspidalAdmissibility.ineq hSt u x, CuspidalAdmissibility.siegel hB hU hn hSt S f, CuspidalAdmissibility.decay hB hU hn S f⟩
end UnitaryWhittaker
end
end
section
namespace UnitaryWhittaker
example : SiegelSectionAdmissibility := tAdmL
example : TBasic := tBasic
end UnitaryWhittaker
end
