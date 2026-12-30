import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.Statements.CMFields.AbelianSurfaceModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.CompatibleSystemsCM.Defs
import Gln.Functoriality.SmallRank.Statements.CMFields.AbelianSurfaceLFunction
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.BigImage
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicHeckeCharacters.FromIdeleCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full md)
open AbelianSurfaceModularity
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.S
def IsBorelResiduallyReducible {l : ℕ} [Fact l.Prime] (k : Fld) (ρ : Rep 2 ℤ_[l]) : Prop :=
  ∃ X : GL (Fin 2) (kl l), ∀ g ∈ Gal k, (X * red (EllipticTateModule.du ρ) g * X⁻¹).val 1 0 = 0
def OrdinaryFullOrReducible : Prop := ∀ (k M : Fld) (a : Ideal Zb → M) (B : Finset ℕ), ModularityOverCMFields.IsCMNumberField₃ k → IsIntegralPureCoefficients k M a (fun P => normOfPlaceUnder k P) B →
  (¬ ∃ K, IsQuadraticExtensionFld k K ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → a P = 0) →
  ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) ρ, b < l → SplC l k → TotallyRealModularity.LatticeSystemMember k M a B lam ρ → Full k ρ ∨ IsBorelResiduallyReducible k ρ
def MuO : Prop := ∀ (k M : Fld) [NumberField k] (a : Ideal Zb → M) (B : Finset ℕ) (c : ℕ), ModularityOverCMFields.IsCMNumberField₃ k →
  IsIntegralPureCoefficients k M a (fun P => normOfPlaceUnder k P) B → (∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]) (ρ : Rep 2 ℤ_[l]), b < l ∧
    SplC l k ∧ Bdd B c l ∧ TotallyRealModularity.LatticeSystemMember k M a B lam ρ ∧ IsBorelResiduallyReducible k ρ) → ∃ B' Φ μ, DerivedPatching.K.IsAlgebraicFrobeniusRootCharacter k M a B' Φ μ
def MembersPotentiallyAbelian : Prop := ∀ (k M : Fld) [NumberField k] (a : Ideal Zb → M) (B B' : Finset ℕ) Φ μ (l : ℕ) [Fact l.Prime]
  (lam : M →+* ℚ_[l]) (ρ : Rep 2 ℤ_[l]), ModularityOverCMFields.IsCMNumberField₃ k → IsIntegralPureCoefficients k M a (fun P => normOfPlaceUnder k P) B → DerivedPatching.K.IsAlgebraicFrobeniusRootCharacter k M a B' Φ μ →
  TotallyRealModularity.LatticeSystemMember k M a B lam ρ → PAb k (up ρ)
def FullOrdinaryMemberModular : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (s : Rep 2 ℤ_[l]), C < l → SplC l k → IsContinuousFinitelyRamified k (up s) → IsPureOfWeight₅ 1 k (up s) → (∀ g ∈ Gal k, (s g).val.det = ez l g) → IsOrdinaryDistinguished₂ k s →
  Full k s → Mod 1 ι k (up s)
def OrdinaryFontaineMazurReduction : Prop := U.FontaineMazurCrystalline₂ False → U.GenAuto → TotallyRealModularity.OrdBox → FullOrdinaryMemberModular
def OrdinaryMemberAbelianOrModular : Prop := ∀ (k M : Fld) [NumberField k] [IsCMField k] (a : Ideal Zb → M) (B : Finset ℕ) (c : ℕ)
  (fam : ∀ (l : ℕ) [Fact l.Prime], Rep 2 ℤ_[l] → Prop), IsIntegralPureCoefficients k M a (fun P => normOfPlaceUnder k P) B →
  (∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]) (s : Rep 2 ℤ_[l]), b < l ∧ SplC l k ∧ Bdd B c l ∧
    TotallyRealModularity.LatticeSystemMember k M a B lam s ∧ IsOrdinaryDistinguished₂ k s ∧ fam l s) →
  ∃ (l : ℕ) (_ : Fact l.Prime) (s : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ), fam l s ∧ (PAb k (up s) ∨ Mod 1 ι k (up s))
def GL2KOf : Prop := OrdinaryFullOrReducible → MuO → MembersPotentiallyAbelian → FullOrdinaryMemberModular → T.PotentiallyAbelianCriterion → OrdinaryMemberAbelianOrModular
def Delta (S : Sys) : Prop := ∃ t b c, S.IsTraceZeroSquareRoot t b ∧ 0 < b ∧ IsComplexConjugation₄ c ∧ S.a c t = -t ∧ ∀ g, S.a g t = t ∨ S.a g t = -t
def DeltaSystemModularity : Prop := ∀ S : Sys, S.SystemConsequences → Delta S → S.IsModularSystem
def DeltaSystemModularityReduction : Prop := OrdinaryMemberAbelianOrModular → T.EndomorphismActionPieces → T.OrdinaryDistinguishedPrimes → T.ORD → T.PotentiallyAbelianCase → T.PiecesOrdinary → T.PotentiallyAbelianCriterion → T.ModularSumInduction → DeltaSystemModularity
def SurfOf : Prop := DeltaSystemModularity → T.I4 → T.SystemConsequencesHold → T.EndomorphismActionPieces → T.SystemFromGeometry → T.NilpotentGivesRealProjector → PotentialRMSurfaceModularity
end ModularityOverCMFields.S
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (IsComplexConjugation₄)
open AbelianSurfaceModularity
noncomputable section
namespace ModularityOverCMFields.RealMultiplicationSurface
section abstract
variable {E : Type} [Ring E] (f : E ≃+* E)

theorem anti (hinv : ∀ y, f (f y) = y) (hfix : ∀ y, f y = y → ∃ m : ℤ, y = m)
    (htf : ∀ (n : ℤ) (y : E), (n : E) * y = 0 → n = 0 ∨ y = 0) {w : E} {b : ℤ} (hw : w * w = b)
    (hne : ∀ m : ℤ, w ≠ m) : f w = -w := by
  obtain ⟨n, hn⟩ := hfix (w + f w) (by rw [map_add, hinv, add_comm])
  have h1 : f w = n - w := by rw [← hn]; abel
  have h2 : f w * f w = b := by rw [← map_mul, hw, map_intCast]
  have hc : (n : E) * w = w * n := (Int.cast_commute n w).eq
  have h3 : (n : E) * ((n : E) - 2 * w) = 0 := by
    have e : ((n : E) - w) * (n - w) = n * (n - 2 * w) + w * w := by
      simp only [mul_sub, sub_mul, two_mul, mul_add, hc]
      abel
    rw [h1, e, hw] at h2
    simpa using h2
  rcases htf n _ h3 with h | h
  · rw [h1, h]; simp
  · exfalso
    have h4 : (n : E) = 2 * w := sub_eq_zero.1 h
    obtain ⟨m, hm⟩ := hfix w (by rw [h1, h4, two_mul]; abel)
    exact hne m hm

theorem pm (hfix : ∀ y, f y = y → ∃ m : ℤ, y = m)
    (htf : ∀ (n : ℤ) (y : E), (n : E) * y = 0 → n = 0 ∨ y = 0) {x w : E} {b : ℤ} (hx : x * x = b) (hw : w * w = b)
    (hb : b ≠ 0) (hx0 : x ≠ 0) (fx : f x = -x) (fw : f w = -w) : w = x ∨ w = -x := by
  obtain ⟨k, hk⟩ := hfix (x * w) (by rw [map_mul, fx, fw, neg_mul_neg])
  have e1 : (k : E) * x = b * w := by
    rw [(Int.cast_commute k x).eq, ← hk, ← mul_assoc, hx]
  have e2 : (k : E) * w = b * x := by
    rw [← hk, mul_assoc, hw]
    exact (Int.cast_commute b x).eq.symm
  have e3 : (b : E) * (b * x) = k * (k * x) := by
    rw [← e2, e1, ← mul_assoc, ← mul_assoc, (Int.cast_commute b (k : E)).eq]
  have e4 : (((b * b - k * k : ℤ)) : E) * x = 0 := by
    push_cast
    rw [sub_mul, mul_assoc, mul_assoc, e3, sub_self]
  rcases htf _ _ e4 with h | h
  · rcases mul_self_eq_mul_self_iff.1 (sub_eq_zero.1 h) with h | h
    · left
      subst h
      have : (b : E) * (w - x) = 0 := by rw [mul_sub, e1, sub_self]
      exact sub_eq_zero.1 ((htf _ _ this).resolve_left hb)
    · right
      have hk' : k = -b := by omega
      subst hk'
      have : (b : E) * (w + x) = 0 := by
        rw [mul_add, ← e1]; push_cast; rw [neg_mul]; abel
      exact eq_neg_of_add_eq_zero_left ((htf _ _ this).resolve_left hb)
  · exact absurd h hx0
end abstract

theorem tf (S : Sys) (hok : S.Ok) (n : ℤ) (y : S.E) (h : (n : S.E) * y = 0) : n = 0 ∨ y = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := congrArg (S.τ 2) h
  rw [map_mul, map_intCast, map_zero, ← zsmul_eq_mul] at h1
  by_cases hn : n = 0
  · exact .inl hn
  · refine .inr (hok.inj 2 ?_)
    rw [map_zero]
    ext i j
    have h2 := congrFun (congrFun h1 i) j
    simp only [Matrix.smul_apply, Matrix.zero_apply, zsmul_eq_mul] at h2 ⊢
    exact (mul_eq_zero.1 h2).resolve_left (by exact_mod_cast hn)

theorem complex_conj_mul_self {c : G} (hc : IsComplexConjugation₄ c) : c * c = 1 := by
  obtain ⟨φ, h⟩ := hc
  refine AlgEquiv.ext fun z => φ.injective ?_
  show φ (c (c z)) = φ z
  rw [h, h, star_star]

theorem trace_eq_zero_of_act_eq_neg (S : Sys) (hok : S.Ok) (l : ℕ) [Fact l.Prime] {c : G} {x : S.E} (h : S.a c x = -x) :
    (S.τ l x).trace = 0 := by
  have e := hok.eqv l c x
  rw [h, map_neg] at e
  have e2 : -(S.τ l x) = (S.ρ l c).val * S.τ l x * (S.ρ l c)⁻¹.val := by
    rw [← e, Units.mul_inv_cancel_right]
  have e3 := congrArg Matrix.trace e2
  rw [Matrix.trace_neg, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul] at e3
  have e4 : (2 : ℤ_[l]) * (S.τ l x).trace = 0 := by rw [two_mul]; nth_rw 1 [← e3]; simp
  exact (mul_eq_zero.1 e4).resolve_left two_ne_zero

theorem delta (S : Sys) (hok : S.Ok) (hf : ∀ g, ∃ f : S.E ≃+* S.E, ∀ x, S.a g x = f x) (h1 : ∀ x, S.a 1 x = x)
    (hm : ∀ g h x, S.a (g * h) x = S.a g (S.a h x)) {c : G} (hc : IsComplexConjugation₄ c) {x : S.E} {b : ℤ} (hb : 0 < b)
    (hx : x * x = b) (hne : ∀ m : ℤ, x ≠ m) (hfix : ∀ y, S.a c y = y → ∃ m : ℤ, y = m) : ModularityOverCMFields.S.Delta S := by
  obtain ⟨f, hf'⟩ := hf c
  have hinv : ∀ y, f (f y) = y := fun y => by rw [← hf', ← hf', ← hm, complex_conj_mul_self hc, h1]
  have hfx : ∀ y, f y = y → ∃ m : ℤ, y = m := fun y h => hfix y (by rw [hf', h])
  have htf := tf S hok
  have fx : f x = -x := anti f hinv hfx htf hx hne
  have hx0 : x ≠ 0 := by simpa using hne 0
  have acx : S.a c x = -x := by rw [hf', fx]
  refine ⟨x, b, c, ⟨hb.ne', hx, fun l _ => trace_eq_zero_of_act_eq_neg S hok l acx⟩, hb, hc, acx, fun g => ?_⟩
  obtain ⟨fg, hfg⟩ := hf g
  have hw : S.a g x * S.a g x = b := by rw [hfg, ← map_mul, hx, map_intCast]
  have wne : ∀ m : ℤ, S.a g x ≠ m := fun m e => by
    obtain ⟨fi, hfi⟩ := hf g⁻¹
    have h2 := hm g⁻¹ g x
    rw [inv_mul_cancel, h1, e, hfi, map_intCast] at h2
    exact hne m h2
  have fw := anti f hinv hfx htf hw wne
  exact pm f hfx htf hx hw hb.ne' hx0 fx fw
end ModularityOverCMFields.RealMultiplicationSurface
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (ez SplC normOfPlaceUnder Full)
open AbelianSurfaceModularity
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.S
def FullOrdinaryMemberModularVariant : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (s : Rep 2 ℤ_[l]), C < l → SplC l k → IsContinuousFinitelyRamified k (up s) → IsPureOfWeight₅ 1 k (up s) → (∀ g ∈ Gal k, (s g).val.det = ez l g) → IsOrdinaryDistinguished₂ k s →
  Full k s → IsExactlyModularAt 0 1 ι k (up s)
def OrdFontaineMazurCompatReduction : Prop := U.FontaineMazurCrystalline₂ False → U.GenAuto → TotallyRealModularity.OrdBox → FullOrdinaryMemberModularVariant
def CMRankTwoFamilyModularity : Prop := ∀ (k M : Fld) [NumberField k] [IsCMField k] (a : Ideal Zb → M) (B : Finset ℕ) (c : ℕ)
  (fam : ∀ (l : ℕ) [Fact l.Prime], Rep 2 ℤ_[l] → Prop), IsIntegralPureCoefficients k M a (fun P => normOfPlaceUnder k P) B →
  (∀ b : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]) (s : Rep 2 ℤ_[l]), b < l ∧ SplC l k ∧ Bdd B c l ∧
    TotallyRealModularity.LatticeSystemMember k M a B lam s ∧ IsOrdinaryDistinguished₂ k s ∧ fam l s) →
  ∃ (l : ℕ) (_ : Fact l.Prime) (s : Rep 2 ℤ_[l]) (ι : Ql l ≃+* ℂ), fam l s ∧ (PAb k (up s) ∨ IsExactlyModularAt 0 1 ι k (up s))
def CMRankTwoFamilyReduction : Prop := OrdinaryFullOrReducible → MuO → MembersPotentiallyAbelian → FullOrdinaryMemberModularVariant → T.PotentiallyAbelianCriterion → CMRankTwoFamilyModularity
def DeltaSystemModularityCompat : Prop := ∀ S : Sys, S.SystemConsequences → Delta S → S.MdC 0
def DeltaSystemCompatReduction : Prop := CMRankTwoFamilyModularity → T.EndomorphismActionPieces → T.OrdinaryDistinguishedPrimes → T.ORD → T.PAc → T.PiecesOrdinary → T.PotentiallyAbelianCriterion → T.ModularSumInductionExact → DeltaSystemModularityCompat
def SurfLOf : Prop := DeltaSystemModularityCompat → T.I4c 0 → T.SystemConsequencesHold → T.EndomorphismActionPieces → T.SystemFromGeometry → T.NilpotentGivesRealProjector → T.IsobaricLFunctionEntire → PotentialRMSurfaceLFunction
end ModularityOverCMFields.S
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
open scoped Classical Matrix Pointwise
open EllipticTateModule EllipticTateModule.ResidualFullImage EllipticTateModule.BigImagePersistence
noncomputable section
namespace ModularityOverCMFields.ResidualBorelConjugation
variable {l : ℕ} [Fact l.Prime]

def swapMatrixGL (A : Type) [CommRing A] : GL (Fin 2) A :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

theorem swapMatrixGL_conj_apply {A : Type} [CommRing A] (h : GL (Fin 2) A) : (swapMatrixGL A * h * (swapMatrixGL A)⁻¹).val 1 0 = h.val 0 1 := by
  have : ((swapMatrixGL A)⁻¹).val = !![0, 1; 1, 0] := rfl
  rw [Units.val_mul, Units.val_mul, this]
  simp [swapMatrixGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem psiZero (h : GL (Fin 2) (ZMod l)) (e : h.val 1 0 = 0) : (psi l h).val 0 1 = 0 := by
  show zmodCastToCharField l ((h⁻¹).val 1 0) = 0
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
  simp [e]

theorem residually_reducible_of_upper_triangular {k : Fld} {ρ : Rep 2 ℤ_[l]} (Y : GL (Fin 2) (ZMod l))
    (h : ∀ g ∈ Gal k, (Y * md ρ g * Y⁻¹).val 1 0 = 0) : ModularityOverCMFields.S.IsBorelResiduallyReducible k ρ := by
  refine ⟨swapMatrixGL _ * psi l Y, fun g hg => ?_⟩
  have e : swapMatrixGL (kl l) * psi l Y * AutomorphyLiftingStatement.red (EllipticTateModule.du ρ) g * (swapMatrixGL (kl l) * psi l Y)⁻¹ =
      swapMatrixGL (kl l) * psi l (Y * md ρ g * Y⁻¹) * (swapMatrixGL (kl l))⁻¹ := by
    rw [reduction_dualRep_eq, map_mul, map_mul, map_inv]; group
  rw [e, swapMatrixGL_conj_apply]
  exact psiZero _ (h g hg)
end ModularityOverCMFields.ResidualBorelConjugation

namespace ModularityOverCMFields.S
open TotallyRealModularity.ResidualImagePowerSums ModularityOverCMFields.ResidualBorelConjugation

theorem ordinaryFullOrReducible_holds : OrdinaryFullOrReducible := by
  intro k M a B hcm hcf hnD
  have hI := EllipticTateModule.ine
  obtain ⟨hnf, -⟩ := hcm
  have hfd : FiniteDimensional ℚ k := hnf.to_finiteDimensional
  have hM : FiniteDimensional ℚ M := hcf.1
  have hint : ∀ P, IsIntegral ℤ (a P) := fun P => (hcf.2.1 P).1
  obtain ⟨C, hC⟩ := EllipticTateModule.dck
  obtain ⟨NK, hNK, hher⟩ := WeilDeligneTheory.hermite k B 2 hfd
  have hb : ∀ K : Fld, ∃ b' : ℕ, IsQuadraticExtensionFld k K →
      ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) (r : G → GL (Fin 2) (ZMod l)), b' < l →
      TotallyRealModularity.ResidualImagePowerSums.ResidualRepBasisData k B (fun P => lam (a P)) r → (∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ⊓ Gal k ≤ Gal K) →
      (∀ g ∈ Gal k, g ∉ Gal K → ad (r g).val) → False := fun K => by
    by_cases h : IsQuadraticExtensionFld k K
    · obtain ⟨b', hb'⟩ := TotallyRealModularity.ResidualImagePowerSums.exists_bound_not_antidiagonal_off_subgroup hI hfd hM hint h.fd fun x => hnD ⟨K, h, B, x⟩
      exact ⟨b', fun _ => hb'⟩
    · exact ⟨0, fun a1 => (h a1).elim⟩
  choose bK hbK using hb
  obtain ⟨bm, hbm⟩ := ((fin_fld NK hNK).image bK).bddAbove
  refine ⟨5 + C + bm, fun l fl lam ρ hl hspk mb => ?_⟩
  obtain ⟨P, hP, hlP⟩ := AutomorphyLiftingStatement.exists_over fl.out
  obtain ⟨X, x1, x2⟩ := mb.ord P hP hlP
  let Z := Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) X
  have pk := TotallyRealModularity.ResidualImagePowerSums.residualRepBasisData_of_member hfd mb Z
  have hv : ∀ g, (Z * md ρ g * Z⁻¹).val = (X * ρ g * X⁻¹).val.map PadicInt.toZMod := fun g => by
    have : Z * md ρ g * Z⁻¹ = Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := l)) (X * ρ g * X⁻¹) := by
      rw [map_mul, map_mul, map_inv]; rfl
    rw [this]; rfl
  have hcy : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ d : (ZMod l)ˣ, ∃ g ∈ Ine P, um l (ez l g) = d := by
    intro P hP hlP d
    obtain ⟨u, hu⟩ := ResidualFullImage.um_surjective d
    obtain ⟨g, hg, e⟩ := hI.2.1 l P hP hlP u
    exact ⟨g, hg, by rw [show ez l g = u from e]; exact hu⟩
  have half : ∀ d : (ZMod l)ˣ, ∃ h ∈ img pk.hom, h.val 1 0 = 0 ∧ h.val 1 1 = 1 ∧ h.val 0 0 = d := by
    intro d
    obtain ⟨g, hg, e⟩ := hcy P hP hlP d
    have hk : g ∈ Gal k := (Ine_le_Dec P).trans (hspk P hP hlP) hg
    have v10 : (Z * md ρ g * Z⁻¹).val 1 0 = 0 := by
      rw [hv, Matrix.map_apply, x1 g ⟨Ine_le_Dec P hg, hk⟩, map_zero]
    have v11 : (Z * md ρ g * Z⁻¹).val 1 1 = 1 := by
      rw [hv, Matrix.map_apply, x2 g ⟨hg, hk⟩, map_one]
    have dd := pk.det g hk
    rw [e, Matrix.det_fin_two, v10, v11] at dd
    exact ⟨_, ⟨g, hk, rfl⟩, v10, v11, by simpa using dd⟩
  rcases (hC l (img pk.hom) (by omega)).1 half with hi | ⟨X', hX'⟩
  · exact Or.inl (TotallyRealModularity.ResidualImagePowerSums.full_of mb (Z := Z) fun s hs => by
      obtain ⟨g, hg, e⟩ := hi s hs
      exact ⟨g, hg, e⟩)
  have pk' := TotallyRealModularity.ResidualImagePowerSums.residualRepBasisData_of_member hfd mb (X' * Z)
  let r' : G → GL (Fin 2) (ZMod l) := fun g => X' * Z * md ρ g * (X' * Z)⁻¹
  have hr' : ∀ g, r' g = X' * (Z * md ρ g * Z⁻¹) * X'⁻¹ := fun g => by
    simp only [r', mul_inv_rev, mul_assoc]
  by_cases nB : ∀ g ∈ Gal k, (r' g).val 1 0 = 0
  · exact Or.inr (residually_reducible_of_upper_triangular (X' * Z) nB)
  exfalso
  rcases hX' with st | dd
  · exact nB fun g hg => by
      rw [hr']; exact st _ ⟨g, hg, rfl⟩
  · have hda : ∀ g ∈ Gal k, dg (r' g).val ∨ ad (r' g).val := fun g hg => by
      rw [hr']; exact (dd _ ⟨g, hg, rfl⟩).imp And.symm id
    have hne : ∃ g ∈ Gal k, ¬ dg (r' g).val := by
      by_contra hn
      simp only [not_exists, not_and, not_not] at hn
      exact nB fun g hg => (hn g hg).2
    obtain ⟨K, qK, h2, hun, had⟩ := TotallyRealModularity.ResidualImagePowerSums.exK pk' hfd hspk (by omega) hcy hda hne
    have hKN : K ≤ NK := hher K qK.fd qK.le h2.le hun
    have := hbm (Set.mem_image_of_mem bK hKN)
    exact hbK K qK l lam r' (by omega) pk' hun had
end ModularityOverCMFields.S
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter EllipticTateModule.ImaginaryQuadraticHeckeChar
open EllipticTateModule (normOfPlaceUnder)
open AbelianSurfaceModularity
open scoped NumberField Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ModularityOverCMFields.FrobeniusTraceRelation
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {M : Fld} {a : Ideal Zb → M} {B : Finset ℕ}
  {Φ : Finset (k →+* Qb)} {μ : IdeleGroup₄ k →* Qbˣ} {j : Qb →+* Ql l}

theorem ext_c {F L C : Type} [Field F] [Field L] [Field C] [IsAlgClosed C] [Algebra F L]
    [Algebra.IsAlgebraic F L] (s : F →+* C) : ∃ σ : L →+* C, ∀ x, σ (algebraMap F L x) = s x := by
  let _ := s.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[F] C).toRingHom, fun x => AlgHom.commutes _ x⟩

theorem ext_j (lam : M →+* ℚ_[l]) : ∃ j : Qb →+* Ql l, ∀ x : M, j (x : Qb) = algebraMap ℚ_[l] (Ql l) (lam x) := by
  have : Algebra.IsAlgebraic M Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) M
  exact ext_c ((algebraMap ℚ_[l] (Ql l)).comp lam)

def lAdicAvatarCharacter (j : Qb →+* Ql l) (Φ : Finset (k →+* Qb)) (μ : IdeleGroup₄ k →* Qbˣ) : IdeleGroup₄ k →* (Ql l)ˣ :=
  mj j μ * ∏ τ ∈ Φ, lAt (j.comp τ)

lemma lAdicAvatarCharacter_val (x : IdeleGroup₄ k) : (lAdicAvatarCharacter j Φ μ x : Ql l) = j (μ x) * ∏ τ ∈ Φ, (lAt (j.comp τ) x : Ql l) := by
  simp [lAdicAvatarCharacter, mj]

lemma lAt_c (σ : k →+* Ql l) : Continuous (lAt σ) :=
  (Continuous.units_map _ (exists_ellAdicCharacterLocal σ).choose_spec.choose_spec.1).comp (continuous_ideleComponent₄ _)

lemma continuous_mj (h : ∃ U : Subgroup (IdeleGroup₄ k), IsOpen (U : Set (IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ u = 1) : Continuous (mj j μ) := by
  obtain ⟨U, hU, h1⟩ := h
  exact cont_of_ker _ (hU.mem_nhds U.one_mem) fun x hx => by simp [mj, h1 x hx]

lemma lAdicAvatarCharacter_cont (h : ∃ U : Subgroup (IdeleGroup₄ k), IsOpen (U : Set (IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ u = 1) :
    Continuous (lAdicAvatarCharacter j Φ μ) := by
  have e : ⇑(lAdicAvatarCharacter j Φ μ) = fun x => mj j μ x * ∏ τ ∈ Φ, lAt (j.comp τ) x := funext fun x => by simp [lAdicAvatarCharacter]
  rw [e]
  exact (continuous_mj h).mul (continuous_finsetProd _ fun τ _ => lAt_c _)

lemma lAdicAvatarCharacter_principal_eq_one (hp : ∀ x : kˣ, (μ (principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹) (x : kˣ) : lAdicAvatarCharacter j Φ μ (principalIdele₄ k x) = 1 := by
  apply Units.ext
  rw [lAdicAvatarCharacter_val, hp, map_prod, Units.val_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun τ _ => ?_
  rw [lAt_principal, RingHom.comp_apply, map_inv₀]
  exact inv_mul_cancel₀ ((_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 x.ne_zero))

lemma lAdicAvatarCharacter_inf [IsCMField k] (h : ∃ U : Subgroup (IdeleGroup₄ k), IsOpen (U : Set (IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ u = 1) (x) :
    lAdicAvatarCharacter j Φ μ ((x, 1) : IdeleGroup₄ k) = 1 := by
  apply Units.ext
  rw [lAdicAvatarCharacter_val, ModularityOverCMFields.AlgebraicHeckeCharacter.inf_one h _ rfl]
  simp [lAt_inf]

lemma lAdicAvatarCharacter_off {v : HeightOneSpectrum (𝓞 k)} (hv : (l : 𝓞 k) ∉ v.asIdeal) (b) :
    (lAdicAvatarCharacter j Φ μ (atF v b) : Ql l) = j (μ (atF v b)) := by
  rw [lAdicAvatarCharacter_val, Finset.prod_eq_one fun τ _ => by rw [embeddingCharacter_localIdele_eq_one_of_not_mem _ hv]; rfl, mul_one]

lemma frob_root {B' : Finset ℕ} {θ : Gal k →* (Ql l)ˣ} (h : DerivedPatching.K.IsAlgebraicFrobeniusRootCharacter k M a B' Φ μ) (hc : Continuous θ)
    (hθ : hecke k θ = lAdicAvatarCharacter j Φ μ) {P : Ideal Zb} (hP : P.IsMaximal) (hO : Off B' P) (hl : (l : Zb) ∉ P) (φ : Gal k)
    (hφ : IsFrob k P φ) : (θ φ : Ql l) ^ 2 - j (a P : Qb) * (θ φ : Ql l) + (normOfPlaceUnder k P : Ql l) = 0 := by
  obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal := ⟨(ptP k inferInstance P hP).v, rfl⟩
  have := hP
  have a1 := loc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity hc v P hP ho ⟨φ, mem_weilGroup_of_isFrob hφ⟩
  have a2 := rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨k, inferInstance, v, P, hP, ho⟩ ⟨φ, mem_weilGroup_of_isFrob hφ⟩
  rw [hθ] at a1
  rw [ext1_mem _ φ.2] at a1
  change Valued.v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ ⟨φ, mem_weilGroup_of_isFrob hφ⟩ : FinitePlaceCompletion v) = WithZero.exp (deg k P φ) at a2
  rw [deg_frob hφ] at a2
  generalize weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ ⟨φ, mem_weilGroup_of_isFrob hφ⟩ = b at a1 a2
  have G := ((h.good P v hP ho hO b⁻¹).2 (by
    rw [Units.val_inv_eq_inv_val, map_inv₀, a2, ← WithZero.exp_neg]))
  rw [map_inv, map_inv, Units.val_inv_eq_inv_val, inv_inv] at G
  have e : (θ φ : Ql l) = j (μ (atF v b)) := by
    have := congrArg (Units.val) a1
    rw [lAdicAvatarCharacter_off (mt (mem_over ho).2 hl)] at this
    exact this.symm
  have := congrArg j G
  simp only [map_add, map_sub, map_mul, map_pow, map_natCast, map_zero] at this
  rw [e]
  exact this
end ModularityOverCMFields.FrobeniusTraceRelation
end
end
