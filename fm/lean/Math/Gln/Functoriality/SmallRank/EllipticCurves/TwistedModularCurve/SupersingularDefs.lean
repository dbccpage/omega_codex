import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.OrdinaryShape
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial WeierstrassCurve
open EllipticTateModule (Pt xc E1 IsIntegralUnitDiscriminant act IsValuationRingOf IsEllipticCurveOver GoodAt TorIso Cen E₁ IsOpenKernelHom)
open MoretBaillyTheory (yc IsTorsionBasis₂ Eqv SEq)
noncomputable section
namespace TotallyRealModularity.P
structure SupersingularReductionData (l : ℕ) (O : ValuationSubring Qb) (a₂ a₄ ν : Qb) : Prop where
  int : IsIntegralUnitDiscriminant O.valuation (cv a₂ a₄)
  hs : O.valuation (hs l (cv a₂ a₄)) < 1
  nu : O.valuation ν = 1 ∧ O.valuation (ν ^ (l ^ 2 - 1) * ((cv a₂ a₄).preΨ' l).eval 0 + 1) < 1
def SsD : Prop := ∀ l : ℕ, l.Prime → 5 ≤ l → ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧ ∀ (P : Ideal Zb) O,
  P.IsMaximal → (l : Zb) ∈ P → IsValuationRingOf O P → ∃ a₂ ∈ N, ∃ a₄ ∈ N, ∃ ν ∈ N, SupersingularReductionData l O a₂ a₄ ν
def SupersingularTorsionUnramified : Prop := ∀ (l : ℕ) (O : ValuationSubring Qb) (a₂ a₄ ν π : Qb) (D : Subgroup G)
  (β : (Fin 2 → ZMod l) →+ Pt (cv a₂ a₄)), l.Prime → 5 ≤ l → O.valuation l < 1 → SupersingularReductionData l O a₂ a₄ ν → π ^ (l ^ 2 - 1) = l →
  (∀ g ∈ D, (∀ z, O.valuation (g z) = O.valuation z) ∧ g a₂ = a₂ ∧ g a₄ = a₄ ∧ g ν = ν ∧
    ∀ ξ : Qb, ξ ^ (l ^ 2 - 1) = 1 → g ξ = ξ) →
  (∀ z : Qb, (∀ g ∈ D, g z = z) → O.valuation z < 1 → O.valuation z ≤ O.valuation l) → IsTorsionBasis₂ _ l β →
  ∀ g ∈ D, ∀ M, Eqv _ β 1 g M → O.valuation ((M.trace.val : Qb) - (g π / π + (g π / π) ^ l)) < 1
def Alg : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup G) (r r' : Rep 2 (ZMod l)), l ≠ 2 → IsHom H r → IsHom H r' →
  (∀ g ∈ H, (r g).val.trace = (r' g).val.trace ∧ (r g).val.det = (r' g).val.det) →
  ∀ g₀ ∈ H, ¬ IsSquare ((r g₀).val.trace ^ 2 - 4 * (r g₀).val.det) → (∀ g ∈ H, r' g * r' g₀ = r' g₀ * r' g) →
  ∃ X : GL (Fin 2) (ZMod l), X.val.det = 1 ∧ ∀ g ∈ H, r' g * X = X * r g
def LevelTwoFundamentalCharacter : Prop := ∀ (l : ℕ) [Fact l.Prime] (P : Ideal Zb) (H : Subgroup G) (r : Rep 2 (ZMod l)), 5 ≤ l → P.IsMaximal →
  (l : Zb) ∈ P → Ine P ≤ H → H ≤ Dec P ⊓ Gal (AutomorphyLiftingStatement.cyc (l ^ 2 - 1)) → IsHom H r → (∀ g ∈ H, (r g).val.det = eb l g) →
  HasLevelTwoFundamentalTrace H P r → ∃ g₀ ∈ Ine P, ¬ IsSquare ((r g₀).val.trace ^ 2 - 4 * (r g₀).val.det) ∧ ∀ g ∈ H, r g * r g₀ = r g₀ * r g
def Kill : Prop := ∀ (l e : ℕ) (F : Fld), l.Prime → 0 < e → FiniteDimensional ℚ F → ∃ N : Fld, FiniteDimensional ℚ N ∧
  UnramIn l N ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ (A : Type) [CommGroup A] (χ : G → A), IsOpenKernelHom (loc F P) χ →
    (∀ g ∈ Ine P ⊓ Gal F, χ g = 1) → (∀ g ∈ loc F P, χ g ^ e = 1) → ∀ g ∈ loc F P ⊓ Gal N, χ g = 1
def ShP : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld), 5 ≤ l → FiniteDimensional ℚ F → UnramIn l F → ∃ N : Fld,
  FiniteDimensional ℚ N ∧ UnramIn l N ∧ ∀ (r : Rep 2 (ZMod l)) (P : Ideal Zb) (K : Fld), P.IsMaximal → (l : Zb) ∈ P →
    IsOpenKernelHom (loc F P) r → (∀ g ∈ loc F P, (r g).val.det = eb l g) → F ≤ K → loc K P ≤ Gal N → IsPeuRamifieeOnInertia₂ P r → Peu K P r
def ShL : Prop := ∀ (l : ℕ) [Fact l.Prime] (F : Fld), 5 ≤ l → FiniteDimensional ℚ F → UnramIn l F → ∃ N : Fld,
  FiniteDimensional ℚ N ∧ UnramIn l N ∧ AutomorphyLiftingStatement.cyc (l ^ 2 - 1) ≤ N ∧ ∀ (r : Rep 2 (ZMod l)) (P : Ideal Zb) (K : Fld), P.IsMaximal →
    (l : Zb) ∈ P → IsOpenKernelHom (loc F P) r → (∀ g ∈ loc F P, (r g).val.det = eb l g) → F ≤ K → loc K P ≤ Gal N →
    HasLevelTwoFundamentalTrace (Ine P) P r → HasLevelTwoFundamentalTrace (loc K P) P r
def GlobalCurveWithFlatShapes : Prop := ∀ (l : ℕ) [Fact l.Prime], 5 ≤ l → ∃ N : Fld, FiniteDimensional ℚ N ∧ UnramIn l N ∧
  ∀ (F : Fld) (r : Rep 2 (ZMod l)) (S : Finset (Ideal Zb)), TR F → UnramIn l F → IsOpenKernelHom (Gal F) r →
  (∀ g ∈ Gal F, (r g).val.det = eb l g) →
  (∀ P ∈ S, ∀ P' ∈ S, Same F P P' → P = P') → (∃ P ∈ S, (l : Zb) ∈ P) →
  (∀ P ∈ S, P.IsMaximal ∧ (((l : Zb) ∈ P ∧ loc F P ≤ Gal N ∧ Fl F P r) ∨
    ((l : Zb) ∉ P ∧ (2 : Zb) ∉ P ∧ TorIso F (loc F P) E₁ r ∧ Cen (loc F P) r))) →
  ∃ (E : WeierstrassCurve Qb) (β : (Fin 2 → ZMod l) →+ Pt E), IsEllipticCurveOver F E ∧ E.a₁ = 0 ∧ E.a₃ = 0 ∧ IsTorsionBasis₂ E l β ∧
    ∀ P ∈ S, (∃ a, GoodAt F E P a) ∧ SEq E β (loc F P) r
def Glob2Of : Prop := Nrm → Dat → SsD → Unr → Kra → Sgn → SameGoodReductionTorsionIso → SupersingularTorsionUnramified → Alg → LevelTwoFundamentalCharacter → GlobalCurveWithFlatShapes
def FlatAuxiliaryCurveImplication : Prop := GlobalCurveWithFlatShapes → MoretBaillyTheory.T.AuxiliaryCurveOverNumberFields → CurveA2
end TotallyRealModularity.P
end
end
section
open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (IsValuationRingOf normOfPlaceUnder IsOpenKernelHom)
noncomputable section
namespace TotallyRealModularity.P
namespace Y
variable {l : ℕ} {P : Ideal Zb}

theorem q_pow {F : Fld} (hF : FiniteDimensional ℚ F) (hP : P.IsMaximal) (hp : l.Prime) (hl : (l : Zb) ∈ P) :
    ∃ f : ℕ, 0 < f ∧ f ≤ Module.finrank ℚ F ∧ normOfPlaceUnder F P = l ^ f := by
  have : NumberField F := { to_charZero := inferInstance, to_finiteDimensional := hF }
  have := hP.isPrime
  obtain ⟨qd, q0⟩ := H.q_dvd (F := F) hF hP hp hl
  have e : normOfPlaceUnder F P = Ideal.absNorm (P.under (𝓞 F)) := rfl
  have hm' : (l : 𝓞 F) ∈ P.under (𝓞 F) := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hl
  have le : P.under (𝓞 F) ≥ Ideal.span {(l : 𝓞 F)} := (Ideal.span_singleton_le_iff_mem _).2 hm'
  have dv := Ideal.absNorm_dvd_absNorm_of_le le
  have nl : Ideal.absNorm (Ideal.span {(l : 𝓞 F)}) = l ^ Module.finrank ℚ F := by
    rw [Ideal.absNorm_span_singleton, show (l : 𝓞 F) = algebraMap ℤ (𝓞 F) (l : ℤ) by simp, Algebra.norm_algebraMap,
      NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  rw [nl, ← e] at dv
  obtain ⟨f, hf, hq⟩ := (Nat.dvd_prime_pow hp).1 dv
  refine ⟨f, Nat.pos_of_ne_zero fun h => ?_, hf, hq⟩
  rw [hq, h, pow_zero] at qd
  exact hp.one_lt.ne' (Nat.dvd_one.1 qd)

theorem kill' : Kill := by
  intro l e F hp e0 hF
  have : Fact l.Prime := ⟨hp⟩
  set c := e * (Module.finrank ℚ F).factorial with hc
  have c0 : 0 < c := Nat.mul_pos e0 (Nat.factorial_pos _)
  set n := l ^ c - 1 with hn
  have big : 1 < l ^ c := Nat.one_lt_pow c0.ne' hp.one_lt
  have n0 : 0 < n := by omega
  have nl : ¬ l ∣ n := fun d => by
    have := (Nat.dvd_sub_iff_right big.le (dvd_pow_self l c0.ne')).1 d
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have fN : FiniteDimensional ℚ (cyc n) := fd_cyc n0
  refine ⟨cyc n, fN, fun P' hP' hl' g hg => mem_Gal_cyc.2 fun z hz => ?_, ?_⟩
  · have := hP'.isPrime
    let y : Zb := ⟨z, IsIntegral.of_pow n0 (hz ▸ isIntegral_one)⟩
    exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y) (H.nat_notin hP' hp hl' nl)
      (NumberField.RingOfIntegers.ext hz) hg)
  intro P hP hl A _ χ hχ hi he g hg
  obtain ⟨hμ, N₁, hN₁, h1⟩ := hχ
  obtain ⟨f, f0, fd, hq⟩ := Y.q_pow (F := F) hF hP hp hl
  obtain ⟨hgl, hgN⟩ := Subgroup.mem_inf.1 hg
  have hI := EllipticTateModule.ine
  obtain ⟨φ, hφ⟩ := hI.2.2.1 F P hF hP
  have fS : FiniteDimensional ℚ ↥(cyc n ⊔ N₁) := inferInstance
  obtain ⟨hφl, hd⟩ := hI.2.2.2 F (cyc n ⊔ N₁) P φ hF fS hP hφ
  obtain ⟨m, i, h, hiF, hh, rfl⟩ := hd g hgl
  obtain ⟨hh1, hh2⟩ := mem_Gal_sup.1 hh
  have il : i ∈ loc F P := ⟨Ine_le_Dec P hiF.1, hiF.2⟩
  have pl : φ ^ m ∈ loc F P := pow_mem hφl m
  have hl' : h ∈ loc F P := by
    have := mul_mem (inv_mem (mul_mem pl il)) hgl
    rwa [inv_mul_cancel_left] at this
  have mp : ∀ k : ℕ, χ (φ ^ k) = χ φ ^ k := fun k => by
    induction k with
    | zero => simpa using hi 1 (one_mem _)
    | succ k ih => rw [pow_succ, hμ _ (pow_mem hφl k) _ hφl, ih, pow_succ]
  rw [hμ _ (mul_mem pl il) _ hl', hμ _ pl _ il, hi i hiF, h1 h (Subgroup.mem_inf.2 ⟨hl', hh2⟩), mul_one, mul_one, mp]
  have : NeZero n := ⟨n0.ne'⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb n
  let x : Zb := ⟨ξ, IsIntegral.of_pow n0 (hξ.pow_eq_one ▸ isIntegral_one)⟩
  have xn : x ^ n = 1 := NumberField.RingOfIntegers.ext hξ.pow_eq_one
  have fix : (φ ^ m * i) • x = x := by
    have e1 : (φ ^ m * i * h) ξ = ξ := mem_Gal_cyc.1 hgN ξ hξ.pow_eq_one
    have e2 : h ξ = ξ := mem_Gal_cyc.1 hh1 ξ hξ.pow_eq_one
    have e3 : (φ ^ m * i) ξ = ξ := by
      rw [AlgEquiv.mul_apply, e2] at e1; exact e1
    exact NumberField.RingOfIntegers.ext e3
  have a : φ ^ m • (i • x - x) ∈ P := by
    have := Ideal.smul_mem_pointwise_smul (φ ^ m) _ P (hiF.1 x)
    rwa [show φ ^ m • P = P from pow_mem hφl.1 m] at this
  have b := H.frob_pow hφl.1 hφ m x
  have c' : x - x ^ (normOfPlaceUnder F P ^ m) ∈ P := by
    have := P.add_mem a b
    rw [smul_sub, ← mul_smul, fix] at this
    convert this using 1
    ring
  have := hP.isPrime
  have xP : x ∉ P := fun h' => hP.ne_top ((Ideal.eq_top_iff_one _).2 (xn ▸ P.pow_mem_of_mem h' n n0))
  have e₁ : x ^ (normOfPlaceUnder F P ^ m) = x := kummer_eq (H.nat_notin hP hp hl nl) xP
    (by rw [← pow_mul, mul_comm, pow_mul, xn, one_pow]) (by
      have := P.neg_mem c'; rwa [neg_sub] at this)
  have e₂ : ξ ^ (normOfPlaceUnder F P ^ m) = ξ := congrArg (fun t : Zb => (t : Qb)) e₁
  have p1 : 1 ≤ normOfPlaceUnder F P ^ m := Nat.one_le_pow _ _ (by rw [hq]; exact pow_pos hp.pos _)
  have e₃ : ξ ^ (normOfPlaceUnder F P ^ m - 1) = 1 := by
    have : ξ ^ (normOfPlaceUnder F P ^ m - 1) * ξ = 1 * ξ := by rw [← pow_succ, Nat.sub_add_cancel p1, e₂, one_mul]
    exact mul_right_cancel₀ (hξ.ne_zero n0.ne') this
  have dv := hξ.dvd_of_pow_eq_one _ e₃
  rw [hq, ← pow_mul] at dv
  have d2 : c ∣ f * m := H.ord_dvd hp.one_lt dv
  have d3 : f ∣ (Module.finrank ℚ F).factorial := Nat.dvd_factorial f0 fd
  have d4 : f * e ∣ f * m := (mul_comm e f ▸ mul_dvd_mul_left e d3).trans d2
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left f0 d4
  rw [pow_mul, he φ hφl, one_pow]
end Y
end TotallyRealModularity.P
end
end
