import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.Families
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationModularity
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.GammaQuotient
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.HeckeCharacterWeights
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.GaloisCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.OneField
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
open AutomorphicRepresentationsGL (Hecke)
open AutomorphicTensorProduct (Isob)
variable {l : ℕ} [Fact l.Prime]
def hf {M : Fld} [NumberField M] (η : Hecke M) : Hecke M := η.mul (Hecke.abs M (1 / 2))
def Spl (K L : Fld) (ρ : Rep 2 ℤ_[l]) (θ θ' : G → ℤ_[l]ˣ) : Prop := K ≤ L ∧ FiniteDimensional ℚ L ∧ (L = K ∨ IsQuadraticExtensionFld K L) ∧
  SplC l L ∧ IsContinuousPadicChar (Gal L) θ ∧ IsContinuousPadicChar (Gal L) θ' ∧
  (∃ X : GL (Fin 2) ℤ_[l], ∀ g ∈ Gal L, (X * ρ g * X⁻¹).val = !![(θ g : ℤ_[l]), 0; 0, (θ' g : ℤ_[l])]) ∧
  (∀ s ∈ Gal K, s ∉ Gal L → ∀ g ∈ Gal L, θ' g = θ (s * g * s⁻¹)) ∧
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    (∀ g ∈ Ine P, θ g = ez l g ∧ θ' g = 1) ∨ ∀ g ∈ Ine P, θ g = 1 ∧ θ' g = ez l g
namespace T
def CMGaloisSplitting : Prop := ∀ (K : Fld) (W : WeierstrassCurve Qb) (f : Pt W →+ Pt W), IsEllipticCurveOver K W → RatEnd W f →
  (∀ n : ℤ, ∃ P, f P ≠ n • P) → ∃ (C : ℕ) (N : Fld), FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime] e
    (ρ : Rep 2 ℤ_[l]), C < l → SplC l N → Tate K W e ρ → ∃ (L : Fld) (θ θ' : G → ℤ_[l]ˣ), Spl K L ρ θ θ'
def CMHeckeCharacterWeights : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (K L : Fld) [NumberField L] (W : WeierstrassCurve Qb) e
  (ρ : Rep 2 ℤ_[l]) (θ θ' : G → ℤ_[l]ˣ), IsEllipticCurveOver K W → Tate K W e ρ → Spl K L ρ θ θ' →
  ∃ (η η' : Hecke L) (a : (L →+* ℂ) → ℤ), LocalCoefficients.Alg η a ∧ LocalCoefficients.Alg η' (fun τ => 1 - a τ) ∧ (∀ τ, a τ = 0 ∨ a τ = 1) ∧
    (∀ τ, a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) = 1) ∧
    (∀ τ τ' : L →+* ℂ, (∀ x : L, (x : Qb) ∈ K → τ x = τ' x) → τ ≠ τ' → a τ' = 1 - a τ) ∧
    AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η (fun g => zO l ((θ g)⁻¹ : ℤ_[l]ˣ)) ∧ AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η' (fun g => zO l ((θ' g)⁻¹ : ℤ_[l]ˣ))
def InducedSumInfinitesimalChar : Prop := BaseChangeAndInduction.QuadraticExtensionWithCharacter (fun k k' _ _ _ _ _ C => ∀ (η : Hecke k') (a : (k' →+* ℂ) → ℤ) (A : Isob k),
    LocalCoefficients.Alg η a → (∀ τ, a τ = 0 ∨ a τ = 1) → (∀ τ τ' : k' →+* ℂ, (∀ x : k', (x : Qb) ∈ k → τ x = τ' x) → τ ≠ τ' → a τ' = 1 - a τ) →
    AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.IsWeakAutomorphicInduction C.le {AutomorphicTensorProduct.cf (hf η).cusp one_pos} A → ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) ∧
  ∀ (k : Fld) [NumberField k] (η η' : Hecke k) (a : (k →+* ℂ) → ℤ), LocalCoefficients.Alg η a → LocalCoefficients.Alg η' (fun τ => 1 - a τ) →
    (∀ τ, a τ = 0 ∨ a τ = 1) → (∀ τ, a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) = 1) →
    ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter {AutomorphicTensorProduct.cf (hf η).cusp one_pos, AutomorphicTensorProduct.cf (hf η').cusp one_pos} φ = {1 / 2, -1 / 2}
def CMAssemblyOverSubfield : Prop := ∀ (K : Fld) [NumberField K] (W : WeierstrassCurve Qb) (f : Pt W →+ Pt W), IsEllipticCurveOver K W → RatEnd W f →
  (∀ n : ℤ, ∃ P, f P ≠ n • P) → ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧ (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) ∧
    ∀ P hP a, GoodAt K W P a → AutomorphicTensorProduct.SphI A (PolarisedDeformation.pt K P hP).v ∧
      ∃ α β : ℂ, AutomorphicTensorProduct.satI A (PolarisedDeformation.pt K P hP).v = {α, β} ∧ α * β = 1 ∧ (√(normOfPlaceUnder K P) : ℝ) * (α + β) = a
end T
end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
namespace CMCurveGaloisSide
variable {l : ℕ} [Fact l.Prime]

def D0 : Matrix (Fin 2) (Fin 2) ℤ_[l] := !![-1, 0; 0, 1]

theorem two_cancel {x : ℤ_[l]} (h : 2 * x = 0) : x = 0 :=
  (mul_eq_zero.1 h).resolve_left two_ne_zero

theorem diagonal_of_commute_diagonal {A M : Matrix (Fin 2) (Fin 2) ℤ_[l]} (h01 : M 0 1 = 0) (h10 : M 1 0 = 0) (hne : M 0 0 ≠ M 1 1)
    (h : A * M = M * A) : A 0 1 = 0 ∧ A 1 0 = 0 := by
  have e1 := congrFun (congrFun h 0) 1
  have e2 := congrFun (congrFun h 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] at e1 e2
  have n : M 1 1 - M 0 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  exact ⟨(mul_eq_zero.1 (by linear_combination e1 : A 0 1 * (M 1 1 - M 0 0) = 0)).resolve_right n,
    (mul_eq_zero.1 (by linear_combination -e2 : A 1 0 * (M 1 1 - M 0 0) = 0)).resolve_right n⟩

theorem comm_D0 {A : Matrix (Fin 2) (Fin 2) ℤ_[l]} (h : A * D0 = D0 * A) : A 0 1 = 0 ∧ A 1 0 = 0 :=
  diagonal_of_commute_diagonal (by simp [D0]) (by simp [D0]) (by simp [D0]; intro e; have := two_cancel (l := l) (x := 1) (by linear_combination -e); simp at this) h

theorem det_conj_padicInt (X A : GL (Fin 2) ℤ_[l]) : (X * A * X⁻¹).val.det = A.val.det := by
  simp only [Units.val_mul, Matrix.det_mul]
  rw [mul_comm, ← mul_assoc, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]; simp

theorem two_unit (h : l ≠ 2) : IsUnit (2 : ℤ_[l]) := by
  by_contra hn
  have m : (2 : ℤ_[l]) ∈ IsLocalRing.maximalIdeal ℤ_[l] := hn
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_ofNat] at m
  have d := (ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast m)
  exact h ((Nat.prime_two.eq_one_or_self_of_dvd l d).resolve_left (Fact.out : l.Prime).one_lt.ne')

theorem tri (hl : l ≠ 2) (B : GL (Fin 2) ℤ_[l]) (h10 : B.val 1 0 = 0) (h11 : B.val 1 1 = 1) (hd : B.val.det = -1) :
    ∃ U : GL (Fin 2) ℤ_[l], (U * B * U⁻¹).val = D0 := by
  obtain ⟨u, hu⟩ := two_unit hl
  set c := -(B.val 0 1) * (↑u⁻¹ : ℤ_[l])
  have h00 : B.val 0 0 = -1 := by rw [Matrix.det_fin_two, h10, h11] at hd; simpa using hd
  have hc : 2 * c = -(B.val 0 1) := by
    rw [← hu]; have := u.mul_inv; simp only [c]; linear_combination (-(B.val 0 1)) * this
  let U : GL (Fin 2) ℤ_[l] := ⟨!![1, c; 0, 1], !![1, -c; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  refine ⟨U, ?_⟩
  show !![1, c; 0, 1] * B.val * !![1, -c; 0, 1] = D0
  rw [Matrix.eta_fin_two B.val, h10, h11, h00]
  ext i j; fin_cases i <;> fin_cases j <;> simp [D0]
  linear_combination hc

theorem anti (S A : GL (Fin 2) ℤ_[l]) (hA : A.val = D0) (h01 : (S * A * S⁻¹).val 0 1 = 0)
    (h10 : (S * A * S⁻¹).val 1 0 = 0) (hS : ¬ (S.val 0 1 = 0 ∧ S.val 1 0 = 0)) : S.val 0 0 = 0 ∧ S.val 1 1 = 0 := by
  set E := (S * A * S⁻¹).val with hE
  have hES : E * S.val = S.val * D0 := by
    rw [hE, ← hA, ← Units.val_mul, ← Units.val_mul]; congr 1; group
  have hd : E.det = -1 := by rw [hE, det_conj_padicInt, hA]; simp [D0]
  have ht : E.trace = 0 := by
    rw [hE, Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, inv_mul_cancel_left]; simp [hA, D0]
  rw [Matrix.det_fin_two, h01, h10] at hd
  rw [Matrix.trace_fin_two] at ht
  have e : ∀ i j, E i i * S.val i j = S.val i j * D0 j j := by
    intro i j; have := congrFun (congrFun hES i) j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, D0, h01, h10] at this ⊢ <;> linear_combination this
  have hp : (E 0 0 - 1) * (E 0 0 + 1) = 0 := by linear_combination E 0 0 * ht - hd
  rcases mul_eq_zero.1 hp with p | p
  · have a : E 0 0 * S.val 0 0 = -S.val 0 0 := by simpa [D0] using e 0 0
    have b : E 1 1 * S.val 1 1 = S.val 1 1 := by simpa [D0] using e 1 1
    exact ⟨two_cancel (by linear_combination a - S.val 0 0 * p), two_cancel (by linear_combination -b + S.val 1 1 * ht - S.val 1 1 * p)⟩
  · have a : E 0 0 * S.val 0 1 = S.val 0 1 := by simpa [D0] using e 0 1
    have b : E 1 1 * S.val 1 0 = -S.val 1 0 := by simpa [D0] using e 1 0
    exact absurd ⟨two_cancel (by linear_combination -a + S.val 0 1 * p), two_cancel (by linear_combination b - S.val 1 0 * ht + S.val 1 0 * p)⟩ hS

theorem gal_le {E K : Fld} : Gal K ≤ Gal E ↔ E ≤ K := by
  refine ⟨fun h x hx => ?_, fun h _ hg => mem_Gal.2 fun x hx => mem_Gal.1 hg x (h hx)⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  rintro ⟨g, hg⟩
  exact mem_Gal.1 (h hg) x hx

theorem fix {L : Fld} [FiniteDimensional ℚ L] (H : Subgroup G) (h : Gal L ≤ H) : ∃ E : Fld, E ≤ L ∧ Gal E = H := by
  have o : IsOpen (Gal L : Set G) := IntermediateField.fixingSubgroup_isOpen L
  have c : IsClosed (H : Set G) := Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono h o)
  have e : Gal (IntermediateField.fixedField H) = H :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H, c⟩ : ClosedSubgroup G)
  exact ⟨_, gal_le.1 (by rw [e]; exact h), e⟩

theorem conj (N : Fld) [FiniteDimensional ℚ N] : ∃ N' : Fld, FiniteDimensional ℚ N' ∧
    ∀ (s g : G), g ∈ Gal N' → s * g * s⁻¹ ∈ Gal N := by
  refine ⟨IntermediateField.normalClosure ℚ N Qb, inferInstance, fun s g hg => mem_Gal.2 fun x hx => ?_⟩
  have : s⁻¹ x ∈ IntermediateField.normalClosure ℚ N Qb :=
    AlgHom.fieldRange_le_normalClosure (((s⁻¹ : G) : Qb →ₐ[ℚ] Qb).comp N.val) ⟨⟨x, hx⟩, rfl⟩
  have e := mem_Gal.1 hg _ this
  show s (g (s⁻¹ x)) = x
  rw [e]; exact s.apply_symm_apply x

theorem ex_P {q : ℕ} (hp : q.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (q : Zb) ∈ P := by
  have hm : (Ideal.span {(q : ℤ)}).IsMaximal :=
    (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible)
  obtain ⟨P, hP, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ Zb)]; exact bot_le)
  refine ⟨P, hP, ?_⟩
  have : (q : ℤ) ∈ P.comap (algebraMap ℤ Zb) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this

theorem inf_of_bas {A : Type} [AddCommGroup A] {e : ℕ → Fin 2 → A} (h : Bas l e) : Infinite A := by
  by_contra hf
  have : Finite A := not_infinite_iff_finite.1 hf
  have c0 : Nat.card A • e (Nat.card A) 0 = 0 := card_nsmul_eq_zero'
  have d := h.free (Nat.card A) ![(Nat.card A : ℤ), 0] (by simp [Fin.sum_univ_two, c0]) 0
  simp only [Matrix.cons_val_zero] at d
  have d' : l ^ Nat.card A ∣ Nat.card A := by exact_mod_cast d
  exact absurd (Nat.le_of_dvd Nat.card_pos d') (not_le.2 (Nat.lt_pow_self (Fact.out : l.Prime).one_lt))

theorem zero_of_fin {A B : Type} [AddCommGroup A] [AddCommGroup B] [Infinite A] (D : A →+ B)
    (h : {P | D P ≠ 0}.Finite) : D = 0 := by
  ext Q; by_contra hQ
  apply Set.infinite_univ (α := A)
  refine (h.union (h.preimage (add_left_injective Q).injOn)).subset fun P _ => ?_
  by_cases hP : D P = 0
  · right; simpa [hP] using hQ
  · left; exact hP
end CMCurveGaloisSide
end EllipticTateModule
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
namespace CMCurveGaloisSide

theorem g_eval (g : G) (p : MvPolynomial (Fin 2) Qb) (hp : ∀ z ∈ p.coeffs, g z = z) (x y : Qb) :
    g (p.eval ![x, y]) = p.eval ![g x, g y] := by
  have e : MvPolynomial.map (g : Qb →+* Qb) p = p := by
    ext m
    rw [CompatibilityTheory.MvPolynomial.coeff_map]
    by_cases h : p.coeff m = 0
    · simp [h]
    · exact hp _ (CompatibilityTheory.MvPolynomial.coeff_mem_coeffs m h)
  have e2 : ((g : Qb →+* Qb) ∘ ![x, y]) = ![g x, g y] := by ext i; fin_cases i <;> rfl
  have t := MvPolynomial.eval₂_comp_left (g : Qb →+* Qb) (RingHom.id Qb) ![x, y] p
  rw [MvPolynomial.eval₂_id, RingHom.comp_id, e2, ← MvPolynomial.eval_map, e] at t
  exact t

theorem map_W {K : Fld} {W : WeierstrassCurve Qb} (o : IsEllipticCurveOver K W) {g : G} (hg : g ∈ Gal K) :
    W.map (g : Qb →+* Qb) = W := by
  have a := mem_Gal.1 hg
  ext <;> simp [a _ o.a₁, a _ o.a₂, a _ o.a₃, a _ o.a₄, a _ o.a₆]

theorem act_some₂ {K : Fld} {W : WeierstrassCurve Qb} (o : IsEllipticCurveOver K W) {g : G} (hg : g ∈ Gal K) (x y : Qb)
    (h : W.toAffine.Nonsingular x y) : ∃ h', act W g (.some x y h) = .some (g x) (g y) h' := by
  have h' : W.toAffine.Nonsingular (g x) (g y) := by
    have t := (WeierstrassCurve.Affine.map_nonsingular W (f := (g : Qb →+* Qb)) (RingHom.injective _) x y).2 h
    have e : Affine.map W (g : Qb →+* Qb) = W := map_W o hg
    rw [e] at t; exact t
  exact ⟨h', by simp only [act, pm]; exact dif_pos h'⟩

def Bd {W : WeierstrassCurve Qb} (f : Pt W → Pt W) (p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) Qb) : Set (Pt W) :=
  {P : Pt W | ¬ ∃ x y h, P = .some x y h ∧ q₁.eval ![x, y] ≠ 0 ∧ q₂.eval ![x, y] ≠ 0 ∧
    ∃ h', f P = .some (p₁.eval ![x, y] / q₁.eval ![x, y]) (p₂.eval ![x, y] / q₂.eval ![x, y]) h'}

theorem not_bd {W : WeierstrassCurve Qb} {f : Pt W → Pt W} {p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) Qb} {P : Pt W}
    (h : P ∉ Bd f p₁ q₁ p₂ q₂) : ∃ x y h, P = .some x y h ∧ q₁.eval ![x, y] ≠ 0 ∧ q₂.eval ![x, y] ≠ 0 ∧
    ∃ h', f P = .some (p₁.eval ![x, y] / q₁.eval ![x, y]) (p₂.eval ![x, y] / q₂.eval ![x, y]) h' := not_not.1 h

theorem comm_f {K : Fld} {W : WeierstrassCurve Qb} (o : IsEllipticCurveOver K W) (f : Pt W →+ Pt W) (hf : RatEnd W f) (hP : T.PointMapAdditive)
    [Infinite (Pt W)] : ∃ K₀ : Fld, FiniteDimensional ℚ K₀ ∧ K ≤ K₀ ∧ ∀ g ∈ Gal K₀, ∀ P, act W g (f P) = f (act W g P) := by
  obtain ⟨p₁, q₁, p₂, q₂, hb⟩ := hf
  have hb' : (Bd f p₁ q₁ p₂ q₂).Finite := hb
  let S : Finset Qb := p₁.coeffs ∪ q₁.coeffs ∪ p₂.coeffs ∪ q₂.coeffs
  have := o.fd
  have fA : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set Qb)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨K ⊔ IntermediateField.adjoin ℚ (S : Set Qb), inferInstance, le_sup_left, fun g hg => ?_⟩
  have hgK : g ∈ Gal K := gal_le.2 le_sup_left hg
  have hS : ∀ z ∈ S, g z = z := fun z hz =>
    mem_Gal.1 hg z ((le_sup_right : _ ≤ K ⊔ _) (IntermediateField.subset_adjoin ℚ _ hz))
  have s1 : ∀ z ∈ p₁.coeffs, g z = z := fun z h => hS z (by simp [S, h])
  have s2 : ∀ z ∈ q₁.coeffs, g z = z := fun z h => hS z (by simp [S, h])
  have s3 : ∀ z ∈ p₂.coeffs, g z = z := fun z h => hS z (by simp [S, h])
  have s4 : ∀ z ∈ q₂.coeffs, g z = z := fun z h => hS z (by simp [S, h])
  have hPM := ((hP Qb Qb W).1 (g : Qb →+* Qb) W (map_W o hgK).symm)
  let a : Pt W →+ Pt W := AddMonoidHom.mk' (act W g) hPM.2.1
  have ha : ∀ P, a P = act W g P := fun _ => rfl
  let D : Pt W →+ Pt W := a.comp f - f.comp a
  have fin : {P | D P ≠ 0}.Finite := by
    refine (hb'.union (hb'.preimage (f := a) (Function.Injective.injOn hPM.1))).subset fun P hD => ?_
    by_contra hn
    obtain ⟨x, y, h, rfl, c1, c2, h3, e3⟩ := not_bd fun c => hn (Or.inl c)
    obtain ⟨x', y', h4, e4, d1, d2, h5, e5⟩ := not_bd fun c => hn (Or.inr c)
    obtain ⟨h'', ea⟩ := act_some₂ o hgK x y h
    have i := ea.symm.trans ((ha _).symm.trans e4)
    simp only [Affine.Point.some.injEq] at i
    obtain ⟨rfl, rfl⟩ := i
    obtain ⟨h6, e6⟩ := act_some₂ o hgK _ _ h3
    apply hD
    show a (f _) - f (a _) = 0
    rw [e3, e5, ha, e6, sub_eq_zero]
    simp only [Affine.Point.some.injEq, map_div₀, g_eval g _ s1, g_eval g _ s2, g_eval g _ s3, g_eval g _ s4, and_self]
  have z := zero_of_fin D fin
  exact fun P => sub_eq_zero.1 (DFunLike.congr_fun z P)
end CMCurveGaloisSide
end EllipticTateModule
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
namespace CMCurveGaloisSide
variable {l : ℕ} [Fact l.Prime]

def IsDiagonalPadicGL2 (A : GL (Fin 2) ℤ_[l]) : Prop := A.val 0 1 = 0 ∧ A.val 1 0 = 0

theorem commute_iff_isDiagonalPadicGL2 {A D : GL (Fin 2) ℤ_[l]} (hD : D.val = D0) : Commute A D ↔ IsDiagonalPadicGL2 A := by
  refine ⟨fun c => comm_D0 (by rw [← hD, ← Units.val_mul, ← Units.val_mul, c.eq]), fun c => Units.ext ?_⟩
  rw [Units.val_mul, Units.val_mul, hD, Matrix.eta_fin_two A.val, c.1, c.2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [D0]

structure DiagonalInvolutionSetup (K K₀ K' : Fld) (r : G → GL (Fin 2) ℤ_[l]) (h : G) : Prop where
  hom : IsHom (Gal K) r
  one : r 1 = 1
  le₀ : Gal K₀ ≤ Gal K
  dg : ∀ g ∈ Gal K₀, IsDiagonalPadicGL2 (r g)
  le' : Gal K' ≤ Gal K₀
  mem : h ∈ Gal K'
  nrm : ∀ s g, g ∈ Gal K' → s * g * s⁻¹ ∈ Gal K₀
  D : (r h).val = D0

variable {K K₀ K' : Fld} {r : G → GL (Fin 2) ℤ_[l]} {h : G}

theorem DiagonalInvolutionSetup.inv (S : DiagonalInvolutionSetup K K₀ K' r h) {g : G} (hg : g ∈ Gal K) : r g⁻¹ = (r g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← S.hom _ (inv_mem hg) _ hg, inv_mul_cancel, S.one])

theorem DiagonalInvolutionSetup.cj (S : DiagonalInvolutionSetup K K₀ K' r h) {s g : G} (hs : s ∈ Gal K) (hg : g ∈ Gal K) : r (s * g * s⁻¹) = r s * r g * (r s)⁻¹ := by
  rw [S.hom _ (mul_mem hs hg) _ (inv_mem hs), S.hom _ hs _ hg, S.inv hs]

theorem DiagonalInvolutionSetup.anti (S : DiagonalInvolutionSetup K K₀ K' r h) {s : G} (hs : s ∈ Gal K) (hn : ¬ IsDiagonalPadicGL2 (r s)) :
    (r s).val 0 0 = 0 ∧ (r s).val 1 1 = 0 := by
  have hh := S.le₀ (S.le' S.mem)
  have d := S.dg _ (S.nrm s h S.mem)
  rw [S.cj hs hh] at d
  exact CMCurveGaloisSide.anti (r s) (r h) S.D d.1 d.2 hn

theorem ne_of_anti {A : GL (Fin 2) ℤ_[l]} (h0 : A.val 0 0 = 0) (h1 : A.val 1 1 = 0) : A.val 0 1 ≠ 0 ∧ A.val 1 0 ≠ 0 := by
  have u : IsUnit A.val.det := (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit
  rw [Matrix.det_fin_two, h0, zero_mul, zero_sub, IsUnit.neg_iff] at u
  exact ⟨fun e => by simp [e] at u, fun e => by simp [e] at u⟩

theorem DiagonalInvolutionSetup.two (S : DiagonalInvolutionSetup K K₀ K' r h) {a b : G} (ha : a ∈ Gal K) (hb : b ∈ Gal K) (na : ¬ IsDiagonalPadicGL2 (r a)) (nb : ¬ IsDiagonalPadicGL2 (r b)) :
    IsDiagonalPadicGL2 (r (a * b)) := by
  have x := S.anti ha na
  have y := S.anti hb nb
  rw [S.hom _ ha _ hb]
  constructor <;> simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, x.1, x.2, y.1, y.2]

theorem DiagonalInvolutionSetup.sw (S : DiagonalInvolutionSetup K K₀ K' r h) {s g : G} (hs : s ∈ Gal K) (hn : ¬ IsDiagonalPadicGL2 (r s)) (hg : g ∈ Gal K) (d : IsDiagonalPadicGL2 (r g)) :
    IsDiagonalPadicGL2 (r (s * g * s⁻¹)) ∧ (r (s * g * s⁻¹)).val 0 0 = (r g).val 1 1 ∧ (r (s * g * s⁻¹)).val 1 1 = (r g).val 0 0 := by
  obtain ⟨x0, x1⟩ := S.anti hs hn
  obtain ⟨nb, nc⟩ := ne_of_anti x0 x1
  have e : r (s * g * s⁻¹) * r s = r s * r g := by rw [S.cj hs hg]; group
  have f : (r (s * g * s⁻¹)).val * (r s).val = (r s).val * (r g).val := by rw [← Units.val_mul, ← Units.val_mul, e]
  have e00 := congrFun (congrFun f 0) 0
  have e01 := congrFun (congrFun f 0) 1
  have e10 := congrFun (congrFun f 1) 0
  have e11 := congrFun (congrFun f 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, x0, x1, d.1, d.2] at e00 e01 e10 e11
  refine ⟨⟨e00.resolve_right nc, e11.resolve_right nb⟩, ?_, ?_⟩
  · exact mul_right_cancel₀ nb (by linear_combination e01)
  · exact mul_right_cancel₀ nc (by linear_combination e10)

def DiagonalInvolutionSetup.H (S : DiagonalInvolutionSetup K K₀ K' r h) : Subgroup G where
  carrier := {g | g ∈ Gal K ∧ IsDiagonalPadicGL2 (r g)}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [S.hom _ ha.1 _ hb.1, ← commute_iff_isDiagonalPadicGL2 S.D]
    exact ((commute_iff_isDiagonalPadicGL2 S.D).2 ha.2).mul_left ((commute_iff_isDiagonalPadicGL2 S.D).2 hb.2)⟩
  one_mem' := ⟨one_mem _, by rw [S.one, ← commute_iff_isDiagonalPadicGL2 S.D]; exact Commute.one_left _⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    rw [S.inv ha.1, ← commute_iff_isDiagonalPadicGL2 S.D]; exact ((commute_iff_isDiagonalPadicGL2 S.D).2 ha.2).inv_left⟩

theorem DiagonalInvolutionSetup.field (S : DiagonalInvolutionSetup K K₀ K' r h) [FiniteDimensional ℚ K'] : ∃ L : Fld, L ≤ K' ∧ K ≤ L ∧
    (∀ g, g ∈ Gal L ↔ g ∈ Gal K ∧ IsDiagonalPadicGL2 (r g)) ∧ (L = K ∨ IsQuadraticExtensionFld K L) := by
  obtain ⟨L, hL, e⟩ := fix (L := K') S.H fun g hg => ⟨S.le₀ (S.le' hg), S.dg _ (S.le' hg)⟩
  have m : ∀ g, g ∈ Gal L ↔ g ∈ Gal K ∧ IsDiagonalPadicGL2 (r g) := fun g => by rw [e]; rfl
  have kl : K ≤ L := gal_le.1 fun g hg => ((m g).1 hg).1
  refine ⟨L, hL, kl, m, ?_⟩
  by_cases c : ∃ s ∈ Gal K, s ∉ Gal L
  · right
    have fd : FiniteDimensional ℚ L :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hL).toLinearMap (RingHom.injective _)
    have n : ∀ g ∈ Gal K, g ∉ Gal L → ¬ IsDiagonalPadicGL2 (r g) := fun g hg hn d => hn ((m g).2 ⟨hg, d⟩)
    exact ⟨kl, fd, fun g hg k hk ng nk => (m _).2 ⟨mul_mem hg hk, S.two hg hk (n g hg ng) (n k hk nk)⟩, c⟩
  · left
    push_neg at c
    exact le_antisymm (gal_le.1 c) kl
end CMCurveGaloisSide
end EllipticTateModule
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
namespace CMCurveGaloisSide
variable {l : ℕ} [Fact l.Prime]

def th (r : G → GL (Fin 2) ℤ_[l]) (i : Fin 2) (g : G) : ℤ_[l]ˣ :=
  if hh : IsUnit ((r g).val i i) then hh.unit else 1

theorem th_val {r : G → GL (Fin 2) ℤ_[l]} {g : G} (d : IsDiagonalPadicGL2 (r g)) (i : Fin 2) : ((th r i g : ℤ_[l]ˣ) : ℤ_[l]) = (r g).val i i := by
  have u : IsUnit (r g).val.det := (Matrix.isUnit_iff_isUnit_det _).1 (r g).isUnit
  rw [Matrix.det_fin_two, d.1, zero_mul, sub_zero] at u
  have v : IsUnit ((r g).val i i) := by
    fin_cases i
    · exact isUnit_of_mul_isUnit_left u
    · exact isUnit_of_mul_isUnit_right u
  simp [th, dif_pos v]

theorem conj_mul_conj_padicInt (X : GL (Fin 2) ℤ_[l]) (A B : Matrix (Fin 2) (Fin 2) ℤ_[l]) :
    (X.val * A * X⁻¹.val) * (X.val * B * X⁻¹.val) = X.val * (A * B) * X⁻¹.val := by
  have e : X⁻¹.val * X.val = 1 := by rw [← Units.val_mul]; simp
  calc _ = X.val * A * (X⁻¹.val * X.val) * B * X⁻¹.val := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [e]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem dvd_conj_sub_one₂ (X : GL (Fin 2) ℤ_[l]) {A : Matrix (Fin 2) (Fin 2) ℤ_[l]} {a : ℤ_[l]} (h : ∀ i j, a ∣ (A - 1) i j) (i j : Fin 2) :
    a ∣ (X.val * A * X⁻¹.val - 1) i j := by
  have e : X.val * A * X⁻¹.val - 1 = X.val * (A - 1) * X⁻¹.val := by
    rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, mul_inv_cancel]; simp
  rw [e, Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left ?_ _
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun m _ => dvd_mul_of_dvd_right (h m k) _

theorem diag {X : GL (Fin 2) ℤ_[l]} {A : Matrix (Fin 2) (Fin 2) ℤ_[l]} {M : Matrix (Fin 2) (Fin 2) ℤ_[l]}
    (hA : X.val * A * X⁻¹.val = D0) (cA : A * M = M * A) (hM : ∀ c : ℤ_[l], M ≠ c • 1) :
    ∃ M' : Matrix (Fin 2) (Fin 2) ℤ_[l], M' 0 1 = 0 ∧ M' 1 0 = 0 ∧ M' 0 0 ≠ M' 1 1 ∧ M' = X.val * M * X⁻¹.val := by
  have c : (X.val * M * X⁻¹.val) * D0 = D0 * (X.val * M * X⁻¹.val) := by
    rw [← hA, conj_mul_conj_padicInt, conj_mul_conj_padicInt, cA]
  obtain ⟨a, b⟩ := comm_D0 c
  refine ⟨_, a, b, fun e => ?_, rfl⟩
  have e1 : X⁻¹.val * X.val = 1 := by rw [← Units.val_mul]; simp
  have m : M = X⁻¹.val * (X.val * M * X⁻¹.val) * X.val := by
    simp only [Matrix.mul_assoc, e1, Matrix.mul_one]; rw [← Matrix.mul_assoc, e1, Matrix.one_mul]
  generalize X.val * M * X⁻¹.val = M' at a b e m
  apply hM (M' 0 0)
  have s : M' = (M' 0 0) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, ← e]
  generalize M' 0 0 = c at s
  rw [m, s, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, e1]

theorem diagonal_characters_eq_or_swap (r : G → GL (Fin 2) ℤ_[l]) (I : Set G) (ε : G → ℤ_[l]ˣ) (Z : GL (Fin 2) ℤ_[l]) (hd : ∀ g ∈ I, IsDiagonalPadicGL2 (r g))
    (hdet : ∀ g ∈ I, (r g).val.det = ε g) (h1 : ∀ g ∈ I, (Z * r g * Z⁻¹).val 1 0 = 0)
    (h2 : ∀ g ∈ I, (Z * r g * Z⁻¹).val 1 1 = 1) :
    (∀ g ∈ I, th r 0 g = ε g ∧ th r 1 g = 1) ∨ ∀ g ∈ I, th r 0 g = 1 ∧ th r 1 g = ε g := by
  have key : ∀ g ∈ I, Z.val 1 0 * (r g).val 0 0 = Z.val 1 0 ∧ Z.val 1 1 * (r g).val 1 1 = Z.val 1 1 := by
    intro g hg
    have e : Z * r g = (Z * r g * Z⁻¹) * Z := by group
    have f := congrArg Units.val e
    rw [Units.val_mul, Units.val_mul (Z * r g * Z⁻¹)] at f
    have a := congrFun (congrFun f 1) 0
    have b := congrFun (congrFun f 1) 1
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h1 g hg, h2 g hg] at a b
    simp only [(hd g hg).1, (hd g hg).2] at a b
    exact ⟨by linear_combination a, by linear_combination b⟩
  have dd : ∀ g ∈ I, (r g).val 0 0 * (r g).val 1 1 = ε g := fun g hg => by
    rw [← hdet g hg, Matrix.det_fin_two, (hd g hg).1]; ring
  have u : IsUnit Z.val.det := (Matrix.isUnit_iff_isUnit_det _).1 Z.isUnit
  rw [Matrix.det_fin_two] at u
  by_cases z : Z.val 1 0 = 0
  · have n : Z.val 1 1 ≠ 0 := fun e => by simp [z, e] at u
    left; intro g hg
    have o : (r g).val 1 1 = 1 := mul_left_cancel₀ n (by rw [(key g hg).2, mul_one])
    have t := dd g hg
    rw [o, mul_one] at t
    exact ⟨Units.ext (by rw [th_val (hd g hg), t]), Units.ext (by rw [th_val (hd g hg), o]; rfl)⟩
  · right; intro g hg
    have o : (r g).val 0 0 = 1 := mul_left_cancel₀ z (by rw [(key g hg).1, mul_one])
    have t := dd g hg
    rw [o, one_mul] at t
    exact ⟨Units.ext (by rw [th_val (hd g hg), o]; rfl), Units.ext (by rw [th_val (hd g hg), t])⟩

theorem not_two {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (a : (p : Zb) ∈ P) (b : (q : Zb) ∈ P) : False := by
  obtain ⟨u, v, e⟩ : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
  have e' : ((u : Zb)) * (p : Zb) + (v : Zb) * (q : Zb) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ add_mem (P.mul_mem_left _ a) (P.mul_mem_left _ b)))

theorem rep_mul_comm_of_act_comm {K : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → Pt W} {ρ : Rep 2 ℤ_[l]} (hA : T.TA)
    (t : Tate K W e ρ) (f : Pt W →+ Pt W) {M : Matrix (Fin 2) (Fin 2) ℤ_[l]} (hM : Mx l e f M) {g : G} (hg : g ∈ Gal K)
    (ag : ∀ P Q, act W g (P + Q) = act W g P + act W g Q) (c : ∀ P, act W g (f P) = f (act W g P)) :
    (ρ g).val * M = M * (ρ g).val := by
  have hT := (hA l (Pt W)).2 e t.1
  let a : Pt W →+ Pt W := AddMonoidHom.mk' (act W g) ag
  have x := (hT.2.2.1 a f (ρ g).val M (t.2 g hg) hM).1
  have y := (hT.2.2.1 f a M (ρ g).val hM (t.2 g hg)).1
  have e1 : (⇑a ∘ ⇑f) = ⇑f ∘ ⇑a := funext c
  rw [← e1] at y
  exact (hT.1 (a.comp f)).unique x y

theorem rho_one {K : Fld} {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → Pt W} {ρ : Rep 2 ℤ_[l]} (hA : T.TA)
    (t : Tate K W e ρ) (h1 : ∀ P, act W 1 P = P) : ρ 1 = 1 := by
  have hT := (hA l (Pt W)).2 e t.1
  have x := t.2 1 (one_mem _)
  have e1 : act W 1 = id := funext h1
  rw [e1] at x
  exact Units.ext ((hT.1 (AddMonoidHom.id _)).unique x hT.2.1)
end CMCurveGaloisSide
end EllipticTateModule
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
namespace CMCurveGaloisSide
variable {l : ℕ} [Fact l.Prime]

theorem spl_l {K K₀ K' N : Fld} [FiniteDimensional ℚ K'] {W : WeierstrassCurve Qb} {e : ℕ → Fin 2 → Pt W}
    {ρ : Rep 2 ℤ_[l]} (f : Pt W →+ Pt W) {M : Matrix (Fin 2) (Fin 2) ℤ_[l]}
    (hA : T.TA) (hX : T.TateModuleExistence) (hD : T.TateDeterminantCyclotomic) (hO : T.OrdinaryUnramifiedQuotient) (h5 : T.FiveTorsionSplitOrdinary) (hI : T.AbelianInertiaImages)
    (o : IsEllipticCurveOver K W) (k₀ : K ≤ K₀) (le' : Gal K' ≤ Gal K₀) (nrm : ∀ s g, g ∈ Gal K' → s * g * s⁻¹ ∈ Gal K₀)
    (n1 : K' ≤ N) (n2 : tf K W 5 ≤ N) (comm : ∀ g ∈ Gal K₀, ∀ P, act W g (f P) = f (act W g P))
    (hM : Mx l e f M) (nsc : ∀ c : ℤ_[l], M ≠ c • 1) (l5 : 5 < l) (hs : SplC l N) (t : Tate K W e ρ)
    (good : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a, GoodAt K W P a) :
    ∃ (L : Fld) (θ θ' : G → ℤ_[l]ˣ), UnitaryHeckeCharacterCM.Spl K L ρ θ θ' := by
  obtain ⟨hadd, -, hone, htf, hl⟩ := hX K W o
  obtain ⟨hhom, -, hcont, -⟩ := (hl l).2 e ρ t
  have lp : l.Prime := Fact.out
  have gN : Gal N ≤ Gal (tf K W 5) := gal_le.2 n2
  have gK' : Gal N ≤ Gal K' := gal_le.2 n1
  have gK : Gal N ≤ Gal K := fun g hg => gal_le.2 (show K ≤ tf K W 5 from le_sup_left) (gN hg)
  have flag : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ Y : GL (Fin 2) ℤ_[l],
      (∀ g ∈ loc K P, (Y * ρ g * Y⁻¹).val 1 0 = 0) ∧ ∀ g ∈ Ine P ⊓ Gal K, (Y * ρ g * Y⁻¹).val 1 1 = 1 := by
    intro P hP hlP
    obtain ⟨a, ga⟩ := good P hP hlP
    have q := h5 K W l P a o lp l5 (fun P' h1 h2 g hg => gN (hs P' h1 h2 hg)) hP hlP ga
    obtain ⟨Y, y1, y2, -⟩ := hO l K W e ρ P a o t hP ga hlP q.2.1
    exact ⟨Y, y1, y2⟩
  obtain ⟨P₀, m₀, l₀⟩ := ex_P lp
  obtain ⟨Y, y1, y2⟩ := flag P₀ m₀ l₀
  obtain ⟨h, i₀, he⟩ := hI.2.1 l P₀ m₀ l₀ (-1)
  have hN := hs P₀ m₀ l₀ (Ine_le_Dec _ i₀)
  have hK := gK hN
  have bd : (Y * ρ h * Y⁻¹).val.det = -1 := by
    rw [det_conj_padicInt, hD l K W e ρ o t h hK]
    show ((ez l h : ℤ_[l]ˣ) : ℤ_[l]) = -1
    rw [he]; simp
  obtain ⟨U, hU⟩ := tri (by omega) _ (y1 h ⟨Ine_le_Dec _ i₀, hK⟩) (y2 h ⟨i₀, hK⟩) bd
  obtain ⟨X, hXh⟩ : ∃ X : GL (Fin 2) ℤ_[l], (X * ρ h * X⁻¹).val = D0 :=
    ⟨U * Y, by rw [← hU]; congr 1; group⟩
  let r : G → GL (Fin 2) ℤ_[l] := fun g => X * ρ g * X⁻¹
  have rv : ∀ g, (r g).val = X.val * (ρ g).val * X⁻¹.val := fun g => by simp only [r, Units.val_mul]
  have hK₀ : h ∈ Gal K₀ := le' (gK' hN)
  have g0 : Gal K₀ ≤ Gal K := gal_le.2 k₀
  have ca : ∀ g ∈ Gal K₀, (ρ g).val * M = M * (ρ g).val :=
    fun g hg => rep_mul_comm_of_act_comm hA t f hM (g0 hg) (hadd g (g0 hg)) (comm g hg)
  obtain ⟨M', a, b, ne, eM⟩ := diag ((rv h).symm.trans hXh) (ca h hK₀) nsc
  have dg : ∀ g ∈ Gal K₀, IsDiagonalPadicGL2 (r g) := fun g hg => by
    have c : (r g).val * M' = M' * (r g).val := by rw [rv, eM, conj_mul_conj_padicInt, conj_mul_conj_padicInt, ca g hg]
    exact diagonal_of_commute_diagonal a b ne c
  have S : DiagonalInvolutionSetup K K₀ K' r h := ⟨fun a ha b hb => by simp only [r]; rw [hhom a ha b hb]; group,
    by simp only [r]; rw [rho_one hA t hone]; group, g0, dg, le', gK' hN, nrm, hXh⟩
  obtain ⟨L, lK', kL, mL, hQ⟩ := S.field
  have fL : FiniteDimensional ℚ L :=
    FiniteDimensional.of_injective (IntermediateField.inclusion lK').toLinearMap (RingHom.injective _)
  have cz : ∀ i, IsContinuousPadicChar (Gal L) (th r i) := fun i => by
    refine ⟨fun a ha b hb => ?_, fun n => ⟨tf K W (l ^ n), (htf _ (pow_ne_zero n lp.ne_zero)).1, fun g hg => ?_⟩⟩
    · obtain ⟨ka, da⟩ := (mL a).1 ha
      obtain ⟨kb, db⟩ := (mL b).1 hb
      have dab := ((mL _).1 (mul_mem ha hb)).2
      apply Units.ext
      rw [Units.val_mul, th_val dab, th_val da, th_val db, S.hom a ka b kb, Units.val_mul]
      fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, da.1, da.2, db.1, db.2]
    · obtain ⟨kg, dgg⟩ := (mL g).1 hg.1
      have v := dvd_conj_sub_one₂ X ((hcont n g kg).1 hg.2) i i
      rw [← rv] at v
      rw [th_val dgg]
      simpa using v
  refine ⟨L, th r 0, th r 1, kL, fL, hQ, fun P h1 h2 => (hs P h1 h2).trans (gal_le.2 (lK'.trans n1)), cz 0, cz 1,
    ⟨X, fun g hg => ?_⟩, fun s hs' hn g hg => ?_, fun P hP hlP => ?_⟩
  · have d := ((mL g).1 hg).2
    rw [th_val d, th_val d]
    show (r g).val = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [d.1, d.2]
  · have ns : ¬ IsDiagonalPadicGL2 (r s) := fun d => hn ((mL s).2 ⟨hs', d⟩)
    obtain ⟨kg, dgg⟩ := (mL g).1 hg
    obtain ⟨d, e0, -⟩ := S.sw hs' ns kg dgg
    exact Units.ext (by rw [th_val dgg, th_val d, e0])
  · obtain ⟨Y, y1, y2⟩ := flag P hP hlP
    have iL : ∀ g ∈ Ine P, g ∈ Gal L := fun g hg => gal_le.2 (lK'.trans n1) (hs P hP hlP (Ine_le_Dec _ hg))
    have iK : ∀ g ∈ Ine P, g ∈ Gal K := fun g hg => ((mL g).1 (iL g hg)).1
    have cjY : ∀ g, (Y * X⁻¹) * r g * (Y * X⁻¹)⁻¹ = Y * ρ g * Y⁻¹ := fun g => by simp only [r]; group
    exact diagonal_characters_eq_or_swap r (Ine P) (ez l) (Y * X⁻¹) (fun g hg => ((mL g).1 (iL g hg)).2)
      (fun g hg => by
        show (X * ρ g * X⁻¹).val.det = _
        rw [det_conj_padicInt]; exact hD l K W e ρ o t g (iK g hg))
      (fun g hg => by rw [cjY]; exact y1 g ⟨Ine_le_Dec _ hg, iK g hg⟩)
      (fun g hg => by rw [cjY]; exact y2 g ⟨hg, iK g hg⟩)
end CMCurveGaloisSide

namespace UnitaryHeckeCharacterCM
theorem cmGaloisSplitting_of (hP : EllipticTateModule.T.PointMapAdditive) (h3 : EllipticTateModule.T.N3) (hA : EllipticTateModule.T.TA) (hX : EllipticTateModule.T.TateModuleExistence) (hB : EllipticTateModule.T.GoodReductionBasics) (hD : EllipticTateModule.T.TateDeterminantCyclotomic)
    (hO : EllipticTateModule.T.OrdinaryUnramifiedQuotient) (h5 : EllipticTateModule.T.FiveTorsionSplitOrdinary) (hI : EllipticTateModule.T.AbelianInertiaImages) (_hCh : CharactersWithLocalConditions.Chebotarev) : T.CMGaloisSplitting := by
  intro K W f o hf hn
  obtain ⟨⟨e₂, ρ₂, t₂⟩, -⟩ := (hX K W o).2.2.2.2 2
  have : Infinite (Pt W) := CMCurveGaloisSide.inf_of_bas t₂.1
  obtain ⟨K₀, f₀, k₀, comm⟩ := CMCurveGaloisSide.comm_f o f hf hP
  obtain ⟨K', fK', nrm⟩ := CMCurveGaloisSide.conj K₀
  obtain ⟨⟨B, hBg⟩, -⟩ := hB K W o
  obtain ⟨t, d, htd⟩ := h3 Qb W f o.ne hf
  have f5 := ((hX K W o).2.2.2.1 5 (by norm_num)).1
  refine ⟨B.sup id + 5, K' ⊔ tf K W 5, inferInstance, fun l _ e ρ hC hs tt => ?_⟩
  have lp : l.Prime := Fact.out
  obtain ⟨M, hM, -⟩ := ((hA l (Pt W)).2 e tt.1).1 f
  have nsc := ((hA l (Pt W)).2 e tt.1).2.2.2.2.2.2 f M t d hM fun m => htd m (hn m)
  refine CMCurveGaloisSide.spl_l f hA hX hD hO h5 hI o k₀ (fun g hg => by simpa using nrm 1 g hg) nrm le_sup_left le_sup_right
    comm hM nsc (by omega) hs tt fun P hP hlP => ?_
  refine hBg P hP fun p hpB pp hpP => CMCurveGaloisSide.not_two hP pp lp ?_ hpP hlP
  have := Finset.le_sup (f := id) hpB
  simp only [id] at this
  omega
end UnitaryHeckeCharacterCM
end EllipticTateModule
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
open AutomorphicTensorProduct (Isob)
namespace T
def CMTransportToSubfield : Prop := ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K), W.Δ ≠ 0 → HasComplexMultiplication₂ W →
  ∃ (k : Fld) (_ : NumberField k) (σ : K ≃+* k) (f : Pt (W.map ((algebraMap k Qb).comp (σ : K →+* k))) →+
    Pt (W.map ((algebraMap k Qb).comp (σ : K →+* k)))),
    IsEllipticCurveOver k (W.map ((algebraMap k Qb).comp (σ : K →+* k))) ∧ RatEnd _ f ∧ ∀ n : ℤ, ∃ P, f P ≠ n • P
def PartialLFunctionEntire : Prop := ∀ (K : Fld) [NumberField K] (A : Isob K) (S : Finset (AutomorphicTensorProduct.Pl K)), AutomorphicTensorProduct.Unit A →
  (∀ π ∈ A, ∀ t, ¬ RankinSelbergTheory.Du π.f (AutomorphicRepresentationsGL.Hecke.one K).cusp t) → (∀ v ∉ S, AutomorphicTensorProduct.SphI A v) →
  ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : {v // v ∉ S} =>
    ((AutomorphicTensorProduct.satI A v.1).map fun α => 1 - α * (SymplecticTransfer.qv v.1 : ℂ) ^ (1 / 2 - s)).prod⁻¹) (L s)
end T
end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
namespace CMRationalEndomorphismTransport

theorem exE (hP : EllipticTateModule.T.PointMapAdditive) {L L' : Type} [Field L] [Field L'] (τ : L ≃+* L') (V : WeierstrassCurve L)
    (V' : WeierstrassCurve L') (hV : V' = V.map (τ : L →+* L')) :
    ∃ e : Pt V ≃+ Pt V', ∀ x y h, ∃ h', e (.some x y h) = .some (τ x) (τ y) h' := by
  subst hV
  obtain ⟨hi, ha, -⟩ := (hP L L' V).1 (τ : L →+* L') _ rfl
  have hinj : Function.Injective (τ : L →+* L') := τ.injective
  have hns : ∀ x y, V.toAffine.Nonsingular x y →
      (V.map (τ : L →+* L')).toAffine.Nonsingular (τ x) (τ y) := fun x y h =>
    (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine) (f := (τ : L →+* L')) (hf := hinj) x y).2 h
  have hs : ∀ x y h, pm V (V.map (τ : L →+* L')) (τ : L →+* L') (.some x y h) = .some (τ x) (τ y) (hns x y h) :=
    fun x y h => dif_pos (hns x y h)
  have hsurj : Function.Surjective (pm V (V.map (τ : L →+* L')) (τ : L →+* L')) := by
    rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    · have h' : V.toAffine.Nonsingular (τ.symm x) (τ.symm y) :=
        (WeierstrassCurve.Affine.map_nonsingular (W := V.toAffine) (f := (τ : L →+* L')) (hf := hinj) _ _).1
          (by simpa using h)
      refine ⟨.some _ _ h', ?_⟩
      rw [hs]
      simp
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' _ ha) ⟨hi, hsurj⟩, fun x y h => ⟨hns x y h, hs x y h⟩⟩

theorem exT (K : Type) [Field K] [NumberField K] (ι : K →+* Qb) :
    ∃ τ : AlgebraicClosure K ≃+* Qb, (τ : AlgebraicClosure K →+* Qb).comp (algebraMap K _) = ι := by
  let _ : Algebra K Qb := ι.toAlgebra
  have : IsScalarTower ℚ K Qb := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic K Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  have : IsAlgClosure K Qb := ⟨inferInstance, inferInstance⟩
  let t := IsAlgClosure.equiv K (AlgebraicClosure K) Qb
  exact ⟨t.toRingEquiv, RingHom.ext fun a => t.commutes a⟩

theorem evalMap {L L' : Type} [Field L] [Field L'] (τ : L ≃+* L') (p : MvPolynomial (Fin 2) L) (x y : L) :
    (MvPolynomial.map (τ : L →+* L') p).eval ![τ x, τ y] = τ (p.eval ![x, y]) := by
  have : ![τ x, τ y] = (τ : L →+* L') ∘ ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [this, MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
  exact (MvPolynomial.eval₂_comp_left (τ : L →+* L') (RingHom.id L) ![x, y] p).symm

end CMRationalEndomorphismTransport
end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM

theorem cmTransportToSubfield_of_pointMap (hP : EllipticTateModule.T.PointMapAdditive) (_h1 : EllipticTateModule.T.N1) : T.CMTransportToSubfield := by
  intro K _ _ W hΔ ⟨f, ⟨p₁, q₁, p₂, q₂, hS⟩, hf⟩
  let ιa : K →ₐ[ℚ] Qb := IsAlgClosed.lift
  let k : Fld := ιa.fieldRange
  let σ : K ≃+* k := (AlgHom.equivFieldRange ιa).toRingEquiv
  have hι : (algebraMap k Qb).comp (σ : K →+* k) = (ιa : K →+* Qb) :=
    RingHom.ext fun a => AlgHom.equivFieldRange_apply_coe ιa a
  obtain ⟨τ, hτ⟩ := CMRationalEndomorphismTransport.exT K ιa
  have hk : NumberField k :=
    { to_finiteDimensional := LinearEquiv.finiteDimensional (AlgHom.equivFieldRange ιa).toLinearEquiv }
  obtain ⟨e, he⟩ := CMRationalEndomorphismTransport.exE hP τ (W.baseChange (AlgebraicClosure K))
    (W.map ((algebraMap k Qb).comp (σ : K →+* k)))
    (by rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map, hτ, hι])
  refine ⟨k, hk, σ, (e : _ →+ _).comp (f.comp (e.symm : _ →+ _)),
    ⟨hk.to_finiteDimensional, (σ W.a₁).2, (σ W.a₂).2, (σ W.a₃).2, (σ W.a₄).2, (σ W.a₆).2,
      by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ⟩,
    ⟨MvPolynomial.map (τ : _ →+* Qb) p₁, MvPolynomial.map (τ : _ →+* Qb) q₁,
      MvPolynomial.map (τ : _ →+* Qb) p₂, MvPolynomial.map (τ : _ →+* Qb) q₂, ?_⟩, fun n => ?_⟩
  · refine (hS.image e).subset fun P' hP' => ⟨e.symm P', fun hin => hP' ?_, e.apply_symm_apply P'⟩
    obtain ⟨x, y, h, hxy, h1, h2, h', hfx⟩ := hin
    obtain ⟨h2', he2⟩ := he x y h
    obtain ⟨h3, he3⟩ := he _ _ h'
    refine ⟨τ x, τ y, h2', by rw [← he2, ← hxy, e.apply_symm_apply], by
      rw [CMRationalEndomorphismTransport.evalMap]; exact (map_ne_zero _).2 h1, by
      rw [CMRationalEndomorphismTransport.evalMap]; exact (map_ne_zero _).2 h2, ?_⟩
    simp only [CMRationalEndomorphismTransport.evalMap, ← map_div₀]
    refine ⟨h3, ?_⟩
    exact (congrArg e hfx).trans he3
  · obtain ⟨P, hP⟩ := hf n
    refine ⟨e P, fun h => hP (e.injective ?_)⟩
    rw [map_zsmul]
    simpa using h

end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
open NumberField CharactersWithLocalConditions
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
open AutomorphicRepresentationsGL
def ArchimedeanTwistCharacters {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (χ : Cusp K (Fin 1)) : Multiset (ℤ × ℂ) :=
  ∑ φ : K →+* ℂ, (π.parameterAtEmbedding φ).bind fun x => (χ.parameterAtEmbedding φ).map fun y => (x.1 + y.1, x.2 + y.2)
namespace T
def OppositeSignHeckeCharsExist : Prop := ∀ (k : Fld) [NumberField k] (φ : k →+* ℂ) (T : ℝ), ∃ (μ μ' : Hecke k) (l : (k →+* ℂ) → ℤ)
  (t : InfinitePlace k → ℝ), BaseChangeAndInduction.UH μ ∧ BaseChangeAndInduction.UH μ' ∧
  (∀ ψ, μ.cusp.parameterAtEmbedding ψ = {(l ψ, (t (InfinitePlace.mk ψ) : ℂ) * Complex.I)} ∧ μ'.cusp.parameterAtEmbedding ψ = μ.cusp.parameterAtEmbedding ψ) ∧
  (∀ w, (μ.re w (-1) : ℂ) = -(μ'.re w (-1) : ℂ)) ∧ (∀ ψ, (InfinitePlace.mk ψ).IsReal → l ψ = 0) ∧
  (¬ (InfinitePlace.mk φ).IsReal → T ≤ l φ) ∧ ∀ v, v ≠ InfinitePlace.mk φ → T ≤ |t v - t (InfinitePlace.mk φ)|
def SignTwistGammaProduct : Prop := RankinSelbergTheory.GodementJacquetGammaFactor → ∀ (k : Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (μ μ' : Hecke k) (a b a' b' : ℂ → ℂ),
  0 < n → π.Unitary → BaseChangeAndInduction.UH μ → BaseChangeAndInduction.UH μ' → (∀ ψ, μ'.cusp.parameterAtEmbedding ψ = μ.cusp.parameterAtEmbedding ψ) →
  (∀ w, (μ.re w (-1) : ℂ) = -(μ'.re w (-1) : ℂ)) → RankinSelbergTheory.Gam π μ.cusp a b → RankinSelbergTheory.Gam π μ'.cusp a' b' →
  ∃ C : ℂ, C ≠ 0 ∧ BaseChangeAndInduction.MeromorphicEq (fun s => a s / b s * (a' s / b' s)) fun s => C * BaseChangeAndInduction.Ar.gR (ArchimedeanTwistCharacters π μ.cusp) s
def HeckeWeightConjSumConstant : Prop := ∀ (M : Fld) [NumberField M] [IsTotallyComplex M] (η : Hecke M) (a : (M →+* ℂ) → ℤ), LocalCoefficients.Alg η a →
  ∃ c : ℤ, ∀ τ, a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) = c
end T
end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.OppositeSignHeckeChars
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
open NumberField.Units NumberField.Units.dirichletUnitTheorem
variable {K : Type} [Field K] [NumberField K]
theorem unit_bdd : ∃ B : ℝ, ∀ h : (𝓞 K)ˣ →* ℂˣ, (∀ u, ‖(h u : ℂ)‖ = 1) → (∀ u ∈ torsion K, h u = 1) →
    ∃ t : InfinitePlace K → ℝ, (∀ w, |t w| ≤ B) ∧ ∀ u, (h u : ℂ) = Complex.exp
      ((∑ w, t w * ((w.mult : ℝ) * Real.log (w (u : K))) : ℝ) * Complex.I) := by
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  refine ⟨∑ w' : {w : InfinitePlace K // w ≠ w₀}, ∑ i, Real.pi * |b.coord i (Pi.single w' 1)|, fun h hn ht => ?_⟩
  let θ : Fin (rank K) → ℝ := fun i => Complex.arg (h (fundSystem K i))
  have hθ : ∀ i, (h (fundSystem K i) : ℂ) = Complex.exp (θ i * Complex.I) := fun i => by
    have := Complex.norm_mul_exp_arg_mul_I (h (fundSystem K i) : ℂ)
    rw [hn] at this
    simpa using this.symm
  let l : Module.Dual ℝ (logSpace K) := ∑ i, θ i • b.coord i
  let t : InfinitePlace K → ℝ := fun w => if e : w = w₀ then 0 else l (Pi.single ⟨w, e⟩ 1)
  have nn : ∀ w' : {w : InfinitePlace K // w ≠ w₀}, 0 ≤ ∑ i, Real.pi * |b.coord i (Pi.single w' 1)| := fun _ =>
    Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨t, fun w => ?_, fun u => ?_⟩
  · by_cases e : w = w₀
    · simpa [t, e] using Finset.sum_nonneg fun w' _ => nn w'
    · simp only [t, dif_neg e]
      refine le_trans ?_ (Finset.single_le_sum (f := fun w' : {w : InfinitePlace K // w ≠ w₀} =>
        ∑ i, Real.pi * |b.coord i (Pi.single w' 1)|) (fun w' _ => nn w') (Finset.mem_univ ⟨w, e⟩))
      simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) (abs_nonneg _)
  have hu : logEmbedding K (Additive.ofMul u) ∈ unitLattice K := ⟨_, trivial, rfl⟩
  let r := (basisUnitLattice K).repr ⟨_, hu⟩
  have e1 : ∑ w, t w * ((w.mult : ℝ) * Real.log (w (u : K))) = l (logEmbedding K (Additive.ofMul u)) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, LinearMap.pi_apply_eq_sum_univ l (logEmbedding K (Additive.ofMul u))]
    simp only [t, dite_true, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [dif_neg w.2, logEmbedding_component, mul_comm,
      show (fun j => if w = j then (1 : ℝ) else 0) = Pi.single w 1 from funext fun j => by simp [Pi.single_apply, eq_comm]]
    simp
  have e2 : l (logEmbedding K (Additive.ofMul u)) = ∑ i, θ i * (r i : ℝ) := by
    simp only [l, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (basisUnitLattice K).ofZLatticeBasis_repr_apply ℝ (unitLattice K) ⟨_, hu⟩ i]
  have e3 : u * (∏ i, fundSystem K i ^ r i)⁻¹ ∈ torsion K := by
    refine logEmbedding_eq_zero_iff.1 ?_
    have s := (basisUnitLattice K).sum_repr ⟨_, hu⟩
    have s' : ∑ i, r i • ((basisUnitLattice K i : unitLattice K) : logSpace K) = logEmbedding K (Additive.ofMul u) := by
      have := congrArg (unitLattice K).subtype s
      rw [map_sum] at this
      exact this
    rw [ofMul_mul, map_add, ofMul_inv, map_neg, ofMul_prod, map_sum, ← sub_eq_add_neg, sub_eq_zero]
    refine s'.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [ofMul_zpow, map_zsmul, logEmbedding_fundSystem]
  have e4 : h u = ∏ i, h (fundSystem K i) ^ r i := by
    have := ht _ e3
    rw [map_mul, map_inv, map_prod, mul_inv_eq_one] at this
    simpa using this
  rw [e1, e2, e4, Units.coe_prod, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val, hθ, ← Complex.exp_int_mul]
  congr 1; push_cast; ring
theorem exists_sgn (k : Fld) [NumberField k] : ∃ η : Hecke k, (∀ x, η.χ x ^ 2 = 1) ∧ ∀ w, η.re w (-1) = -1 := by
  have o : IsOpen {x : (RP k → ℝ) × (CP k → ℂ) | (∀ w, x.1 w < 0) ∧ ∀ w, x.2 w ≠ 0} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun w => isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_iInter_of_finite fun w => isOpen_ne_fun (by fun_prop) continuous_const)
  obtain ⟨a, ha, ha'⟩ := dense_inf.exists_mem_open o ⟨(fun _ => -1, 1), fun w => by simp, fun w => one_ne_zero⟩
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ : Nonempty (InfinitePlace k) := inferInstance
    rcases w.isReal_or_isComplex with h | h
    · simpa using ha ⟨w, h⟩
    · simpa using ha' ⟨w, h⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a : Qb) two_pos
  have r0 : r ≠ 0 := by rintro rfl; exact a0 (Subtype.ext (by simpa using hr.symm))
  obtain ⟨θ, hθ⟩ := kummerB (Gal k) r r0 fun g hg => by rw [hr]; exact mem_Gal.1 hg _ a.2
  have hc := cont_fin (k := k) (χ := θ) (fd_adjoin r) fun g hg => by
    refine ((hθ g).resolve_right fun e => r0 ?_).1
    linear_combination (1 / 2 : Qb) * ((mem_Gal_adjoin.1 hg).symm.trans e.2)
  obtain ⟨η, h1⟩ := exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity hc
  refine ⟨η, h1.pow hc 2 fun g => by rcases hθ g with e | e <;> simp [e.1], fun w => ?_⟩
  obtain ⟨c, φ, c1, c2, c3⟩ := conj_ex' k w
  rw [(h1.re ClassFieldsTheory.classFieldTheory_of_reciprocity hc w).1 c c1]
  have e : φ r ^ 2 = reE w a := by rw [← map_pow, hr, c2]
  have n := Complex.mul_conj (φ r)
  have p := Complex.normSq_nonneg (φ r)
  have q : reE w a < 0 := ha w
  rw [← c3] at n
  rcases hθ c with ⟨u, s⟩ | ⟨u, s⟩ <;> rw [s] at n <;> rw [u]
  · have : reE w a = Complex.normSq (φ r) := Complex.ofReal_injective (by rw [← e, ← n, sq])
    linarith
theorem quadratic_hecke_iE_eq_one (η : Hecke K) (h : ∀ x, η.χ x ^ 2 = 1) (φ z) : η.χ (iE φ z) = 1 := by
  obtain ⟨k, u, -, e⟩ := η.exists_embeddingParam_cusp LocalCoefficients.locInf φ
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) two_pos
  have s0 : s ≠ 0 := by rintro rfl; exact z.ne_zero (by simpa using hs.symm)
  have e' := e (Units.mk0 s s0)
  rw [Units.val_mk0] at e'
  refine Units.ext ?_
  rw [e z, ← hs, show chC k u (s ^ 2) = chC k u s ^ 2 from map_pow (Loc.complexCharHom k u) s 2,
    ← e', ← Units.val_pow_eq_pow_val, h]
end EllipticTateModule.UnitaryHeckeCharacterCM.OppositeSignHeckeChars
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.OppositeSignHeckeChars
open AutomorphicRepresentationsGL RankinSelbergTheory.HeckeCharacterWeights₂
open NumberField.Units
variable {K : Type} [Field K] [NumberField K]
abbrev uu (t : InfinitePlace K → ℝ) (τ : K →+* ℂ) : ℂ := ((t (InfinitePlace.mk τ) / 2 : ℝ) : ℂ) * Complex.I
def cu (a : (K →+* ℂ) → ℤ) (t : InfinitePlace K → ℝ) : IdeleGroup₃ K →* ℂˣ :=
  MonoidHom.mk' (fun x => ∏ τ, Units.map (Loc.complexCharHom (a τ) (uu t τ)) (embeddingComponent x τ)) fun x y => by
    simp [embeddingComponent_mul, Finset.prod_mul_distrib]
theorem coe_cu (a : (K →+* ℂ) → ℤ) (t) (x : IdeleGroup₃ K) : (cu a t x : ℂ) = ∏ τ, chC (a τ) (uu t τ) (embeddingComponent x τ : ℂ) := by
  show ((∏ τ, Units.map (Loc.complexCharHom (a τ) (uu t τ)) (embeddingComponent x τ) : ℂˣ) : ℂ) = _
  rw [Units.coe_prod]; rfl
theorem continuous_cu₃ (a : (K →+* ℂ) → ℤ) (t) : Continuous (cu a t) := by
  refine Units.isEmbedding_val₀.continuous_iff.2 ?_
  have : (Units.val ∘ cu a t) = fun x => ∏ τ, chC (a τ) (uu t τ) (embeddingComponent x τ : ℂ) := funext fun x => coe_cu a t x
  rw [this]
  refine continuous_finsetProd _ fun τ _ => ?_
  exact (Loc.contDiffOn_complexCharHom (a τ) _).continuousOn.comp_continuous (Units.continuous_val.comp (continuous_embeddingComponent τ))
    fun x => Units.ne_zero _
theorem norm_cu₂ (a : (K →+* ℂ) → ℤ) (t) (x : IdeleGroup₃ K) : ‖(cu a t x : ℂ)‖ = 1 := by
  rw [coe_cu, norm_prod]
  exact Finset.prod_eq_one fun τ _ => norm_complexCharacter_imaginary_eq_one _ _ (Units.ne_zero _)
theorem infinityTypeChar_add (a a' : (K →+* ℂ) → ℤ) (t t') (x : IdeleGroup₃ K) : cu (a + a') (t + t') x = cu a t x * cu a' t' x :=
  Units.ext (by
    rw [Units.val_mul, coe_cu, coe_cu, coe_cu, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    have e : uu (t + t') τ = uu t τ + uu t' τ := by simp only [uu, Pi.add_apply]; push_cast; ring
    rw [Loc.chC_mul _ _ _ _ (Units.ne_zero _), e, Pi.add_apply])
theorem cu_nsmul_eq_pow (N : ℕ) (a : (K →+* ℂ) → ℤ) (x : IdeleGroup₃ K) : cu (fun τ => N * a τ) 0 x = cu a 0 x ^ N := Units.ext (by
  rw [Units.val_pow_eq_pow_val, coe_cu, coe_cu, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [show uu (0 : InfinitePlace K → ℝ) τ = 0 by simp [uu]]
  exact complexCharacter_natMul_eq_pow _ _ (Units.ne_zero _))
theorem cu_unit_eq_exp (t) (u : (𝓞 K)ˣ) : (cu 0 t (integerUnitsToIdeles K u) : ℂ) = Complex.exp
    ((∑ w, t w * ((w.mult : ℝ) * Real.log (w (u : K))) : ℝ) * Complex.I) := by
  have e : ∀ τ : K →+* ℂ, chC ((0 : (K →+* ℂ) → ℤ) τ) (uu t τ) (embeddingComponent (integerUnitsToIdeles K u) τ : ℂ) = Complex.exp
      (((t (InfinitePlace.mk τ) * Real.log (InfinitePlace.mk τ (u : K)) : ℝ) : ℂ) * Complex.I) := fun τ => by
    rw [Loc.complexChar_eq_zpow_mul_exp _ _ (Units.ne_zero _), show (embeddingComponent (integerUnitsToIdeles K u) τ : ℂ) = τ (u : K) from embeddingComponent_ratI _ τ,
      InfinitePlace.apply]
    simp only [Pi.zero_apply, zpow_zero, one_mul, uu]
    congr 1; push_cast; ring
  have s := Finset.sum_comp (s := Finset.univ) (fun w : InfinitePlace K => t w * Real.log (w (u : K)))
    (InfinitePlace.mk (K := K))
  rw [Finset.image_univ_of_surjective fun w => ⟨_, w.mk_embedding⟩] at s
  rw [coe_cu, Finset.prod_congr rfl fun τ _ => e τ, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, s]
  congr 3
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]; ring
theorem coe_cu_iE_eq_chC (a : (K →+* ℂ) → ℤ) (t) (φ : K →+* ℂ) (z : ℂˣ) : (cu a t (iE φ z) : ℂ) =
    chC (a φ - a (conjugation₂ φ)) ((t (InfinitePlace.mk φ) : ℂ) * Complex.I) z := by
  have key : chC (a φ) (uu t φ) z * chC (a (conjugation₂ φ)) (uu t φ) (starRingEnd ℂ z) =
      chC (a φ - a (conjugation₂ φ)) ((t (InfinitePlace.mk φ) : ℂ) * Complex.I) z := by
    rw [Loc.chC_conj _ _ z.ne_zero, Loc.chC_mul _ _ _ _ z.ne_zero, ← sub_eq_add_neg]
    congr 1; simp only [uu]; push_cast; ring
  have one : ∀ τ : K →+* ℂ, chC (a τ) (uu t τ) ((1 : ℂˣ) : ℂ) = 1 := fun τ => (Loc.complexCharHom _ _).map_one
  rw [coe_cu, ← key]
  by_cases c : conjugation₂ φ = φ
  · rw [Finset.prod_eq_single φ (fun τ _ e => ?_) (by simp), embeddingComponent_iE, if_pos rfl, if_pos c.symm, c]
    · exact (Loc.complexCharHom _ _).map_mul _ _
    · rw [embeddingComponent_iE, if_neg e, if_neg (c.symm ▸ e), one_mul]; exact one τ
  · have m : uu t (conjugation₂ φ) = uu t φ := by simp only [uu, mk_embeddingConj]
    rw [Finset.prod_eq_mul φ (conjugation₂ φ) (Ne.symm c) (fun τ _ e => ?_) (by simp) (by simp), embeddingComponent_iE, embeddingComponent_iE,
      if_pos rfl, if_neg (Ne.symm c), if_neg c, if_pos rfl, mul_one, one_mul, m]
    · rfl
    · rw [embeddingComponent_iE, if_neg e.1, if_neg e.2, one_mul]; exact one τ
theorem exists_mu : ∃ (N : ℕ) (B : ℝ), 0 < N ∧ ∀ (a : (K →+* ℂ) → ℤ) (s : InfinitePlace K → ℝ),
    ∃ (χ : Hecke K) (t : InfinitePlace K → ℝ), (∀ x, ‖(χ.χ x : ℂ)‖ = 1) ∧ (∀ w, |t w - s w| ≤ B) ∧
      ∀ φ z, (χ.χ (iE φ z) : ℂ) = chC (N * (a φ - a (conjugation₂ φ))) ((t (InfinitePlace.mk φ) : ℂ) * Complex.I) z := by
  obtain ⟨B, hB⟩ := unit_bdd (K := K)
  refine ⟨Nat.card (torsion K), B, Nat.card_pos, fun a s => ?_⟩
  let N := Nat.card (torsion K)
  let k : (K →+* ℂ) → ℤ := fun τ => N * a τ
  let A : IdeleGroup₃ K →* ℂˣ := cu k s
  let h : (𝓞 K)ˣ →* ℂˣ := (A.comp (integerUnitsToIdeles K))⁻¹
  have hv : ∀ u, (h u : ℂ) = (A (integerUnitsToIdeles K u) : ℂ)⁻¹ := fun u => by
    show ((A (integerUnitsToIdeles K u))⁻¹ : ℂˣ).val = _
    rw [Units.val_inv_eq_inv_val]
  have hn : ∀ u, ‖(h u : ℂ)‖ = 1 := fun u => by rw [hv, norm_inv, norm_cu₂, inv_one]
  have ht : ∀ u ∈ torsion K, h u = 1 := fun u hu => by
    have e : integerUnitsToIdeles K u ^ N = 1 := by
      rw [← map_pow]
      have : (⟨u, hu⟩ : torsion K) ^ N = 1 := pow_card_eq_one'
      rw [show u ^ N = 1 from congrArg Subtype.val this, map_one]
    have e1 : A (integerUnitsToIdeles K u) = cu a 0 (integerUnitsToIdeles K u) ^ N * cu 0 s (integerUnitsToIdeles K u) := by
      rw [← cu_nsmul_eq_pow, ← infinityTypeChar_add]; simp [A, k]
    have e2 : cu 0 s (integerUnitsToIdeles K u) = 1 := Units.ext (by
      rw [cu_unit_eq_exp]
      simp [(NumberField.Units.mem_torsion K).1 hu])
    show (A (integerUnitsToIdeles K u))⁻¹ = 1
    rw [e1, e2, ← map_pow, e, map_one, one_mul, inv_one]
  obtain ⟨t', b1, b2⟩ := hB h hn ht
  let c : IdeleGroup₃ K →* ℂˣ := cu k (s + t')
  have ce : ∀ x, c x = A x * cu 0 t' x := fun x => by
    rw [← infinityTypeChar_add]; simp [c]
  have cu1 : ∀ u, c (integerUnitsToIdeles K u) = 1 := fun u => Units.ext (by
    rw [ce, Units.val_mul, cu_unit_eq_exp, ← b2, hv, mul_inv_cancel₀ (Units.ne_zero _)]; rfl)
  obtain ⟨χ, c1, c2, c3⟩ := extend_char (A := IdeleGroup₃ K) ((IntegralFiniteAdeleUnits K).comap (MonoidHom.snd _ _)) (principalIdele₂ K).range
    (isOpen_integralFiniteAdeleUnits.preimage continuous_snd) (c.comp (Subgroup.subtype _))
    ((continuous_cu₃ _ _).comp continuous_subtype_val) fun u ⟨a, ha⟩ => by
      have hu : (principalIdele₂ K a).2 ∈ IntegralFiniteAdeleUnits K := by rw [ha]; exact u.2
      obtain ⟨p, hp⟩ := LocalHarmonicAnalysis.Red.int_of (x := a.val) hu.1
      obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.Red.int_of (x := a⁻¹.val) hu.2
      have e : p * q = 1 := RingOfIntegers.ext (by simp [hp, hq])
      have e' : integerUnitsToIdeles K (Units.mkOfMulEqOne p q e) = u.1 := by
        rw [← ha]
        exact congrArg (principalIdele₂ K) (Units.ext hp)
      show c u.1 = 1
      rw [← e', cu1]
  have c4 : ∀ x : IdeleGroup₃ K, x.2 = 1 → χ x = c x := fun x hx => c3 ⟨x, show x.2 ∈ IntegralFiniteAdeleUnits K from hx ▸ one_mem _⟩
  refine ⟨⟨χ, c1, fun a => c2 _ ⟨a, rfl⟩⟩, s + t', fun x => ?_, fun w => ?_, fun φ z => ?_⟩
  · refine (Hecke.unitary_iff _).1 (Hecke.unitary_of _ ?_) x
    show ‖(χ (aI 1) : ℂ)‖ = 1
    rw [c4 _ rfl]
    exact norm_cu₂ _ _ _
  · simpa using b1 w
  · show (χ (iE φ z) : ℂ) = _
    rw [c4 _ (iE_snd_eq_one φ z), mul_sub]
    exact coe_cu_iE_eq_chC k (s + t') φ z
end EllipticTateModule.UnitaryHeckeCharacterCM.OppositeSignHeckeChars
end
end
section
open NumberField
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
open AutomorphicRepresentationsGL
theorem oppositeSignHeckeCharsExist₂ : T.OppositeSignHeckeCharsExist := by
  intro k _ φ T
  obtain ⟨N, B, N0, h⟩ := OppositeSignHeckeChars.exists_mu (K := k)
  obtain ⟨η, e1, e2⟩ := OppositeSignHeckeChars.exists_sgn k
  let v := InfinitePlace.mk φ
  let L : ℤ := ⌈|T|⌉
  let a : (k →+* ℂ) → ℤ := fun τ => if τ = φ then L else 0
  let S : ℝ := |T| + 2 * B
  obtain ⟨μ, t, u, tb, m⟩ := h a fun w => if w = v then S else 0
  let l : (k →+* ℂ) → ℤ := fun ψ => N * (a ψ - a (conjugation₂ ψ))
  have pμ : ∀ ψ, μ.cusp.parameterAtEmbedding ψ = {(l ψ, (t (InfinitePlace.mk ψ) : ℂ) * Complex.I)} := fun ψ =>
    Hecke.embeddingParam_cusp_eq LocalCoefficients.locInf μ ψ _ _ (m ψ)
  have nη : ∀ x, ‖(η.χ x : ℂ)‖ = 1 := fun x => (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, e1]; simp)
  refine ⟨μ, μ.hmul η, l, t, u, fun x => ?_, fun ψ => ⟨pμ ψ, ?_⟩, fun w => ?_, fun ψ hψ => ?_, fun hc => ?_,
    fun w hw => ?_⟩
  · show ‖((μ.χ x * η.χ x : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, u, nη, one_mul]
  · rw [pμ]
    refine Hecke.embeddingParam_cusp_eq LocalCoefficients.locInf _ ψ _ _ fun z => ?_
    show ((μ.χ (iE ψ z) * η.χ (iE ψ z) : ℂˣ) : ℂ) = _
    rw [OppositeSignHeckeChars.quadratic_hecke_iE_eq_one η e1, mul_one, m]
  · show (μ.re w (-1) : ℂ) = -((μ.re w (-1) * η.re w (-1) : ℂˣ) : ℂ)
    rw [e2]; simp
  · have : conjugation₂ ψ = ψ := ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 hψ)
    show (N : ℤ) * (a ψ - a (conjugation₂ ψ)) = 0
    rw [this]; simp
  · have c : conjugation₂ φ ≠ φ := fun e => hc (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 e))
    have l1 : |T| ≤ L := Int.le_ceil _
    have l0 : 0 ≤ L := by exact_mod_cast (abs_nonneg T).trans l1
    have e : l φ = N * L := by simp [l, a, c]
    have n1 : (1 : ℤ) ≤ N := by exact_mod_cast N0
    have : L ≤ l φ := by rw [e]; nlinarith
    have : (L : ℝ) ≤ l φ := by exact_mod_cast this
    linarith [le_abs_self T]
  · have b1 := tb w
    have b2 := abs_le.1 (tb v)
    rw [if_neg (show w ≠ v from hw), sub_zero] at b1
    replace b1 := abs_le.1 b1
    simp only [if_true] at b2
    rw [abs_sub_comm]
    have : |T| ≤ t v - t w := by simp only [S] at b2; linarith [b1.2, b2.1]
    exact (le_abs_self T).trans (this.trans (le_abs_self _))
end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
open NumberField Filter CharactersWithLocalConditions InfinitePlace
open ComplexEmbedding (conjugate)
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CMInducedInfinitesimalChar
open AutomorphicRepresentationsGL AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem gamma_factor_prod_eq (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (h : k ≤ k') {A' : Isob k'} {B : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uB : AutomorphicTensorProduct.Unit B)
    (hW : IsWeakAutomorphicInduction h A' B) : ∃ K : ℂ, K ≠ 0 ∧ ∀ χ : Hecke k, UH χ → ∃ (x y : Fin A'.toList.length → ℂ → ℂ)
      (x' y' : Fin B.toList.length → ℂ → ℂ), (∀ i, RankinSelbergTheory.Gam (A'.toList[i.1]).f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp (x i) (y i)) ∧
      (∀ j, RankinSelbergTheory.Gam (B.toList[j.1]).f χ.cusp (x' j) (y' j)) ∧
      MeromorphicEq (fun s => ∏ i, x i s / y i s) fun s => K * ∏ j, x' j s / y' j s := by
  obtain ⟨c, hc0, -, -, hinf⟩ := LG k _ _ (fam h A' uA') (fam (le_refl k) B uB) (eulerFactor_eventually_eq_of_isWeakInduction gl h uA' uB hW)
  have cf0 := finprod_ne hc0
  refine ⟨(∏ᶠ v, c v)⁻¹, inv_ne_zero cf0, fun χ uχ => ?_⟩
  have u1 : χ.cusp.Unitary := (Hecke.unitary_iff χ).2 uχ
  have ex1 := fun i : Fin A'.toList.length => gam_ex FE (A'.toList[i.1]) ((fam h A' uA' i).ua) _ (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm h u1)
  have ex2 := fun j : Fin B.toList.length => gam_ex FE (B.toList[j.1]) ((fam (le_refl k) B uB j).ua) _
    (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm (le_refl k) u1)
  choose x y hxy using ex1
  choose x' y' hxy' using ex2
  have id := hinf χ x y x' y' uχ hxy hxy'
  have mY : IsMeromorphicNowhereLocallyZero fun s => ∏ i, y i s := IsMeromorphicNowhereLocallyZero.prod _ fun i _ => meromorphic_of_gammaFactor₂ (hxy i)
  have mY' : IsMeromorphicNowhereLocallyZero fun s => ∏ j, y' j s := IsMeromorphicNowhereLocallyZero.prod _ fun j _ => meromorphic_of_gammaFactor₂ (hxy' j)
  refine ⟨x, y, x', y', fun i => ?_, fun j => ?_, ?_⟩
  · have := hxy i; rwa [Hecke.one_cusp_twist] at this
  · have := hxy' j; rwa [Hecke.one_cusp_twist, SupportCharacterSeparation.heckeCharCompNorm_refl] at this
  · show ∀ᶠ s in codiscrete ℂ, _ = _
    filter_upwards [mY.ne, mY'.ne] with s h1 h2
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_eq_iff h1]
    field_simp
    linear_combination id s
theorem comb {I J : Type} [Fintype I] [Fintype J] {x y p q X1 X2 : I → ℂ → ℂ} {x' y' p' q' Z : J → ℂ → ℂ} {C D : I → ℂ} {F : J → ℂ} {K : ℂ}
    (hK : K ≠ 0) (hC : ∀ i, C i ≠ 0) (hD : ∀ i, D i ≠ 0) (hF : ∀ j, F j ≠ 0)
    (E1 : ∀ i, MeromorphicEq (fun s => x i s / y i s) fun s => C i * X1 i s)
    (E2 : ∀ i, MeromorphicEq (fun s => p i s / q i s) fun s => D i * X2 i s)
    (E3 : ∀ j, MeromorphicEq (fun s => x' j s / y' j s * (p' j s / q' j s)) fun s => F j * Z j s)
    (e : MeromorphicEq (fun s => ∏ i, x i s / y i s) fun s => K * ∏ j, x' j s / y' j s)
    (e' : MeromorphicEq (fun s => ∏ i, p i s / q i s) fun s => K * ∏ j, p' j s / q' j s) :
    ∃ c : ℂ, c ≠ 0 ∧ MeromorphicEq (fun s => ∏ i, X1 i s * X2 i s) fun s => c * ∏ j, Z j s := by
  have L := (MeromorphicEq.prod Finset.univ fun i _ => E1 i).mul (MeromorphicEq.prod Finset.univ fun i _ => E2 i)
  have R := MeromorphicEq.prod Finset.univ fun j _ => E3 j
  have M := L.symm.trans ((e.mul e').trans (MeromorphicEq.of_eq (g := fun s => K * K * ∏ j, (x' j s / y' j s * (p' j s / q' j s))) fun s => by
    rw [Finset.prod_mul_distrib]; ring))
  have M2 := M.trans (MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => K * K)) R)
  have c0 : (∏ i, C i) * ∏ i, D i ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hC i)
    (Finset.prod_ne_zero_iff.2 fun i _ => hD i)
  refine ⟨((∏ i, C i) * ∏ i, D i)⁻¹ * (K * K * ∏ j, F j), mul_ne_zero (inv_ne_zero c0)
    (mul_ne_zero (mul_ne_zero hK hK) (Finset.prod_ne_zero_iff.2 fun j _ => hF j)), ?_⟩
  refine (MeromorphicEq.of_eq fun s => ?_).trans ((MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => ((∏ i, C i) * ∏ i, D i)⁻¹)) M2).trans (MeromorphicEq.of_eq fun s => ?_))
  · simp only [Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm, inv_mul_cancel_left₀ c0]
  · simp only [Finset.prod_mul_distrib]
    ring
theorem gr1 (A' : Isob k') (F G : CF k' → Multiset (ℤ × ℂ)) (s : ℂ) : gR (A'.bind fun a => F a + G a) s =
    ∏ i : Fin A'.toList.length, gR (F A'.toList[i.1]) s * gR (G A'.toList[i.1]) s := by
  rw [gammaQuotient_bind, ← prod_fam A' (fun a => gR (F a + G a) s)]
  simp only [gammaQuotient_add]
theorem gr2 (B : Isob k) (Z : CF k → Multiset (ℤ × ℂ)) (s : ℂ) :
    ∏ j : Fin B.toList.length, gR (Z B.toList[j.1]) s = gR (B.bind Z) s := by
  rw [gammaQuotient_bind, prod_fam B (fun b => gR (Z b) s)]
theorem gamma_identity_sign_twists (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (hR : T.SignTwistGammaProduct) [IsTotallyComplex k'] (h : k ≤ k')
    {A' : Isob k'} {B : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uB : AutomorphicTensorProduct.Unit B) (hW : IsWeakAutomorphicInduction h A' B) (μ μ' : Hecke k) (u : UH μ) (u' : UH μ')
    (hp : ∀ ψ, μ'.cusp.parameterAtEmbedding ψ = μ.cusp.parameterAtEmbedding ψ) (hs : ∀ w, (μ.re w (-1) : ℂ) = -(μ'.re w (-1) : ℂ)) :
    ∃ C : ℂ, C ≠ 0 ∧ MeromorphicEq (gR (A'.bind fun a => Xpc a.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp + Xpc a.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ').cusp))
      fun s => C * gR (B.bind fun b => ArchimedeanTwistCharacters b.f μ.cusp) s := by
  obtain ⟨K, hK, H⟩ := gamma_factor_prod_eq LG gl FE h uA' uB hW
  obtain ⟨x, y, x', y', g1, g2, e⟩ := H μ u
  obtain ⟨p, q, p', q', f1, f2, e'⟩ := H μ' u'
  have I := LocalHarmonicAnalysis.locAll.2.1
  have uμ : μ.cusp.Unitary := (Hecke.unitary_iff μ).2 u
  have uμ' : μ'.cusp.Unitary := (Hecke.unitary_iff μ').2 u'
  have a1 := fun i : Fin A'.toList.length => gammaFactor_eq_const_mul_gammaQuotient I G (k := k') (A'.toList[i.1]).f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp (A'.toList[i.1]).2
    ((fam h A' uA' i).ua) (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm h uμ) (g1 i)
  have a2 := fun i : Fin A'.toList.length => gammaFactor_eq_const_mul_gammaQuotient I G (k := k') (A'.toList[i.1]).f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ').cusp (A'.toList[i.1]).2
    ((fam h A' uA' i).ua) (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm h uμ') (f1 i)
  have b1 := fun j : Fin B.toList.length => hR G k _ (B.toList[j.1]).f μ μ' (x' j) (y' j) (p' j) (q' j) (B.toList[j.1]).2
    ((fam (le_refl k) B uB j).ua) u u' hp hs (g2 j) (f2 j)
  choose C hC E1 using a1
  choose D hD E2 using a2
  choose F hF E3 using b1
  obtain ⟨c, c0, E⟩ := comb hK hC hD hF E1 E2 E3 e e'
  exact ⟨c, c0, (MeromorphicEq.of_eq (gr1 A' (fun a => Xpc a.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp) (fun a => Xpc a.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ').cusp))).trans
    (E.trans (MeromorphicEq.of_eq fun s => congrArg (c * ·) (gr2 B (fun b => ArchimedeanTwistCharacters b.f μ.cusp) s)))⟩
end EllipticTateModule.UnitaryHeckeCharacterCM.CMInducedInfinitesimalChar
end
end
section
open NumberField Filter CharactersWithLocalConditions InfinitePlace
open ComplexEmbedding (conjugate)
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CMInducedInfinitesimalChar
open AutomorphicRepresentationsGL AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar
theorem fib_mk {K : Type} [Field K] [NumberField K] (φ : K →+* ℂ) :
    Finset.univ.filter (fun ψ : K →+* ℂ => InfinitePlace.mk ψ = InfinitePlace.mk φ) = {φ, conjugate φ} := by
  ext ψ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, InfinitePlace.mk_eq_iff]
  have cc : ∀ ψ : K →+* ℂ, conjugate (conjugate ψ) = ψ := fun ψ => embeddingConj_embeddingConj ψ
  constructor
  · rintro (h | h)
    · exact .inl h
    · right; rw [← h, cc]
  · rintro (h | h)
    · exact .inl h
    · right; rw [h, cc]
theorem sum_emb {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {M : Type} [AddCommMonoid M] (F : (K →+* ℂ) → M) :
    ∑ φ, F φ = ∑ w : CP K, (F w.1.embedding + F (conjugate w.1.embedding)) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun φ => InfinitePlace.mk φ) F,
    ← Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun w => IsTotallyComplex.isComplex w))
      (fun w : CP K => ∑ i with InfinitePlace.mk i = w.1, F i) _ fun w => rfl]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e := fib_mk w.1.embedding
  rw [mk_embedding] at e
  rw [e]
  exact Finset.sum_pair (fun h => embeddingConj_complex_ne w h.symm)
theorem sum_filt {ι : Type} (s : Finset ι) (F : ι → Multiset ℂ) (P : ι → Prop) (p : ℂ → Prop) (h : ∀ i ∈ s, ∀ y ∈ F i, p y ↔ P i) :
    (∑ i ∈ s, F i).filter p = ∑ i ∈ s.filter P, F i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.filter_add, ih fun i hi => h i (Finset.mem_insert_of_mem hi), Finset.filter_insert]
    by_cases pa : P a
    · rw [if_pos pa, Finset.sum_insert (by simp [ha]),
        Multiset.filter_eq_self.2 fun y hy => (h a (Finset.mem_insert_self _ _) y hy).2 pa]
    · rw [if_neg pa, Multiset.filter_eq_nil.2 fun y hy c => pa ((h a (Finset.mem_insert_self _ _) y hy).1 c), zero_add]
theorem sep_sum {ι : Type} [Fintype ι] {F G : ι → Multiset ℂ} (P : ι → Prop) (p : ℂ → Prop) (hF : ∀ i, ∀ y ∈ F i, p y ↔ P i)
    (hG : ∀ i, ∀ y ∈ G i, p y ↔ P i) (e : ∑ i, F i = ∑ i, G i) :
    ∑ i with P i, F i = ∑ i with P i, G i := by
  rw [← sum_filt _ F P p fun i _ => hF i, ← sum_filt _ G P p fun i _ => hG i, e]
theorem nsmul2_cancel {X Y : Multiset ℂ} (h : X + X = Y + Y) : X = Y := by
  ext y
  have := congrArg (Multiset.count y) h
  simp only [Multiset.count_add] at this
  omega
theorem bd (W : Multiset (ℤ × ℂ)) : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ W, |x.2.im| < R ∧ (x.1.natAbs : ℝ) < R := by
  induction W using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | cons a W ih =>
    obtain ⟨R, h0, h⟩ := ih
    have p1 := abs_nonneg a.2.im
    have p2 : (0 : ℝ) ≤ a.1.natAbs := Nat.cast_nonneg _
    refine ⟨R + |a.2.im| + a.1.natAbs + 1, by positivity, fun x hx => ?_⟩
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · constructor <;> linarith
    · have := h x hx
      constructor <;> linarith [this.1, this.2]
theorem real_fin {Z : Multiset (SymmetricPowerDeduction.RI × ℝ)} (hZ : ∀ a ∈ Z, |a.2| < 1 / 2) (h : (restrictRealParameterToComplex Z).map yv = {1 / 2, 1 / 2}) :
    pz (restrictRealParameterToComplex Z) = {1 / 2, -1 / 2} := by
  have key : ∀ a ∈ Z, a = (.inr (1, 0), 0) := fun a ha => by
    have hb := abs_lt.1 (hZ a ha)
    obtain ⟨c, x⟩ := a
    have hsub : restrictRealParameterToComplex {(c, x)} ≤ restrictRealParameterToComplex Z := by
      obtain ⟨Z', rfl⟩ := Multiset.exists_cons_of_mem ha
      simp only [restrictRealParameterToComplex, Multiset.cons_bind, Multiset.singleton_bind]
      exact Multiset.le_add_right _ _
    have mem : ∀ y ∈ restrictRealParameterToComplex {(c, x)}, yv y = 1 / 2 := fun y hy => by
      have := Multiset.mem_map_of_mem yv (Multiset.mem_of_le hsub hy)
      rw [h] at this
      simpa using this
    rcases c with c | c
    · have := mem (0, x + c.2 * Complex.I) (by simp [restrictRealParameterToComplex])
      have := congrArg Complex.re this
      simp [yv] at this
      simp only at hb
      linarith [hb.2]
    · have e := mem (((c.1 : ℕ) : ℤ), x + c.2 * Complex.I) (by simp [restrictRealParameterToComplex])
      have e1 := congrArg Complex.re e
      have e2 := congrArg Complex.im e
      simp [yv] at e1 e2
      simp only at hb
      have c1 : (1 : ℝ) ≤ (c.1 : ℕ) := by exact_mod_cast c.1.pos
      have c2 : ((c.1 : ℕ) : ℝ) < 2 := by linarith [hb.1]
      have c3 : (c.1 : ℕ) = 1 := by
        have : (c.1 : ℕ) < 2 := by exact_mod_cast c2
        have := c.1.pos
        omega
      have c4 : c.1 = 1 := PNat.coe_eq_one_iff.1 c3
      rw [c3] at e1
      have x0 : x = 0 := by push_cast at e1; linarith
      obtain ⟨c', t⟩ := c
      simp only at c4 e2
      subst c4 x0 e2
      rfl
  have cd : Multiset.card (restrictRealParameterToComplex Z) = 2 * Multiset.card Z := by
    have : Z = Multiset.replicate (Multiset.card Z) (.inr (1, 0), 0) := Multiset.eq_replicate_card.2 key
    rw [this]
    generalize Multiset.card Z = m
    induction m with
    | zero => simp [restrictRealParameterToComplex]
    | succ m ih =>
      simp only [Multiset.replicate_succ, restrictRealParameterToComplex, Multiset.cons_bind, Multiset.card_add, Multiset.card_replicate] at ih ⊢
      simp at ih ⊢
      omega
  have c2 := congrArg Multiset.card h
  simp only [Multiset.card_map, cd] at c2
  have c1 : Multiset.card Z = 1 := by simpa using c2
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 c1
  rw [key a (Multiset.mem_singleton_self _)]
  simp [pz, restrictRealParameterToComplex]
theorem yv_neg_fst_eq (x : ℤ × ℂ) : yv (-x.1, x.2) = yv x := by simp [yv]
theorem map_sum' {ι α β : Type} (s : Finset ι) (F : ι → Multiset α) (f : α → β) : (∑ i ∈ s, F i).map f = ∑ i ∈ s, (F i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) F s
theorem parE_conjugate {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (φ : K →+* ℂ) (hr : ¬ (InfinitePlace.mk φ).IsReal) :
    π.parameterAtEmbedding (conjugate φ) = negateWeights₃ (π.parameterAtEmbedding φ) := by
  have hm : InfinitePlace.mk (conjugate φ) = InfinitePlace.mk φ := mk_conjugate_eq φ
  have cw : (InfinitePlace.mk φ).IsComplex := not_isReal_iff_isComplex.1 hr
  have hc : conjugate φ ≠ φ := fun e => hr (isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 e))
  rw [embeddingParam_eq_ite₂ π φ ⟨_, cw⟩ rfl, embeddingParam_eq_ite₂ π (conjugate φ) ⟨_, cw⟩ hm]
  rcases embedding_mk_eq φ with e | e
  · rw [if_pos (show φ = (InfinitePlace.mk φ).embedding from e.symm),
      if_neg (show ¬ conjugate φ = (InfinitePlace.mk φ).embedding by rw [e]; exact hc)]
  · rw [if_pos (show conjugate φ = (InfinitePlace.mk φ).embedding from e.symm),
      if_neg (show ¬ φ = (InfinitePlace.mk φ).embedding by rw [e]; exact fun h => hc h.symm), negMultiset_negMultiset]
theorem map_yv_Xpc_add_Xpc_eq_map_yv_Yt {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ} (π : Cusp K (Fin n)) (χ : Cusp K (Fin 1)) :
    (Xpc π χ + Xpc π χ).map yv = (ArchimedeanTwistCharacters π χ).map yv := by
  have hr : ∀ w : CP K, ¬ (InfinitePlace.mk w.1.embedding).IsReal := fun w => by
    rw [mk_embedding]; exact not_isReal_iff_isComplex.2 w.2
  rw [ArchimedeanTwistCharacters, sum_emb, Xpc, ← Finset.sum_add_distrib, map_sum', map_sum']
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [parE_conjugate π _ (hr w), parE_conjugate χ _ (hr w), embeddingParam_embedding₂, embeddingParam_embedding₂, Multiset.map_add, Multiset.map_add]
  congr 1
  simp only [negateWeights₃, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun x _ => Multiset.map_congr rfl fun y _ => ?_
  simp only [yv]
  rw [show -x.1 + -y.1 = -(x.1 + y.1) by ring, Int.natAbs_neg]
end EllipticTateModule.UnitaryHeckeCharacterCM.CMInducedInfinitesimalChar
end
end
section
open NumberField
open scoped Classical
noncomputable section
namespace EllipticTateModule.CMCurveEulerFactors
open AutomorphicRepresentationsGL (Cusp Hecke HeckeM ms)
open AutomorphicTensorProduct (Isob)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K]

theorem eul_eq {n : ℕ} (α : Fin n → ℂ) (x : ℂ) :
    RankinSelbergTheory.eul α (fun _ : Fin 1 => (1 : ℂ)) x = ((ms α).map fun a => 1 - a * x).prod := by
  simp only [RankinSelbergTheory.eul, ms, Fin.prod_univ_one, mul_one, Multiset.map_map]
  rfl

theorem one_mem (hP : RankinSelbergTheory.Part) (hG : BaseChangeAndInduction.Glob) (S : Finset (AutomorphicTensorProduct.Pl K)) (π : AutomorphicTensorProduct.CF K) (hu : π.f.Unitary)
    (hd : ∀ t, ¬ RankinSelbergTheory.Du π.f (Hecke.one K).cusp t) (hs : ∀ v ∉ S, (π.f.loc v).Sph) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : {v // v ∉ S} =>
      ((AutomorphicTensorProduct.sat (π.f.loc v.1)).map fun α => 1 - α * (SymplecticTransfer.qv v.1 : ℂ) ^ (1 / 2 - s)).prod⁻¹) (L s) := by
  have hα : ∀ v, v ∉ S → ∃ α, HeckeM (π.f.loc v) α ∧ AutomorphicTensorProduct.sat (π.f.loc v) = ms α := fun v hv =>
    ((hG K π.rk π.f v π.2).2.2.2.2.2.2.2.2.2.1 (hs v hv)).1
  choose! α hα using hα
  obtain ⟨L, dL, -, hL, -⟩ := (hP K π.rk 1 π.f (Hecke.one K).cusp S α (fun _ _ => 1) π.2 one_pos hu AutomorphicTensorProduct.one_unit
    (fun v hv => (hα v hv).1) (fun v _ => AutomorphicTensorProduct.one_hecke hG v)).1 hd
  refine ⟨fun s => L (s - 1 / 2), dL.comp (differentiable_id.sub_const _), fun s hs' => ?_⟩
  have h1 : 1 < (s - 1 / 2).re := by norm_num; linarith
  convert hL _ h1 using 2 with v
  rw [(hα v.1 v.2).2, eul_eq, neg_sub]

theorem main (hP : RankinSelbergTheory.Part) (hG : BaseChangeAndInduction.Glob) (S : Finset (AutomorphicTensorProduct.Pl K)) (A : Isob K) : AutomorphicTensorProduct.Unit A →
    (∀ π ∈ A, ∀ t, ¬ RankinSelbergTheory.Du π.f (Hecke.one K).cusp t) → (∀ v ∉ S, AutomorphicTensorProduct.SphI A v) →
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : {v // v ∉ S} =>
      ((AutomorphicTensorProduct.satI A v.1).map fun α => 1 - α * (SymplecticTransfer.qv v.1 : ℂ) ^ (1 / 2 - s)).prod⁻¹) (L s) := by
  induction A using Multiset.induction_on with
  | empty => intro _ _ _; exact ⟨fun _ => 1, differentiable_const _, fun s _ => by simp [AutomorphicTensorProduct.satI]⟩
  | cons π A ih =>
    intro hu hd hs
    have m : π ∈ π ::ₘ A := Multiset.mem_cons.2 (Or.inl rfl)
    obtain ⟨L, dL, hL⟩ := ih (fun p hp => hu p (Multiset.mem_cons_of_mem hp))
      (fun p hp => hd p (Multiset.mem_cons_of_mem hp)) (fun v hv p hp => hs v hv p (Multiset.mem_cons_of_mem hp))
    obtain ⟨M, dM, hM⟩ := one_mem hP hG S π (hu π m) (hd π m) (fun v hv => hs v hv π m)
    refine ⟨fun s => M s * L s, dM.mul dL, fun s h => ?_⟩
    convert (hM s h).mul (hL s h) using 1
    funext v
    simp only [AutomorphicTensorProduct.satI, Multiset.cons_bind, Multiset.map_add, Multiset.prod_add, mul_inv]

end EllipticTateModule.CMCurveEulerFactors
end
end
section
noncomputable section
namespace EllipticTateModule

theorem UnitaryHeckeCharacterCM.partialLFunction_entire (hP : RankinSelbergTheory.Part) (hG : BaseChangeAndInduction.Glob) : UnitaryHeckeCharacterCM.T.PartialLFunctionEntire := fun _ _ A S hu hd hs =>
  CMCurveEulerFactors.main hP hG S A hu hd hs

end EllipticTateModule
end
end
