import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
section

open scoped TensorProduct Matrix Classical
open Ideal

namespace PadicHodge.T
variable (p : ℕ) [Fact p.Prime]

def Tate : Prop := ∀ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) → ∀ x : ℂ_[p],
  ((∀ g ∈ H, σC g x = x) → ∃ a : Qp p, (∀ g ∈ H, g a = a) ∧ x = a) ∧
  ∀ i : ℤ, i ≠ 0 → (∀ g ∈ H, σC g x = (((epsL g ^ i : (Qp p)ˣ) : Qp p) : ℂ_[p]) * x) → x = 0

structure TiltProperties : Prop where
  mul : ∀ x y : Fl p, nF (x * y) = nF x * nF y
  add : ∀ x y : Fl p, nF (x + y) ≤ max (nF x) (nF y)
  neg : ∀ x : Fl p, nF (-x) = nF x
  zero : ∀ x : Fl p, nF x = 0 ↔ x = 0
  dvd : ∀ x y : Fl p, x ∣ y ↔ nF y ≤ nF x
  coeff : ∀ x y : Fl p, PreTilt.coeff 0 x = PreTilt.coeff 0 y ↔ nF (x - y) ≤ ‖(p : ℂ_[p])‖
  surj : ∀ a : PadicComplexIntegers₃ p, ∃ x : Fl p, x.untilt = a
  pb : (pb p).untilt = p
  kum : ∀ g : Γ p, σF g (PadicHodge.pb p) = kummerCocycle₃ g * PadicHodge.pb p ∧ (kummerCocycle₃ g).untilt = 1
  ep : (ep p ^ p).untilt = 1 ∧ (ep p).untilt ≠ 1
  epsilonValuation : ∀ e : Fl p, (e ^ p).untilt = 1 → e.untilt ≠ 1 → nF (e - 1) ^ (p - 1) = ‖(p : ℂ_[p])‖
  existsEpsilonPow : ∀ e : Fl p, e.untilt = 1 → ∃ a : ℤ_[p], ∀ k : ℕ,
    PadicHodge.pb p ^ k ∣ e - (PadicHodge.ep p ^ p) ^ (PadicInt.toZModPow k a).val
  epsilonGaloisAction : ∀ (g : Γ p) (k : ℕ), PadicHodge.pb p ^ k ∣ σF g (PadicHodge.ep p ^ p) - (PadicHodge.ep p ^ p) ^
    (PadicInt.toZModPow k (cyclotomicCharacter (Qp p) p g.toRingEquiv).val).val
  complete : IsAdicComplete (span {PadicHodge.pb p}) (Fl p)
  root : ∀ P : Polynomial (Fl p), P.Monic → 0 < P.natDegree → ∃ x, P.IsRoot x
  pi0 : IsResidueProjection (pi0 p)
  pi0_fix : ∀ (x : Fl p) (n : ℕ), 0 < n → x ^ p ^ n = x →
    PadicHodge.pi0 p x = x ∧ Smooth (fun g => σF g) x
  pi0_σ : ∀ (g : Γ p) x, PadicHodge.pi0 p (σF g x) = σF g (PadicHodge.pi0 p x)
  cont : ∀ (x : Fl p) (k : ℕ), ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, PadicHodge.pb p ^ k ∣ σF g x - x

structure Ai : Prop where
  surj : Function.Surjective (θ p)
  θ_alg : ∀ a : ℤ_[p], (θ p (algebraMap _ _ a) : ℂ_[p]) = algebraMap _ _ a
  ker : RingHom.ker (θ p) = span {xi p}
  gen : ∀ a, θ p a = 0 → nF (a.coeff 0) = ‖(p : ℂ_[p])‖ → Associated a (xi p)
  mu : Associated (mu p) (mu1 p * xi p)
  mu' : ∀ e : Fl p, (e ^ p).untilt = 1 → e.untilt ≠ 1 → Associated (tm e - 1) (mu1 p)
  J : J0 p = span {(p : Ainf p), tm (pb p)}
  complete : IsAdicComplete (J0 p) (Ainf p)
  unit : ∀ a : Ainf p, IsUnit a ↔ IsUnit (a.coeff 0)
  reg : ∀ a b : Ainf p, a.coeff 0 ≠ 0 → a ∣ p * b → a ∣ b
  closed : ∀ a b : Ainf p, a.coeff 0 ≠ 0 → (∀ k, b ∈ span {a} ⊔ J0 p ^ k) → a ∣ b
  pow : ∀ k κ, J0 p ^ (k + κ) ≤ span {(p : Ainf p) ^ k, xi p ^ κ}
  cont : ∀ (a : Ainf p) (k : ℕ), ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, σA g a - a ∈ J0 p ^ k
  fix : ∀ a : Ainf p, φA a = a → ∃ z : ℤ_[p], a = algebraMap _ _ z
  fixW : ∀ a : WittVectorsOfTilt p, φW a = a → ∃ z : ℤ_[p], a = algebraMap _ _ z
  pi : ∀ a ∈ J0 p, piA p a ∈ J0 p
  step1 : ∀ a : Ainf p, (∀ m, θ p (φA^[m] a) = 0) → PadicHodge.mu p ∣ a

section
variable (A : Type) [CommRing A] [Algebra ℤ_[p] A]
structure IsCoord {I : Type} (e : I → A) (c : AinfWithCoefficients p A →+ I → Ainf p) : Prop where
  inj : Function.Injective c
  lin : ∀ b r i, c (iR p A b * r) i = b * c r i
  mor : ∀ m : Mor p A A, m.x = AlgHom.id _ _ → ∀ r i, c (m.R r) i = m.f (c r i)
  null : ∀ r k, {i | c r i ∉ J0 p ^ k}.Finite
  surj : ∀ b : I → Ainf p, (∀ k, {i | b i ∉ J0 p ^ k}.Finite) → ∃ r, c r = b
  base : ∀ i, c (aR p A (e i)) = Pi.single i 1
  coef : ∀ r, (∀ i, ∃ z : ℤ_[p], c r i = algebraMap _ _ z) ↔ ∃ a, r = aR p A a
  mem : ∀ r k, r ∈ (J0 p).map (iR p A) ^ k ↔ ∀ i, c r i ∈ J0 p ^ k
structure IsCoordW (ϖ : A) {I : Type} (c : AinfWithCoefficients p A →+ I → Fl p) : Prop where
  ker : ∀ r, c r = 0 ↔ aR p A ϖ ∣ r
  lin : ∀ b r i, c (iR p A b * r) i = b.coeff 0 * c r i
  phi : ∀ r i, c ((mφ p A).R r) i = c r i ^ p
  null : ∀ r k, {i | ¬ pb p ^ k ∣ c r i}.Finite
  surj : ∀ b : I → Fl p, (∀ k, {i | ¬ pb p ^ k ∣ b i}.Finite) → ∃ r, c r = b
  coef : ∀ r, (∀ i, c r i ^ p = c r i) → ∃ a, aR p A ϖ ∣ r - aR p A a
structure CoordA : Prop where
  ex : ∃ (I : Type) (e : I → A) (c : AinfWithCoefficients p A →+ I → Ainf p), IsCoord p A e c
  exW : ∀ ϖ : A, ϖ ∣ p → (∃ k, (p : A) ∣ ϖ ^ k) → ∃ (I : Type) (c : AinfWithCoefficients p A →+ I → Fl p), IsCoordW p A ϖ c
  complete : IsAdicComplete ((J0 p).map (iR p A)) (AinfWithCoefficients p A)
  dense : ∀ (r : AinfWithCoefficients p A) k, ∃ x : A ⊗[ℤ_[p]] Ainf p, r - algebraMap _ _ x ∈ (J0 p).map (iR p A) ^ k
  inj : Function.Injective (aR p A)
  alg : ∀ z : ℤ_[p], aR p A (algebraMap _ _ z) = iR p A (algebraMap _ _ z)

structure AmaxCoefficientProperties : Prop where
  tf : ∀ z : AmaxWithCoefficients p A, (p : AmaxWithCoefficients p A) * z = 0 → z = 0
  complete : IsAdicComplete (span {(p : AmaxWithCoefficients p A)}) (AmaxWithCoefficients p A)
  dense : ∀ (z : AmaxWithCoefficients p A) k, ∃ y : M0 p A, (p : AmaxWithCoefficients p A) ^ k ∣ z - algebraMap _ _ y
  inj : Function.Injective (rB p A)
  small : ∀ x, nF x < 1 → ∃ N, IsPowMultipleOfAmax p A 1 (rB p A (iR p A (tm x)) ^ N)
  frobenius_xi_eq_p_mul_unit : ∃ u : (AmaxWithCoefficients p A)ˣ, algebraMap (AinfWithCoefficients p A) (AmaxWithCoefficients p A) (iR p A (φA (xi p))) = p * u
  t_nzd : tB p A ∈ nonZeroDivisors (BmaxPlusWithCoefficients p A)
  t_phi : (mφ p A).B (tB p A) = p * tB p A
  t_σ : ∀ g, (mσ A g).B (tB p A) = rB p A (iR p A (algebraMap ℤ_[p] _
    (cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ))) * tB p A
  t_mu : Associated (tB p A) (rB p A (iR p A (mu p)))
  t_set : ∀ y ∈ muSet p, Associated (tB p A) (rB p A (iR p A y))
  cont : ∀ (z : AmaxWithCoefficients p A) k, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧
    ∀ g ∈ U, (p : AmaxWithCoefficients p A) ^ k ∣ (mσ A g).M z - z
  fs3 : ∀ j, ∃ c, ∀ a m, IsPowMultipleOfAmax p A (m + c) (tB p A ^ j * rB p A (aR p A a)) → (p : A) ^ m ∣ a
structure DeRhamRingEmbedding : Prop where
  iota : ∃ ι : BmaxPlusWithCoefficients p A →+* BdRPlusWithCoefficients p A, IsIota p A ι ∧ ⇑ι = iota p A
  iota_inj : Function.Injective (PadicHodge.iota p A)
  iota_σ : ∀ g y, PadicHodge.iota p A ((mσ A g).B y) = gD A g (PadicHodge.iota p A y)
  iota_t : Associated (PadicHodge.iota p A (tB p A)) (xiD p A)
  p_unit : IsUnit (p : BdRPlusWithCoefficients p A)
  mu1 : IsUnit (coeffAinfToBdRPlus p A (iR p A (mu1 p)))
  nzd : xiD p A ∈ nonZeroDivisors (BdRPlusWithCoefficients p A)
  complete : IsAdicComplete (span {xiD p A}) (BdRPlusWithCoefficients p A)
  bdd : ∀ κ y, ∃ c, IsSmallInDeRham p A κ 0 ((p : BdRPlusWithCoefficients p A) ^ c * y)
  sep : ∀ κ y, (∀ m, IsSmallInDeRham p A κ m y) → xiD p A ^ κ ∣ y
  inv : ∀ κ y, 0 < κ → IsSmallInDeRham p A κ 1 y → ∃ y', IsSmallInDeRham p A κ 1 y' ∧ (1 + y) * (1 + y') = 1
  int : ∀ r, xiD p A ∣ coeffAinfToBdRPlus p A r → iR p A (xi p) ∣ r
structure FundamentalExactSequence : Prop where
  fs1 : ∀ h, ∃ c, ∀ r : AinfWithCoefficients p A, ∃ x : BmaxPlusWithCoefficients p A, IsPowMultipleOfAmax p A 0 ((p : BmaxPlusWithCoefficients p A) ^ c * x) ∧
    (mφ p A).B x = (p : BmaxPlusWithCoefficients p A) ^ h * x ∧ xiD p A ^ h ∣ iota p A x - coeffAinfToBdRPlus p A r
  fs2 : ∀ j x, (mφ p A).B x = (p : BmaxPlusWithCoefficients p A) ^ j * x → xiD p A ^ j ∣ iota p A x →
    ∃ a c, (p : BmaxPlusWithCoefficients p A) ^ c * x = tB p A ^ j * rB p A (aR p A a)
  fs4 : ∀ x, (∀ m, xiD p A ∣ iota p A (((mφ p A).B)^[m + 1] x)) → tB p A ∣ (mφ p A).B x
end

def Coord : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → CoordA p A
def Max : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → AmaxCoefficientProperties p A
def DRs : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → DeRhamRingEmbedding p A
def FundamentalExactSequenceAllCoeffs : Prop := ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → FundamentalExactSequence p A
structure Nat : Prop where
  iota_x : ∀ (A A' : Type) [CommRing A] [Algebra ℤ_[p] A] [CommRing A'] [Algebra ℤ_[p] A']
    (x : A →ₐ[ℤ_[p]] A'), Coef p A → Coef p A' → ∀ y, iota p A' ((mx x).B y) = xD x (iota p A y)
  fin : ∀ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E → Coef p (OE E) ∧
    Function.Bijective (algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))) ∧ ∃ ϖ, IsUnif E ϖ

structure BdRPlusProperties : Prop where
  alg : ∃ f : Qp p →+* BdRPlus p, IsAlg f ∧ ⇑f = algClosureToBdRPlus p
  alg_σ : ∀ g a, σDp g (algClosureToBdRPlus p a) = algClosureToBdRPlus p (g a)
  th_σ : ∀ g x, thD p (σDp g x) = σC g (thD p x)
  th_a : ∀ a, thD p (aD p a) = θ p a
  surj : Function.Surjective (thD p)
  ker : RingHom.ker (thD p) = span {aD p (xi p)}
  dom : ∃ _ : IsDomain (BdRPlus p), IsDiscreteValuationRing (BdRPlus p) ∧ Irreducible (aD p (xi p))
  complete : IsAdicComplete (span {aD p (xi p)}) (BdRPlus p)
  loc : IsLocalization.Away (aD p (xi p)) (BdR p)
  σ_mul : (∀ x, σDp (1 : Γ p) x = x) ∧ ∀ (g h : Γ p) x, σDp (g * h) x = σDp g (σDp h x)
  t : ∃ t : BdRPlus p, Associated t (aD p (xi p)) ∧ (∀ g, σDp g t = algClosureToBdRPlus p (epsL g) * t) ∧
    ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → jD p A t = iota p A (tB p A)
  dens : ∀ (x : BdRPlus p) κ m, ∃ a r d,
    x - algClosureToBdRPlus p a = (p : BdRPlus p) ^ m * aD p r + aD p (xi p) ^ κ * d
structure Cmp : Prop where
  idem : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E], IsIdem E (eS E)
  bij : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E],
    Function.Bijective fun b : Sg E → BdRPlus p => ∑ σ, eS E σ * jD p _ (b σ)
  fix : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (g : Γ p) (σ : Sg E), (∀ a, g (σ a) = σ a) →
    gD _ g (eS E σ) = eS E σ
  ext : ∀ (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') σ,
    xD (inc h) (eS E σ) = ∑ σ' : Sg E',
      if σ'.comp (IntermediateField.inclusion h) = σ then eS E' σ' else 0
  jσ : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] g b, gD A g (jD p A b) = jD p A (σDp g b)
  dens : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], Coef p A → ∀ (y : BdRPlusWithCoefficients p A) κ m,
    ∃ y', Smooth (fun g => gD A g) y' ∧ IsSmallInDeRham p A κ m (y' - y)
def Core : Prop := ∀ (n c : ℕ) (H : Subgroup (Γ p)) (P Q : Matrix (Fin n) (Fin n) (BdRPlus p)),
  IsOpen (H : Set (Γ p)) → P * Q = aD p (xi p) ^ c • (1 : Matrix _ _ _) →
  (∀ g ∈ H, ∃ r : GL (Fin n) (BdRPlus p), r.val * P.map (σDp g) = P) →
  ∃ (γ : GL (Fin n) (Qp p)) (M : GL (Fin n) (BdRPlus p)) (lam : Fin n → ℕ), Antitone lam ∧
    (∀ g ∈ H, γ.val.map g = γ.val) ∧
    P * γ.val.map (algClosureToBdRPlus p) = M.val * Matrix.diagonal fun l => aD p (xi p) ^ lam l

def CrysMax : Prop := ∀ (n : ℕ) (E : PadicCoeffField p) (H : Subgroup (Γ p)) (ρ : Γ p → GL (Fin n) (OE E)),
  FiniteDimensional ℚ_[p] E → IsRepL H (toL ρ) → (Crys H (toL ρ) ↔
    ∃ (E' : PadicCoeffField p) (h : E ≤ E') (P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E'))) (c d : ℕ),
      FiniteDimensional ℚ_[p] E' ∧ P * Q = tB p (OE E') ^ c • (1 : Matrix (Fin n) (Fin n) _) ∧ ∀ g ∈ H,
        (ρ g).val.map ((rB p _).comp ((aR p _).comp (inc h).toRingHom)) * P.map (mσ _ g).B =
          rB p (OE E') (iR p _ (algebraMap ℤ_[p] _
            (cyclotomicCharacter (Qp p) p g.toRingEquiv).val)) ^ d • P)
def Real : Prop := ∀ (n : ℕ) (E E' : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (h : E ≤ E')
  (lam : Sg E → Fin n → ℕ) (δ : Dat lam (inc h)) H ρ, FiniteDimensional ℚ_[p] E' → GalOn δ H ρ →
  Crys H (toL ρ) ∧ DeR H (toL ρ) ∧ ∀ (γ : Γ p) (σ : Sg E), (∀ a : E, γ (σ a) = a) →
    HasHT H (toL ρ) γ (Finset.univ.val.map fun l => (lam σ l : ℤ))

end PadicHodge.T
end
section

open Polynomial
namespace PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem coeff_prod_le (r : ℝ) (hr : 0 ≤ r) (s : Multiset (Qp p)) (hs : ∀ b ∈ s, ‖b‖ ≤ r) (k : ℕ) :
    ‖((s.map fun b => X - C b).prod).coeff k‖ * r ^ k ≤ r ^ s.card := by
  induction s using Multiset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | cons a s ih =>
    have ih := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have ha := hs a (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, sub_mul, coeff_sub, coeff_C_mul]
    have h2 : ‖a * ((s.map fun b => X - C b).prod).coeff k‖ * r ^ k ≤ r ^ (s.card + 1) := by
      rw [norm_mul, mul_assoc, pow_succ']
      exact mul_le_mul ha (ih k) (by positivity) hr
    cases k with
    | zero => simpa using h2
    | succ k =>
      rw [coeff_X_mul, sub_eq_add_neg]
      refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (by positivity)).trans ?_
      rw [max_mul_of_nonneg _ _ (by positivity), norm_neg]
      refine max_le ?_ h2
      rw [pow_succ, ← mul_assoc, pow_succ]
      exact mul_le_mul_of_nonneg_right (ih k) hr

theorem exists_root_near (f : (Qp p)[X]) (hd : 0 < f.natDegree) (a : Qp p) :
    ∃ b, f.IsRoot b ∧ ‖f.leadingCoeff‖ * ‖a - b‖ ^ f.natDegree ≤ ‖f.eval a‖ := by
  classical
  have hc : f.roots.card = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have h0 : f ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨b, hb, hm⟩ := f.roots.toFinset.exists_min_image (fun b => ‖a - b‖) (by
    rw [Multiset.toFinset_nonempty, ← Multiset.card_pos]; omega)
  refine ⟨b, (mem_roots h0).1 (Multiset.mem_toFinset.1 hb), ?_⟩
  conv_rhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hc]
  rw [eval_mul, eval_C, norm_mul, eval_multiset_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← hc]
  have : ∀ s : Multiset (Qp p), (∀ x ∈ s, ‖a - b‖ ≤ ‖a - x‖) →
      ‖a - b‖ ^ s.card ≤ ‖((s.map fun b => X - C b).map (eval a)).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      intro h
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ',
        eval_sub, eval_X, eval_C]
      exact mul_le_mul (h x (Multiset.mem_cons_self _ _))
        (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (by positivity) (norm_nonneg _)
  exact this _ fun x hx => hm x (Multiset.mem_toFinset.2 hx)

theorem norm_natCast_padicAlgClosure (n : ℕ) : ‖(n : Qp p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends p]; simp

theorem exists_choose (m : ℕ) (hm : 2 ≤ m) : ∃ (q : ℕ) (e : ℝ), 0 < q ∧ q < m ∧ 0 ≤ e ∧
    1 ≤ ‖(m.choose q : Qp p)‖ * ((p : ℝ) ^ e) ^ (m - q) ∧
    (p - p / (m - q : ℕ) : ℝ) + e ≤ p - p / m := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases h : ∀ i ∈ Finset.Icc 1 (m - 1), m.choose i ≡ 0 [MOD p]
  · have e := Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (p := p) (by omega : 0 < m) h
    generalize multiplicity p m = k at e
    subst e
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by rcases k with _ | k <;> simp at hm ⊢⟩
    have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
    have hd : (0 : ℝ) < (p ^ (k + 1) - p ^ k : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
    refine ⟨p ^ k, 1 / (p ^ (k + 1) - p ^ k : ℕ), pow_pos hp.pos _, hlt, by positivity, ?_, ?_⟩
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, one_div_mul_cancel hd.ne', Real.rpow_one,
        norm_natCast_padicAlgClosure, Padic.norm_eq_zpow_neg_valuation (by
          exact_mod_cast (Nat.choose_pos hlt.le).ne'), Padic.valuation_natCast,
        ← Nat.factorization_def _ hp, Nat.factorization_choose_prime_pow hp hlt.le (pow_pos hp.pos _).ne']
      simp [hp.factorization, hp0.ne']
    · rw [Nat.cast_sub hlt.le] at hd ⊢
      push_cast at hd ⊢
      apply le_of_eq
      field_simp
      ring
  · push Not at h
    obtain ⟨q, hq, h⟩ := h
    rw [Finset.mem_Icc] at hq
    refine ⟨q, 0, by omega, by omega, le_rfl, ?_, ?_⟩
    · rw [norm_natCast_padicAlgClosure, Padic.norm_natCast_eq_one_iff.2
        ((hp.coprime_iff_not_dvd).2 fun d => h (Nat.modEq_zero_iff_dvd.2 d))]
      simp
    · have : (p : ℝ) / m ≤ p / (m - q : ℕ) := div_le_div_of_nonneg_left hp0.le
        (by exact_mod_cast (by omega : 0 < m - q)) (by exact_mod_cast Nat.sub_le _ _)
      linarith

theorem ax_aux (H : Subgroup (Γ p)) (n : ℕ) : ∀ (a : Qp p) (P : (Qp p)[X]) (r : ℝ), P ≠ 0 →
    P.natDegree ≤ n → (∀ g ∈ H, P.map (g : Qp p →+* Qp p) = P) → P.IsRoot a →
    (∀ g ∈ H, ‖g a - a‖ ≤ r) → ∃ b, (∀ g ∈ H, g b = b) ∧ ‖a - b‖ ≤ (p : ℝ) ^ (p - p / n : ℝ) * r := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a P r hP hn hi ha hr
  have hr0 : 0 ≤ r := by simpa using hr 1 H.one_mem
  by_cases hfix : ∀ g ∈ H, g a = a
  · exact ⟨a, hfix, by simp; positivity⟩
  push Not at hfix
  obtain ⟨g₀, hg₀, hne⟩ := hfix
  have hr1 : 0 < r := (norm_pos_iff.2 (sub_ne_zero.2 hne)).trans_le (hr g₀ hg₀)
  let S := P.roots.toFinset.filter fun b => ∃ g ∈ H, g a = b
  have hS : ∀ b, b ∈ S ↔ ∃ g ∈ H, g a = b := fun b => by
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hP, and_iff_right_iff_imp]
    rintro ⟨g, hg, rfl⟩
    rw [← hi g hg]
    exact IsRoot.map (f := (g : Qp p →+* Qp p)) ha
  have hm : 2 ≤ S.card := Finset.one_lt_card.2 ⟨_, (hS _).2 ⟨g₀, hg₀, rfl⟩, _, (hS _).2 ⟨1, H.one_mem, rfl⟩, hne⟩
  have hmn : S.card ≤ n := (Finset.card_filter_le _ _).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans hn))
  let f : (Qp p)[X] := ∏ b ∈ S, (X - C b)
  have hf : f.Monic := monic_prod_X_sub_C _ _
  have hfd : f.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card _ _
  have hfi : ∀ g ∈ H, f.map (g : Qp p →+* Qp p) = f := fun g hg => by
    simp only [f, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_bij (fun b _ => g b) (fun b hb => ?_) (fun _ _ _ _ h => g.injective h)
      (fun b hb => ?_) fun _ _ => rfl
    · obtain ⟨h, hh, rfl⟩ := (hS _).1 hb
      exact (hS _).2 ⟨g * h, mul_mem hg hh, rfl⟩
    · obtain ⟨h, hh, rfl⟩ := (hS _).1 hb
      exact ⟨(g⁻¹ * h) a, (hS _).2 ⟨_, mul_mem (inv_mem hg) hh, rfl⟩, by simp⟩
  obtain ⟨q, e, hq0, hq, he, h1, h2⟩ := exists_choose (p := p) S.card hm
  have hd : (hasseDeriv q f).natDegree = S.card - q := by rw [natDegree_hasseDeriv, hfd]
  obtain ⟨β, hβ, hb⟩ := exists_root_near (hasseDeriv q f) (by omega) a
  have hl : (hasseDeriv q f).leadingCoeff = S.card.choose q := by
    rw [leadingCoeff, hd, hasseDeriv_coeff, Nat.sub_add_cancel hq.le, ← hfd, hf.coeff_natDegree, mul_one]
  have h3 : ‖(hasseDeriv q f).eval a‖ ≤ r ^ (S.card - q) := by
    have := coeff_prod_le r hr0 (S.val.map fun b => b - a) (fun b hb => by
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
      obtain ⟨h, hh, rfl⟩ := (hS _).1 hc
      exact hr h hh) q
    have e : ((S.val.map fun b => b - a).map fun b => X - C b).prod = taylor a f := by
      rw [Multiset.map_map, taylor_apply, Polynomial.prod_comp]
      refine Finset.prod_congr rfl fun b _ => ?_
      simp; ring
    rw [e, taylor_coeff, Multiset.card_map, Finset.card_val] at this
    refine le_of_mul_le_mul_right ?_ (pow_pos hr1 q)
    rwa [← pow_add, Nat.sub_add_cancel hq.le]
  rw [hl, hd] at hb
  have h4 : ‖a - β‖ ≤ (p : ℝ) ^ e * r := by
    refine le_of_pow_le_pow_left₀ (by omega : S.card - q ≠ 0) (by positivity) ?_
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left (hb.trans h3) (show 0 ≤ ((p : ℝ) ^ e) ^ (S.card - q) by positivity)
    nlinarith [pow_nonneg (norm_nonneg (a - β)) (S.card - q)]
  have h5 : r ≤ (p : ℝ) ^ e * r := le_mul_of_one_le_left hr0 (Real.one_le_rpow hp1 he)
  obtain ⟨b, hb1, hb2⟩ := ih (S.card - q) (by omega) β (hasseDeriv q f) ((p : ℝ) ^ e * r)
    (by rintro h; rw [h] at hd; simp at hd; omega) hd.le (fun g hg => by
      ext k
      rw [coeff_map, hasseDeriv_coeff, map_mul, map_natCast, ← coeff_map, hfi g hg]) hβ fun g hg => by
      have : g β - β = (g a - a) + ((a - β) + -g (a - β)) := by rw [map_sub]; ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hr g hg).trans h5) ?_)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h4 ?_)
      rwa [norm_neg, norm_gal]
  have h6 : (p : ℝ) / n ≤ p / S.card := div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast (by omega : 0 < S.card)) (by exact_mod_cast hmn)
  have h7 : (0 : ℝ) ≤ p - p / (S.card - q : ℕ) := sub_nonneg.2 (div_le_self (by positivity)
    (by exact_mod_cast (by omega : 1 ≤ S.card - q)))
  refine ⟨b, hb1, ?_⟩
  rw [← sub_add_sub_cancel a β b]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h4.trans ?_) (hb2.trans ?_))
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) hr0
  · rw [← mul_assoc, ← Real.rpow_add (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)) hr0

theorem ax (H : Subgroup (Γ p)) (a : Qp p) (r : ℝ) (hr : ∀ g ∈ H, ‖g a - a‖ ≤ r) :
    ∃ b, (∀ g ∈ H, g b = b) ∧ ‖a - b‖ ≤ (p : ℝ) ^ p * r := by
  have hi : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  obtain ⟨b, h1, h2⟩ := ax_aux H _ a ((minpoly ℚ_[p] a).map (algebraMap _ _)) r
    (Polynomial.map_ne_zero (minpoly.ne_zero hi)) le_rfl (fun g _ => by
      rw [Polynomial.map_map]; congr 1; ext x; simp) (by simp [IsRoot, eval_map_algebraMap]) hr
  refine ⟨b, h1, h2.trans (mul_le_mul_of_nonneg_right ?_ (by simpa using hr 1 H.one_mem))⟩
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Fact.out : p.Prime).pos)
    (sub_le_self _ (by positivity))

theorem axC (H : Subgroup (Γ p)) (x : ℂ_[p]) (r : ℝ) (h0 : 0 < r) (hr : ∀ g ∈ H, ‖σC g x - x‖ ≤ r) :
    ∃ b : Qp p, (∀ g ∈ H, g b = b) ∧ ‖x - b‖ ≤ (p : ℝ) ^ p * r := by
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := Qp p)) x r h0
  rw [dist_eq_norm] at ha
  obtain ⟨b, h1, h2⟩ := ax H a r fun g hg => by
    rw [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub, ← σC_coe]
    have : σC g a - a = (σC g x - x) + ((x - a) + -σC g (x - a)) := by rw [map_sub]; ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hr g hg) ?_)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.le ?_)
    rw [norm_neg, norm_σC]; exact ha.le
  refine ⟨b, h1, ?_⟩
  rw [← sub_add_sub_cancel x a b]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha.le.trans ?_) ?_)
  · exact le_mul_of_one_le_left h0.le (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).pos))
  · rwa [← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends]
end PadicHodge
end
section

open Polynomial
namespace PadicHodge
variable {p : ℕ} [Fact p.Prime]

noncomputable def chi (g : Γ p) : ℤ_[p] := (cyclotomicCharacter (Qp p) p g.toRingEquiv).val
theorem chi_mul (g h : Γ p) : chi (g * h) = chi g * chi h := by
  rw [chi, chi, chi, ← Units.val_mul, ← map_mul]; rfl
theorem chi_one : chi (1 : Γ p) = 1 := 
  congrArg Units.val (map_one (cyclotomicCharacter (Qp p) p))
theorem chi_pow (g : Γ p) (k : ℕ) : chi (g ^ k) = chi g ^ k := by
  induction k with
  | zero => simpa using chi_one
  | succ k ih => rw [pow_succ, chi_mul, ih, pow_succ]
theorem cyclotomicCharacter_val_eq_algebraMap (g : Γ p) : (epsL g : Qp p) = algebraMap ℤ_[p] _ (chi g) := rfl
theorem cyclotomicCharacter_map_mul (g h : Γ p) : epsL (g * h) = epsL g * epsL h :=
  Units.ext (by simp [cyclotomicCharacter_val_eq_algebraMap, chi_mul])
theorem cyclotomicCharacter_map_one : epsL (1 : Γ p) = 1 := Units.ext (by simp [cyclotomicCharacter_val_eq_algebraMap, chi_one])
theorem galois_apply_algebraMap_padicInt (g : Γ p) (a : ℤ_[p]) : g (algebraMap ℤ_[p] (Qp p) a) = algebraMap _ _ a := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), AlgEquiv.commutes]
theorem norm_algebraMap_padicInt₆ (a : ℤ_[p]) : ‖algebraMap ℤ_[p] (Qp p) a‖ = ‖a‖ := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]
  exact PadicAlgCl.norm_extends p _

theorem fix_iff {ζ : Qp p} {k : ℕ} (h : IsPrimitiveRoot ζ (p ^ k)) (g : Γ p) :
    g ζ = ζ ↔ ‖chi g - 1‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
  have hp : p.Prime := Fact.out
  have e : g ζ = ζ ^ (PadicInt.toZModPow k (chi g)).val :=
    cyclotomicCharacter.spec p g.toRingEquiv ζ h.pow_eq_one
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    map_one, sub_eq_zero, e]
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  conv_lhs => rhs; rw [← pow_one ζ]
  rw [(h.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← h.eq_orderOf, ← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val, Nat.cast_one]

theorem norm_pow_sub_one {c : ℤ_[p]} {j : ℕ} (h : ‖c - 1‖ < ‖(j : ℤ_[p])‖) :
    ‖c ^ j - 1‖ = ‖(j : ℤ_[p])‖ * ‖c - 1‖ := by
  obtain ⟨w, hw⟩ : ∃ w, c ^ j - 1 = (j + (c - 1) * w) * (c - 1) := by
    clear h
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w * c + j, by push_cast; linear_combination c * hw⟩
  have : ‖(c - 1) * w‖ < ‖(j : ℤ_[p])‖ := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) w.norm_le_one).trans_lt h
  rw [hw, norm_mul, PadicInt.norm_add_eq_max_of_ne this.ne', max_eq_left this.le]

theorem norm_pow_p_pow {c : ℤ_[p]} (h : ‖c - 1‖ < ‖(p : ℤ_[p])‖) (r : ℕ) :
    ‖c ^ p ^ r - 1‖ = ‖(p : ℤ_[p])‖ ^ r * ‖c - 1‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, norm_pow_sub_one, ih, pow_succ]
    · ring
    · rw [ih]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (PadicInt.norm_le_one _))).trans_lt h

theorem pow_ne_one' {c : ℤ_[p]} (h : ‖c - 1‖ < ‖(p : ℤ_[p])‖) (h1 : c ≠ 1) {j : ℕ} (hj : j ≠ 0) :
    c ^ j ≠ 1 := by
  obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hj p (Fact.out : p.Prime).ne_one
  have hu : ‖(m : ℤ_[p])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm)
  have h0 : 0 < ‖(p : ℤ_[p])‖ := (norm_nonneg _).trans_lt h
  rw [← sub_ne_zero, ← norm_pos_iff] at h1 ⊢
  rw [pow_mul, norm_pow_sub_one, norm_pow_p_pow h, hu]
  · positivity
  · rw [norm_pow_p_pow h, hu]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (PadicInt.norm_le_one _))).trans_lt (h.trans_le (PadicInt.norm_le_one _))

theorem norm_root {ζ : Qp p} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) : ‖ζ‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 (by rw [← norm_pow, h, norm_one])

theorem norm_pow_sub_le {ζ : Qp p} (h : ‖ζ‖ ≤ 1) (j : ℕ) : ‖1 - ζ ^ j‖ ≤ ‖1 - ζ‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 1 - ζ ^ (j + 1) = (1 - ζ) + ζ * (1 - ζ ^ j) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h).trans ih

theorem norm_pi {ζ : Qp p} {m : ℕ} (h : IsPrimitiveRoot ζ (p ^ (m + 1))) :
    ‖1 - ζ‖ ^ (p ^ (m + 1)).totient = (p : ℝ)⁻¹ := by
  have h0 : p ^ (m + 1) ≠ 0 := (pow_pos (Fact.out : p.Prime).pos _).ne'
  have : NeZero (p ^ (m + 1)) := ⟨h0⟩
  have e := eval_one_cyclotomic_prime_pow (R := Qp p) (p := p) m
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots h, eval_prod] at e
  rw [← Padic.norm_p, ← norm_natCast_padicAlgClosure, ← e, norm_prod, ← h.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun μ hμ => ?_
  have hμ := isPrimitiveRoot_of_mem_primitiveRoots hμ
  simp only [eval_sub, eval_X, eval_C]
  apply le_antisymm
  · obtain ⟨i, -, rfl⟩ := hμ.eq_pow_of_pow_eq_one h.pow_eq_one
    exact norm_pow_sub_le (norm_root h0 hμ.pow_eq_one).le _
  · obtain ⟨i, -, rfl⟩ := h.eq_pow_of_pow_eq_one hμ.pow_eq_one
    exact norm_pow_sub_le (norm_root h0 h.pow_eq_one).le _

theorem span_pi {ζ : Qp p} {n : ℕ} (hn : 0 < n) (h : IsPrimitiveRoot ζ n) (x : Qp p)
    (hx : ∀ g : Γ p, g ζ = ζ → g x = x) :
    ∃ a : ℕ → ℚ_[p], x = ∑ i ∈ Finset.range n.totient, a i • (1 - ζ) ^ i := by
  have h1 : x ∈ IntermediateField.adjoin ℚ_[p] {1 - ζ} := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (IntermediateField.adjoin ℚ_[p] {1 - ζ})]
    rintro ⟨g, hg⟩
    have := hg ⟨_, IntermediateField.mem_adjoin_simple_self _ _⟩
    exact hx g (by simpa using this)
  have h2 : x ∈ Algebra.adjoin ℚ_[p] {1 - ζ} := by
    rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _)]
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h2
  obtain ⟨f, rfl⟩ := h2
  have hd : (minpoly ℚ_[p] (1 - ζ)).natDegree ≤ n.totient := by
    have : (minpoly ℚ_[p] (1 - ζ)) ∣ (cyclotomic n ℚ_[p]).comp (1 - X) := minpoly.dvd _ _ (by
      rw [aeval_comp]; simp only [map_sub, map_one, aeval_X, sub_sub_cancel]
      rw [aeval_def, ← eval_map, map_cyclotomic]; exact h.isRoot_cyclotomic hn)
    have h3 : (1 - X : ℚ_[p][X]).natDegree = 1 := by compute_degree!
    refine (natDegree_le_of_dvd this ?_).trans (by rw [natDegree_comp, natDegree_cyclotomic, h3, mul_one])
    intro h0
    have := congrArg natDegree h0
    rw [natDegree_comp, natDegree_cyclotomic, h3, mul_one, natDegree_zero] at this
    exact (Nat.totient_pos.2 hn).ne' this
  have hi : IsIntegral ℚ_[p] (1 - ζ) := Algebra.IsIntegral.isIntegral _
  refine ⟨(f %ₘ minpoly ℚ_[p] (1 - ζ)).coeff, ?_⟩
  rw [← aeval_eq_sum_range' ((natDegree_modByMonic_lt f (minpoly.monic hi) (minpoly.ne_one _ _)).trans_le hd),
    minpoly.aeval_modByMonic_minpoly]
  rfl

theorem norm_sum_pi {π : Qp p} {e : ℕ} (h : ‖π‖ ^ e = (p : ℝ)⁻¹) (a : ℕ → ℚ_[p]) :
    ‖∑ i ∈ Finset.range e, a i • π ^ i‖₊ = (Finset.range e).sup fun i => ‖a i • π ^ i‖₊ := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [← Finset.sum_filter_ne_zero, IsUltrametricDist.nnnorm_sum_eq_sup_of_pairwise_ne]
  · refine le_antisymm (Finset.sup_mono (Finset.filter_subset _ _)) (Finset.sup_le fun i hi => ?_)
    by_cases h0 : a i • π ^ i = 0
    · simp [h0]
    · exact Finset.le_sup (f := fun i => ‖a i • π ^ i‖₊) (Finset.mem_filter.2 ⟨hi, h0⟩)
  · intro i hi j hj hij e1
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    have e2 := congrArg (fun x : NNReal => (x : ℝ) ^ e) e1
    simp only [coe_nnnorm, norm_smul, norm_pow, mul_pow, ← pow_mul, mul_comm _ e] at e2
    rw [pow_mul, pow_mul, h, Padic.norm_eq_zpow_neg_valuation (left_ne_zero_of_smul hi.2),
      Padic.norm_eq_zpow_neg_valuation (left_ne_zero_of_smul hj.2), inv_pow, inv_pow] at e2
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg] at e2
    rw [← zpow_add₀ (by positivity), ← zpow_add₀ (by positivity), zpow_right_inj₀ (by positivity) hp.ne'] at e2
    have : (e : ℤ) ∣ (i : ℤ) - j := ⟨(a j).valuation - (a i).valuation, by linarith⟩
    have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; omega)
    omega

theorem exists_prim (k : ℕ) : ∃ ζ : Qp p, IsPrimitiveRoot ζ (p ^ k) :=
  HasEnoughRootsOfUnity.exists_primitiveRoot _ _

theorem exists_chi_ne (n : ℕ) : ∃ g : Γ p, chi g ≠ 1 ∧ ‖chi g - 1‖ ≤ (p : ℝ) ^ (-(n + 1 : ℕ) : ℤ) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  by_contra! hc
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) (n + 1)
  obtain ⟨ζ', hζ'⟩ := exists_prim (p := p) (n + 1 + 1)
  obtain ⟨a, ha⟩ := span_pi (pow_pos hp.pos _) hζ (1 - ζ') fun g hg => by
    rw [map_sub, map_one, (fix_iff hζ' g).2]
    by_contra h
    exact (hc g fun h1 => h (by rw [h1, sub_self, norm_zero]; positivity)).not_ge ((fix_iff hζ g).1 hg)
  have h1 := norm_sum_pi (norm_pi hζ) a
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.range (p ^ (n + 1)).totient)
    ⟨0, Finset.mem_range.2 (Nat.totient_pos.2 (pow_pos hp.pos _))⟩ fun i => ‖a i • (1 - ζ) ^ i‖₊
  rw [← ha, hi] at h1
  have h2 : ‖1 - ζ'‖ = ‖a i‖ * ‖1 - ζ‖ ^ i := by simpa [norm_smul] using congrArg NNReal.toReal h1
  have h3 := norm_pi hζ'
  have h4 : a i ≠ 0 := by
    rintro h; rw [h2, h, norm_zero, zero_mul, zero_pow (Nat.totient_pos.2 (pow_pos hp.pos _)).ne'] at h3
    exact (inv_pos.2 (by positivity)).ne h3
  have h5 : (p ^ (n + 1 + 1)).totient = (p ^ (n + 1)).totient * p := by
    rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp]; ring
  rw [h5, pow_mul, h2, mul_pow, ← pow_mul, mul_comm i, pow_mul, norm_pi hζ,
    Padic.norm_eq_zpow_neg_valuation h4, inv_pow] at h3
  simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg] at h3
  rw [← zpow_add₀ (by positivity), ← zpow_mul, ← zpow_neg_one, zpow_right_inj₀ (by positivity) hp1.ne'] at h3
  have : (p : ℤ) ∣ 1 := dvd_neg.1 (Dvd.intro_left _ h3)
  exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)

theorem avg_root {γ : Γ p} (hγ : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖) (S : Qp p →+ Qp p) (N : Qp p) (k : ℕ)
    (h1 : ∀ x, γ x = x → S x = N * x) (h2 : ∀ x y, γ x = x → S (x * y) = x * S y)
    (h3 : ∀ x, x ^ p ^ k = 1 → S (γ x) = S x) (x : Qp p) (hx : x ^ p ^ k = 1) : ‖S x‖ ≤ ‖N‖ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  by_cases h : γ x = x
  · rw [h1 x h, norm_mul, norm_root (pow_pos hp.pos _).ne' hx, mul_one]
  obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hx)
  have hz : IsPrimitiveRoot x (p ^ l) := hl ▸ IsPrimitiveRoot.orderOf x
  have h4 : ∀ j, S ((γ ^ j) x) = S x := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, h3 _ (by rw [← map_pow, hx, map_one]), ih]
  rw [fix_iff hz, not_le] at h
  have h0 : chi γ - 1 ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) h)
  rw [PadicInt.norm_eq_zpow_neg_valuation h0] at h
  obtain ⟨r, rfl⟩ : ∃ r, l = r + (chi γ - 1).valuation + 1 := by
    have := (zpow_lt_zpow_iff_right₀ hp1).1 h
    exact ⟨l - (chi γ - 1).valuation - 1, by omega⟩
  have h5 := norm_pow_p_pow hγ r
  rw [PadicInt.norm_eq_zpow_neg_valuation h0, PadicInt.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg,
    ← zpow_add₀ (by positivity), ← chi_pow] at h5
  set g := γ ^ p ^ r
  have h6 : g x ≠ x := by
    rw [Ne, fix_iff hz, h5, zpow_le_zpow_iff_right₀ hp1]; omega
  have h7 : g (x ^ p) = x ^ p := by
    rw [fix_iff (hz.pow (pow_pos hp.pos _) (pow_succ' _ _)), h5, zpow_le_zpow_iff_right₀ hp1]; omega
  have hx0 : x ≠ 0 := hz.ne_zero (pow_pos hp.pos _).ne'
  have h8 : (g x / x) ^ p = 1 := by rw [div_pow, ← map_pow, h7, div_self (pow_ne_zero _ hx0)]
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) 1
  have h9 : γ (g x / x) = g x / x := by
    have : NeZero (p ^ 1) := ⟨(pow_pos hp.pos _).ne'⟩
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g x / x) (by rwa [pow_one])
    rw [← hi, map_pow, (fix_iff hζ γ).2 (hγ.le.trans (by simp))]
  have := h2 _ x h9
  rw [div_mul_cancel₀ _ hx0, h4] at this
  have : S x = 0 := by
    by_contra h
    exact h6 ((div_eq_one_iff_eq hx0).1 (mul_right_cancel₀ h (this.symm.trans (one_mul _).symm)))
  rw [this, norm_zero]; exact norm_nonneg _
end PadicHodge
end
section

namespace PadicHodge
variable {p : ℕ} [Fact p.Prime]

def CyclotomicLevelSubgroup₂ (p : ℕ) [Fact p.Prime] (n : ℕ) : Subgroup (Γ p) where
  carrier := {g | ‖chi g - 1‖ ≤ (p : ℝ) ^ (-n : ℤ)}
  one_mem' := by simp [chi_one]
  mul_mem' := fun {a b} ha hb => by
    change ‖chi (a * b) - 1‖ ≤ _
    rw [show chi (a * b) - 1 = (chi a - 1) + chi a * (chi b - 1) by rw [chi_mul]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha ?_)
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hb
  inv_mem' := fun {a} ha => by
    change ‖chi a⁻¹ - 1‖ ≤ _
    rw [show chi a⁻¹ - 1 = -chi a⁻¹ * (chi a - 1) by
      linear_combination chi_one (p := p) - chi_mul a⁻¹ a + congrArg chi (inv_mul_cancel a)]
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ha

theorem avg_bound {γ : Γ p} (hγ : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖) (m : ℕ) :
    ∃ T : Qp p →ₗ[ℚ_[p]] Qp p, (∀ x, γ x = x → T x = x) ∧
      ∀ x, (∀ g ∈ CyclotomicLevelSubgroup₂ p (m + 1), g x = x) → T (γ x) = T x ∧ ‖T x‖ ≤ p * ‖x‖ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  set N := p ^ (m + 1) with hN
  have hN0 : (N : Qp p) ≠ 0 := by exact_mod_cast (pow_pos hp.pos _).ne'
  let S : Qp p →ₗ[ℚ_[p]] Qp p := ∑ j ∈ Finset.range N, (γ ^ j).toLinearMap
  have hS : ∀ x, S x = ∑ j ∈ Finset.range N, (γ ^ j) x := fun x => by simp [S]
  have hf : ∀ x, γ x = x → ∀ j, (γ ^ j) x = x := fun x hx j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hx]
  have h1 : ∀ x, γ x = x → S x = N * x := fun x hx => by simp [hS, hf x hx]
  have h2 : ∀ x y, γ x = x → S (x * y) = x * S y := fun x y hx => by
    simp only [hS, map_mul, hf x hx, Finset.mul_sum]
  have hH : γ ^ N ∈ CyclotomicLevelSubgroup₂ p (m + 1) := by
    change ‖chi (γ ^ N) - 1‖ ≤ _
    rw [chi_pow, norm_pow_p_pow hγ, PadicInt.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  have h3 : ∀ x, (γ ^ N) x = x → S (γ x) = S x := fun x hx => by
    have := (Finset.sum_range_succ' (fun j => (γ ^ j) x) N).symm.trans
      (Finset.sum_range_succ (fun j => (γ ^ j) x) N)
    simp only [hx, pow_zero, AlgEquiv.one_apply, add_left_inj, pow_succ, AlgEquiv.mul_apply] at this
    rw [hS, hS, this]
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) (m + 1)
  have : NeZero (p ^ (m + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
  have h4 := avg_root hγ S.toAddMonoidHom N (m + 1) h1 h2 fun x hx => h3 x (by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    rw [map_pow, (fix_iff hζ _).2 hH])
  have h5 : ∀ i j, ‖S (ζ ^ j * (1 - ζ) ^ i)‖ ≤ ‖(N : Qp p)‖ := fun i => by
    induction i with
    | zero => intro j; simpa using h4 (ζ ^ j) (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
    | succ i ih =>
      intro j
      rw [show ζ ^ j * (1 - ζ) ^ (i + 1) = ζ ^ j * (1 - ζ) ^ i + -(ζ ^ (j + 1) * (1 - ζ) ^ i) by ring,
        map_add, map_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ih _) (by rw [norm_neg]; exact ih _))
  refine ⟨(N : ℚ_[p])⁻¹ • S, fun x hx => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · rw [LinearMap.smul_apply, h1 x hx, Algebra.smul_def, map_inv₀, map_natCast, inv_mul_cancel_left₀ hN0]
  · rw [LinearMap.smul_apply, h3 x (hx _ hH), LinearMap.smul_apply]
  · obtain ⟨a, ha⟩ := span_pi (pow_pos hp.pos _) hζ x fun g hg => hx g ((fix_iff hζ g).1 hg)
    have h6 := norm_sum_pi (norm_pi hζ) a
    rw [← ha] at h6
    rw [LinearMap.smul_apply, norm_smul, norm_inv, ← norm_natCast_padicAlgClosure,
      inv_mul_le_iff₀ (norm_pos_iff.2 hN0)]
    conv_lhs => rw [ha, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    have h7 : ‖a i • (1 - ζ) ^ i‖ ≤ ‖x‖ := by
      have := Finset.le_sup (f := fun i => ‖a i • (1 - ζ) ^ i‖₊) hi
      rw [← h6] at this
      exact this
    have h8 : (p : ℝ)⁻¹ ≤ ‖1 - ζ‖ ^ i := by
      rw [← norm_pi hζ]
      refine pow_le_pow_of_le_one (norm_nonneg _) ?_ (Finset.mem_range.1 hi).le
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (by simp [norm_root (NeZero.ne _) hζ.pow_eq_one])
    rw [norm_smul, norm_pow] at h7
    rw [map_smul, norm_smul, mul_comm]
    refine mul_le_mul (by simpa using h5 i 0) ?_ (norm_nonneg _) (norm_nonneg _)
    rw [← inv_mul_le_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_left h8 (norm_nonneg _)).trans h7

theorem tate_nat (j : ℕ) (hj : j ≠ 0) (y : ℂ_[p])
    (hy : ∀ g, σC g y = ((algebraMap ℤ_[p] (Qp p) (chi g ^ j) : Qp p) : ℂ_[p]) * y) : y = 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  by_contra h0
  have hy0 := norm_pos_iff.2 h0
  have hA : ∀ n : ℕ, ∃ b : Qp p, (∀ g ∈ CyclotomicLevelSubgroup₂ p n, g b = b) ∧
      ‖y - b‖ ≤ (p : ℝ) ^ p * ((p : ℝ) ^ (-n : ℤ) * ‖y‖) := fun n =>
    axC _ y _ (by positivity) fun g hg => by
      rw [hy, ← sub_one_mul, norm_mul, ← UniformSpace.Completion.coe_one,
        ← UniformSpace.Completion.coe_sub, PadicComplex.norm_extends, ← map_one (algebraMap ℤ_[p] (Qp p)),
        ← map_sub, norm_algebraMap_padicInt₆]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hg) hy0.le
      obtain ⟨w, hw⟩ := sub_one_dvd_pow_sub_one (chi g) j
      rw [hw, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  obtain ⟨γ, h1, h2⟩ := exists_chi_ne (p := p) (p + 1)
  have hγ : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖ := h2.trans_lt (by
    rw [PadicInt.norm_p, ← zpow_neg_one, zpow_lt_zpow_iff_right₀ hp1]; omega)
  have h3 : 0 < ‖chi γ ^ j - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 (pow_ne_one' hγ h1 hj))
  obtain ⟨z, hz1, hz2⟩ := hA (p + 1 + 1)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, p + 1 ≤ m ∧ (p : ℝ) * (p ^ p * p ^ (-(m + 1 : ℕ) : ℤ)) < ‖chi γ ^ j - 1‖ := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos h3 (show (0 : ℝ) < p * p ^ p by positivity))
      (inv_lt_one_of_one_lt₀ hp1)
    refine ⟨m + (p + 1), by omega, ?_⟩
    rw [lt_div_iff₀' (by positivity), inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, mul_assoc] at hm
    refine lt_of_le_of_lt ?_ hm
    rw [zpow_natCast]
    gcongr
    · exact hp1.le
    · omega
  obtain ⟨w, hw1, hw2⟩ := hA (m + 1)
  obtain ⟨T, hT1, hT2⟩ := avg_bound hγ m
  have hle : CyclotomicLevelSubgroup₂ p (m + 1) ≤ CyclotomicLevelSubgroup₂ p (p + 1 + 1) := fun g hg =>
    le_trans (b := (p : ℝ) ^ (-(m + 1 : ℕ) : ℤ)) (c := (p : ℝ) ^ (-(p + 1 + 1 : ℕ) : ℤ)) hg
      (zpow_le_zpow_right₀ hp1.le (by push_cast; omega))
  have e1 : (p : ℝ) ^ p * ((p : ℝ) ^ (-(p + 1 + 1 : ℕ) : ℤ) * ‖y‖) = ‖y‖ / p ^ 2 := by
    rw [zpow_neg, zpow_natCast]; field_simp; ring
  have h4 : ‖y - w‖ ≤ ‖y‖ / p ^ 2 := hw2.trans (by
    rw [← e1]; gcongr
    exact hp1.le)
  rw [e1] at hz2
  have h5 : ‖w - z‖ ≤ ‖y‖ / p ^ 2 := by
    rw [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub,
      show (w : ℂ_[p]) - z = (y - z) + -(y - w) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hz2 (by rwa [norm_neg]))
  have h6 := (hT2 (w - z) fun g hg => by rw [map_sub, hw1 g hg, hz1 g (hle hg)]).2
  rw [map_sub, hT1 z (hz1 γ h2)] at h6
  have h7 : ‖y‖ / p ^ 2 < ‖y‖ := div_lt_self hy0 (one_lt_pow₀ hp1 two_ne_zero)
  have h8 : ‖T w - z‖ < ‖y‖ := h6.trans_lt ((mul_le_mul_of_nonneg_left h5 (by positivity)).trans_lt (by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hy0 (sub_pos.2 hp1)]))
  have h9 : ‖y‖ ≤ ‖T w‖ := by
    by_contra! h
    have : y = (y - z) + (((T w : Qp p) : ℂ_[p]) + -((T w - z : Qp p) : ℂ_[p])) := by
      rw [UniformSpace.Completion.coe_sub]; ring
    refine lt_irrefl ‖y‖ ?_
    conv_lhs => rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hz2.trans_lt h7) ?_)
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rwa [PadicComplex.norm_extends]
    · rwa [norm_neg, PadicComplex.norm_extends]
  set c := chi γ ^ j
  have hw3 : ∀ g ∈ CyclotomicLevelSubgroup₂ p (m + 1), g (γ w) = γ w := fun g hg => by
    have : γ⁻¹ * g * γ ∈ CyclotomicLevelSubgroup₂ p (m + 1) := by
      change ‖chi _ - 1‖ ≤ _
      rw [chi_mul, chi_mul, mul_right_comm, ← chi_mul, inv_mul_cancel, chi_one, one_mul]; exact hg
    simpa using congrArg γ (hw1 _ this)
  have h10 := (hT2 (γ w - (c : ℚ_[p]) • w) fun g hg => by
    rw [map_sub, hw3 g hg, Algebra.smul_def, map_mul, AlgEquiv.commutes, hw1 g hg]).2
  rw [map_sub, map_smul, (hT2 w hw1).1, show T w - (c : ℚ_[p]) • T w = -(((c - 1 : ℤ_[p]) : ℚ_[p]) • T w) by
    push_cast; rw [sub_smul, one_smul, neg_sub], norm_neg, norm_smul] at h10
  have h11 : ‖γ w - (c : ℚ_[p]) • w‖ ≤ ‖y - w‖ := by
    have hc : (c : ℚ_[p]) • w = algebraMap ℤ_[p] (Qp p) c * w := Algebra.smul_def _ _
    rw [hc, ← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_mul,
      ← σC_coe, show σC γ w - (algebraMap ℤ_[p] (Qp p) c : Qp p) * (w : ℂ_[p]) =
        (algebraMap ℤ_[p] (Qp p) c : Qp p) * (y - w) + -σC γ (y - w) by rw [map_sub, hy]; ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg, norm_σC]))
    rw [norm_mul, PadicComplex.norm_extends, norm_algebraMap_padicInt₆]
    exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)
  have h12 : ‖c - 1‖ * ‖y‖ ≤ p * (p ^ p * (p ^ (-(m + 1 : ℕ) : ℤ) * ‖y‖)) :=
    (mul_le_mul_of_nonneg_left h9 h3.le).trans (h10.trans
      (mul_le_mul_of_nonneg_left (h11.trans hw2) (by positivity)))
  nlinarith [mul_lt_mul_of_pos_right hm' hy0]

theorem galois_padicComplex_fix_padicInt (g : Γ p) (a : ℤ_[p]) : σC g (algebraMap ℤ_[p] (Qp p) a : Qp p) =
    (algebraMap ℤ_[p] (Qp p) a : Qp p) := by rw [σC_coe, galois_apply_algebraMap_padicInt]

theorem tate_open (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) (j : ℕ) (hj : j ≠ 0) (x : ℂ_[p])
    (hx : ∀ g ∈ H, σC g x = ((algebraMap ℤ_[p] (Qp p) (chi g ^ j) : Qp p) : ℂ_[p]) * x) : x = 0 := by
  have := H.quotient_finite_of_isOpen hH
  have := Fintype.ofFinite (Γ p ⧸ H)
  let c : ℤ_[p] →+* ℂ_[p] := (algebraMap (Qp p) ℂ_[p]).comp (algebraMap _ _)
  have hc : ∀ g a, σC g (c a) = c a := galois_padicComplex_fix_padicInt
  let u : Γ p → ℂ_[p] := fun s => c (chi s⁻¹ ^ j) * σC s x
  have hi : ∀ g : Γ p, chi g⁻¹ * chi g = 1 := fun g => by rw [← chi_mul, inv_mul_cancel, chi_one]
  have h1 : ∀ s, ∀ h ∈ H, u (s * h) = u s := fun s h hh => by
    have e : σC h x = c (chi h ^ j) * x := hx h hh
    simp only [u]
    rw [σC_mul, e, map_mul, hc, ← mul_assoc, ← map_mul, ← mul_pow, mul_inv_rev, chi_mul, mul_right_comm,
      hi, one_mul]
  have h2 : ∀ g s, σC g (u s) = c (chi g ^ j) * u (g * s) := fun g s => by
    simp only [u]
    rw [map_mul, hc, σC_mul, ← mul_assoc, ← map_mul, ← mul_pow, mul_inv_rev, chi_mul, mul_comm (chi g),
      mul_assoc _ _ (chi g), hi, mul_one]
  have h3 : ∀ (g : Γ p) (q : Γ p ⧸ H), u (g * q.out) = u (g • q).out := fun g q => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H (g * q.out)
    rw [← h1 _ h h.2, ← e]
    congr 2
    conv_rhs => rw [← q.out_eq]
    rfl
  have := tate_nat (j * Fintype.card (Γ p ⧸ H)) (mul_ne_zero hj Fintype.card_ne_zero)
    (∏ q : Γ p ⧸ H, u q.out) fun g => by
      rw [map_prod]
      simp only [h2, h3]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow, ← pow_mul]
      exact congrArg₂ _ rfl (Equiv.prod_comp (MulAction.toPerm g) fun q : Γ p ⧸ H => u q.out)
  obtain ⟨q, -, hq⟩ := Finset.prod_eq_zero_iff.1 this
  rcases mul_eq_zero.1 hq with h | h
  · have := congrArg c (congrArg (· ^ j) (hi q.out))
    rw [mul_pow, map_mul, h] at this
    simp at this
  · exact (map_eq_zero _).1 h

theorem fin_fixed (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) :
    FiniteDimensional ℚ_[p] (IntermediateField.fixedField H) := by
  rw [← InfiniteGalois.isOpen_iff_finite]
  exact Subgroup.isOpen_mono (IntermediateField.le_iff_le _ _ |>.1 le_rfl) hH

theorem tate : T.Tate p := fun H hH x => by
  refine ⟨fun h => ?_, fun i hi h => ?_⟩
  · have := fin_fixed H hH
    let f : IntermediateField.fixedField H →ₗ[ℚ_[p]] ℂ_[p] :=
      (IsScalarTower.toAlgHom ℚ_[p] (Qp p) ℂ_[p]).toLinearMap ∘ₗ (IntermediateField.val _).toLinearMap
    have hc := (LinearMap.range f).closed_of_finiteDimensional
    have : x ∈ closure (LinearMap.range f : Set ℂ_[p]) := Metric.mem_closure_iff.2 fun ε hε => by
      have hp : (0 : ℝ) < p ^ p := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
      obtain ⟨b, h1, h2⟩ := axC H x (ε / 2 / p ^ p) (by positivity) fun g hg => by
        rw [h g hg, sub_self, norm_zero]; positivity
      refine ⟨b, ⟨⟨b, fun g => h1 g g.2⟩, rfl⟩, ?_⟩
      rw [mul_div_cancel₀ _ hp.ne'] at h2
      rw [dist_eq_norm]; linarith
    rw [hc.closure_eq] at this
    obtain ⟨a, rfl⟩ := this
    exact ⟨a, fun g hg => a.2 ⟨g, hg⟩, rfl⟩
  · obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · refine tate_open H hH j (by omega) x fun g hg => ?_
      rw [h g hg, zpow_natCast, Units.val_pow_eq_pow_val, cyclotomicCharacter_val_eq_algebraMap, map_pow]
    · refine inv_eq_zero.1 (tate_open H hH j (by omega) x⁻¹ fun g hg => ?_)
      rw [map_inv₀, h g hg, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        cyclotomicCharacter_val_eq_algebraMap, map_pow, mul_inv, PadicComplex.coe_eq, PadicComplex.coe_eq, map_inv₀, inv_inv]
end PadicHodge
end
