import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.RingAsLattice
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function

theorem exists_prod_frobenius_conjugates_eq_map_pow (F L M : Type) [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M] [Finite L] [Finite M] (g : ℕ) (hg : g ≠ 0)
    (h1 : g ∣ Module.finrank F L) (h2 : g ∣ Module.finrank F M) : ∃ (β : L) (μ : F[X]), μ.Separable ∧ (∃ b : M, aeval b μ = 0) ∧
      (∃ a, μ.eval a ≠ 0) ∧ ∀ r, ∏ i ∈ Finset.range (g * r), (X - C (β ^ Nat.card F ^ i)) = μ.map (algebraMap F L) ^ r := by
  have : Finite F := Finite.of_injective _ (algebraMap F L).injective
  have := Fintype.ofFinite F
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  have : NeZero g := ⟨hg⟩
  let N := FiniteField.Extension F (ringChar F) g
  have hN : Module.finrank F N = g := FiniteField.finrank_extension F _ g
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F) (K := N) (L := L) (by rw [hN]; exact h1)
  obtain ⟨ι'⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F) (K := N) (L := M) (by rw [hN]; exact h2)
  let pb := Field.powerBasisOfFiniteOfSeparable F N
  have hi := pb.isIntegral_gen
  have hf : ∀ i, (FiniteField.frobeniusAlgHom F N ^ i) pb.gen = pb.gen ^ Nat.card F ^ i := fun i => by
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, Nat.card_eq_fintype_card]
  have ho := (FiniteField.orderOf_frobeniusAlgHom F N).trans hN
  have key : (minpoly F pb.gen).map (algebraMap F N) = ∏ i ∈ Finset.range g, (X - C (pb.gen ^ Nat.card F ^ i)) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) ((minpoly.monic hi).map _)
      (Finset.prod_dvd_of_coprime (fun i h j h' e => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 fun e' => e ?_).isUnit)
        fun i _ => ?_) ?_
    · rw [← hf, ← hf] at e'
      exact pow_injOn_Iio_orderOf (by simpa [ho] using h) (by simpa [ho] using h') (pb.algHom_ext e')
    · rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap, ← hf, aeval_algHom_apply, minpoly.aeval, map_zero]
    · rw [natDegree_map, pb.natDegree_minpoly, ← pb.finrank, hN, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]
  refine ⟨ι pb.gen, minpoly F pb.gen, Algebra.IsSeparable.isSeparable F _, ⟨ι' pb.gen, by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩,
    ?_, fun r => ?_⟩
  · by_contra! h
    have := (minpoly.root hi (h 0)).trans (minpoly.root hi (h 1)).symm
    simp at this
  · have : ∏ i ∈ Finset.range (g * r), (X - C (pb.gen ^ Nat.card F ^ i)) = (minpoly F pb.gen).map (algebraMap F N) ^ r := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [mul_add_one, Finset.prod_range_add, ih, pow_succ, key]
        refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
        rw [← hf, ← hf, pow_add, pow_mul, orderOf_dvd_iff_pow_eq_one.1 ho.dvd, one_pow, one_mul]
    have := congrArg (Polynomial.map (ι : N →+* L)) this
    simpa [Polynomial.map_prod, Polynomial.map_map] using this

theorem exists_dvd_aeval_not_sq_dvd_isCoprime {F R : Type} [Field F] [CommRing R] [IsDomain R] [Algebra F R] {p h : R} (hp : Prime p) (hc : IsCoprime p h) (μ : F[X])
    (hs : μ.Separable) (b₀ : R) (hb : p ∣ aeval b₀ μ) (a : F) (ha : μ.eval a ≠ 0) :
    ∃ b : R, p ∣ aeval b μ ∧ ¬ p ^ 2 ∣ aeval b μ ∧ IsCoprime (aeval b μ) h := by
  have hd : ∀ u v : R, u - v ∣ aeval u μ - aeval v μ := fun u v => by
    rw [← eval_map_algebraMap, ← eval_map_algebraMap]; exact sub_dvd_eval_sub _ _ _
  have k1 : ∀ b, p ∣ b - b₀ → p ∣ aeval b μ := fun b e => by simpa using dvd_add (e.trans (hd _ _)) hb
  have k2 : ∀ b, h ∣ b - algebraMap F R a → IsCoprime (aeval b μ) h := fun b e => by
    obtain ⟨c, e⟩ := e.trans (hd _ _)
    rw [aeval_algebraMap_apply, coe_aeval_eq_eval, sub_eq_iff_eq_add'] at e
    rw [e]
    exact IsCoprime.add_mul_left_left ⟨algebraMap F R (μ.eval a)⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ ha]; simp⟩ _
  obtain ⟨m, n, e⟩ := id hc
  let b := algebraMap F R a * (m * p) + b₀ * (n * h)
  have e1 : p ∣ b - b₀ := ⟨m * (algebraMap F R a - b₀), by simp only [b]; linear_combination b₀ * e⟩
  have e2 : h ∣ b - algebraMap F R a := ⟨n * (b₀ - algebraMap F R a), by simp only [b]; linear_combination algebraMap F R a * e⟩
  by_cases h2 : p ^ 2 ∣ aeval b μ
  · refine ⟨b + p * h, k1 _ (by rw [add_sub_right_comm]; exact dvd_add e1 (dvd_mul_right _ _)), fun h3 => ?_,
      k2 _ (by rw [add_sub_right_comm]; exact dvd_add e2 (dvd_mul_left _ _))⟩
    obtain ⟨c, e3⟩ := binomExpansion (μ.map (algebraMap F R)) b (p * h)
    rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at e3
    have : p * p ∣ p * (aeval b (derivative μ) * h) := by
      have := dvd_sub (dvd_sub h3 h2) (dvd_mul_right (p ^ 2) (c * h ^ 2))
      rw [e3] at this
      convert this using 1 <;> ring
    rcases hp.dvd_or_dvd ((mul_dvd_mul_iff_left hp.ne_zero).1 this) with h4 | h4
    · exact hp.not_isUnit ((IsCoprime.map hs (aeval b : F[X] →ₐ[F] R).toRingHom).isUnit_of_dvd' (k1 _ e1) h4)
    · exact hp.not_isUnit (hc.isUnit_of_dvd h4)
  · exact ⟨b, k1 _ e1, h2, k2 _ e2⟩

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {x : P ka K} {γ : GL (Fin k) K}
  {E : Type} [Field E] [Algebra K E] {s s' : ℕ}

def LaurentMonomialHom (p : Fin s → Eˣ) : Multiplicative (Fin s → ℤ) →* Eˣ :=
  MonoidHom.mk' (fun a => ∏ i, p i ^ a.toAdd i) fun a b => by simp [_root_.zpow_add, Finset.prod_mul_distrib]

variable {ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K} {e : Eˣ} {R : Subring E} {g₀ : GL (Fin k) K} {v₀ : Fin k → K}
  {w : Eˣ → (Fin s → ℤ) × (Fin s' → ℤ)}

theorem SemilocalExponentVectors.mon (W : SemilocalExponentVectors R w e) {p : Fin s → Eˣ} (hp : ∀ i, w (p i) = (Pi.single i 1, 0)) (a) : w (LaurentMonomialHom p a) = (a.toAdd, 0) := by
  have : (W.q (∏ i, p i ^ a.toAdd i)).toAdd = ∑ i, a.toAdd i • w (p i) := by
    simp only [map_prod, map_zpow, toAdd_prod, toAdd_zpow]; rfl
  refine this.trans (Prod.ext ?_ ?_)
  · ext j; simp [hp, Prod.fst_sum, Pi.single_apply]
  · simp [hp, Prod.snd_sum]

theorem EllipticElementLatticeData.unit' (D : EllipticElementLatticeData x γ ρ e R g₀ v₀) (W : SemilocalExponentVectors R w e) {y : Eˣ} (h : w y = 0) : g₀⁻¹ * UnitsToGeneralLinear ρ y * g₀ ∈ Kx k x :=
  D.unit ((W.mem _).2 h.ge) ((W.mem _).2 (by rw [W.inv, h, neg_zero]))

theorem EllipticElementLatticeData.f (D : EllipticElementLatticeData x γ ρ e R g₀ v₀) (W : SemilocalExponentVectors R w e) (hF : B.IsFunField ka K) : ∃ f : Fin s → ℕ, ∀ y, (w y).2 = 0 →
    ∀ t, B.IsUnif x t → x.1.valuation (UnitsToGeneralLinear ρ y).val.det = x.1.valuation t ^ ∑ i, f i * (w y).1 i := by
  choose p hp using fun i : Fin s => W.sur (Pi.single i 1, 0)
  choose n hn using fun i => IdeleDivisorExistence.ord_ex hF x _ (Matrix.isUnits_det_units (UnitsToGeneralLinear ρ (p i))).ne_zero
  refine ⟨fun i => (n i).toNat, fun y hy t ht => ?_⟩
  have h0 := valuation_unif_pos₃ ht
  have h1 : ∀ i, ((n i).toNat : ℤ) = n i := fun i => Int.toNat_of_nonneg (by
    have := valuation_det_le_one_of_isIntegralAtPlace ((D.int (p i)).1 ((W.mem _).2 (hp i ▸ ⟨Pi.single_nonneg.2 zero_le_one, le_rfl⟩)))
    rw [det_conj_gl, hn i t ht] at this
    exact (zpow_le_one_iff_right_of_lt_one₀ h0 ht.1).1 this)
  let N : Eˣ →* x.1.ValueGroup := (x.1.valuation : K →* _).comp (Matrix.detMonoidHom.comp ((Units.coeHom _).comp (UnitsToGeneralLinear ρ)))
  have h2 : N ((LaurentMonomialHom p (.ofAdd (w y).1))⁻¹ * y) = 1 := by
    have := valuation_det_eq_one_of_mem_kx (D.unit' W (y := (LaurentMonomialHom p (.ofAdd (w y).1))⁻¹ * y) (by
      rw [W.mul, W.inv, W.mon hp, ← hy]; exact neg_add_cancel _))
    rwa [det_conj_gl] at this
  have h3 : ∀ i, N (p i) = x.1.valuation t ^ n i := fun i => hn i t ht
  show N y = _
  conv_lhs => rw [← mul_inv_cancel_left (LaurentMonomialHom p (.ofAdd (w y).1)) y, map_mul, h2, mul_one]
  show N (∏ i, p i ^ (w y).1 i) = _
  simp only [map_prod, map_zpow, h3, h1, ← _root_.zpow_mul]
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, ih, zpow_add₀ h0.ne']
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
