import Mathlib
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
section

open Ideal Matrix

namespace BreuilKisin.GaloisInvariantsOfPeriods

theorem det_mem {R : Type} [CommRing R] {n d : ℕ} (I : Ideal R) (M : Matrix (Fin n) (Fin d) R)
    (N : Matrix (Fin d) (Fin n) R) (h : ∀ f : Fin n → Fin d, det (M.submatrix id f) ∈ I) : det (M * N) ∈ I := by
  have e : (M * N)ᵀ = fun i => ∑ k, N k i • fun j => M j k := by
    ext i j; simp [Matrix.mul_apply, mul_comm]
  rw [← det_transpose, e]
  have := (detRowAlternating (n := Fin n) (R := R)).toMultilinearMap.map_sum
    (fun i k => N k i • fun j => M j k)
  refine (congrArg (· ∈ I) this).mpr (sum_mem fun f _ => ?_)
  rw [MultilinearMap.map_smul_univ]
  refine I.smul_mem _ ?_
  have := h f
  rw [← det_transpose] at this
  exact this

theorem det_mem₂ {R : Type} [CommRing R] {n d d' : ℕ} (I : Ideal R) (G : Matrix (Fin d') (Fin d) R)
    (Q' : Matrix (Fin n) (Fin d') R) (Q : Matrix (Fin d) (Fin n) R)
    (h : ∀ f' f, det (G.submatrix f' f : Matrix (Fin n) (Fin n) R) ∈ I) : det (Q' * G * Q) ∈ I :=
  det_mem I _ _ fun f => by
    have : (Q' * G).submatrix id f = Q' * G.submatrix id f := by ext; simp [Matrix.mul_apply]
    rw [this, ← det_transpose, transpose_mul]
    refine det_mem I _ _ fun f' => ?_
    have := h f' f
    rw [← det_transpose] at this
    exact this

theorem notMem_map_of_mem_nonZeroDivisors_of_isArtinianRing {F B : Type} [CommRing F] [CommRing B] [IsArtinianRing F] (i : F →+* B)
    (hi : Function.Injective i) {t : B} (ht : t ∈ nonZeroDivisors B) (m : Ideal F) (hm : m ≠ ⊤) :
    t ∉ m.map i := fun h => by
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes (R := F) (M := F)
    ⟨fun n => OrderDual.toDual (m ^ n), fun a b h => Ideal.pow_le_pow_right h⟩
  have e : m ^ N = m ^ (N + 1) := hN _ N.le_succ
  obtain ⟨r, r1, r2⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m (m ^ N)
    (IsNoetherian.noetherian _) (by rw [smul_eq_mul, ← pow_succ', ← e])
  have h2 : t ^ N ∈ (m ^ N).map i := by rw [Ideal.map_pow]; exact pow_mem_pow h N
  have h3 : (m ^ N).map i ≤ LinearMap.ker (LinearMap.mulLeft B (i r)) := map_le_iff_le_comap.2 fun x hx => by
    change i r * i x = 0
    rw [← map_mul, ← smul_eq_mul, r2 x hx, map_zero]
  have h4 : i r = 0 := (pow_mem ht N).2 _ (h3 h2)
  obtain rfl : r = 0 := hi (by rw [h4, map_zero])
  exact hm ((eq_top_iff_one _).2 (by simpa using r1))

theorem exists_mul_mul_left_invertible_of_artinian {F B : Type} [CommRing F] [CommRing B] [IsArtinianRing F] (i : F →+* B)
    (hi : Function.Injective i) {t : B} (ht : t ∈ nonZeroDivisors B) {n d d' : ℕ}
    (G : Matrix (Fin d') (Fin d) F) (Q' : Matrix (Fin n) (Fin d') B) (Q : Matrix (Fin d) (Fin n) B)
    (h : Q' * G.map i * Q = t • (1 : Matrix (Fin n) (Fin n) B)) :
    ∃ (C' : Matrix (Fin n) (Fin d') F) (C : Matrix (Fin d) (Fin n) F) (U : Matrix (Fin n) (Fin n) F),
      U * (C' * G * C) = 1 := by
  have : ∀ m : MaximalSpectrum F, ∃ f' f, det (G.submatrix f' f : Matrix (Fin n) (Fin n) F) ∉ m.asIdeal :=
    fun m => by
      by_contra hc
      push Not at hc
      refine notMem_map_of_mem_nonZeroDivisors_of_isArtinianRing i hi (pow_mem ht n) m.asIdeal m.isMaximal.ne_top ?_
      have := det_mem₂ (m.asIdeal.map i) (G.map i) Q' Q fun f' f => by
        rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact mem_map_of_mem _ (hc f' f)
      simpa [h] using this
  choose f' f hf using this
  have co : Pairwise (Function.onFun IsCoprime fun m : MaximalSpectrum F => m.asIdeal) :=
    fun _ _ h => MaximalSpectrum.isCoprime_of_ne h
  have crt := fun x => Ideal.exists_forall_sub_mem_ideal co x
  choose c hc using crt
  let C' : Matrix (Fin n) (Fin d') F := of fun a b => c fun m => (1 : Matrix _ _ F) (f' m a) b
  let C : Matrix (Fin d) (Fin n) F := of fun a b => c fun m => (1 : Matrix _ _ F) a (f m b)
  have : IsUnit (C' * G * C).det := by
    by_contra hu
    obtain ⟨m, hm, h2⟩ := exists_max_ideal_of_mem_nonunits hu
    refine hf ⟨m, hm⟩ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det, RingHom.mapMatrix_apply] at h2 ⊢
    have e1 : C'.map (Ideal.Quotient.mk m) =
        ((1 : Matrix _ _ F).submatrix (f' ⟨m, hm⟩) id).map (Ideal.Quotient.mk m) :=
      Matrix.ext fun a b => Ideal.Quotient.eq.2 (hc _ ⟨m, hm⟩)
    have e2 : C.map (Ideal.Quotient.mk m) =
        ((1 : Matrix _ _ F).submatrix id (f ⟨m, hm⟩)).map (Ideal.Quotient.mk m) :=
      Matrix.ext fun a b => Ideal.Quotient.eq.2 (hc _ ⟨m, hm⟩)
    rw [Matrix.map_mul, Matrix.map_mul, e1, e2, ← Matrix.map_mul, ← Matrix.map_mul] at h2
    convert h2
    ext a b
    simp [Matrix.mul_apply, Matrix.one_apply]
  exact ⟨C', C, (C' * G * C)⁻¹, nonsing_inv_mul _ this⟩

theorem sq_abs {k B : Type} [Field k] [CommRing B] [Algebra k B] (S : Subalgebra k B)
    (hS : ∀ x ∈ S, IsIntegral k x) {t : B} (ht : t ∈ nonZeroDivisors B) {n d d' : ℕ}
    (G : Matrix (Fin d') (Fin d) B) (hG : ∀ a b, G a b ∈ S) (Q' : Matrix (Fin n) (Fin d') B)
    (Q : Matrix (Fin d) (Fin n) B) (h : Q' * G * Q = t • (1 : Matrix (Fin n) (Fin n) B)) :
    ∃ (C' : Matrix (Fin n) (Fin d') B) (C : Matrix (Fin d) (Fin n) B),
      (∀ a b, C a b ∈ S) ∧ C' * G * C = 1 := by
  let s : Set B := Set.range fun x : Fin d' × Fin d => G x.1 x.2
  have le : Algebra.adjoin k s ≤ S := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact hG _ _)
  have : Module.Finite k (Algebra.adjoin k s) := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range _) (by rintro _ ⟨x, rfl⟩; exact hS _ (hG _ _))
  have : IsArtinianRing (Algebra.adjoin k s) := IsArtinianRing.of_finite k _
  let i := (Algebra.adjoin k s).val.toRingHom
  let G0 : Matrix (Fin d') (Fin d) (Algebra.adjoin k s) :=
    of fun a b => ⟨G a b, Algebra.subset_adjoin ⟨(a, b), rfl⟩⟩
  obtain ⟨C', C, U, e⟩ := exists_mul_mul_left_invertible_of_artinian i Subtype.val_injective ht G0 Q' Q h
  refine ⟨(U * C').map i, C.map i, fun a b => le (C a b).2, ?_⟩
  have := congrArg (·.map i) e
  simp only [← Matrix.mul_assoc, Matrix.map_one i (map_zero _) (map_one _)] at this
  rw [Matrix.map_mul, Matrix.map_mul] at this
  exact this
end BreuilKisin.GaloisInvariantsOfPeriods
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z PadicHodge.G PadicHodge.W Ideal Matrix

namespace BreuilKisin.GaloisInvariantsOfPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem ex_K {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) :
    ∃ K : PadicCoeffField p, FiniteDimensional ℚ_[p] K ∧ K.fixingSubgroup = H :=
  ⟨_, fin_fixed H ho, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩⟩

theorem aB_alg (z : ℤ_[p]) : aB A (algebraMap _ _ z) = zB p A z := congrArg (rB p A) (aR_alg z)

variable (A) in
def qA : ℚ_[p] →+* BmaxPlusWithCoefficients p A := (periodRingBaseChange₂ A).comp padicToBmaxPlus
theorem qA_coe_padicInt_eq_zB (z : ℤ_[p]) : qA A (z : ℚ_[p]) = zB p A z := (congrArg (periodRingBaseChange₂ A) (qB_coe_eq_zB z)).trans (baseChange_padicInt_scalar _ _)
theorem gB_qA_eq (g : Γ p) (a) : gB A g (qA A a) = qA A a :=
  (coeffMap_galois_comm _ g _).symm.trans (congrArg (periodRingBaseChange₂ A) (mor_q _ a))

theorem int_a [Module.Finite ℤ_[p] A] (a : A) : (qA (p := p) A).IsIntegralElem (aB A a) := by
  obtain ⟨P, h1, h2⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) a
  refine ⟨P.map (algebraMap _ _), h1.map _, ?_⟩
  rw [Polynomial.eval₂_map, show (qA A).comp (algebraMap ℤ_[p] ℚ_[p]) = (aB A).comp (algebraMap _ _) from
    RingHom.ext fun z => (qA_coe_padicInt_eq_zB z).trans (aB_alg z).symm, ← Polynomial.hom_eval₂, h2, map_zero]

theorem int_inv (hF : T.Fn p) (hA : FF p A) {H : Subgroup (Γ p)} (ho : IsOpen (H : Set (Γ p))) {b : BmaxPlusWithCoefficients p A}
    (h : ∀ g ∈ H, gB A g b = b) : (qA (p := p) A).IsIntegralElem b := by
  have := hA.1; have := hA.2
  have bij := ((hF A hA).2 _ (Module.finBasis ℤ_[p] A)).B
  obtain ⟨c, rfl⟩ := bij.2 b
  let _ := (qA (p := p) A).toAlgebra
  refine IsIntegral.sum _ fun i _ => IsIntegral.mul (int_a _) ?_
  obtain ⟨a, -, ha⟩ := exists_eq_of_invariant_BdR ho (x := ιp (c i)) fun g hg => by
    have := bij.1 (a₁ := fun i => gB _ g (c i)) (a₂ := c) (by
      have := h g hg
      simp only [map_sum, map_mul, σ_a, RingHom.comp_apply] at this
      simp only [coeffMap_galois_comm, RingHom.comp_apply, this])
    rw [← ιp_σ]
    exact congrArg ιp (congrFun this i)
  obtain ⟨P, h1, h2⟩ := isIntegral_algClosureToBdRPlus a
  refine ⟨P, h1, ?_⟩
  have : Polynomial.eval₂ padicToBmaxPlus (c i) P = 0 := ιp_inj (by
    rw [Polynomial.hom_eval₂, ha, map_zero, ← h2]
    congr 1
    exact RingHom.ext ιp_q)
  exact (Polynomial.hom_eval₂ P padicToBmaxPlus (periodRingBaseChange₂ A) (c i)).symm.trans (by rw [this, map_zero])

theorem tw_val {n : ℕ} (a : ℤ) (ρ : Γ p → GL (Fin n) A) (g : Γ p) : (tw a ρ g).val =
    algebraMap ℤ_[p] A (cyclotomicCharacter (Qp p) p g.toRingEquiv ^ a).val • (ρ g).val := by
  rw [tw, Units.val_mul]
  exact (Matrix.smul_eq_diagonal_mul _ _).symm

theorem zB_chi_pow_smul_dtw_val_map {n : ℕ} (h : ℕ) (ρ : Γ p → GL (Fin n) A) (g : Γ p) :
    zB p A (chi g) ^ h • (dualCyclotomicTwist h ρ g).val.map (aB A) = ((ρ g)⁻¹.val.map (aB (p := p) A))ᵀ := by
  rw [dualCyclotomicTwist, tw_val, Matrix.map_smul' _ _ _ (map_mul _), smul_smul, aB_alg, ← map_pow, ← map_mul, chi,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one, map_one, one_smul]
  rfl

theorem _root_.BreuilKisin.sq (hR : T.PeriodRingPropertiesAll p) (hF : T.Fn p) : T.RectangularToSquare p := by
  rintro A _ _ n h H ρ hA - ho ⟨d, P, Q, h1, h2⟩ ⟨d', P', Q', h1', h2'⟩
  obtain ⟨K, _, rfl⟩ := ex_K ho
  have hC := (hF A hA).1
  have : ∀ i j, ∃ b ∈ CoefficientUnramifiedSubring A K, (P'ᵀ * P) i j = tB p A ^ h * b := fun i j => semi_A hR hF hA h fun g hg => by
    have e0 := congrArg (zB p A (chi g) ^ h • ·) (h1' g hg)
    simp only [← Matrix.smul_mul, zB_chi_pow_smul_dtw_val_map] at e0
    have e1 := congrArg transpose e0
    simp only [transpose_mul, transpose_transpose, transpose_smul] at e1
    have e2 : (P'ᵀ * P).map (gB A g) = zB p A (chi g) ^ h • (P'ᵀ * P) := by
      rw [← Matrix.smul_mul, ← e1, Matrix.map_mul, Matrix.mul_assoc, transpose_map]
      congr 1
      conv_rhs => rw [← h1 g hg, ← Matrix.mul_assoc, ← Matrix.map_mul]
      simp
    exact congrFun (congrFun e2 i) j
  choose G g1 g2 using this
  have e : P'ᵀ * P = tB p A ^ h • of G := Matrix.ext g2
  let _ := (qA (p := p) A).toAlgebra
  let S : Subalgebra ℚ_[p] (BmaxPlusWithCoefficients p A) :=
    { carrier := {b | ∀ g ∈ K.fixingSubgroup, gB A g b = b}
      mul_mem' := fun a b g hg => by rw [map_mul, a g hg, b g hg]
      add_mem' := fun a b g hg => by rw [map_add, a g hg, b g hg]
      algebraMap_mem' := fun a g _ => gB_qA_eq g a }
  obtain ⟨C', C, c1, c2⟩ := sq_abs S (fun x hx => int_inv hF hA ho hx) (t_pow_mem_nonZeroDivisors₂ hC h) (of G)
    (fun a b g hg => galois_fixes_coefficientUnramifiedSubring (g1 a b) hg) Q'ᵀ Q (smul_cancel (t_pow_mem_nonZeroDivisors₂ hC h) (by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← e, ← Matrix.mul_assoc, ← transpose_mul, h2',
        Matrix.mul_assoc, h2]
      simp))
  refine ⟨P * C, C' * P'ᵀ, fun g hg => ?_, swap (t_pow_mem_nonZeroDivisors₂ hC h) ?_⟩
  · have : C.map (gB A g) = C := Matrix.ext fun a b => c1 a b g hg
    rw [Matrix.map_mul, this, ← Matrix.mul_assoc, h1 g hg]
  · rw [← c2, Matrix.mul_assoc, ← Matrix.mul_assoc P'ᵀ, e, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
end
end BreuilKisin.GaloisInvariantsOfPeriods
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.G PadicHodge.W Ideal Matrix

namespace BreuilKisin.GaloisInvariantsOfPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def rI (δ : Γ p) : Qp p →+* BdRPlus p := (fD p).comp (δ⁻¹ : Γ p).toRingEquiv.toRingHom

theorem sh_abs {R : Type} [CommRing R] [IsDomain R] {t u : R} (t0 : t ≠ 0) (t1 : ¬ IsUnit t) (hu : IsUnit u)
    {P Q M M' G G' : Matrix (Fin n) (Fin n) R} {c : ℕ} {lam : Fin n → ℕ} (hM : M' * M = 1) (hG : G * G' = 1)
    (hG' : ∀ l, ∃ i, IsUnit (G' i l)) (h : P * Q = (u * t ^ c) • (1 : Matrix (Fin n) (Fin n) _))
    (h5 : P = M' * diagonal (fun l => t ^ lam l) * G) : (∀ l, lam l ≤ c) ∧
      (∀ k, (∀ l, k ≤ lam l) → ∀ i j, t ^ k ∣ P i j) ∧ ∀ k, (∀ l, lam l + k ≤ c) → ∀ i j, t ^ k ∣ Q i j := by
  have h6 : ∀ i l, (Q * M') i l * t ^ lam l = u * t ^ c * G' i l := fun i l => by
    have := congrArg (· * G')
      (swap (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hu.ne_zero (pow_ne_zero c t0))) h)
    simp only [h5, Matrix.mul_assoc, hG, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] at this
    rw [← Matrix.mul_assoc] at this
    have := congrFun (congrFun this i) l
    rw [mul_diagonal] at this
    exact this
  refine ⟨fun l => ?_, fun k hk i j => ?_, fun k hk i j => ?_⟩
  · obtain ⟨i, hi⟩ := hG' l
    have := hi.dvd_mul_right.1 (Dvd.intro_left _ (h6 i l))
    rw [hu.dvd_mul_left] at this
    exact (pow_dvd_pow_iff t0 t1).1 this
  · rw [h5, Matrix.mul_apply]
    refine Finset.dvd_sum fun l _ => Dvd.dvd.mul_right ?_ _
    rw [mul_diagonal]
    exact (pow_dvd_pow _ (hk l)).mul_left _
  · rw [← Matrix.mul_one Q, ← hM, ← Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.dvd_sum fun l _ => Dvd.dvd.mul_right ?_ _
    rw [← mul_dvd_mul_iff_right (pow_ne_zero (lam l) t0), h6, ← pow_add, add_comm]
    exact ((pow_dvd_pow _ (hk l)).mul_left _).mul_right _

theorem mul_map_apply_mul_pow_eq_pow_mul {R : Type} [CommRing R] [IsDomain R] {t e : R} (t0 : t ≠ 0) (g : R →+* R) (ht : g t = e * t)
    {r M' G G' : Matrix (Fin n) (Fin n) R} {d : ℕ} {lam : Fin n → ℕ} (hG : G * G' = 1) (h8 : G.map g = G)
    (h7 : r * (M' * diagonal (fun l => t ^ lam l) * G).map g = e ^ d • (M' * diagonal (fun l => t ^ lam l) * G))
    (i l) : (r * M'.map g) i l * e ^ lam l = e ^ d * M' i l := by
  rw [Matrix.map_mul, Matrix.map_mul, h8, ← Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    diagonal_map (map_zero _)] at h7
  have h9 := congrArg (· * G') h7
  simp only [Matrix.mul_assoc _ G, hG, Matrix.mul_one] at h9
  have e5 := congrFun (congrFun h9 i) l
  rw [mul_diagonal, Matrix.smul_apply, mul_diagonal, map_pow, ht, mul_pow, ← mul_assoc, smul_eq_mul,
    ← mul_assoc] at e5
  exact mul_right_cancel₀ (pow_ne_zero _ t0) e5

theorem sh_aux {R : Type} [CommRing R] {t x : R} (h0 : Associated t x) {u : R} (hu : IsUnit u) {c : ℕ}
    {P Q : Matrix (Fin n) (Fin n) R} (h : P * Q = (u * t ^ c) • (1 : Matrix (Fin n) (Fin n) _)) :
    ∃ Q', P * Q' = x ^ c • (1 : Matrix (Fin n) (Fin n) _) := by
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨w, rfl⟩ := h0
  refine ⟨(u⁻¹.val * w.val ^ c) • Q, ?_⟩
  rw [Matrix.mul_smul, h, smul_smul, mul_pow]
  congr 1
  linear_combination (w.val ^ c * t ^ c) * u.inv_mul

theorem sh_aux2 {R : Type} [CommRing R] {e : R} (he : IsUnit e) {P P' r : Matrix (Fin n) (Fin n) R}
    (hr : IsUnit r) (h : r * P' = e • P) : ∃ r : GL (Fin n) R, r.val * P' = P := by
  obtain ⟨e, rfl⟩ := he
  obtain ⟨r, rfl⟩ := hr
  exact ⟨e⁻¹ • r, by rw [Units.val_smul, Matrix.smul_mul, h, Units.smul_def, smul_smul]; simp⟩

theorem map_mul_map_mul_diagonal_zpow_eq {ρ : LRep p n} {δ g : Γ p} {M : Matrix (Fin n) (Fin n) (BdRPlus p)} {lam : Fin n → ℕ} {d : ℕ}
    (h : ∀ i l, ((ρ g).val.map (rI δ) * M.map (σDp g)) i l * fD p (epsL g) ^ lam l =
      fD p (epsL g) ^ d * M i l) : (ρ g).val.map (cI δ) * (M.map (thD p)).map (σC g) *
        diagonal (fun l => eC g ^ ((lam l : ℤ) - d)) = M.map (thD p) := by
  refine Matrix.ext fun i l => ?_
  have e6 := congrArg (thD p) (h i l)
  have e : ((ρ g).val.map (rI δ) * M.map (σDp g)).map (thD p) =
      (ρ g).val.map (cI δ) * (M.map (thD p)).map (σC g) := by
    rw [Matrix.map_mul]
    exact congrArg₂ (· * ·) (Matrix.ext fun _ _ => thetaBdR_algClosureToBdRPlus _) (Matrix.ext fun _ _ => thetaBdR_galois _ _)
  rw [map_mul, map_mul, map_pow, map_pow, thetaBdR_algClosureToBdRPlus] at e6
  rw [mul_diagonal, zpow_sub₀ (cyclotomicCharacter_padicComplex_ne_zero g), zpow_natCast, zpow_natCast, mul_div_assoc',
    div_eq_iff (pow_ne_zero _ (cyclotomicCharacter_padicComplex_ne_zero g)), mul_comm _ (eC g ^ d), ← e]
  exact e6

set_option maxHeartbeats 800000 in
theorem shapeD {V : Subgroup (Γ p)} (hV : IsOpen (V : Set (Γ p))) (ρ : LRep p n) (δ : Γ p)
    {P Q : Matrix (Fin n) (Fin n) (BdRPlus p)} {u : BdRPlus p} (hu : IsUnit u) {c d : ℕ}
    (h : P * Q = (u * tD p ^ c) • (1 : Matrix (Fin n) (Fin n) _))
    (h2 : ∀ g ∈ V, (ρ g).val.map (rI δ) * P.map (σDp g) = fD p (epsL g) ^ d • P) :
    ∃ lam : Fin n → ℕ, HasWeightEigenbasis₂ ρ δ (fun l => (lam l : ℤ) - d) ∧ (∀ l, lam l ≤ c) ∧
      (∀ k, (∀ l, k ≤ lam l) → ∀ i j, tD p ^ k ∣ P i j) ∧
      ∀ k, (∀ l, lam l + k ≤ c) → ∀ i j, tD p ^ k ∣ Q i j := by
  have t0 : tD p ≠ 0 := tBdRPlus_associated_xi.ne_zero_iff.2 xB_ne_zero
  obtain ⟨Q', hQ⟩ := sh_aux tBdRPlus_associated_xi hu h
  obtain ⟨G, M, lam, ⟨G, rfl⟩, h3, h4, ⟨M, rfl⟩⟩ := core_aux _ tBdRPlus_associated_xi galois_tBdRPlus n c V P Q' hV hQ fun g hg =>
    sh_aux2 (((epsL g).isUnit.map (fD p)).pow d) ((ρ g).isUnit.map (rI δ).mapMatrix) (h2 g hg)
  have h5 : P = M⁻¹.val * diagonal (fun l => tD p ^ lam l) * G.val.map (fD p) := by
    rw [mul_assoc, Units.eq_inv_mul_iff_mul_eq, h4]
  refine ⟨lam, ⟨V, GeneralLinearGroup.map (thD p) M⁻¹, hV, fun g hg => ?_⟩,
    sh_abs t0 (tBdRPlus_associated_xi.isUnit_iff.not.2 prime_xB.not_isUnit) hu M.inv_mul (map_inv_mul (fD p) G) (fun l => ?_) h h5⟩
  · have h8 : (G.val.map (fD p)).map (σDp g) = G.val.map (fD p) := by
      conv_rhs => rw [← h3 g hg]
      exact Matrix.ext fun _ _ => galois_algClosureToBdRPlus _ _
    have h7 := h2 g hg
    rw [h5] at h7
    exact map_mul_map_mul_diagonal_zpow_eq (mul_map_apply_mul_pow_eq_pow_mul t0 _ (galois_tBdRPlus g) (map_inv_mul (fD p) G) h8 h7)
  · obtain ⟨i, hi⟩ : ∃ i, G⁻¹.val i l ≠ 0 := by
      by_contra hc
      push Not at hc
      have := congrFun (congrFun G.mul_inv l) l
      rw [Matrix.mul_apply, one_apply_eq, Finset.sum_eq_zero fun i _ => by rw [hc, mul_zero]] at this
      exact zero_ne_one this
    exact ⟨i, (Ne.isUnit hi).map (fD p)⟩

end
end BreuilKisin.GaloisInvariantsOfPeriods
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.G PadicHodge.W Ideal Matrix

namespace BreuilKisin.GaloisInvariantsOfPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]
def sgI (E : PadicCoeffField p) (δ : Γ p) : Sg E := ((δ⁻¹ : Γ p) : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val
def pI (σ : Sg E) : BmaxPlusWithCoefficients p (OE E) →+* BdRPlus p := (piD σ).comp (io (integers_isCoefficientRing E))
theorem pI_tB (σ : Sg E) : pI σ (tB p _) = tD p := by
  rw [pI, RingHom.comp_apply, coe_bmaxToDeRham_eq_iota, ← (ex_t (p := p) PadicHodge.max drs).choose_spec.2.2 _ (integers_isCoefficientRing E), deRhamProj_inclusion]; rfl
theorem pI_zB_chi (σ : Sg E) (g : Γ p) : pI σ (zB p _ (chi g)) = fD p (epsL g) := by
  rw [cyclotomicCharacter_val_eq_algebraMap, algClosureToBdRPlus_padicInt, ← deRhamProj_inclusion σ (aD p _), jD_aD_eq_rD_iR, ← io_rB_eq_rD (integers_isCoefficientRing E)]; rfl

theorem xiD_pow_dvd_iota_of_forall_dvd_pI {x : BmaxPlusWithCoefficients p (OE E)} {k : ℕ} (h : ∀ δ, tD p ^ k ∣ pI (sgI E δ) x) :
    xiD p _ ^ k ∣ iota p _ x := by
  have : ∀ σ : Sg E, xiBdRPlus p ^ k ∣ pI σ x := fun σ => by
    obtain ⟨δ, hδ⟩ := ex_ext σ
    obtain rfl : sgI E δ⁻¹ = σ := AlgHom.ext fun a => by rw [← hδ, sgI, inv_inv]; rfl
    exact (pow_dvd_pow_of_dvd tBdRPlus_associated_xi.symm.dvd k).trans (h _)
  choose y hy using this
  obtain ⟨z, hz⟩ := deRhamProj_bijective.2 y
  refine ⟨z, deRhamProj_ext fun σ => ?_⟩
  rw [map_mul, map_pow, deRhamProj_xi, show piD σ z = y σ from congrFun hz σ, ← hy, ← coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)]; rfl

theorem pI_aB (σ : Sg E) (a) : pI σ (aB _ a) = fD p (σ (toE E a)) :=
  (congrArg (piD σ) (io_rB_eq_rD (integers_isCoefficientRing E) _)).trans (deRhamProj_coeff _ _)
theorem pI_sgI_aB (δ : Γ p) (a) : pI (sgI E δ) (aB (OE E) a) = ((rI δ).comp (OE E).val.toRingHom) a := by
  rw [pI_aB, rI, RingHom.comp_apply, RingHom.comp_apply]
  exact congrArg (fD p) rfl
theorem pI_gB_of_comp_eq {σ : Sg E} {g : Γ p} (e1 : (g : Qp p →ₐ[ℚ_[p]] Qp p).comp σ = σ) (y) :
    pI σ (gB _ g y) = σDp g (pI σ y) := by
  have : io (integers_isCoefficientRing E) (gB _ g y) = gD _ g (io (integers_isCoefficientRing E) y) := io_naturality _ _ _ _ y
  have h := deRhamProj_galois g σ (io (integers_isCoefficientRing E) y)
  rw [e1, ← this] at h
  exact h
theorem map_rel {O B D : Type} [CommRing O] [CommRing B] [CommRing D] (π : B →+* D) (a : O →+* B)
    (g : B →+* B) (g' : D →+* D) (r : O →+* D) (h1 : ∀ x, π (a x) = r x) (h2 : ∀ x, π (g x) = g' (π x))
    {ρ : Matrix (Fin n) (Fin n) O} {d : ℕ} {P : Matrix (Fin n) (Fin d) B} {z : B}
    (h : ρ.map a * P.map g = z • P) : ρ.map r * (P.map π).map g' = π z • P.map π := by
  rw [show π z • P.map π = (z • P).map π from Matrix.ext fun _ _ => (map_mul π _ _).symm, ← h, Matrix.map_mul]
  exact congrArg₂ (· * ·) (Matrix.ext fun _ _ => (h1 _).symm) (Matrix.ext fun _ _ => (h2 _).symm)

set_option maxHeartbeats 800000 in
theorem shapeE {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) (OE E)} (hρ : IsRepL H (toL ρ)) (δ : Γ p)
    {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))} {u : BmaxPlusWithCoefficients p (OE E)} (hu : IsUnit u) {c d : ℕ}
    (h : P * Q = (u * tB p _ ^ c) • (1 : Matrix (Fin n) (Fin n) _))
    (h2 : ∀ g ∈ H, (ρ g).val.map (aB (OE E)) * P.map (gB (OE E) g) = zB p (OE E) (chi g) ^ d • P) :
    ∃ lam : Fin n → ℕ, HasHT H (toL ρ) δ (Finset.univ.val.map fun l => (lam l : ℤ) - d) ∧ (∀ l, lam l ≤ c) ∧
      (∀ k, (∀ l, k ≤ lam l) → ∀ i j, tD p ^ k ∣ pI (sgI E δ) (P i j)) ∧
      ∀ k, (∀ l, lam l + k ≤ c) → ∀ i j, tD p ^ k ∣ pI (sgI E δ) (Q i j) := by
  obtain ⟨U, hU, hUf⟩ := open_fix E
  have hcont : Continuous (MulAut.conj δ).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  obtain ⟨lam, a, b⟩ := shapeD (V := H ⊓ U.comap (MulAut.conj δ).toMonoidHom)
    (hρ.1.inter (hU.preimage hcont)) (toL ρ) δ (P := P.map (pI (sgI E δ))) (Q := Q.map (pI (sgI E δ)))
    (hu.map (pI (sgI E δ))) (c := c) (d := d) (by
      rw [← Matrix.map_mul, h, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        map_mul, map_pow, pI_tB]) fun g hg => by
      have e1 : (g : Qp p →ₐ[ℚ_[p]] Qp p).comp (sgI E δ) = sgI E δ := AlgHom.ext fun a => by
        have := hUf _ (show δ * g * δ⁻¹ ∈ U from hg.2) a a.2
        exact δ.eq_symm_apply.2 this
      have := map_rel (pI (sgI E δ)) (aB (OE E)) (gB (OE E) g) (σDp g) ((rI δ).comp (OE E).val.toRingHom)
        (pI_sgI_aB δ) (pI_gB_of_comp_eq e1) (h2 g hg.1)
      rw [map_pow, pI_zB_chi] at this
      exact this
  exact ⟨lam, a.has hρ, b⟩
end
end BreuilKisin.GaloisInvariantsOfPeriods
end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.G PadicHodge.W Ideal Matrix

namespace BreuilKisin.GaloisInvariantsOfPeriods
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem φ_iter {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A} {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {c d : ℕ}
    (h : P * Q = tB p A ^ c • (1 : Matrix (Fin n) (Fin n) _))
    (h2 : ∀ g ∈ H, (ρ g).val.map (aB A) * P.map (gB A g) = zB p A (chi g) ^ d • P) (m : ℕ) :
    (∃ u, IsUnit u ∧ P.map (fB A)^[m] * Q.map (fB A)^[m] = (u * tB p A ^ c) • (1 : Matrix (Fin n) (Fin n) _)) ∧
    ∀ g ∈ H, (ρ g).val.map (aB A) * (P.map (fB A)^[m]).map (gB A g) =
      zB p A (chi g) ^ d • P.map (fB A)^[m] := by
  induction m with
  | zero => exact ⟨⟨1, isUnit_one, by rw [one_mul]; exact h⟩, h2⟩
  | succ m ih =>
    obtain ⟨⟨u, hu, e⟩, e2⟩ := ih
    simp only [Function.iterate_succ', ← Matrix.map_map]
    refine ⟨⟨fB A u * p ^ c, (hu.map _).mul (isUnit_p_bmaxPlusWithCoefficients.pow c), ?_⟩, fun g hg => ?_⟩
    · rw [← Matrix.map_mul, e, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _),
        map_mul, map_pow, t_phi, mul_pow, mul_assoc]
    · have := congrArg (·.map (fB A)) (e2 g hg)
      simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul (fB A)), map_pow, frobenius_padicInt_scalar] at this
      rw [← this]
      congr 1
      · exact Matrix.ext fun _ _ => (frobenius_coefficient _).symm
      · exact Matrix.ext fun _ _ => σB_φB _ _

theorem wt_ne {H : Subgroup (Γ p)} {ρ : LRep p n} {δ} {a : Fin n → ℤ}
    (h : HasHT H ρ δ (Finset.univ.val.map a)) (i : ℤ) :
    Module.finrank (Qp p) (HodgeTateSpace H ρ δ i) ≠ 0 ↔ ∃ l, a l = i := by
  rw [← h i, Multiset.count_ne_zero, Multiset.mem_map]
  simp

theorem admS_of_hodgeTate_weights_bounded (hR : T.PeriodRingPropertiesAll p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {H : Subgroup (Γ p)}
    {ρ : Γ p → GL (Fin n) (OE E)} (hρ : IsRepL H (toL ρ)) {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))}
    {c d h : ℕ} (h1 : P * Q = tB p (OE E) ^ c • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))))
    (h2 : ∀ g ∈ H, (ρ g).val.map (aB (OE E)) * P.map (gB (OE E) g) = zB p (OE E) (chi g) ^ d • P)
    (hw : ∀ γ (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace H (toL ρ) γ i) ≠ 0 → 0 ≤ i ∧ i ≤ h) : IsCrystallineWithBasis H ρ h := by
  have hC := integers_isCoefficientRing E
  have h1' : P * (tB p (OE E) ^ (d + h) • Q) = tB p (OE E) ^ (c + (d + h)) • (1 : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE E))) := by
    rw [Matrix.mul_smul, h1, smul_smul, ← pow_add, add_comm]
  have key : ∀ m δ i j, tD p ^ d ∣ pI (sgI E δ) ((fB (OE E))^[m] (P i j)) ∧
      tD p ^ c ∣ pI (sgI E δ) ((fB (OE E))^[m] ((tB p (OE E) ^ (d + h) • Q) i j)) := fun m δ i j => by
    obtain ⟨⟨u, hu, e⟩, e2⟩ := φ_iter h1' h2 m
    obtain ⟨lam, a1, -, a2, a3⟩ := shapeE hρ δ hu e e2
    have := fun l => hw δ _ ((wt_ne a1 _).2 ⟨l, rfl⟩)
    exact ⟨a2 d (fun l => by have := this l; omega) i j, a3 c (fun l => by have := this l; omega) i j⟩
  choose P0 hP using fun i j => (hR _ hC).tcrit d (P i j) fun m => xiD_pow_dvd_iota_of_forall_dvd_pI fun δ => (key m δ i j).1
  choose Q0 hQ using fun i j => (hR _ hC).tcrit c _ fun m => xiD_pow_dvd_iota_of_forall_dvd_pI fun δ => (key m δ i j).2
  obtain rfl : P = tB p (OE E) ^ d • of P0 := Matrix.ext hP
  rw [show tB p (OE E) ^ (d + h) • Q = tB p (OE E) ^ c • of Q0 from Matrix.ext hQ] at h1'
  refine ⟨of P0, of Q0, fun g hg => smul_cancel
    (mul_mem ((chi_unit g).pow d).mem_nonZeroDivisors (t_pow_mem_nonZeroDivisors₂ hC d)) ?_, smul_cancel (t_pow_mem_nonZeroDivisors₂ hC (c + d)) ?_⟩
  · have := h2 g hg
    rwa [Matrix.map_smul' _ _ _ (map_mul _), galois_t_pow, Matrix.mul_smul, smul_smul] at this
  · rw [smul_smul, ← pow_add, add_assoc, ← h1', Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← pow_add]

theorem psh_detTwist {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (x : A →ₐ[ℤ_[p]] A') (h : ℕ)
    (ρ : Γ p → GL (Fin n) A) : psh x.toRingHom (dualCyclotomicTwist h ρ) = dualCyclotomicTwist h (psh x.toRingHom ρ) := by
  funext g
  refine Units.ext ?_
  change (dualCyclotomicTwist h ρ g).val.map x.toRingHom = _
  rw [dualCyclotomicTwist, dualCyclotomicTwist, tw_val, tw_val, Matrix.map_smul' _ _ _ (map_mul _)]
  congr 1
  exact x.commutes _

theorem AdmS.adm1_of_admS {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A} {h : ℕ} (a : IsCrystallineWithBasis H ρ h) : TPowMemSpanInvariants H ρ h :=
  let ⟨P, Q, b⟩ := a; ⟨n, P, Q, b⟩

theorem inc_ne {E E' : PadicCoeffField p} (le : E ≤ E') {a : OE E} (h : a ≠ 0) : inc le a ≠ 0 :=
  fun e => h (Subtype.ext (congrArg Subtype.val e :))

theorem _root_.BreuilKisin.int (hR : T.PeriodRingPropertiesAll p) (hF : T.Fn p) (hO : T.Ops p) : T.Int p := by
  intro E n h H ρ fd hρ
  constructor
  · rintro ⟨P, Q, h1, h2⟩
    refine ⟨(crysMax n E H ρ fd hρ).2 ⟨E, le_rfl, P, Q, h, 0, fd, h2, fun g hg => by
      rw [pow_zero, one_smul]; exact h1 g hg⟩, fun γ i hi => ?_⟩
    obtain ⟨lam, a1, a2, -⟩ := shapeE hρ γ (P := P) (Q := Q) (c := h) isUnit_one (d := 0)
      (by rw [one_mul]; exact h2) fun g hg => by
      rw [pow_zero, one_smul]; exact h1 g hg
    obtain ⟨l, rfl⟩ := (wt_ne a1 i).1 hi
    have := a2 l
    omega
  · rintro ⟨hc, hw⟩
    obtain ⟨E', le, P, Q, c, d, fd', h1, h2⟩ := (crysMax n E H ρ fd hρ).1 hc
    have a : IsCrystallineWithBasis H (psh (inc le).toRingHom ρ) h := admS_of_hodgeTate_weights_bounded hR (ρ := psh (inc le).toRingHom ρ) hρ h1 h2 hw
    have ff : FF p (OE E) := ⟨inferInstance, inferInstance⟩
    refine BreuilKisin.sq hR hF _ n h H ρ ff inferInstance hρ.1
      (hO.pts _ n h H _ ff fun x hx => ⟨E', inc le, fd', inc_ne le hx, AdmS.adm1_of_admS a⟩)
      (hO.pts _ n h H _ ff fun x hx => ⟨E', inc le, fd', inc_ne le hx, ?_⟩)
    rw [psh_detTwist]
    exact AdmS.adm1_of_admS (hO.dual _ n h H _ (integers_isCoefficientRing E') a)
end
end BreuilKisin.GaloisInvariantsOfPeriods
end
