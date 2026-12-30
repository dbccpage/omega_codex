import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Traces
noncomputable section
namespace ArtinSoluble.G.Descent
open Finset Matrix Charts
open MvPowerSeries (coeff)
set_option linter.unusedSectionVars false
variable {ι κ μ Δ R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Δ] [DecidableEq Δ]

def defect (N : Matrix ι ι R) (a b : κ → ι) : Matrix ι ι R :=
  (N.submatrix a b).det • N - N.submatrix id b * (N.submatrix a b).adjugate * N.submatrix a id

theorem defect_map (f : R →+* S) (N : Matrix ι ι R) (a b : κ → ι) : defect (N.map f) a b = (defect N a b).map f := by
  have h1 := f.map_adjugate (N.submatrix a b)
  have h2 := f.map_det (N.submatrix a b)
  simp only [RingHom.mapMatrix_apply] at h1 h2
  simp only [defect, submatrix_map, ← h1, ← h2, ← Matrix.map_mul]
  ext; simp [-Matrix.map_mul]

theorem defect_eq_zero {N : Matrix ι ι R} {a b : κ → ι} (h : IsUnit (N.submatrix a b).det) :
    defect N a b = 0 ↔ N = N.submatrix id b * (N.submatrix a b)⁻¹ * N.submatrix a id := by
  rw [defect, sub_eq_zero, ← h.smul_left_cancel (x := N), Matrix.inv_def, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    Ring.mul_inverse_cancel _ h, one_smul]

theorem eq_of_minors {N : Matrix ι ι R} {a b : κ → ι} (h : IsUnit (N.submatrix a b).det)
    (m : ∀ k, Fintype.card κ < k → ∀ a b : Fin k → ι, (N.submatrix a b).det = 0) :
    N = N.submatrix id b * (N.submatrix a b)⁻¹ * N.submatrix a id := by
  ext i j
  let e := (Fintype.equivFin (κ ⊕ Unit)).symm
  have := m _ (by simp) (Sum.elim a (fun _ => i) ∘ e) (Sum.elim b (fun _ => j) ∘ e)
  let _ := invertibleOfIsUnitDet _ h
  rw [← submatrix_submatrix, det_submatrix_equiv_self, show N.submatrix (Sum.elim a fun _ : Unit => i) (Sum.elim b fun _ : Unit => j) =
    fromBlocks (N.submatrix a b) (N.submatrix a fun _ => j) (N.submatrix (fun _ => i) b) (N.submatrix (fun _ => i) fun _ => j) by
      ext (_ | _) (_ | _) <;> rfl, det_fromBlocks₁₁, h.mul_right_eq_zero, det_unique, invOf_eq_nonsing_inv] at this
  exact sub_eq_zero.1 this

section
variable (ρ : R →+* Matrix Δ Δ S)
def big (M : Matrix ι μ R) : Matrix (ι × Δ) (μ × Δ) S := of fun a b => ρ (M a.1 b.1) a.2 b.2

theorem big_mul (M : Matrix ι κ R) (N : Matrix κ μ R) : big ρ (M * N) = big ρ M * big ρ N := by
  ext; simp [big, mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem big_add (M N : Matrix ι κ R) : big ρ (M + N) = big ρ M + big ρ N := by ext; simp [big]

theorem big_diagonal {t : ι → R} {s : ι → S} (h : ∀ i, ρ (t i) = diagonal fun _ => s i) : big ρ (diagonal t) = diagonal fun a => s a.1 := by
  ext ⟨i, d⟩ ⟨j, e⟩; by_cases n : i = j <;> simp [big, diagonal_apply, n, h]

theorem big_one : big ρ (1 : Matrix ι ι R) = 1 := big_diagonal ρ (s := fun _ => 1) (by simp)

theorem big_inv {M : Matrix ι ι R} (h : IsUnit M.det) : (big ρ M)⁻¹ = big ρ M⁻¹ ∧ IsUnit (big ρ M).det := by
  have : big ρ M * big ρ M⁻¹ = 1 := by rw [← big_mul, mul_nonsing_inv _ h, big_one]
  exact ⟨inv_eq_right_inv this, isUnit_det_of_right_inverse this⟩

theorem exists_series : ∃ P : MvPowerSeries ι R →+* Matrix Δ Δ (MvPowerSeries ι S), ∀ f d e m, coeff m (P f d e) = ρ (coeff m f) d e := by
  obtain ⟨P, h⟩ : ∃ P : MvPowerSeries ι R → Matrix Δ Δ (MvPowerSeries ι S), ∀ f d e m, coeff m (P f d e) = ρ (coeff m f) d e :=
    ⟨fun f => of fun d e m => ρ (coeff m f) d e, fun _ _ _ _ => rfl⟩
  refine ⟨.mk' ⟨⟨P, ?_⟩, fun f g => ?_⟩ fun f g => ?_, h⟩ <;> ext d e m
  · by_cases n : d = e <;> by_cases z : m = 0 <;> simp only [h, one_apply, MvPowerSeries.coeff_one, n, z, if_true, if_false, map_one, map_zero, Matrix.zero_apply]
  · simp only [h, mul_apply, MvPowerSeries.coeff_mul, map_sum, map_mul, Matrix.sum_apply]; exact sum_comm
  · simp [h]

theorem coeff_logDeriv_principalMinor_big (M : Matrix ι ι R) (i d m) : coeff m (logDerivSeries Prod.fst (pminor (big ρ M)) (i, d)) = ρ (coeff m (logDerivSeries id (pminor M) i)) d d := by
  obtain ⟨P, h⟩ := exists_series (ι := ι) ρ
  have u := isUnit_ev id (pminor_empty M)
  have u' := isUnit_ev Prod.fst (pminor_empty (big ρ M))
  simp only [logDerivSeries, ← principalMinor_map₂, id] at u u' ⊢
  rw [slope_pminor u, slope_pminor u', principalMinor_singleton, principalMinor_singleton, ← h]
  rw [ev_pminor] at u
  have e1 : (big ρ M).map MvPowerSeries.C = big P (M.map MvPowerSeries.C) := by
    ext a b m; simp only [big, map_apply, of_apply, h, MvPowerSeries.coeff_C]; split_ifs <;> simp
  have e2 := big_diagonal P (t := MvPowerSeries.X) (s := MvPowerSeries.X) fun i => by
    ext a b m; simp only [h, MvPowerSeries.coeff_X, diagonal_apply]; split_ifs <;> simp [*, MvPowerSeries.coeff_X]
  rw [matrixResolventSlope, e1, ← e2, ← big_one P, ← big_mul, ← big_add, (big_inv P u).1, ← big_mul]; rfl
end

variable [CommGroup Δ]

def reg : MonoidAlgebra S Δ →+* Matrix Δ Δ S where
  toFun x := of fun g h => x.coeff (g⁻¹ * h)
  map_one' := by ext g h; simp [MonoidAlgebra.one_def, Finsupp.single_apply, one_apply, eq_inv_mul_iff_mul_eq]
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    ext g h
    rw [of_apply, MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp), mul_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => by simp [mul_assoc]

@[simp] theorem reg_apply (x : MonoidAlgebra S Δ) (g h) : reg x g h = x.coeff (g⁻¹ * h) := rfl

def ofFun (a : Δ → S) : MonoidAlgebra S Δ := ⟨Finsupp.equivFunOnFinite.symm a⟩

@[simp] theorem coeff_ofFun (a : Δ → S) (d) : (ofFun a).coeff d = a d := rfl

def at' (ν : Δ →* Sˣ) : MonoidAlgebra S Δ →ₐ[S] S := MonoidAlgebra.lift S S Δ ((Units.coeHom S).comp ν)

theorem at_apply (ν : Δ →* Sˣ) (x : MonoidAlgebra S Δ) : at' ν x = ∑ d, x.coeff d * ν d := by
  rw [at', MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp)]; rfl

theorem sub_aug_mem {I : Ideal (MonoidAlgebra S Δ)} (h : ∀ g, MonoidAlgebra.of S Δ g - 1 ∈ I) (x) : x - algebraMap S _ (at' 1 x) ∈ I := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simpa only [map_add, add_sub_add_comm] using add_mem hx hy
  | single g r => simpa [at', mul_sub] using I.mul_mem_left (.single 1 r) (h g)

theorem dvd_sub_aug {δ : Δ} (h : ∀ g, ∃ n : ℕ, δ ^ n = g) (x) : MonoidAlgebra.of S Δ δ - 1 ∣ x - algebraMap S _ (at' 1 x) :=
  Ideal.mem_span_singleton.1 <| sub_aug_mem (fun g => by
    obtain ⟨n, rfl⟩ := h g
    rw [map_pow, Ideal.mem_span_singleton]; exact sub_one_dvd_pow_sub_one _ _) x

variable {p : ℕ} [Fact p.Prime]

theorem nilpotent_sub_aug (hΔ : IsPGroup p Δ) (hp : IsNilpotent (p : S)) (x : MonoidAlgebra S Δ) : IsNilpotent (x - algebraMap S _ (at' 1 x)) := by
  refine nilpotent_iff_mem_prime.2 fun P _ => sub_aug_mem (fun g => ?_) x
  obtain ⟨k, hk⟩ := hΔ g
  have : CharP (MonoidAlgebra S Δ ⧸ P) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    simpa using (hp.map (algebraMap S (MonoidAlgebra S Δ ⧸ P))).eq_zero)
  refine Ideal.Quotient.eq_zero_iff_mem.1 (IsNilpotent.eq_zero ⟨p ^ k, ?_⟩)
  rw [map_sub, sub_pow_char_pow, ← map_pow, ← map_pow, hk, map_one, map_one, one_pow, sub_self]

theorem isUnit_of_aug (hΔ : IsPGroup p Δ) (hp : IsNilpotent (p : S)) {x : MonoidAlgebra S Δ} (h : IsUnit (at' 1 x)) : IsUnit x := by
  simpa only [sub_add_cancel] using (nilpotent_sub_aug hΔ hp x).isUnit_add_right_of_commute (h.map (algebraMap S _)) (.all _ _)

def push (N : Matrix (ι × Δ) (ι × Δ) S) : Matrix ι ι S := of fun i j => ∑ d, N (i, 1) (j, d)

def IsInv (N : Matrix (ι × Δ) (ι × Δ) S) : Prop := ∀ i j h g g', N (i, h * g) (j, h * g') = N (i, g) (j, g')

variable {N : Matrix (ι × Δ) (ι × Δ) S}

theorem push_map (f : S →+* S') : push (N.map f) = (push N).map f := by ext; simp [push]

theorem IsInv.map (h : IsInv N) (f : S →+* S') : IsInv (N.map f) := fun i j a b c => congrArg f (h i j a b c)

theorem IsInv.eq (h : IsInv N) (i j g g') : N (i, g) (j, g') = N (i, 1) (j, g⁻¹ * g') := by rw [← h i j g⁻¹, inv_mul_cancel]

theorem IsInv.exists (h : IsInv N) : ∃ M : Matrix ι ι (MonoidAlgebra S Δ), N = big reg M ∧ push N = M.map (at' (S := S) (Δ := Δ) 1).toRingHom :=
  ⟨of fun i j => ofFun fun d => N (i, 1) (j, d), by ext; exact h.eq .., by ext; simp [push, at_apply]⟩

theorem IsInv.skew (h : IsInv N) (s : IsSkew id N) : IsSkew id (push N) := fun i j => by
  simp only [push, of_apply, ← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.inv Δ) _ _ fun d => (s (i, d) (j, 1)).trans ?_
  rw [h.eq]; simp

theorem IsInv.isUnit (h : IsInv N) (hΔ : IsPGroup p Δ) (hp : IsNilpotent (p : S)) {a b : κ → ι} (u : IsUnit ((push N).submatrix a b).det) :
    IsUnit (N.submatrix (Prod.map a id) (Prod.map b id)).det ∧
    ((∀ k, Fintype.card κ * Fintype.card Δ < k → ∀ a b : Fin k → ι × Δ, (N.submatrix a b).det = 0) → defect (push N) a b = 0) := by
  obtain ⟨M, rfl, e⟩ := h.exists
  rw [e] at u ⊢
  have v : IsUnit (M.submatrix a b).det := isUnit_of_aug hΔ hp (by rw [AlgHom.map_det]; exact u)
  have v' : IsUnit (big (reg (S := S) (Δ := Δ)) (M.submatrix a b)).det := (big_inv _ v).2
  refine ⟨v', fun m => ?_⟩
  have : big reg M = big reg (M.submatrix id b) * (big reg (M.submatrix a b))⁻¹ * big reg (M.submatrix a id) :=
    eq_of_minors (N := big (reg (S := S) (Δ := Δ)) M) (a := Prod.map a id) (b := Prod.map b id) v' (by simpa using m)
  rw [(big_inv reg v).1, ← big_mul, ← big_mul] at this
  rw [defect_map, (defect_eq_zero v).2, Matrix.map_zero _ (map_zero _)]
  ext i j d; simpa [big] using congr($this (i, 1) (j, d))

structure Tower (a : Finset ι → MonoidAlgebra S Δ) (A' : Finset (ι × Δ) → S) : Prop where
  one : a ∅ = 1
  one' : A' ∅ = 1
  trace : ∀ i m, (coeff m (logDerivSeries id a i)).coeff 1 = coeff m (logDerivSeries Prod.fst A' (i, 1))
  gen : ∀ q, ∃ (δ : Δ) (u : _), (∀ g, ∃ n : ℕ, δ ^ n = g) ∧ IsUnit (at' 1 u) ∧ a {q} = (MonoidAlgebra.of S Δ δ - 1) * u

theorem aug_map (f : S →+* S') (x : MonoidAlgebra S Δ) : at' 1 (MonoidAlgebra.mapRingHom Δ f x) = f (at' 1 x) := by simp [at_apply]

variable {a : Finset ι → MonoidAlgebra S Δ} {A' : Finset (ι × Δ) → S}

theorem Tower.map (h : Tower a A') (f : S →+* S') : Tower (fun J => MonoidAlgebra.mapRingHom Δ f (a J)) fun J => f (A' J) where
  one := by rw [h.one, map_one]
  one' := by rw [h.one', map_one]
  trace i m := by rw [← map_coeff_logDeriv _ _ h.one, ← map_coeff_logDeriv _ _ h.one', MonoidAlgebra.coeff_mapRingHom, h.trace]
  gen q := by
    obtain ⟨δ, u, h1, h2, h3⟩ := h.gen q
    exact ⟨δ, MonoidAlgebra.mapRingHom Δ f u, h1, aug_map f u ▸ h2.map f, by simp [h3]⟩

theorem Tower.surj (t : Tower a A') (hΔ : IsPGroup p Δ) (hp : IsNilpotent (p : S)) (q) : Function.Surjective (Polynomial.aeval (R := S) (-a {q})) := by
  obtain ⟨δ, u, h1, h2, h3⟩ := t.gen q
  have z : at' 1 (-a {q}) = 0 := by simp [h3, at']
  obtain ⟨n, hn⟩ := nilpotent_sub_aug hΔ hp (-a {q})
  rw [z, map_zero, sub_zero] at hn
  have key (n : ℕ) : ∀ x, ∃ (P : Polynomial S) (y : _), P.aeval (-a {q}) + (-a {q}) ^ n * y = x := by
    induction n with
    | zero => exact fun x => ⟨0, x, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨x', hx⟩ : -a {q} ∣ x - algebraMap S _ (at' 1 x) := by
        rw [neg_dvd, h3, (isUnit_of_aug hΔ hp h2).mul_right_dvd]; exact dvd_sub_aug h1 x
      obtain ⟨P, y, rfl⟩ := ih x'
      refine ⟨.C (at' 1 x) + .X * P, y, ?_⟩
      rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]; linear_combination -hx
  intro x
  obtain ⟨P, y, e⟩ := key n x
  exact ⟨P, by rwa [hn, zero_mul, add_zero] at e⟩

theorem Tower.pminor_push (t : Tower a (pminor N)) (h : IsInv N) (hΔ : IsPGroup p Δ) (hp : IsNilpotent (p : S)) (d : ∀ q, push N q q = 0) (J) :
    pminor (push N) J = at' 1 (a J) := by
  obtain ⟨M, rfl, e⟩ := h.exists
  rw [e] at d ⊢
  rw [principalMinor_map₂]
  let E : MonoidAlgebra S Δ ≃ₗ[S] Δ → S := (MonoidAlgebra.coeffLinearEquiv S).trans (Finsupp.linearEquivFunOnFinite S S Δ)
  have hE (x d) : E x d = x.coeff d := rfl
  refine (aug_eq (LinearMap.proj 1 ∘ₗ E.toLinearMap) E (fun d => .single d⁻¹ 1) (by simp [hE]) (at' 1) t.one (pminor_empty M)
    (fun i m => by simp [hE, t.trace, coeff_logDeriv_principalMinor_big]) (t.surj hΔ hp) (fun q => ?_) J).symm
  obtain ⟨δ, u, h1, h2, h3⟩ := t.gen q
  rw [principalMinor_singleton]; exact Eq.trans (by simp [h3, at']) (d q).symm

end ArtinSoluble.G.Descent
