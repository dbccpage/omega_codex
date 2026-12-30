import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ThreeCircles.Main
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.BoundaryVector
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N h : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] (F : Model 𝔈 K)
open Matrix
open Polynomial (X)
open Highest (cochar diffs)

section
variable {R R' : Type} [CommRing R] [CommRing R'] (𝒱 : Weight N) (A B : Matrix (Fin N) (Fin N) R)

def vc : 𝒱.d → R := 𝒱.ρ A *ᵥ (𝒱.vec ·)
def cl (u : 𝒱.d) (n : Fin N → ℕ) (A : Matrix (Fin N) (Fin N) R) : R := vc 𝒱 A u * ∏ i, A i 0 ^ n i

theorem map_vc (f : R →+* R') (u) : f (vc 𝒱 A u) = vc 𝒱 (A.map f) u := by simp [vc, mulVec, dotProduct, Highest.apply_ρ]
theorem map_cl (f : R →+* R') (u n) : f (cl 𝒱 u n A) = cl 𝒱 u n (A.map f) := by simp [cl, map_vc]
theorem map_cochar (f : R →+* R') (z) : (cochar N z).map f = cochar N (f z) := by simp [cochar]
theorem vc_mul : vc 𝒱 (A * B) = 𝒱.ρ A *ᵥ vc 𝒱 B := by simp [vc]
theorem vc_upper (h : B.BlockTriangular id) (u) : vc 𝒱 (A * B) u = Highest.top (diffs 𝒱) B * vc 𝒱 A u := by
  rw [vc_mul, vc, Highest.ρ_vec 𝒱 h, mulVec_smul]; rfl

def ord : ℕ := ∑ i : Fin N, i * 𝒱.hw i

def err (u : 𝒱.d) : R[X] := vc 𝒱 (cochar N X * B.map Polynomial.C) u - X ^ ord 𝒱 * .C (Highest.top (diffs 𝒱) B * 𝒱.vec u)

theorem err_lower (hl : ∀ i j, i < j → B i j = 0) (u) : X ^ (ord 𝒱 + 1) ∣ err 𝒱 B u := by
  let l : Matrix (Fin N) (Fin N) R[X] := .of fun i j => .C (B i j) * X ^ ((i : ℕ) - j)
  have h1 : cochar N X * B.map Polynomial.C = l * cochar N X := Matrix.ext fun i j => by
    simp only [cochar, diagonal_mul, mul_diagonal, map_apply, l, of_apply]
    obtain h | h := lt_or_ge i j
    · simp [hl i j h]
    · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h, mul_comm]
  have h2 : l.map (Polynomial.evalRingHom 0) = diagonal fun i => B i i := Matrix.ext fun i j => by
    obtain h | rfl | h := lt_trichotomy i j
    · simp [l, hl i j h, h.ne]
    · simp [l]
    · simp [l, h.ne', Nat.sub_ne_zero_of_lt h]
  have h3 : Highest.top (diffs 𝒱) (cochar N (X : R[X])) = X ^ ord 𝒱 := by
    simp [cochar, Highest.top_upper _ (blockTriangular_diagonal _), Highest.sum_diffs, ← pow_mul, Finset.prod_pow_eq_pow_sum, ord]
  rw [err, h1, vc_upper 𝒱 l (cochar N X) (blockTriangular_diagonal _), h3, ← mul_sub, pow_succ]
  refine mul_dvd_mul_left _ (Polynomial.X_dvd_iff.2 ?_)
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, map_vc, h2, vc,
    Highest.ρ_vec 𝒱 (blockTriangular_diagonal _), Highest.top_upper _ (blockTriangular_diagonal _),
    show Highest.top (diffs 𝒱) B = Highest.top (diffs 𝒱) Bᵀ by simp only [Highest.top, Highest.minor, ← transpose_submatrix, det_transpose],
    Highest.top_upper (b := Bᵀ) _ fun i j h => hl j i h]
  simp

theorem err_dvd (u) : X ^ (ord 𝒱 + 1) ∣ err 𝒱 B u := by
  have : X ^ (ord 𝒱 + 1) ∣ err 𝒱 (mvPolynomialX _ _ ℤ) u := Polynomial.X_pow_dvd_iff.2 fun j l => by
    refine Highest.eq_zero_of_lower (diffs 𝒱) (f := fun B => (err 𝒱 B u).coeff j) (fun g b hb => ?_) fun B h => Polynomial.X_pow_dvd_iff.1 (err_lower 𝒱 B h u) j l
    rw [← Polynomial.coeff_mul_C, err, err, Matrix.map_mul, ← mul_assoc, vc_upper 𝒱 _ _ (hb.map Polynomial.C), ← Highest.map_top, Highest.top_mul_upper _ _ hb]
    congr 1; simp only [Polynomial.C_mul]; ring
  have := map_dvd (Polynomial.mapRingHom (evalMat B)) this
  rw [err, map_sub, map_vc, Matrix.map_mul, map_cochar, show ((mvPolynomialX _ _ ℤ).map Polynomial.C).map (Polynomial.mapRingHom (evalMat B)) = B.map Polynomial.C
    from Matrix.ext (by simp)] at this
  simpa [err, Highest.map_top (evalMat B), show (mvPolynomialX (Fin N) (Fin N) ℤ).map (evalMat B) = B by ext; simp] using this

theorem lead (u n) : ∃ q, cl 𝒱 u n (A.map Polynomial.C * (cochar N X * B.map Polynomial.C)) = X ^ ord 𝒱 * q ∧
    q.eval 0 = cl 𝒱 u n A * (Highest.top (diffs 𝒱) B * B 0 0 ^ ∑ i, n i) := by
  choose q hq using err_dvd 𝒱 B
  have e : vc 𝒱 (cochar N X * B.map Polynomial.C) = (X ^ ord 𝒱 : R[X]) • fun u => X * q u + .C (Highest.top (diffs 𝒱) B * 𝒱.vec u) := funext fun u => by
    rw [Pi.smul_apply, smul_eq_mul, sub_eq_iff_eq_add.1 (hq u)]; ring
  have c (i) : ((A.map Polynomial.C * (cochar N X * B.map Polynomial.C) : Matrix _ _ R[X]) i 0).eval 0 = A i 0 * B 0 0 := by
    rw [mul_apply]; simp [cochar, Polynomial.eval_finsetSum, zero_pow_eq]
  refine ⟨_, by rw [cl, vc_mul, e, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_assoc], ?_⟩
  rw [cl, mul_mul_mul_comm, Polynomial.eval_mul]
  congr 1
  · simp [vc, mulVec, dotProduct, ← Highest.apply_ρ, Polynomial.eval_finsetSum, Finset.sum_mul, mul_assoc, mul_comm (Highest.top _ _)]
  · simp only [Polynomial.eval_prod, Polynomial.eval_pow, c, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem lagrange [Algebra ℚ R] {U : Submodule ℚ R} {q : R[X]} {Z : Set ℚ} (inf : Z.Infinite) (h : ∀ z ∈ Z, q.eval (algebraMap ℚ R z) ∈ U) (j) : q.coeff j ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun l m => ?_
  obtain ⟨Q, a, b⟩ : ∃ Q : ℚ[X], l (q.coeff j) = Q.coeff j ∧ ∀ z, Q.eval z = l (q.eval (algebraMap ℚ R z)) := by
    clear h
    refine q.induction_on' (fun _ _ ⟨Q, a, b⟩ ⟨Q', a', b'⟩ => ⟨Q + Q', by simp [a, a', b, b']⟩) fun n r => ⟨.monomial n (l r), ?_, fun z => ?_⟩
    · simp [Polynomial.coeff_monomial, apply_ite l]
    · simp only [Polynomial.eval_monomial]; rw [← map_pow, mul_comm r, ← Algebra.smul_def, map_smul, mul_comm]; rfl
  rw [a, Q.eq_zero_of_infinite_isRoot (inf.mono fun z k => (b z).trans ((Submodule.mem_dualAnnihilator l).1 m _ (h z k))), Polynomial.coeff_zero]

theorem product_mem {ι Y : Type} [Fintype ι] [Algebra ℚ R] (U : Submodule ℚ (Y → R)) (A B : Y → ι → Matrix (Fin N) (Fin N) R) (u : ι → 𝒱.d) (n : ι → Fin N → ℕ)
    {Z : Set ℚ} (inf : Z.Infinite) (h : ∀ z ∈ Z, (fun y => ∏ σ, cl 𝒱 (u σ) (n σ) (A y σ * (cochar N (algebraMap ℚ R z) * B y σ))) ∈ U) :
    (fun y => ∏ σ, cl 𝒱 (u σ) (n σ) (A y σ) * (Highest.top (diffs 𝒱) (B y σ) * B y σ 0 0 ^ ∑ i, n σ i)) ∈ U := by
  choose q e k using fun σ => lead 𝒱 (.of fun i j y => A y σ i j) (.of fun i j y => B y σ i j) (u σ) (n σ)
  refine Set.mem_of_eq_of_mem (funext fun y => ?_) (lagrange (q := ∏ σ, X ^ ord 𝒱 * q σ) inf
    (fun z m => Set.mem_of_eq_of_mem (funext fun y => ?_) (h z m)) (0 + ∑ _ : ι, ord 𝒱))
  · rw [Finset.prod_mul_distrib (g := q), Finset.prod_pow_eq_pow_sum, Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_prod, Finset.prod_apply]
    refine Finset.prod_congr rfl fun σ _ => show _ = Pi.evalRingHom (fun _ => R) y ((q σ).eval 0) from ?_
    rw [k, map_mul, map_mul, map_cl, Highest.map_top]; rfl
  · refine (map_prod ((Pi.evalRingHom (fun _ => R) y).comp (Polynomial.evalRingHom _)) _ _).trans (Finset.prod_congr rfl fun σ _ => ?_)
    rw [← e, map_cl, Matrix.map_mul, Matrix.map_mul, map_cochar]
    exact congrArg _ (congrArg₂ _ (by ext; simp) (congrArg₂ _ (by simp) (by ext; simp)))
end

theorem algHom_add (D D' : Emb p K → ℤ) (z) : algHom (D + D') z = algHom D z * algHom D' z :=
  Units.ext (by simp [algHom_apply, zpow_add₀, Finset.prod_mul_distrib])

theorem monom_add (m m' D D') (x : GL (Fin N) K) : monom (m + m') (D + D') x = monom m D x * monom m' D' x := by
  simp only [monom, algHom_add, Units.val_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring

theorem monom_single (σ i j) (x : GL (Fin N) K) :
    monom (fun τ a b => if b = j then if a = i then if τ = σ then 1 else 0 else 0 else 0) 0 x = embIn ℂ_[p] σ (x⁻¹ i j) := by simp [monom, algHom_apply]

variable (N) in
def hom (d : (Emb p K → ℤ) × ℕ) : Submodule ℚ (GL (Fin N) K → ℂ_[p]) := .span ℚ {f | ∃ m : _ → _ → _ → ℕ, ∑ σ, ∑ i, ∑ j, m σ i j = d.2 ∧ monom m d.1 = f}

instance : SetLike.GradedMonoid (hom (K := K) N) where
  one_mem := Submodule.subset_span ⟨0, by simp, by ext; simp [monom, algHom_apply]⟩
  mul_mem d d' f g a b := Submodule.span_mono (by
    rintro _ ⟨_, ⟨m, e, rfl⟩, _, ⟨m', e', rfl⟩, rfl⟩
    exact ⟨m + m', by simp [Finset.sum_add_distrib, e, e'], funext (monom_add _ _ _ _)⟩) ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul a b))

theorem hom_nat (Φ : ∀ (R : Type) [CommRing R], Matrix (Fin N) (Fin N) R → R) (n : ℕ)
    (nat : ∀ {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') A, f (Φ R A) = Φ R' (A.map f))
    (sm : ∀ {R : Type} [CommRing R] (c : R) A, Φ R (c • A) = c ^ n * Φ R A) {d} {A : GL (Fin N) K → Matrix (Fin N) (Fin N) ℂ_[p]}
    (h : ∀ i j, (A · i j) ∈ hom N d) : (fun x => Φ _ (A x)) ∈ hom N (n • d) := by
  let B : Matrix (Fin N) (Fin N) (GL (Fin N) K → ℂ_[p]) := .of fun i j x => A x i j
  obtain ⟨f, e⟩ : ∃ f : MvPolynomial (Fin N × Fin N) ℤ →+* (GL (Fin N) K → ℂ_[p])[X], ∀ i, f (.X i) = X * .C (B i.1 i.2) :=
    ⟨MvPolynomial.eval₂Hom (Int.castRingHom _) _, MvPolynomial.eval₂Hom_X' _ _⟩
  have key (Q) : ∀ j, (f Q).coeff j ∈ hom N (j • d) := by
    induction Q using MvPolynomial.induction_on with
    | C a =>
      rw [eq_intCast, map_intCast, ← Polynomial.C_eq_intCast]
      rintro (_ | j)
      · rw [Polynomial.coeff_C_zero, zero_smul]; exact SetLike.intCast_mem_graded _ a
      · rw [Polynomial.coeff_C_succ]; exact zero_mem _
    | add _ _ a b => intro j; rw [map_add, Polynomial.coeff_add]; exact add_mem (a j) (b j)
    | mul_X Q i a =>
      rw [map_mul, e, ← mul_assoc]
      rintro (_ | j) <;> rw [Polynomial.coeff_mul_C]
      · simp
      · rw [Polynomial.coeff_mul_X, succ_nsmul]; exact SetLike.mul_mem_graded (a j) (h _ _)
  refine Set.mem_of_eq_of_mem (funext fun x => ?_) (key (Φ _ (mvPolynomialX _ _ ℤ)) n)
  rw [nat, show (mvPolynomialX _ _ ℤ).map f = (X : (GL (Fin N) K → ℂ_[p])[X]) • B.map Polynomial.C from Matrix.ext fun i j => e (i, j), sm, ← nat,
    Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_self, one_mul]
  exact (nat (Pi.evalRingHom _ x) B).symm

variable (N) in
theorem hom_entry (o) (σ : Emb p K) : ∃ d : _ × ℕ, d.1 ≤ Pi.single σ 1 ∧ ∀ i j, (fun x => mats (idOrInverseTranspose o x).val σ i j) ∈ hom N d := by
  have inv (i j) : (fun x => mats x⁻¹.val σ i j) ∈ hom N (0, 1) := Submodule.subset_span ⟨_, by simp, funext (monom_single σ i j)⟩
  cases o
  · exact ⟨(0, 1), by simp, fun i j => inv j i⟩
  have det : monom 0 (Pi.single σ 1) ∈ hom N (Pi.single σ 1, 0) := Submodule.subset_span ⟨0, by simp, rfl⟩
  refine ⟨_, ?_, fun i j => Set.mem_of_eq_of_mem (funext fun x => ?_) (SetLike.mul_mem_graded det
    (hom_nat (fun _ _ A => adjugate A i j) (N - 1) (fun f A => congrFun₂ (f.map_adjugate A) i j) (fun c A => by simp [adjugate_smul]) inv))⟩
  · simp
  have e : mats x.val σ * mats x⁻¹.val σ = 1 := (x.map (embIn ℂ_[p] σ)).mul_inv
  have d : monom 0 (Pi.single σ 1) x = (mats x.val σ).det := by simp [monom, algHom_apply, Pi.single_apply, RingHom.map_det, mats]
  have : mats x.val σ = (mats x.val σ).det • (mats x.val σ * mats x⁻¹.val σ * adjugate (mats x⁻¹.val σ)) := by
    rw [mul_assoc, mul_adjugate, Matrix.mul_smul, smul_smul, ← det_mul, e]; simp
  rw [e, one_mul, ← d] at this
  exact congrFun₂ this i j

theorem exists_tau (o) (k : ℤ) (j : ℕ) : ∃ g ∈ Vec.cpt K N, (∃ c : ℚ, c * (algHom (fun _ => k) g.det : ℂ_[p]) = 1) ∧
    ∀ σ, mats (idOrInverseTranspose o g).val σ = cochar N (1 + p * j : ℂ_[p]) := by
  have n : ‖(1 + p * j : K)‖ = 1 := by
    rw [← CritCl.norm_embedding₂ K.val]
    refine CritCl.eq_one ?_
    simp only [map_add, map_mul, map_one, map_natCast, add_sub_cancel_left, norm_mul, CritCl.np]
    exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ j)).trans_lt CritCl.p1
  obtain ⟨z, hz⟩ : ∃ z : ℕ, 1 + p * j = z := ⟨_, rfl⟩
  simp only [← Nat.cast_mul, ← Nat.cast_one (R := K), ← Nat.cast_add, hz] at n
  have d : (cochar N (z : K)).det = z ^ ∑ i : Fin N, i.1 := by rw [cochar, det_diagonal, Finset.prod_pow_eq_pow_sum]
  have dn : ‖(cochar N (z : K)).det‖ = 1 := by rw [d, norm_pow, n, one_pow]
  obtain ⟨g, e⟩ := (isUnit_iff_isUnit_det _).2 (norm_ne_zero_iff.1 (dn.trans_ne one_ne_zero)).isUnit
  refine ⟨idOrInverseTranspose o g, Circ.ori_mem_cptG o ⟨fun i j => ?_, by rwa [← e] at dn⟩, ?_, fun σ => by rw [Circ.orient_orient₂, e, mats, map_cochar, ← hz]; simp⟩
  · change ‖g.val i j‖ ≤ 1
    rw [e, cochar, diagonal_apply]; split_ifs <;> simp only [norm_pow, n, one_pow, le_rfl, norm_zero, zero_le_one]
  obtain ⟨c, hc⟩ : ∃ c : ℚ, (idOrInverseTranspose o g).val.det = c := by
    cases o
    exacts [⟨(z ^ ∑ i : Fin N, i.1)⁻¹, (det_transpose g⁻¹.val).trans (by simp [e, d])⟩, ⟨z ^ ∑ i : Fin N, i.1, by simp [idOrInverseTranspose, e, d]⟩]
  refine ⟨(∏ _ : Emb p K, c ^ k)⁻¹, Units.mul_eq_one_iff_eq_inv.2 ?_⟩
  simp only [Units.val_inv_eq_inv_val, algHom_apply, GeneralLinearGroup.val_det_apply, hc, map_ratCast, Rat.cast_inv, Rat.cast_prod, Rat.cast_zpow]

variable (P : Par N) (h)

def supp : Set (GL (Fin N) K × GL (Fin N) K) := (idOrInverseTranspose P.o ⁻¹' iwahoriSubgroup₈ K N) ×ˢ nearCen N F h

def gens (D : Emb p K → ℤ) (t : ℕ) : Set (GL (Fin N) K × GL (Fin N) K → ℂ_[p]) :=
  {Ω | ∃ m : _ → _ → _ → ℕ, ∑ σ, ∑ i, ∑ j, m σ i j = t ∧ ∃ g ∈ Vec.cpt K N, Ω = (supp h F P).indicator fun k => monom m D (k.1 * g * k.2)}

theorem mem_span [HasQuad K] (hp : 2 < p) {w : ℕ} (dvd : (p : ℤ) ^ 2 - 1 ∣ (w : ℤ)) : ∃ (D : Emb p K → ℤ) (t : ℕ), (∀ σ ∉ cmType K !P.s, N + D σ ≤ P.big) ∧
    ∀ u (m : _ → Fin N → ℕ), (∀ σ ∉ cmType K !P.s, m σ = 0) → (∀ σ, ∑ i, m σ i ≤ w) →
    (fun k => P.cut k.1 * gen P.s P.𝒱 u m w (mats (idOrInverseTranspose P.o k.1).val) * (nearCen N F h).indicator (P.hi w) k.2) ∈ Submodule.span ℚ (gens h F P D t) := by
  choose d le mem using hom_entry (K := K) N P.o
  obtain ⟨v, hv⟩ : ∃ v : Emb p K → ℕ, ∀ σ, v σ = if σ ∈ cmType K !P.s then w else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, ∑ σ, (∑ i, P.𝒱.hw i + v σ) • d σ = D := ⟨_, rfl⟩
  refine ⟨D.1 + fun _ => P.k, D.2, fun σ n => ?_, fun u m rig sm => ?_⟩
  · have : D.1 σ ≤ (∑ i, P.𝒱.hw i : ℕ) := by
      rw [← hD, Prod.fst_sum]
      refine (Finset.sum_le_sum (fun τ _ => nsmul_le_nsmul_right (le τ) (∑ i, P.𝒱.hw i + v τ)) σ).trans ?_
      simp [Pi.single_apply, hv, n]
    rw [Par.big, Pi.add_apply]; linarith [le_abs_self P.k]
  choose r hr using fun σ => Nat.exists_eq_add_of_le (show ∑ i, m σ i ≤ v σ by rw [hv]; split_ifs with n; exacts [sm σ, by simp [rig σ n]])
  obtain ⟨n, hn⟩ : ∃ n : Emb p K → Fin N → ℕ, ∀ σ i, n σ i = m σ i + if i = 0 then r σ else 0 := ⟨_, fun _ _ => rfl⟩
  have sum (σ) : ∑ i, n σ i = v σ := by simp [hn, hr, Finset.sum_add_distrib]
  have hm := SetLike.prod_mem_graded (hom N) _ _ (F := .univ) fun σ _ => hom_nat (fun _ _ => cl P.𝒱 (u σ) (n σ)) (∑ i, P.𝒱.hw i + v σ) (fun f A => map_cl ..)
    (fun c A => by simp [cl, vc, P.𝒱.ρ_smul, smul_mulVec, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum]; ring) (mem σ)
  rw [hD] at hm
  let U := (Submodule.span ℚ (gens h F P (D.1 + fun _ => P.k) D.2)).comap (LinearMap.mulLeft ℚ ((supp h F P).indicator
    fun k => (algHom (fun _ => P.k) k.1.det : ℂ_[p]) * algHom (fun _ => P.k) k.2.det))
  refine Set.mem_of_eq_of_mem (funext fun k => ?_) (Submodule.mem_comap.1 (product_mem P.𝒱 U (mats <| idOrInverseTranspose P.o ·.1) (mats <| idOrInverseTranspose P.o ·.2) u n
    (Set.infinite_range_of_injective (f := fun j : ℕ => (1 + p * j : ℚ)) fun _ _ => by simp [NeZero.ne p]) (Set.forall_mem_range.2 fun j => ?_)))
  · by_cases a : idOrInverseTranspose P.o k.1 ∈ iwahoriSubgroup₈ K N
    swap; · simp [supp, Par.cut, a]
    by_cases b : k.2 ∈ nearCen N F h
    swap; · simp [supp, b]
    have c := Circ.mem_iwahori_of_mem_nearCen F (Circ.ori_mem_nearCen F P.o b)
    have one {x} (m : x ∈ iwahoriSubgroup₈ K N) (σ) : ‖mats x.val σ 0 0‖ = 1 := (CritCl.norm_embedding₂ σ _).trans (norm_diag m 0)
    have e {x} (m : x ∈ iwahoriSubgroup₈ K N) : pw w (∏ σ ∈ cmType K !P.s, mats x.val σ 0 0) = ∏ σ, mats x.val σ 0 0 ^ v σ := by
      simpa [one m, hv, Finset.prod_pow] using weightPow_intCast hp (u := ∏ σ ∈ cmType K !P.s, mats x.val σ 0 0)
        (isPw_prod_embIn (.mk0 (x 0 0) (norm_ne_zero_iff.1 ((norm_diag m 0).trans_ne one_ne_zero))) _) dvd
    rw [LinearMap.mulLeft_apply, Pi.mul_apply, Set.indicator_of_mem b, Set.indicator_of_mem (show k ∈ supp h F P from ⟨a, b⟩), Par.hi, Par.cut, Par.cut,
      if_pos a, if_pos c, mul_mul_mul_comm, gen, top, e a, e c]
    simp only [← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun σ _ => congrArg₂ _ ?_ ?_)
    · have := norm_ne_zero_iff.1 ((one a σ).trans_ne one_ne_zero)
      simp only [cl, vc, hn, hr, pow_add, div_pow, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, pow_ite, pow_zero,
        Fintype.prod_ite_eq']
      field_simp
    · rw [sum, mul_comm]; simp only [Highest.top, Highest.minor_eq, diffs]
  obtain ⟨g, cpt, ⟨c, hc⟩, e⟩ := exists_tau (K := K) (N := N) P.o P.k j
  have : hom N D ≤ U.comap (LinearMap.funLeft ℚ ℂ_[p] fun k => k.1 * g * k.2) := Submodule.span_le.2 <| by
    rintro _ ⟨m, t, rfl⟩
    refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun k => ?_) (Submodule.smul_mem _ c (Submodule.subset_span ⟨m, t, g, cpt, rfl⟩))))
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, LinearMap.funLeft_apply, Pi.smul_apply, Set.indicator_apply]
    split_ifs
    · rw [Algebra.smul_def, eq_ratCast, monom.eq_1 m (_ + _), algHom_add, Units.val_mul, mul_right_comm (algHom D.1 _).val, ← monom]
      simp only [map_mul, Units.val_mul]
      linear_combination -(algHom (fun _ => P.k) k.1.det * algHom (fun _ => P.k) k.2.det * monom m D.1 (k.1 * g * k.2)) * hc
    · simp
  refine Set.mem_of_eq_of_mem (funext fun k => ?_) (Submodule.mem_comap.1 (this hm))
  rw [LinearMap.funLeft_apply, Finset.prod_apply]
  refine Finset.prod_congr rfl fun σ _ => congrArg _ ?_
  simp only [map_add, map_mul, map_one, map_natCast, ← e σ, mats, Units.val_mul, Matrix.map_mul, mul_assoc]

end ArtinAllFields.EF.An.BoundaryVector
