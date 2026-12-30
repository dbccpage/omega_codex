import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Crystalline
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Eigenperiods.EigenrowInverse
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable {F : Frame K} {W : ContinuousWeilRep K C ν} {U : ContinuousWeilRep K C n} {U' : ContinuousWeilRep K C n'} {X : Matrix n ν C} {Y : Matrix n' n C} {γ : Kˣ →ₜ* Cˣ}
  {a b m : Emb p K → ℤ}

theorem xz_mul (h : ∀ σ, a σ + b σ = m σ) : xz C a * xz C b = xz C m := by rw [← xz_add]; simp only [h]
theorem type_xz (m : Emb p K → ℤ) : OfType (xz C m) m := fun _ _ => xz_apply ..
theorem type_mul {δ} (x : OfType γ a) (y : OfType δ b) : OfType (γ * δ) fun σ => a σ + b σ := fun u h => by
  rw [← xz_apply, xz_add, mul_val, mul_val, xz_apply, xz_apply, x u h, y u h]

theorem solv_mono {P Q : (Kˣ →ₜ* Cˣ) → Prop} (s : Solv W P) (h : ∀ δ, P δ → Q δ) : Solv W Q :=
  let ⟨W', X, u, ⟨b, t, d⟩, e⟩ := s
  ⟨W', X, u, ⟨b, t, fun i => (d i).imp fun δ => .imp_left (h δ)⟩, e⟩

theorem mvec_smul_comm (a : Per p C) (x : ν → Per p C) : mvec X (a • x) = a • mvec X x := by ext; simp [mvec, Finset.mul_sum]
theorem periodMulVec_sub (x y : ν → Per p C) : mvec X (x - y) = mvec X x - mvec X y := (matVecLin _ X).map_sub x y

theorem tw_mvec_comm {w} (h : X * W w = U w * X) (x) : tw U w (mvec X x) = mvec X (tw W w x) := by
  have : w.1 • mvec X x = mvec X (w.1 • x) := by ext; simp [mvec, Finset.smul_sum, smul_comm w.1 (_ : C)]
  change mvec (U w) (w.1 • mvec X x) = mvec X (mvec (W w) (w.1 • x))
  rw [this, ← matVec_mul, ← matVec_mul, h]

theorem cob_twist_mvec_comm {w} (h : X * W w = U w * X) (x) : cob (twist U γ) (mvec X x) w = mvec X (cob (twist W γ) x w) := by
  rw [cob_apply, cob_apply, periodMulVec_sub, tw_mvec_comm (W := twist W γ) (by simp [h])]

theorem cob_twist (x w) : cob (twist W γ) x w = (γ (recip w) : C) • tw W w x - x := by
  ext; simp [cob_apply, tw_apply, Finset.smul_sum, mul_smul]
theorem cob_twist_eq_dv (x w) : cob (twist W γ) x w = dv (fun w => (W w).map (algebraMap C _)) γ w x := cob_twist x w

theorem shortExact_mul_eq_zero (s : IsShortExactSequence W U U' X Y) : Y * X = 0 :=
  Matrix.ext_iff_mulVec.2 fun v => by rw [← Matrix.mulVec_mulVec, s.exact.apply_apply_eq_zero, Matrix.zero_mulVec]

theorem shortExact_exists_splitting (s : IsShortExactSequence W U U' X Y) : ∃ (P : Matrix ν n C) (Q : Matrix n n' C), P * X = 1 ∧ Y * Q = 1 ∧ X * P = 1 - Q * Y := by
  obtain ⟨Q, hQ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 s.surj
  have : Y * (1 - Q * Y) = 0 := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hQ]
  choose P hP using fun j => (s.exact fun i => (1 - Q * Y : Matrix n n C) i j).1 (funext fun i => congrFun₂ this i j)
  have e : X * (Matrix.of P)ᵀ = 1 - Q * Y := Matrix.ext fun i j => congrFun (hP j) i
  refine ⟨_, Q, Matrix.ext_iff_mulVec.2 fun v => s.inj ?_, hQ, e⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.sub_mul, Matrix.mul_assoc, shortExact_mul_eq_zero s]; simp

theorem mem_of_app (s : IsShortExactSequence W U U' X Y) {c} (h : app X c ∈ Z1 U) : c ∈ Z1 W := by
  obtain ⟨P, -, e, -⟩ := shortExact_exists_splitting s
  have l : Function.LeftInverse (mvec (M := Per p C) P) (mvec X) := fun x => by rw [← matVec_mul, e, matVec_one]
  refine ⟨((continuous_const (y := P.map (algebraMap C (Per p C)))).matrix_mulVec h.1).congr fun w => l (c w), fun v w => l.injective ?_⟩
  exact (h.2 v w).trans ((congrArg (_ + ·) (tw_mvec_comm (s.left v) (c w))).trans ((matVecLin _ X).map_add _ _).symm)

variable (F U X Y) in
def IsEigenperiodObstruction (k : ℕ) (e' : n' → Per p C) (r : Emb p K → ℕ) (c : weil K → ν → Per p C) : Prop :=
  ∃ e, mvec Y e = lk C F r • e' ∧ ∀ w, cob (twist U (xz C fun σ => -k - r σ)) e w = mvec X (c w)

variable {k κ : ℕ} {e' : n' → Per p C} {r : Emb p K → ℕ} {c : weil K → ν → Per p C}

variable (F) in
theorem exists_isEigenperiodObstruction (s : IsShortExactSequence W U U' X Y) (he : ∀ w, tw U' w e' = nrm C w ^ k • e') : ∃ c, IsEigenperiodObstruction F U X Y k e' 0 c := by
  obtain ⟨P, Q, -, a, b⟩ := shortExact_exists_splitting s
  have e : mvec Y (mvec Q e') = e' := by rw [← matVec_mul, a, matVec_one]
  have key (x : n → Per p C) (h : mvec Y x = 0) : x = mvec X (mvec P x) := by
    have (A B : Matrix n n C) : mvec (A - B) x = mvec A x - mvec B x := by ext; simp [mvec, sub_smul]
    rw [← matVec_mul, b, this, matVec_one, matVec_mul, h]; ext; simp [mvec]
  refine ⟨_, mvec Q e', by simp [e, lk], fun w => key _ ?_⟩
  rw [← cob_twist_mvec_comm (s.right w), e, cob_twist, he, smul_smul, nrm, ← xz_const, ← mul_val, ← xz_add]; simp [xz]

variable {h : ν → ℤ} {P Q : Matrix ν ν (Per p C)} {δ : ν → Kˣ →ₜ* Cˣ} (hp : p ≠ 2)
  (sp : Splits F (fun w => (W w).map (algebraMap C (Per p C))) h κ P Q) (dg : ∀ w i, W w i i = δ i (recip w))

include hp in
theorem IsEigenperiodObstruction.shift (o : IsEigenperiodObstruction F U X Y k e' r c) (q) : IsEigenperiodObstruction F U X Y k e' (r + q) (lk C F q • c) := by
  obtain ⟨e, a, b⟩ := o
  refine ⟨lk C F q • e, by rw [mvec_smul_comm, a, ellMonomial_add, smul_smul, mul_comm], fun w => ?_⟩
  rw [Pi.smul_apply, mvec_smul_comm, ← b, cob_twist_eq_dv, cob_twist_eq_dv, dv_smul_of_eig (eigen_ellMonomial C F q hp), xz_mul]
  intro σ; simp; ring

include sp dg
theorem row_period (j) : IsPeriod (.of fun _ : Unit => Q j) W (ofChar (δ j * xz C fun _ : Emb p K => -κ)) := fun w _ l => by
  have := congrFun₂ (sp.row w) j l
  simp only [Matrix.diagonal_mul, Matrix.diag_apply, Matrix.map_apply, dg, ← Algebra.smul_def, Matrix.smul_apply, ← xz_const] at this
  rw [Fintype.sum_unique (ι := Unit), ofChar_apply, mul_comm, mul_val, mul_smul, Matrix.of_apply, this, smul_smul, ← mul_val, ← xz_add]
  simp [xz, Matrix.mul_apply, Algebra.smul_def, mul_comm]

theorem cob_col (z w) : cob (twist W γ) (P *ᵥ z) w = P *ᵥ fun j => dd (δ j * (γ * xz C fun _ : Emb p K => κ)) w (z j) := by
  rw [cob_twist_eq_dv, vectorCoboundary_apply, act_mulVec, Matrix.mulVec_mulVec, sp.col, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, smul_smul,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  refine congrArg _ (funext fun j => ?_)
  simp only [Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal, Matrix.diag_apply, Matrix.map_apply, dg, characterCoboundary_apply, mul_val, xz_const]
  rw [← Algebra.smul_def, smul_smul, mul_comm]

include hp in
theorem IsEigenperiodObstruction.fix (o : IsEigenperiodObstruction F U X Y k e' r c) (s : IsShortExactSequence W U U' X Y) (q : Per p C)
    (H : ∀ j, ∃ z, ∀ w, q ∣ (Q *ᵥ c w) j - dd (δ j * xz C fun σ => -k - r σ - κ) w z) :
    ∃ d, IsEigenperiodObstruction F U X Y k e' (r + fun _ => 2 * κ) (q • d) := by
  choose z d hd using H
  obtain ⟨e, a, b⟩ := o.shift hp fun _ => 2 * κ
  refine ⟨fun w => P *ᵥ (d · w), e - mvec X (P *ᵥ z), ?_, fun w => ?_⟩
  · rw [periodMulVec_sub, ← matVec_mul, shortExact_mul_eq_zero s, a]; ext; simp [mvec]
  have : lk C F (fun _ => 2 * κ) • c w = P *ᵥ Q *ᵥ c w := by rw [Matrix.mulVec_mulVec, sp.mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [map_sub, Pi.sub_apply, b, cob_twist_mvec_comm (s.left w), ← periodMulVec_sub, cob_col sp dg, xz_mul (m := fun σ => -k - r σ - κ) fun σ => by simp; ring,
    Pi.smul_apply, Pi.smul_apply, this, ← Matrix.mulVec_sub, ← Matrix.mulVec_smul]
  exact congrArg (fun x => mvec X (P *ᵥ x)) (funext fun j => hd j w)

omit sp dg
variable {V : MatRep K.fixingSubgroup ν C}

theorem type_of_col (o : IsOrd V h) {j} (e : ∀ w, V (weilToGalois w) j j * γ (recip w) = algebraMap _ C (mono m (recip w) * absK (recip w))) :
    OfType γ fun σ => m σ - h j := fun u hu => by
  obtain ⟨w, rfl⟩ := recip_surjective u
  have : absK (recip w) = 1 := by change (p : PadicAlgCl p) ^ (-BlockBundleRank.ord (recip w)) = 1; simp [BlockBundleRank.ord_eq_zero.2 hu]
  refine (ch o j (recip w)).isUnit.mul_left_cancel ?_
  conv_lhs => rw [← diag_galK_eq_ch, e, this, mul_one]
  rw [ofType_ch o j _ hu]
  simp only [← xz_apply, ← mul_val, ← xz_add, add_sub_cancel]

variable (K) in
theorem exists_rigid [HasQuad K] (t) : ∃ σ, σ ∈ cmType K t := by
  obtain ⟨w, e⟩ := deg_surjective (p := p) (cond t 0 1)
  refine ⟨(gal w).toAlgHom.comp K.val, (Finset.mem_filter_univ _).2 ?_⟩
  rw [side_eq (w := w) fun _ => rfl, e]; cases t <;> rfl

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
