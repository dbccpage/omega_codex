import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.FourierInversion
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FlickerIntegralFold
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

theorem ev_val {x : LocalCorrespondence.LF} {n : ℕ} (W : x.G n → ℂ) (g : x.G n) : LocalCorrespondence.ev W g.val = W g := by
  rw [LocalCorrespondence.ev, dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)]
  congr 1
  exact Units.ext rfl

theorem ev_const {x : LocalCorrespondence.LF} {n : ℕ} (c : ℂ) (f : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun g => c * f g) M = c * LocalCorrespondence.ev f M := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

theorem iwasawaIntegral_const_mul₂ {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (c : ℂ) (f : x.G m → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun g => c * f g) = c * LocalCorrespondence.iwasawaIntegral₂ D f := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  simp only [ev_const, integral_const_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun a => by ring

theorem intNAbs_const {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} {c : ℂ} (hc : c ≠ 0) {f : x.G m → ℂ}
    (h : IntNAbs D fun g => c * f g) : IntNAbs D f := by
  unfold IntNAbs at h ⊢
  simp only [ev_const, norm_mul, integral_const_mul] at h
  refine (summable_mul_left_iff (norm_ne_zero_iff.2 hc)).1 (h.congr fun a => ?_)
  ring

theorem whittaker_unipotent_mul₆ {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ)
    (u g : x.G n) (h1 : u.val.BlockTriangular id) (h2 : ∀ i, u.val i i = 1) :
    W (u * g) = (ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * W g := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  simp only [map_mul, Module.End.mul_apply, hΛ u h1 h2]

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
variable {G : Glob F k} (Q : QL G) {r : ℕ}

theorem baseChangeGL_val (h : Q.y.G r) : (upG Q h).val = Q.up h.val := rfl

theorem det_up (h : Q.y.G r) : (upG Q h).val.det = Q.e.f h.val.det := (Q.e.f.map_det h.val).symm

theorem absDet_baseChange_mul (h : Q.y.G r) (g : Q.x.G r) (s : ℂ) :
    Q.absDetPow (upG Q h * g) s = ((‖Q.e.f h.val.det‖ : ℝ) : ℂ) ^ s * Q.absDetPow g s := by
  unfold QL.absDetPow
  rw [Units.val_mul, Matrix.det_mul, det_up, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]

theorem uni_det {u : Q.y.G r} (hu : IsUpperUnitriangularBase Q u) : u.val.det = 1 := by
  rw [Matrix.det_of_upperTriangular hu.1]
  simp [hu.2]

theorem whittaker_baseChange_unipotent_mul {σ : LocalCorrespondence.Irr Q.x r} {W : Q.x.G r → ℂ} (hW : W ∈ σ.Wh Q.Dx.ψ⁻¹) {u : Q.y.G r} (hu : IsUpperUnitriangularBase Q u)
    (g : Q.x.G r) : W (upG Q u * g) = W g := by
  rw [whittaker_unipotent_mul₆ hW (upG Q u) g (fun i j hij => by simp [baseChangeGL_val, QL.up, hu.1 hij])
    (fun i => by simp [baseChangeGL_val, QL.up, hu.2 i])]
  have e : (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then (upG Q u).val i j else 0) =
      Q.e.f (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then u.val i j else 0) := by
    simp only [map_sum, apply_ite Q.e.f, map_zero]
    rfl
  rw [e, AddChar.inv_apply, ← map_neg, Q.triv]
  simp

theorem deltaUnipotent_blockTriangular (b : Tri r → Q.y.K) : (Q.unipotentQuotientRepresentative b).BlockTriangular id := fun i j h => by
  have h' : j < i := h
  simp [QL.unipotentQuotientRepresentative, h'.ne', h'.asymm]

theorem pU_diag_eq_one (b : Tri r → Q.y.K) (i : Fin r) : Q.unipotentQuotientRepresentative b i i = 1 := by simp [QL.unipotentQuotientRepresentative]

theorem det_deltaUnipotent (b : Tri r → Q.y.K) : (Q.unipotentQuotientRepresentative b).det = 1 := by
  rw [Matrix.det_of_upperTriangular (deltaUnipotent_blockTriangular Q b)]
  simp [pU_diag_eq_one]

def unipotentGeneralLinear (b : Tri r → Q.y.K) : Q.x.G r :=
  GeneralLinearGroup.mkOfDetNeZero (Q.unipotentQuotientRepresentative b) (by rw [det_deltaUnipotent]; exact one_ne_zero)

theorem unipotentGeneralLinear_val (b : Tri r → Q.y.K) : (unipotentGeneralLinear Q b).val = Q.unipotentQuotientRepresentative b := rfl

theorem superdiagonalSum_deltaUnipotent (b : Tri r → Q.y.K) : (∑ i : Fin r, ∑ j : Fin r, if i.val + 1 = j.val then Q.unipotentQuotientRepresentative b i j else 0) =
    Q.δv * Q.e.f (∑ p : Tri r, if p.1.1.val + 1 = p.1.2.val then b p else 0) := by
  rw [map_sum, Finset.mul_sum, ← Fintype.sum_prod_type'
    (f := fun i j : Fin r => if i.val + 1 = j.val then Q.unipotentQuotientRepresentative b i j else 0),
    ← Finset.sum_filter_of_ne (p := fun q : Fin r × Fin r => q.1 < q.2) (fun q _ hq => ?_),
    Finset.sum_subtype _ (p := fun q : Fin r × Fin r => q.1 < q.2) (fun q => by simp)]
  · refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1.1.val + 1 = p.1.2.val
    · simp [h, QL.unipotentQuotientRepresentative, p.2, p.2.ne]
    · simp [h]
  · by_contra h
    apply hq
    rw [if_neg fun e => h (Fin.lt_def.2 (by omega))]

theorem apply_unipotentGeneralLinear_mul_of_mem_Wh {σ : LocalCorrespondence.Irr Q.x r} {W : Q.x.G r → ℂ} (hW : W ∈ σ.Wh Q.Dx.ψ⁻¹) (b : Tri r → Q.y.K) (g : Q.x.G r) :
    W (unipotentGeneralLinear Q b * g) = conj (Q.inertBaseUnipotentCharacter b) * W g := by
  rw [whittaker_unipotent_mul₆ hW (unipotentGeneralLinear Q b) g (deltaUnipotent_blockTriangular Q b) (pU_diag_eq_one Q b)]
  simp only [unipotentGeneralLinear_val, superdiagonalSum_deltaUnipotent, AddChar.inv_apply, QL.δv, AddChar.map_neg_eq_inv, ← Q.psiF, Circle.coe_inv_eq_conj,
    QL.inertBaseUnipotentCharacter]

theorem absDet_unipotentGeneralLinear_mul (b : Tri r → Q.y.K) (g : Q.x.G r) (s : ℂ) : Q.absDetPow (unipotentGeneralLinear Q b * g) s = Q.absDetPow g s := by
  unfold QL.absDetPow
  rw [Units.val_mul, Matrix.det_mul, unipotentGeneralLinear_val, det_deltaUnipotent, one_mul]

theorem eLast_vecMul {r' : ℕ} (h : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.y.K) :
    Q.eLast (r' + 1) ᵥ* h = h (Fin.last r') := by
  have e : Q.eLast (r' + 1) = Pi.single (Fin.last r') 1 := by
    funext i
    by_cases hi : i = Fin.last r'
    · subst hi; simp [QL.eLast]
    · rw [Pi.single_eq_of_ne hi, QL.eLast, if_neg]
      exact fun h' => hi (Fin.ext (by simp [Fin.val_last]; omega))
  rw [e, Matrix.single_one_vecMul]
  rfl

theorem eLast_uni {r' : ℕ} {u : Q.y.G (r' + 1)} (hu : IsUpperUnitriangularBase Q u) :
    Q.eLast (r' + 1) ᵥ* u.val = Q.eLast (r' + 1) := by
  rw [eLast_vecMul]
  funext j
  by_cases hj : j = Fin.last r'
  · subst hj; simp [QL.eLast, hu.2]
  · have h1 : j.val + 1 ≠ r' + 1 := fun h' => hj (Fin.ext (by simp [Fin.val_last]; omega))
    rw [QL.eLast, if_neg h1]
    exact hu.1 (show j < Fin.last r' from lt_of_le_of_ne (Fin.le_last j) hj)

theorem dot_eFirst {r' : ℕ} (w : Fin (r' + 1) → Q.y.K) : w ⬝ᵥ Q.eFirst (r' + 1) = w 0 := by
  unfold dotProduct QL.eFirst
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [if_neg (fun h => hi (Fin.ext (by simpa using h))), mul_zero]
  · simp

theorem hat_uni {r' : ℕ} {u : Q.y.G (r' + 1)} (hu : IsUpperUnitriangularBase Q u) (f : (Fin (r' + 1) → Q.y.K) → ℂ) :
    LocalCorrespondence.hat Q.Dy (fun xr => f (xr ᵥ* u.val)) (Q.eFirst (r' + 1)) = LocalCorrespondence.hat Q.Dy f (Q.eFirst (r' + 1)) := by
  have e : ∀ w : Fin (r' + 1) → Q.y.K, (w ᵥ* u.val) 0 = w 0 := fun w => by
    unfold Matrix.vecMul dotProduct
    rw [Finset.sum_eq_single 0]
    · show w 0 * u.val 0 0 = w 0
      rw [hu.2, mul_one]
    · intro i _ hi
      show w i * u.val i 0 = 0
      rw [hu.1 (show (0 : Fin (r' + 1)) < i from Fin.pos_iff_ne_zero.2 hi), mul_zero]
    · simp
  have h := ArtinGaloisProofs.WhittakerUnipotentIntegral₂.subst_vecMul Q.Dy u (fun _ => (1 : ℂ))
    (fun w => f (w ᵥ* u.val) * (Q.Dy.ψ (w 0) : ℂ))
  simp only [uni_det Q hu, norm_one, Complex.ofReal_one, one_mul, Matrix.vecMul_vecMul, Units.inv_mul,
    Matrix.vecMul_one] at h
  unfold LocalCorrespondence.hat
  simp only [dot_eFirst]
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have e' := e (v ᵥ* (u⁻¹).val)
  rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one] at e'
  dsimp only
  rw [← e']

end ArtinGaloisProofs.FlickerIntegralFold
