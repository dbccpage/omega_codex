import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.LeafPoint
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.VanishingHessians
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Defs

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Real MeasureTheory Grand Grand.𝔸 Set NumberField
open Matrix hiding vec
open Complex (normSq)

variable {n k : ℕ} {K : Complexify n k} {c : Chain n} {b : BlurredBall n n} {x : Point k}

theorem rank_eq (f : (Fin n → ℤ) ≃+ Atom k) : n = k + k := by
  let e : Atom k ≃+ (Fin k → ℤ) × (Fin k → ℤ) :=
    ⟨⟨fun t => (fun a => (t a).re, fun a => (t a).im), fun v a => ⟨v.1 a, v.2 a⟩, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl⟩
  simpa using (f.trans e).toIntLinearEquiv.finrank_eq

theorem exists_gaussian (Γ : (Fin n → ℤ) →+ Fin n → ℤ) (sq : ∀ v, Γ (Γ v) = -v) (e : n = k + k) :
    ∃ f : (Fin n → ℤ) ≃+ Atom k, ∀ v, f (Γ v) = (⟨0, 1⟩ : GaussianInt) • f v := by
  suffices ∀ {V : Type} [AddCommGroup V] [Module.Finite ℤ V] [Module.IsTorsionFree ℤ V] (Γ : V →+ V), (∀ v, Γ (Γ v) = -v) →
      ∃ m, ∃ f : V ≃+ Atom m, ∀ v, f (Γ v) = (⟨0, 1⟩ : GaussianInt) • f v by
    obtain ⟨m, f, h⟩ := this Γ sq
    obtain rfl : m = k := by have := rank_eq f; omega
    exact ⟨f, h⟩
  intro V _ _ _ Γ sq
  let : SMul GaussianInt V := ⟨fun z v => z.re • v + z.im • Γ v⟩
  have e (z : GaussianInt) (v : V) : z • v = z.re • v + z.im • Γ v := rfl
  let : Module GaussianInt V := .ofMinimalAxioms (fun _ _ _ => by simp [e]; module) (fun _ _ _ => by simp [e]; module)
    (fun _ _ _ => by simp [e, sq]; module) (by simp [e])
  have := Module.Finite.of_restrictScalars_finite ℤ GaussianInt V
  have : Module.IsTorsionFree GaussianInt V := .of_smul_eq_zero fun z v h => by
    have : z.norm • v = 0 := by rw [← Int.cast_smul_eq_zsmul GaussianInt, Zsqrtd.norm_eq_mul_conj, mul_comm, mul_smul, h, smul_zero]
    simpa using this
  obtain ⟨m, B⟩ := Module.basisOfFiniteTypeTorsionFree' (R := GaussianInt) (M := V)
  exact ⟨m, B.equivFun.toAddEquiv, fun v => .trans (congrArg B.equivFun (by simp [e])) (B.equivFun.map_smul ..)⟩

theorem IsComplex.exists_point (h : IsComplex K c) (hb : c.IsSmoothedChain b) :
    ∃ (b : BlurredBall n n) (x : Point k), c.IsSmoothedChain b ∧ Represents K b.toBallForms x := by
  have key {b : BlurredBall n n} (hb : c.IsSmoothedChain b) : ∃ Γ : Matrix (Fin n) (Fin n) ℚ, (∀ t, b.fin (Γ *ᵥ t) = K.rot.map Int.cast *ᵥ b.fin t) ∧
      (Γ = K.rot.map Int.cast → ∃ x, Represents K b.toBallForms x) := by
    obtain ⟨r, r', g, e, m⟩ := h b hb
    have R : (realGL g).1 = K.J := by change g.1.map Prod.fst = _; rw [e]; rfl
    have Z : (finiteGL g).1 = K.rot.map Int.cast := by change g.1.map Prod.snd = _; rw [e]; rfl
    obtain ⟨Γ, F, G, Q⟩ := exists_matrix m
    refine ⟨Γ, Z ▸ F, fun e => ?_⟩
    replace e : Γ.map Rat.cast = K.J := by ext; simp [e, Complexify.J]
    rw [e] at G Q
    exact exists_represents K r r' (R ▸ G) Q (R ▸ (Chain.Motion.exists_atom m).1.symm)
  have mul (R : Type) [Ring R] (A B : Matrix (Fin n) (Fin n) ℤ) : (A * B).map (Int.cast : ℤ → R) = A.map Int.cast * B.map Int.cast :=
    Matrix.map_mul (f := Int.castRingHom R)
  have neg (R : Type) [Ring R] : (-1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → R) = -1 := by ext; simp [one_apply]
  have sq : K.rot * K.rot = -1 := map_injective (Int.cast_injective (α := ℝ)) ((mul ..).trans (K.J_sq.trans (neg ℝ).symm))
  obtain ⟨Γ, F, -⟩ := key hb
  obtain ⟨Γ, rfl⟩ : ∃ A : Matrix (Fin n) (Fin n) ℤ, Γ = A.map Int.cast := by
    choose m e using fun i => b.fin_mem_lattice.1 ((F _).symm ▸ Chain.integral_mulVec_mem (K.rot.map Int.cast) (fin_single_mem b i))
    exact ⟨(of m)ᵀ, Matrix.ext fun a i => by simpa using congrFun (e i) a⟩
  have : Γ * Γ = -1 := map_injective (Int.cast_injective (α := ℚ)) <| ext_iff_mulVec.2 fun t => b.injective_fin <| by
    dsimp only
    rw [mul, ← mulVec_mulVec, F, F, mulVec_mulVec, ← mul, sq, neg, neg]; simp [neg_mulVec]
  obtain ⟨f, hf⟩ := exists_gaussian Γ.mulVecLin.toAddMonoidHom (by simp [this, neg_mulVec]) (rank_eq K.f)
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin n) (Fin n) ℤ, ∀ v, γ *ᵥ v = f.symm (K.f v) :=
    ⟨LinearMap.toMatrix' (K.f.trans f.symm).toIntLinearEquiv.toLinearMap, fun _ => LinearMap.toMatrix'_mulVec ..⟩
  have comm : γ * K.rot = Γ * γ := ext_of_mulVec_single fun i => f.injective <| by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hγ, hγ, mulVec_single_one]
    refine .trans ?_ (hf _).symm
    rw [f.apply_symm_apply, f.apply_symm_apply]; exact K.f.apply_symm_apply _
  obtain ⟨b', hb', -, -, -, fin⟩ := exists_rebase hb (γ := γ) (mulVec_surjective_iff_isUnit.1 (funext hγ ▸ f.symm.surjective.comp K.f.surjective))
  obtain ⟨Γ', F', ex⟩ := key hb'
  refine ⟨b', (ex (ext_iff_mulVec.2 fun t => b'.injective_fin ?_)).imp fun _ r => ⟨hb', r⟩⟩
  rw [F', fin, fin, ← F, mulVec_mulVec, mulVec_mulVec, ← mul, ← mul, comm]

theorem Represents.length (h : Represents K b.toBallForms x) (hb : c.IsSmoothedChain b) :
    normSq (detAt x) + normSq (detSigma x) = c.z / c.mirror.z := by
  suffices b.block.det = (normSq (detAt x) + normSq (detSigma x)) ^ 2 by
    rw [hb.mirror_z, this, sqrt_sq (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)), div_div_cancel₀ hb.z_pos.ne']
  let y (t : ℝ) : Point k := (fun a i => (t • 1 + of x.1 : Matrix _ _ ℂ) a i, x.2)
  have cy : Continuous y := by simp only [y, Matrix.add_apply, Matrix.smul_apply]; fun_prop
  have c₁ := (isQuat_det (n := k)).1.continuous
  have c₂ := (isQuat_det (n := k)).2.continuous
  have y0 : y 0 = x := by simp [y]
  have := congrFun (Continuous.ext_on ((-b.g).finite_spectrum.countable.dense_compl ℝ)
    (f := fun t : ℝ => (fromBlocks b.q (t • 1 + b.g)ᵀ (-(t • 1 + b.g)) b.q').det)
    (g := fun t => (normSq (detAt (y t)) + normSq (detSigma (y t))) ^ 2) (by fun_prop) (by fun_prop) fun t m => by
      have u : IsUnit (t • 1 + b.g) := by simpa [Algebra.algebraMap_eq_smul_one] using spectrum.notMem_iff.1 m
      have r : Represents K ⟨t • 1 + b.g, b.q, b.q', le_rfl, b.q_nonneg, b.q'_nonneg,
          (BallForms.posDef_add_gram_iff b.q_nonneg).2 fun _ _ e => mulVec_injective_of_isUnit u (by simpa using e)⟩ (y t) :=
        ⟨fun v => by change _ = (t • 1 + of x.1) *ᵥ _; simp [add_mulVec, smul_mulVec, h.pos], h.quad, h.blur⟩
      have ne : detAt (y t) ≠ 0 := by simpa using r.det_g.symm.trans_ne ((isUnit_iff_isUnit_det _).1 u).ne_zero
      refine (r.det_block ne).trans (congrArg (· ^ 2) ?_)
      rw [mul_one_add, ← mul_pow, ← norm_mul, yAt, mul_div_cancel₀ _ ne]; simp only [Complex.sq_norm, detSigma]) 0
  simp only [y0, zero_smul, zero_add] at this
  exact this

theorem exists_complex_view [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {i : 𝓞 (Fld n)} (hi : i * i = -1) (e : n = k + k) :
    ∃ K : Complexify n k, ∀ c : Chain n, c.IsFixed → c.IsPlanar → ∀ h ∈ linearGL n, IsComplex K (Tube.view c h) := by
  unfold Tube.view
  generalize Tube.coords n = C
  obtain ⟨f, hf⟩ := exists_gaussian (.mk' (fun v => C.vec (i • C.vec.symm v)) (by simp)) (by simp [smul_smul, hi]) e
  obtain ⟨K, rfl⟩ := exists_complexify f
  have sq : (i : Fld n) * i = -1 := by simpa using congrArg (algebraMap _ (Fld n)) hi
  let u : (Fld n)ˣ := ⟨i, -i, by simp [sq], by simp [sq]⟩
  refine ⟨K, fun c fixed planar h m => isComplex_of_fixed fixed planar (i := u) (Units.ext (by simp [u]; grind)) ?_⟩
  have comm : mult n i * C.mat.1 = C.mat.1 * K.rot.map Int.cast := ext_of_mulVec_single fun a => by
    have : K.rot.col a = C.vec (i • C.vec.symm (Pi.single a 1)) := K.f.symm_apply_eq.2 (hf _).symm
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_single_one (K.rot.map _), ← int_single a]
    change _ = _ *ᵥ fun l => (K.rot.col a l : ℚ)
    rw [this, C.mat_vec, ← C.vec.apply_symm_apply (Pi.single a 1), C.mat_vec, mult_restrictionCoordinates]
    congr 1; ext; simp
  have : (h * ratGL C.mat)⁻¹ * multGL n u * (h * ratGL C.mat) = ratGL (C.mat⁻¹ * unitsMulGL n u * C.mat) := by
    rw [mul_assoc, ← mul_assoc _ h, ← mem_linearGL.1 m, multGL_eq]; simp [mul_assoc]
  rw [this]
  change (C.mat⁻¹.1 * (unitsMulGL n u).1 * C.mat.1).map (algebraMap ℚ 𝔸) = _
  rw [show (unitsMulGL n u).1 = mult n i by simp [u]]
  rw [mul_assoc, comm, C.mat.inv_mul_cancel_left]; ext1; simp

end FormsAsCovers.Infinity.Patch
