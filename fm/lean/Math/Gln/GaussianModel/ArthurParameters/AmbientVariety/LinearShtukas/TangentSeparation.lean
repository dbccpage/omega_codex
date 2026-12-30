import Gln.GaussianModel.ArthurParameters.AmbientVariety.LinearShtukas.Shtuka
import Gln.GaussianModel.ArthurParameters.Arithmetic.LatticePair

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ArthurParameters.Ground

open RamanujanBound Ambient Matrix
open scoped MatrixGroups DualNumber

variable {𝔊 : Ground} {n : Type} [Fintype n] [DecidableEq n] {w D : ℕ} {Γ : Subgroup SL(𝔊.N n, 𝔊.F₀.K)}

theorem res_eq_toK (γ : GL n 𝔊.F.K) : Chevalley.res (big n 𝔊.basisK).equivFun γ = toK γ := Units.ext <| mulVec_injective <| funext <|
  (big n 𝔊.basisK).equivFun.surjective.forall.2 fun x => by
    rw [Chevalley.res_mulVec, coe_toK, flat_eq]
    exact (LinearMap.toMatrix_mulVec_repr (big n 𝔊.basisK) (big n 𝔊.basisK) (γ.1.mulVecLin.restrictScalars 𝔊.F₀.K) x).symm

theorem toW_injective {R : Type} [CommRing R] [Algebra 𝔊.k R] : Function.Injective (toW : Matrix n n (𝔊.Δ R) → _) := fun A B e => by
  rw [flat_eq, flat_eq] at e; exact mulVec_injective congr(⇑$(LinearEquiv.injective _ e))

theorem dvd_of_toW {R : Type} [CommRing R] [Algebra 𝔊.k R] {A B : Matrix n n (𝔊.Δ R)} (h : toW A ∣ toW B) : A ∣ B := by
  obtain ⟨U, h⟩ := h
  have (x : n → 𝔊.Δ R) : ∃ y, B *ᵥ x = A *ᵥ y := by
    have := congr(toLin (big n (𝔊.basis R)) (big n (𝔊.basis R)) $h x)
    rw [toLin_mul _ (big n (𝔊.basis R)), flat_eq, flat_eq, toLin_toMatrix, toLin_toMatrix] at this
    exact ⟨_, this⟩
  choose f e using this
  exact ⟨.of fun a b => f (Pi.single b 1) a, Matrix.ext fun a b => .trans (by simp) (congrFun (e (Pi.single b 1)) a)⟩

namespace Linear

theorem of_agree {x y : 𝔊.Linear n w D (⊥ : Ideal 𝔊.k)} {U} (le : D ≤ 𝔊.r) (h : Agree ⊥ Γ (toK x.γ) (toK y.γ) (toW x.G) (toW y.G) U) :
    ∃ e ∈ Γ, (∃ C : 𝔊.Big n 𝔊.F₀.O, (toK y.γ).1 * C.map (algebraMap _ 𝔊.F₀.K) = 𝔊.F₀.ϖ • (e.1 * (toK x.γ).1)) ∧ ∀ δ, toK δ = e.toGL →
      ∃ V : Matrix n n (𝔊.Δ 𝔊.k), (δ * x.γ).1.map (algebraMap _ (𝔊.L 𝔊.k)) * x.G.map (algebraMap _ (𝔊.L 𝔊.k)) =
        y.γ.1.map (algebraMap _ (𝔊.L 𝔊.k)) * (y.G * V).map (algebraMap _ (𝔊.L 𝔊.k)) := by
  obtain ⟨e, m, l, C, h, t⟩ := h
  replace t : C.map (algebraMap _ (𝔊.W 𝔊.k)) * toW x.G = 𝔊.F₀.ϖ ^ l • (toW y.G * U) :=
    sub_eq_zero.1 (by ext i j s; exact IsNilpotent.eq_zero (Witt.mem_ideal.1 (t i j) s))
  have ne (l : ℕ) := pow_ne_zero l (irreducible_unif 𝔊.F₀.O).ne_zero
  refine ⟨e, m, ?_, fun δ k => ?_⟩
  · obtain ⟨X, k⟩ := (map_dvd toW x.near).trans (shift_dvd le)
    replace t := congr($t * X)
    rw [mul_assoc, ← k, mul_smul_one, smul_mul_assoc] at t
    have down (l : ℕ) (c : 𝔊.F₀.O) (h : Witt.ϖ _ ^ l ∣ algebraMap _ (𝔊.W 𝔊.k) c) : 𝔊.F₀.ϖ ^ l ∣ c := by
      obtain rfl | n := eq_or_ne c 0; · simp
      obtain ⟨i, a⟩ := IsDiscreteValuationRing.associated_pow_irreducible n (irreducible_unif 𝔊.F₀.O)
      exact (pow_dvd_pow _ ((pow_dvd_pow_iff Witt.irreducible_ϖ.ne_zero Witt.irreducible_ϖ.not_isUnit).1
        (h.trans (by simpa using (a.map (algebraMap _ (𝔊.W 𝔊.k))).dvd)))).trans a.symm.dvd
    choose Y p using fun i j => down l (𝔊.F₀.ϖ * C i j) ⟨(toW y.G * U * X) i j, by
      simpa only [Matrix.smul_apply, smul_eq_mul, Algebra.smul_def (A := 𝔊.W 𝔊.k), map_mul, map_pow] using! congr($t i j)⟩
    have : Module.IsTorsionFree 𝔊.F₀.O (𝔊.Big n 𝔊.F₀.K) := inferInstanceAs (Module.IsTorsionFree _ (_ → _ → _))
    refine ⟨.of Y, smul_right_injective _ (ne l) ?_⟩
    dsimp only; rw [smul_comm _ 𝔊.F₀.ϖ, ← h, ← mul_smul_comm, ← mul_smul_comm]; congr 1; ext i j
    simp only [Matrix.smul_apply, map_apply, Algebra.smul_def (A := 𝔊.F₀.K), ← map_mul, p, of_apply]
  obtain ⟨i, Y, p⟩ := exists_multiple y.γ (δ * x.γ).1
  have : 𝔊.F₀.ϖ ^ l • flat 𝔊.ramified.basis Y = 𝔊.F₀.ϖ ^ i • C := Matrix.map_injective (IsFractionRing.injective _ 𝔊.F₀.K) <| (toK y.γ).isUnit.mul_left_cancel <| by
    simp only [Matrix.map_smul' _ _ _ (map_mul _), mul_smul_comm, h, algebraMap_smul]
    rw [flat_integral, coe_toK, ← map_mul, p, algebraMap_smul, AlgHom.map_smul_of_tower, ← coe_toK, map_mul, k, smul_comm]; rfl
  replace := congr(($this).map (algebraMap _ (𝔊.W 𝔊.k)) * toW x.G)
  simp only [Matrix.map_smul' _ _ _ (map_mul _), smul_mul_assoc, t, toW_const, ← map_mul] at this
  rw [smul_comm, ← algebraMap_smul (𝔊.W 𝔊.k) (_ ^ l), ← smul_mul_assoc, ← _root_.map_smul _ _ y.G, ← algebraMap_smul (𝔊.Δ 𝔊.k) _ y.G, algebraMap_comm, map_pow] at this
  have u : algebraMap _ 𝔊.F.O (𝔊.F₀.ϖ ^ i) ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ..)).2 (ne i)
  generalize algebraMap _ 𝔊.F.O (𝔊.F₀.ϖ ^ i) = c at p this u
  obtain ⟨V, v⟩ := dvd_of_toW ⟨U, Matrix.ext fun a b => (Witt.isRegular_ϖ.pow l).left congr($this a b)⟩
  rw [← algebraMap_smul 𝔊.F.K] at p
  refine ⟨V, ((IsLocalization.map_units 𝔊.F.K ⟨c, mem_nonZeroDivisors_of_ne_zero u⟩).map (algebraMap _ (𝔊.L 𝔊.k))).smul_left_cancel.1 ?_⟩
  rw [← smul_mul_assoc, ← Matrix.map_smul' _ _ _ (map_mul _), ← p]
  simpa [-algebraMap_smul, Matrix.map_mul, Matrix.map_smul', Function.comp_def, algebraMap_field, mul_assoc] using
    congr(y.γ.1.map (algebraMap _ (𝔊.L 𝔊.k)) * ($v).map (algebraMap _ (𝔊.L 𝔊.k)))

open TrivSqZeroExt in
theorem of_kernel {B X : Matrix n n (𝔊.Δ 𝔊.k[ε])} {A : Matrix n n (𝔊.Δ 𝔊.k)} {e : n → ℕ} (le : ∀ a, e a ≤ 𝔊.r) (dvd : B ∣ 𝔊.diag _ fun _ => 𝔊.r)
    (eq : B = 𝔊.diag _ e * X * A.map (Δ.map (Algebra.ofId 𝔊.k 𝔊.k[ε]))) (one : X.map (Δ.map (fstHom 𝔊.k 𝔊.k 𝔊.k)) = 1)
    (h : ∀ v, (toW B).map (·.res.fst) *ᵥ v = 0 → (toW B).map (·.res.snd) *ᵥ v = 0) {a b} (lt : e a < e b) : (X a b).res = 0 := by
  obtain ⟨Y, p⟩ : B.map (Δ.map (fstHom 𝔊.k 𝔊.k 𝔊.k)) ∣ 𝔊.diag _ fun _ => 𝔊.r := by simpa [diag] using map_dvd (Δ.map (fstHom 𝔊.k 𝔊.k 𝔊.k)).mapMatrix dvd
  have q : A * Y = 𝔊.diag _ fun a => 𝔊.r - e a := Matrix.ext fun a b => (Δ.isRegular_t.pow (e a)).left <| by
    have : 𝔊.diag _ e * (A * Y) = 𝔊.diag 𝔊.k e * 𝔊.diag _ fun a => 𝔊.r - e a := by
      simp only [diag_mul, Nat.add_sub_cancel' (le _)]
      rw [p, eq, Matrix.map_mul, Matrix.map_mul, one]; simp [diag, Function.comp_def, mul_assoc]
    simpa only [diag, diagonal_mul] using congr($this a b)
  have z (i j : Fin (𝔊.N n)) : (toW (B * Y.map (Δ.map (Algebra.ofId 𝔊.k 𝔊.k[ε]))) i j).res = 0 := by
    have k : (toW B).map (·.res.fst) *ᵥ (fun i => (toW Y i j).res) = 0 := funext <| idx.surjective.forall.2 fun i => by
      obtain ⟨j, rfl⟩ := idx.surjective j
      have := congr((toW $p (idx i) (idx j)).res)
      rw [res_diag, ite_eq_right (by omega), map_mul, ← Hom.disc_of, ← map_toW] at this
      simpa [mul_apply, mulVec, dotProduct] using this.symm
    rw [map_mul, ← Hom.disc_of, ← map_toW]; ext
    exacts [by simpa [mul_apply, mulVec, dotProduct, fst_sum, algebraMap_eq_inl] using congrFun k i,
      by simpa [mul_apply, mulVec, dotProduct, snd_sum, algebraMap_eq_inl] using congrFun (h _ k) i]
  rw [eq, mul_assoc, ← Matrix.map_mul, q, ← Hom.disc_of, map_diag] at z
  have l := le b
  refine .trans ?_ (z (idx (a, ⟨e a + (𝔊.r - e b), by omega⟩)) (idx (b, 0)))
  rw [flat_apply]
  refine (((Δ.trunc_eq_iff _ (s := (X a b).series * .X ^ (e a + (𝔊.r - e b)))).1 (by simp [diag, basis_apply, ← Δ.trunc_eq]; ring) _).trans ?_).symm
  simp [PowerSeries.coeff_mul_X_pow', Δ.res, Δ.trunc_eq]

end Linear

end ArthurParameters.Ground
