import Gln.ArtinConjecture.AllFieldsProofs.Lattices.LatticePairConfiguration.LocalCoordinates
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open ArtinSoluble.Z.K.Ad
open ArtinSoluble.X.Katz ArtinSoluble.X.Katz.MatrixCoordinates₂
open scoped Classical
namespace ArtinAllFieldsLemmas.ConfigurationLocalCoordinates
variable {k K n : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Fintype n] [DecidableEq n]

theorem mul_apply_zero_zero {R : Type} [CommRing R] (u v : Matrix (Fin 1) (Fin 1) R) : (u * v) 0 0 = u 0 0 * v 0 0 := by
  simp [Matrix.mul_apply]

theorem ext_zero_zero {R : Type} {u v : Matrix (Fin 1) (Fin 1) R} (h : u 0 0 = v 0 0) : u = v :=
  Matrix.ext fun i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]

def ent {R : Type} [CommRing R] (g : GL (Fin 1) R) : Rˣ :=
  ⟨g.val 0 0, g⁻¹.val 0 0, by rw [← mul_apply_zero_zero, Units.mul_inv]; rfl, by rw [← mul_apply_zero_zero, Units.inv_mul]; rfl⟩

theorem mem_maximalCompact_iff_valuation {w : RamanujanSelberg.Pl K} {g : GL (Fin 1) (w.adicCompletion K)} :
    g ∈ RamanujanSelberg.KO w 1 ↔ Valued.v (g.val 0 0) = 1 := by
  constructor
  · rintro ⟨h, rfl⟩
    have h1 : Valued.v ((h.val 0 0 : w.adicCompletionIntegers K) : w.adicCompletion K) ≤ 1 := (h.val 0 0).2
    have h2 : Valued.v ((h⁻¹.val 0 0 : w.adicCompletionIntegers K) : w.adicCompletion K) ≤ 1 := (h⁻¹.val 0 0).2
    have e : Valued.v ((h.val 0 0 : w.adicCompletionIntegers K) : w.adicCompletion K) *
        Valued.v ((h⁻¹.val 0 0 : w.adicCompletionIntegers K) : w.adicCompletion K) = 1 := by
      rw [← map_mul, ← MulMemClass.coe_mul, ← mul_apply_zero_zero, Units.mul_inv]
      simp
    exact le_antisymm h1 (e ▸ mul_le_of_le_one_right' h2)
  · intro h
    have h0 : g.val 0 0 ≠ 0 := fun e => by simp [e] at h
    let u : (w.adicCompletionIntegers K)ˣ :=
      ⟨⟨g.val 0 0, h.le⟩, ⟨(g.val 0 0)⁻¹, (show Valued.v (g.val 0 0)⁻¹ ≤ 1 by simp [h])⟩,
        Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩
    refine ⟨Units.map (Matrix.scalar (Fin 1)).toMonoidHom u, Units.ext (ext_zero_zero ?_)⟩
    simp [u, Matrix.GeneralLinearGroup.map, Matrix.scalar]

theorem cpt_mem_iff (w : RamanujanSelberg.Pl K) (y : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) :
    ArtinGalois.Z.cpt w y ∈ RamanujanSelberg.KO w 1 ↔ Valued.v (y.val 0 0 w) = 1 := mem_maximalCompact_iff_valuation

theorem val_stab {a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} {γ : GL (Fin 1) K} (h : γ ∈ stab a) (w : RamanujanSelberg.Pl K) :
    w.valuation K (γ.val 0 0) = 1 := by
  have := (cpt_mem_iff w _).1 (mem_stab.1 h w)
  have e : (a⁻¹ * ArtinGalois.Z.iK K 1 γ * a).val 0 0 = algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K) (γ.val 0 0) := by
    rw [Units.val_mul, Units.val_mul, mul_apply_zero_zero, mul_apply_zero_zero, mul_comm _ (a.val 0 0), ← mul_assoc, ← mul_apply_zero_zero,
      Units.mul_inv]
    simp [ArtinGalois.Z.iK, Matrix.GeneralLinearGroup.map]
  rw [e] at this
  rwa [show (algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K) (γ.val 0 0)) w = algebraMap K (w.adicCompletion K) (γ.val 0 0) from rfl,
    v_alg] at this

theorem val_stab_quot {a a' : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} {γ γ' : GL (Fin 1) K} (h : γ ∈ stab a) (h' : γ' ∈ stab a') (w : RamanujanSelberg.Pl K) :
    w.valuation K (γ.val 0 0 * γ'⁻¹.val 0 0) = 1 := by
  rw [map_mul, val_stab h, val_stab ((stab a').inv_mem h'), one_mul]

theorem integral_stab {a a' : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} {γ γ' : GL (Fin 1) K} (h : γ ∈ stab a) (h' : γ' ∈ stab a') :
    ∃ x : 𝓞 K, (x : K) = γ.val 0 0 * γ'⁻¹.val 0 0 :=
  RingHom.mem_range.1 (HeightOneSpectrum.mem_integers_of_valuation_le_one K _ fun w => (val_stab_quot h h' w).le)

variable (B : Bases k K n 1)

theorem trace00 (u v : SquareMatrix₂ 1 K) : (u * v).trace = u 0 0 * v 0 0 := by
  rw [Matrix.trace_fin_one, mul_apply_zero_zero]

theorem repr_b (v : SquareMatrix₂ 1 K) (i : n) : B.b.repr v i = Algebra.trace k K (B.d i 0 0 * v 0 0) := by
  conv_rhs => rw [← B.b.sum_repr v, ← trace00, Matrix.mul_sum, Matrix.trace_sum, map_sum]
  simp [Matrix.mul_smul, Matrix.trace_smul, B.dual]

theorem repr_d (v : SquareMatrix₂ 1 K) (i : n) : B.d.repr v i = Algebra.trace k K (v 0 0 * B.b i 0 0) := by
  conv_rhs => rw [← B.d.sum_repr v, ← trace00, Matrix.sum_mul, Matrix.trace_sum, map_sum]
  simp [Matrix.smul_mul, Matrix.trace_smul, B.dual]

theorem rho_apply (γ : GL (Fin 1) K × GL (Fin 1) K) (i j : n) :
    (B.ρ γ).val i j = Algebra.trace k K (B.d i 0 0 * (γ.1.val 0 0 * γ.2⁻¹.val 0 0) * B.b j 0 0) := by
  have := congrFun (B.ρ_mulVec γ (B.b j)) i
  rw [repr_b, mul_apply_zero_zero, mul_apply_zero_zero, Module.Basis.repr_self, Finsupp.single_eq_pi_single, mulVec_single_one] at this
  simpa [mul_assoc, mul_left_comm, mul_comm] using this

theorem rho_b (γ : GL (Fin 1) K × GL (Fin 1) K) (j : n) :
    ∑ i, algebraMap k K ((B.ρ γ).val i j) * B.b i 0 0 = γ.1.val 0 0 * γ.2⁻¹.val 0 0 * B.b j 0 0 := by
  have := congrFun (congrFun (B.b.sum_repr (Matrix.of fun _ _ => γ.1.val 0 0 * γ.2⁻¹.val 0 0 * B.b j 0 0)) 0) 0
  simp only [Matrix.sum_apply, Matrix.smul_apply] at this
  simpa [repr_b, rho_apply, Algebra.smul_def, mul_assoc] using this

theorem rho_d (γ : GL (Fin 1) K × GL (Fin 1) K) (j : n) :
    ∑ i, algebraMap k K ((B.ρ γ).valᵀ i j) * B.d i 0 0 = γ.1.val 0 0 * γ.2⁻¹.val 0 0 * B.d j 0 0 := by
  have := congrFun (congrFun (B.d.sum_repr (Matrix.of fun _ _ => γ.1.val 0 0 * γ.2⁻¹.val 0 0 * B.d j 0 0)) 0) 0
  simp only [Matrix.sum_apply, Matrix.smul_apply] at this
  simpa [repr_d, rho_apply, Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm] using this

theorem rho_bounded (a a' : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) : ∃ D : ℕ, D ≠ 0 ∧
    ∀ γ γ', γ ∈ stab a → γ' ∈ stab a' → ∀ i j, IsIntegral ℤ ((D : k) * (B.ρ (γ, γ')).val i j) := by
  choose D D0 hD using fun ij : n × n => ArtinAllFieldsLemmas.FourierVariablePoint.exists_den_map (k := k) (M := 𝓞 K)
    (AddMonoidHom.mk' (fun x : 𝓞 K => Algebra.trace k K (B.d ij.1 0 0 * (x : K) * B.b ij.2 0 0))
      fun x y => by
        show Algebra.trace k K (B.d ij.1 0 0 * ((x : K) + (y : K)) * B.b ij.2 0 0) = _
        rw [mul_add, add_mul, map_add])
  refine ⟨∏ ij, D ij, Finset.prod_ne_zero_iff.2 fun ij _ => D0 ij, fun γ γ' h h' i j => ?_⟩
  obtain ⟨x, hx⟩ := integral_stab h h'
  rw [rho_apply, ← hx]
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem D (Finset.mem_univ (i, j))
  rw [hc, mul_comm (D (i, j)), Nat.cast_mul, mul_assoc]
  have hn : IsIntegral ℤ (c : k) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := k) (x := (c : ℤ)))
  exact hn.mul (hD (i, j) x)

theorem rho_mulVec_sph {a a' : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} {γ γ' : GL (Fin 1) K} (h : γ ∈ stab a) (h' : γ' ∈ stab a')
    (c : (ArtinGalois.Z.FiniteAdeles₈ K)ˣ) (v : RamanujanSelberg.Pl k) : ∀ z ∈ sphereCompactOpen B.b c v,
      (B.ρ (γ, γ')).val.map (algebraMap k _) *ᵥ z ∈ sphereCompactOpen B.b c v :=
  fun z hz => smul_sph B.b c v _ _ (fun w => val_stab_quot h h' w) (fun j => rho_b B (γ, γ') j) z hz

theorem rho_vecMul_sph {a a' : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1} {γ γ' : GL (Fin 1) K} (h : γ ∈ stab a) (h' : γ' ∈ stab a')
    (c : (ArtinGalois.Z.FiniteAdeles₈ K)ˣ) (v : RamanujanSelberg.Pl k) : ∀ y ∈ sphereCompactOpen B.d c v,
      y ᵥ* (B.ρ (γ, γ')).val.map (algebraMap k _) ∈ sphereCompactOpen B.d c v := fun y hy => by
  rw [← Matrix.mulVec_transpose, ← Matrix.transpose_map]
  exact smul_sph B.d c v _ _ (fun w => val_stab_quot h h' w) (fun j => rho_d B (γ, γ') j) y hy

end ArtinAllFieldsLemmas.ConfigurationLocalCoordinates
