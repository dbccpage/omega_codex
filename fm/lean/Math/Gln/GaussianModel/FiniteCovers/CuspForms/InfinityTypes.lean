import Gln.GaussianModel.RankTwo.Automorphic.StandardLFunction.Main

noncomputable section
namespace FiniteCoverTheory.Forms
open NumberField Filter GaussianFoundations.Ideles RankTwoForms.Statement Automorphic Automorphic.Vectors Automorphic.Standard
open mixedEmbedding (mixedSpace)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {χ η : Class F →ₜ* Circle} {μ ν : (F →+* ℂ) → ℂ}

theorem eq_of_embAt (h : ∀ z, ∑ σ, μ σ * embAt σ z = ∑ σ, ν σ * embAt σ z) : μ = ν :=
  funext ((Fintype.linearIndependent_iffₛ.1 (independent_embAt F)) μ ν (LinearMap.ext fun z => by simpa using h z))

theorem hasType_pow (h : HasType χ μ) (k : ℕ) : HasType (χ ^ k) (k • μ) := by
  induction k with
  | zero => intro z; simp
  | succ k ih => rw [pow_succ, succ_nsmul]; exact ih.mul h

theorem hasType_central {R : Space f} {S φ g} (m : R.Has S φ) (n : φ g ≠ 0) : HasType (central f) R.centre := by
  obtain ⟨μ, type⟩ := exists_type (central f)
  refine eq_of_embAt (μ := μ) (ν := R.centre) (fun z => mul_right_cancel₀ n ?_) ▸ type
  have d := m.smooth.hasDerivAt (c := fun t => diagonalGL (expUnit (t • z)) (expUnit (t • z))) (t := 0) (X := !![z, 0; 0, z])
    (by simpa [expUnit, hasDerivAt_const] using hasDerivAt_exp_smul_const z (0 : ℝ)) g
  have e (t : ℝ) : φ (g * archGL (diagonalGL (expUnit (t • z)) (expUnit (t • z)))) = Complex.exp (t * ∑ σ, μ σ * embAt σ z) * φ g := by
    rw [archGL_diagonal, ← diagonalGL_comm, m.central, ← central_mk, type]; simp [Finset.mul_sum, mul_left_comm]
  have one (σ) : (!![z, 0; 0, z]).map (embAt σ) = embAt σ z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  simp only [e] at d
  refine .trans (by simp) ((((hasDerivAt_mul_const _).cexp.mul_const (φ g)).comp_ofReal.unique d).trans ?_)
  simp [der_eq_sum, one, m.centre, expUnit, Finset.sum_mul, mul_assoc, mul_left_comm (R.centre _)]

def Unramified (χ : Class F →ₜ* Circle) : Prop := ∀ u ∈ level F 1, χ u = 1

theorem exists_unramified (χ : Class F →ₜ* Circle) : ∃ k ≠ (0 : ℕ), Unramified (χ ^ k) := by
  have : CompactSpace (level F 1) := isCompact_iff_compactSpace.1 isCompact_level
  obtain ⟨S, r, p, h⟩ := GaussianFoundations.Ideles.exists_level (GaussianFoundations.HeckeCharacters₂.pull χ)
  let H := ((GaussianFoundations.HeckeCharacters₂.pull χ).toMonoidHom.comp (level F 1).subtype).ker
  have := H.quotient_finite_of_isOpen <| H.isOpen_of_mem_nhds (g := 1) <| by
    have (v : Place F) : Continuous fun u : level F 1 => ‖(fin v u.1).1 - 1‖ := by simp only [fin_eq_ev]; fun_prop
    filter_upwards [S.eventually_all.2 fun v _ => ((this v).tendsto 1).eventually_lt_const (u := r) (by simpa)] with u l
    exact h u u.2.1 (fun v => (u.2.2 v).1) l
  exact ⟨_, H.index_ne_zero_of_finite, fun u m => by simpa [H] using! H.pow_index_mem ⟨u, m⟩⟩

def power (X : Twist f) (k : ℕ) (un : Unramified η) : Twist f :=
  { X with χ := X.χ ^ k * η, kills := fun h => by simp [X.kills h, un _ h.level] }

theorem frequently_deep {X : Twist f} (d : X.Deep) (un : Unramified η) : ∃ᶠ k in atTop, (power X k un).Deep := by
  choose! l u a b n using d
  refine ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually
    (X.S.eventually_all.2 fun v _ => eventually_ne_atTop (orderOf (X.χ (atFin v (u v)))))).mono
      fun k ⟨p, ne⟩ v m => ⟨l v m, u v, a v m, b v m, fun e => ne v m ?_⟩
  have := Fact.mk p
  have one := un _ (near_atFin (𝔠 := ⊤) (a v m) ((norm_sub_le_max ..).trans (by simp [a v m]))).level
  exact (orderOf_eq_prime (by simpa [power, one] using e) (n v m)).symm

end FiniteCoverTheory.Forms
