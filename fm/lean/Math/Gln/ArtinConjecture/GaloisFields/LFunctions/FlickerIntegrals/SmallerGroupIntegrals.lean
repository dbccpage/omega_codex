import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.QuadraticDescent
open NumberField IsDedekindDomain Matrix Filter Topology Polynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.a5_l5
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] {v : Pl F} {w : Pl k} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {f : Fv F v →+* Fv k w} {δ : Fv k w}
  {ψ : AddChar (Fv k w) Circle} {ρ : Representation ℂ (GG (n + 1) w) V} {Λ : V →ₗ[ℂ] ℂ}

structure MatrixMapProperties (f : Fv F v →+* Fv k w) : Prop where
  t : ∀ (m : ℕ) (μ : Fin m → ℤ), ∃ κ ∈ IntegralGLSubgroup w (Fin m), kap f (tμ m v μ) = tμ m w μ * κ
  K : ∀ (m : ℕ) (g : GG m v), g ∈ IntegralGLSubgroup v (Fin m) → kap f g ∈ IntegralGLSubgroup w (Fin m)
  uni : ∀ (m : ℕ) (u : GG m v), UniT u → UniT (kap f u)
  sup : ∀ (m : ℕ) (u : GG m v), supA (kap f u).val = f (supA u.val)

def fQ (f : Fv F v →+* Fv k w) (ρ : Representation ℂ (GG (n + 1) w) V) (Λ : V →ₗ[ℂ] ℂ)
    (x : V × SchwartzBruhatSpace (n + 1) v) (g : GG (n + 1) v) : ℂ := Wf ρ Λ x.1 (kap f g) * x.2.1 (eA (n + 1) _ ᵥ* g.val)

def BilinearEquivarianceRelation (f : Fv F v →+* Fv k w) (ρ : Representation ℂ (GG (n + 1) w) V) : GroupLinearRelation v (n + 1) (V × SchwartzBruhatSpace (n + 1) v) :=
  fun x1 x2 x3 a b g =>
  g = 1 ∧ (x1 = (a • x2.1 + b • x3.1, x2.2) ∧ x3.2 = x2.2 ∨
    x1 = (x2.1, a • x2.2 + b • x3.2) ∧ x3.1 = x2.1) ∨
  a = 0 ∧ b = 1 ∧ x1 = (ρ (kap f g) x3.1, opM g x3.2)

theorem cv_fQ_of_WS (H : IsQuadraticPairData f δ ψ) (M : MatrixMapProperties f) (S : WhittakerFunctionalData ρ ψ Λ) (x) : Cv (fQ f ρ Λ x) := by
  obtain ⟨c, C, A, A1, a⟩ := S.gauge x.1
  obtain ⟨l, hl⟩ := exists_bound_support_SB x.2
  obtain ⟨B, hB⟩ := x.2.2.1.continuous.bounded_above_of_compact_support x.2.2.2
  refine ⟨((S.cont _).comp (kap_cont H.cont)).mul (x.2.2.1.continuous.comp
    (continuous_const.matrix_vecMul Units.continuous_val)), fun u hu g => ?_, c * n + l.toNat, C * B, A * 1,
    by rw [mul_one]; exact A1, fun μ k hk => ?_⟩
  · rw [fQ, map_mul, S.uni (M.uni _ u hu), M.sup, H.triv, Units.val_mul, ← vecMul_vecMul, SymplecticTransfer.lastBasisVector_vecMul hu]
    simp [fQ]
  obtain ⟨κ, hκ, e⟩ := M.t _ μ
  have hK : κ * kap f k ∈ IntegralGLSubgroup w (Fin (n + 1)) := mul_mem hκ (M.K _ k hk)
  have e' : kap f (tμ (n + 1) v μ * k) = tμ (n + 1) w μ * (κ * kap f k) := by rw [map_mul, e, mul_assoc]
  refine ⟨fun z i => ?_, ?_⟩
  · rw [fQ, e'] at z
    have := chain ((a _ _ hK).1 (left_ne_zero_of_mul z)) (n - i) i (Fin.last n)
      (by have := i.2; simp; omega)
    have l1 : c * (n - i) ≤ c * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have l2 := not_lt.1 fun d => right_ne_zero_of_mul z (hl _ d)
    rw [Units.val_mul, ← vecMul_vecMul, norm_vecMul_K hk] at l2
    have l3 := (norm_le_pi_norm _ (Fin.last n)).trans l2
    rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, tμ, diagonalGL_val, diagonal_apply_eq, norm_unif_zpow, zpow_le_zpow_iff_right₀ (one_lt_residueCard₇ v)] at l3
    simp only [← Nat.cast_mul] at this
    omega
  · rw [fQ, e', norm_mul]
    exact bd_mul (a μ _ hK).2 (by rw [one_pow, mul_one]; exact hB _) (norm_nonneg _) (norm_nonneg _)

theorem satQ (H : IsQuadraticPairData f δ ψ) (M : MatrixMapProperties f) (S : WhittakerFunctionalData ρ ψ Λ) :
    SatisfiesLinearRelations (BilinearEquivarianceRelation f ρ).r (fun t s => nt t (0 - s)) fun x => QuotientZetaIntegral 0 (fQ f ρ Λ x) := by
  refine quotientZetaIntegral_satisfies_relations (cv_fQ_of_WS H M S) ?_
  rintro _ ⟨y, φ⟩ ⟨z, χ⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ | ⟨rfl, rfl, rfl⟩) k
  · simp only at e; simp [fQ, Wf, e]; ring
  · simp only at e; simp [fQ, Wf, e]; ring
  · simp [fQ, Wf, leviOperator_apply]

theorem coreQ (H : IsQuadraticPairData f δ ψ) (M : MatrixMapProperties f) (S : WhittakerFunctionalData ρ ψ Λ) : ∃ x0 Q a, Q ≠ 0 ∧ Un (BilinearEquivarianceRelation f ρ).r x0 Q ∧ a ≠ 0 ∧
    (∀ᶠ s in lR, QuotientZetaIntegral 0 (fQ f ρ Λ x0) s = a) ∧ ∃ P, AutomorphicRepresentationsGL.GeneratesLFactorIdeal v (Set.range fun x => QuotientZetaIntegral 0 (fQ f ρ Λ x)) P := by
  obtain ⟨c, h⟩ := exists_conductor (descendedAddChar f δ ψ) (H.continuous_descendedChar S.c) (H.descendedChar_ne_one S.c1)
  obtain ⟨y1, e⟩ := S.one
  obtain ⟨y0, φ0, Q, Q0, G, K⟩ := exists_annihilating_poly_of_equivariant_form (n := n) H S.s S.i S.w
    (quadraticRestrictionDescent_all H h S.c S.c1 S.s S.i S.w e n (Nat.lt_succ_self n))
  obtain ⟨a, a0, ha⟩ := exists_Zt_eventually_const (cv_fQ_of_WS H M S (y0, φ0)) G 0
  have U : Un (BilinearEquivarianceRelation f ρ).r (y0, φ0) Q := fun E _ _ τ B u s z x => by
    have l : ∀ x1 x2 x3 a b, BilinearEquivarianceRelation f ρ x1 x2 x3 a b 1 → B x1 = a • B x2 + b • B x3 := fun x1 x2 x3 a b r => by
      simpa using s _ _ _ _ _ _ ⟨1, rfl, r⟩
    exact K E τ (mkL (fun y => mkL (fun φ => B (y, φ))
      fun a b p q => l _ _ _ _ _ (.inl ⟨rfl, .inr ⟨rfl, rfl⟩⟩))
      fun a b p q => LinearMap.ext fun φ => l _ (_, φ) (_, φ) _ _ (.inl ⟨rfl, .inl ⟨rfl, rfl⟩⟩))
      u (fun g y φ => by
        simpa [mkL] using s _ (y, φ) (y, φ) _ _ _ ⟨g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩) z x.1 x.2
  obtain ⟨g, hg⟩ := exists_norm_det_eq_qv (v := v) (Nat.succ_pos n)
  exact ⟨_, Q, a, Q0, U, a0, ha, exists_lFactor_generator_range Q0 U (satQ H M S) a0 ha fun x => ⟨_, _, hg, g, rfl, .inr ⟨rfl, rfl, rfl⟩⟩⟩

theorem conj_invTranspose_comm {m : ℕ} (g : GG m v) : kap f (invTranspose g) = invTranspose (kap f g) := Units.ext (by
  show ((g⁻¹).valᵀ).map f = ((kap f g)⁻¹).valᵀ
  rw [← map_inv, kap_val, Matrix.transpose_map])

theorem feQ {c : ℤ} {φy : AddChar (Fv F v) Circle} (hy : Cond φy c) (H : IsQuadraticPairData f δ ψ) (H' : IsQuadraticPairData f δ ψ⁻¹) (M : MatrixMapProperties f)
    (S : WhittakerFunctionalData ρ ψ Λ) : ∃ P Pd : ℂ[X], (AutomorphicRepresentationsGL.GeneratesLFactorIdeal v (Set.range fun x => QuotientZetaIntegral 0 (fQ f ρ Λ x)) P) ∧
    (AutomorphicRepresentationsGL.GeneratesLFactorIdeal v (Set.range fun x => QuotientZetaIntegral 0 (fQ f (tρ ρ) (tΛ ρ Λ) x)) Pd) ∧
    ∃ (x0 : V × SchwartzBruhatSpace (n + 1) v) (a : ℂ), a ≠ 0 ∧ (∀ᶠ s in lR, QuotientZetaIntegral 0 (fQ f ρ Λ x0) s = a) ∧
    ∃ ε : ℂ → ℂ, ∀ (x : V × SchwartzBruhatSpace (n + 1) v) e e', AutomorphicRepresentationsGL.Quot v P (QuotientZetaIntegral 0 (fQ f ρ Λ x)) e →
      AutomorphicRepresentationsGL.Quot v Pd (QuotientZetaIntegral 0 (fQ f (tρ ρ) (tΛ ρ Λ) (x.1, hy.W x.2))) e' → ∀ s, e' (1 - s) = ε s * e s := by
  obtain ⟨x0, Q, a, Q0, U, a0, ha, P, G⟩ := coreQ H M S
  obtain ⟨-, -, -, -, -, -, -, Pd, Gd⟩ := coreQ H' M S.tilde_whittakerData
  obtain ⟨ε, hε⟩ := fe Q0 U (satQ H M S) (Pd := Pd)
    (Ψd := fun x => QuotientZetaIntegral 0 (fQ f (tρ ρ) (tΛ ρ Λ) (x.1, hy.W x.2)))
    (quotientZetaIntegral_satisfies_dual_relations (fun x => cv_fQ_of_WS H' M S.tilde_whittakerData _) (by
      rintro _ ⟨y, φ⟩ ⟨z, χ⟩ a b g (⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ | ⟨rfl, rfl, rfl⟩) k
      · simp only at e; simp [fQ, Wf, e, inverseTranspose_one₃, E2.nd]; ring
      · simp only at e; simp [fQ, Wf, e, inverseTranspose_one₃, E2.nd]; ring
      · have := LinearMap.congr_fun (Cond.weylOperator_mul_leviOperator hy g) χ
        simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
        simp only [fQ, Wf, tρ_app' (ρ := ρ) (kap f g), ← conj_invTranspose_comm, this, map_mul, Module.End.mul_apply,
          Submodule.coe_smul, Pi.smul_apply, leviOperator_apply, Units.val_mul, vecMul_vecMul, smul_eq_mul, E2.nd,
          mul_zero, zero_sub, Complex.cpow_neg_one, Complex.ofReal_inv]
        ring)) a0 ha G fun x => Gd.2.1 _ ⟨_, rfl⟩
  exact ⟨P, Pd, G, Gd, x0, a, a0, ha, ε, hε⟩

end ArtinGaloisProofs.a5_l5
