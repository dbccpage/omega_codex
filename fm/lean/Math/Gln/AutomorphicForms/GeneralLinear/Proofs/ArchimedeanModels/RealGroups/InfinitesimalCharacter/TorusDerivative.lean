import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.BlockDeterminant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

variable {𝕜 : Type} [RCLike 𝕜] {l n : ℕ}

theorem ev_prod (p : Multiset ℂ) (u : ℂ) : ((p.map fun a => Polynomial.X + Polynomial.C a).prod).eval u = (p.map (u + ·)).prod := by
  rw [Polynomial.eval_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by simp

theorem poly_div (p₁ : Multiset ℂ) (r : ℂ) (N : ℕ) (c : ℕ → ℂ) (f : ℂ)
    (h : ∀ u, (u + r) * ∑ j ∈ Finset.range N, u ^ j * c j = ((r ::ₘ p₁).map (u + ·)).prod * f) :
    ∀ u, ∑ j ∈ Finset.range N, u ^ j * c j = (p₁.map (u + ·)).prod * f := by
  have key : (Polynomial.X + Polynomial.C r) * ∑ j ∈ Finset.range N, Polynomial.X ^ j * Polynomial.C (c j) =
      (Polynomial.X + Polynomial.C r) * ((p₁.map fun a => Polynomial.X + Polynomial.C a).prod * Polynomial.C f) := by
    refine Polynomial.funext fun u => ?_
    have := h u
    rw [Multiset.map_cons, Multiset.prod_cons] at this
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finset_sum, Polynomial.eval_pow, ev_prod]
    rw [this, mul_assoc]
  have h2 := mul_left_cancel₀ (Polynomial.X_add_C_ne_zero r) key
  intro u
  have := congrArg (Polynomial.eval u) h2
  simpa only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_finset_sum, Polynomial.eval_pow, ev_prod] using this

theorem root_mem (p : Multiset ℂ) (r : ℂ) (h : (p.map (-r + ·)).prod = 0) : r ∈ p := by
  obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
  have : a = r := by linear_combination h0
  exact this ▸ ha

theorem smoothAt_const₂ (c : ℂ) : SmoothAt (MonoidHom.id (GL (Fin n) 𝕜)) (fun _ => c) :=
  fun _ => ⟨fun _ => c, contDiffOn_const, fun _ => rfl⟩

theorem torusDerivative_aux {Φ : GL (Fin (1 + l)) 𝕜 → ℂ} (hΦ : ∀ (u : Fin 1 → Fin l → 𝕜) g, Φ (hi u * g) = Φ g) (b : Fin l) (h : GL (Fin l) 𝕜) :
    elementaryLieDerivative (MonoidHom.id _) i0 (ArchimedeanModels.lw b) Φ (bl 1 h) = 0 := by
  have key : ∀ c : 𝕜, lie (MonoidHom.id _) (single i0 (ArchimedeanModels.lw b) c) Φ (bl 1 h) = 0 := fun c => by
    unfold lie
    have : (fun t : ℝ => Φ (bl 1 h * (MonoidHom.id _) (Matrix.isUnit_exp ((t : 𝕜) • single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) c)).unit)) = fun _ => Φ (bl 1 h) := by
      funext t
      obtain ⟨u, hu⟩ := ex_hi c b t
      obtain ⟨u', hu'⟩ := block_mul_rowUnipotent_comm h u
      rw [MonoidHom.id_apply, hu, hu', hΦ]
    rw [this, deriv_const]
  unfold elementaryLieDerivative
  rw [key, key]; simp

theorem character_apply_one₃ (y : CharacterEntry) : ch y (1 : 𝕜ˣ) = 1 := by
  simp [ArchimedeanWhittaker.ch, md, cc]

theorem derivative_torus (hchd : DetCharacterShiftsDiagonalOperators) {Φ : GL (Fin (1 + l)) 𝕜 → ℂ} (y : CharacterEntry) (hΦ : ∀ (t : GL (Fin 1) 𝕜) g, Φ (bl t 1 * g) = ch y (dt t) * Φ g) (h : GL (Fin l) 𝕜) :
    elementaryLieDerivative (MonoidHom.id _) i0 i0 Φ (bl 1 h) = rA 𝕜 y * Φ (bl 1 h) := by
  have key : ∀ c : 𝕜, lie (MonoidHom.id _) (single i0 i0 c) Φ (bl 1 h) =
      lie (MonoidHom.id _) (single i0 i0 c) (fun x : GL (Fin (1 + l)) 𝕜 => ch y (dt x) * (fun _ => (1 : ℂ)) x) 1 * Φ (bl 1 h) := fun c => by
    unfold lie
    rw [← deriv_mul_const_field]
    congr 1
    funext t
    obtain ⟨τ, hτ⟩ := exists_exp_single_eq_block (l := l) c t
    rw [MonoidHom.id_apply, hτ, block_one_comm, hΦ, one_mul]
    show _ = ArchimedeanWhittaker.ch y (dt (bl τ 1)) * 1 * _
    rw [dt_bl_eq_mul, mul_one]
    simp [dt]
  have h1 := (hchd 𝕜 (1 + l) y).2 (fun _ => (1 : ℂ)) (smoothAt_const₂ 1) i0 i0 1
  have h0 : elementaryLieDerivative (MonoidHom.id _) i0 i0 (fun _ : GL (Fin (1 + l)) 𝕜 => (1 : ℂ)) 1 = 0 := by
    unfold elementaryLieDerivative lie; simp
  have hd : dt (1 : GL (Fin (1 + l)) 𝕜) = 1 := by simp [dt]
  rw [h0, if_pos rfl, hd, character_apply_one₃, zero_add, one_mul, mul_one] at h1
  rw [← h1]
  unfold elementaryLieDerivative
  rw [key, key]; ring

end GeneralLinearForms.Proofs₂.InfinitesimalCharacterLowerRank
