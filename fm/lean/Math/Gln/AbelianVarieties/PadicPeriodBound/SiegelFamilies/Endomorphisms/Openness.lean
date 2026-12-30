import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.AdditionFormula

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace B
variable {g : ℕ} {Ω u A : Mat ℂ g} {U : Mx g ℤ}

theorem unit_c (hU : IsSymplecticMatrix U) : IsUnit (U.map ((↑) : ℤ → ℂ)).det := (isUnit_iff_isUnit_det _).1 (hU.map (Int.castRingHom ℂ)).isUnit
def lo (U : Mx g ℤ) (u : Mat ℂ g) : Mat ℂ g := (NormalizedPeriodMatrix u * (U.map ((↑) : ℤ → ℂ))⁻¹).submatrix id (Fin.natAdd g)
def back (U : Mx g ℤ) (u : Mat ℂ g) : Mat ℂ g := (lo U u)⁻¹ * (NormalizedPeriodMatrix u * (U.map ((↑) : ℤ → ℂ))⁻¹).submatrix id (Fin.castAdd g)

theorem back_eq (hU : IsSymplecticMatrix U) (e : NormalizedPeriodMatrix Ω * U.map ((↑) : ℤ → ℂ) = A * NormalizedPeriodMatrix u) : A * lo U u = 1 ∧ back U u = Ω := by
  have e1 : (1 : Mat ℂ g) * NormalizedPeriodMatrix Ω = A * (NormalizedPeriodMatrix u * (U.map ((↑) : ℤ → ℂ))⁻¹) := by
    rw [← Matrix.mul_assoc, ← e, mul_nonsing_inv_cancel_right _ _ (unit_c hU), Matrix.one_mul]
  have a : A * lo U u = 1 := by rw [← submatrix_mul_periodMatrix_natAdd 1 Ω, e1]; rfl
  refine ⟨a, ?_⟩
  rw [back, inv_eq_left_inv a, ← Matrix.one_mul Ω, ← submatrix_mul_periodMatrix_castAdd 1 Ω, e1]; rfl

theorem continuous_periodMatrix : Continuous (NormalizedPeriodMatrix : Mat ℂ g → _) := continuous_matrix fun i j => by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp only [NormalizedPeriodMatrix, of_apply, Fin.append_left, Fin.append_right] <;> fun_prop

theorem cont_back (hU : IsSymplecticMatrix U) (e : NormalizedPeriodMatrix Ω * U.map ((↑) : ℤ → ℂ) = A * NormalizedPeriodMatrix u) : Tendsto (back U) (𝓝 u) (𝓝 Ω) := by
  obtain ⟨a, b⟩ := back_eq hU e
  have c : Continuous fun u : Mat ℂ g => NormalizedPeriodMatrix u * (U.map ((↑) : ℤ → ℂ))⁻¹ := continuous_periodMatrix.matrix_mul continuous_const
  have d : (lo U u).det ≠ 0 := (isUnit_det_of_left_inverse a).ne_zero
  have i := continuousAt_matrix_inv (lo U u) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ d)
  rw [← b]
  exact (i.comp (f := lo U) (c.matrix_submatrix _ _).continuousAt).mul (c.matrix_submatrix _ _).continuousAt
end B
open B

theorem opnRow_of (hS : Stk) (hP : SupRow) (hX : FixRow) (hE : EndsRow) (hT : TorStmt) (hM : ModStmt) : OpnRow := by
  intro g Ω s V hV
  have hF := (hS.facts g).toFacts
  have cl : ∀ β, ∃ δ, nul Ω (β + δ + δ) ≠ 0 := fun β => thetaVector_zero (Ω := Ω) ▸ (hP g Ω s 0).1 β
  have ev : ∀ᶠ x in 𝓝 (nul Ω), ∀ β, ∃ δ, x (β + δ + δ) ≠ 0 := eventually_all.2 fun β => by
    obtain ⟨δ, h⟩ := cl β
    exact ((continuous_apply (β + δ + δ)).continuousAt.eventually_ne h).mono fun x hx => ⟨δ, hx⟩
  by_contra H
  obtain ⟨x, tx, hx⟩ := exists_seq_forall_of_frequently ((not_eventually.1 H).and_eventually ev)
  have hz := fun k => (Classical.not_imp.1 (hx k).1)
  choose w a sw ew using fun k => hM g (x k) (fun e F h1 h2 => by
    have := (hz k).1.2 _ ⟨F, ⟨⟨e, h1⟩, h2⟩, rfl⟩
    rwa [MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at this) (hx k).2
  obtain ⟨_, -, E⟩ := hE g
  obtain ⟨δ₀, h₀⟩ := cl 0
  obtain ⟨φ, u, u', mφ, su', tu, hu⟩ | ⟨⟨β, hβ⟩, -⟩ := E w a (nul Ω) sw (Function.ne_iff.2 ⟨_, h₀⟩) (tx.congr ew)
  swap
  · obtain ⟨δ, h⟩ := cl β
    exact h (hβ δ)
  choose su b eb using hu
  have t1 := fun i => (tendsto_pi_nhds.1 (tx.comp mφ.tendsto_atTop)) i
  have t2 := fun i => (continuousAt_thetaNull su' i).tendsto.comp tu
  obtain ⟨c, ec⟩ := (prop_iff (v := nul u') ⟨_, h₀⟩).2 fun i j => tendsto_nhds_unique ((t2 i).mul (t1 j))
    (((t2 j).mul (t1 i)).congr fun k => by simp only [Function.comp, ew (φ k), eb, Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨U, A, hU, e, eX⟩ := hT g Ω u' c s su' ec
  have act : AH.Act U Ω u' A := ⟨s, su', IsUnit.of_mul_eq_one _ (back_eq hU e).1, e⟩
  obtain ⟨k, hk⟩ := (((cont_back hU e).comp tu).eventually hV).exists
  obtain ⟨Ω', A', act'⟩ := AH.exists_act hU (su k)
  obtain ⟨a', ea⟩ := hX g U Ω u' A c hU act (fun x => funext fun β => eX β x) _ _ _ act'
  exact (hz (φ k)).2 ⟨Ω', (back_eq hU act'.2.2.2).2 ▸ hk, act'.1, a (φ k) * (b k * a'), by rw [mul_smul, mul_smul, ← ea, ← eb, ← ew]⟩

end MumfordTateTateForms.LG.LevelRing
