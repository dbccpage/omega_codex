import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements


namespace AbsoluteGrothendieck.W72.Eta
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem et_add_atEveryPrime (a b : M.B) : z.β (a + b) = z.β a + z.β b := by
  simp [PtAtEveryPrime.β, et_form_add, mul_add, Finset.sum_add_distrib]

theorem et_sub_atEveryPrime (a b : M.B) : z.β (a - b) = z.β a - z.β b := by
  simp [PtAtEveryPrime.β, et_form_sub, mul_sub, Finset.sum_sub_distrib]

theorem et_zero_atEveryPrime : z.β 0 = 0 := by simpa using et_sub_atEveryPrime z 0 0

theorem et_neg_atEveryPrime (a : M.B) : z.β (-a) = -z.β a := by simpa [et_zero_atEveryPrime] using et_sub_atEveryPrime z 0 a

theorem et_β_fix_atEveryPrime (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a :=
  σ.2.2 _ (Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (et_θ_mem z.G j) (gaussField_constant_mem_subfield z.G _))

theorem et_refl_atEveryPrime (x : z.G.CC) : Eqv z.β x x := ⟨0, by simp [et_zero_atEveryPrime]⟩

theorem et_symm_atEveryPrime {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by simp [et_neg_atEveryPrime]⟩

theorem et_trans_atEveryPrime {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) : Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [et_add_atEveryPrime, add_assoc]⟩

theorem et_map_atEveryPrime (σ : z.G.De) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β (σ.1 x) (σ.1 y) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, by rw [map_add, et_β_fix_atEveryPrime]⟩

def et_St_atEveryPrime (x : z.G.CC) : Subgroup z.G.De where
  carrier := {σ | Eqv z.β x (σ.1 x)}
  one_mem' := et_refl_atEveryPrime z x
  mul_mem' := fun {σ τ} hσ hτ => et_trans_atEveryPrime z hσ (et_map_atEveryPrime z σ hτ)
  inv_mem' := fun {σ} hσ => by
    have h := et_symm_atEveryPrime z (et_map_atEveryPrime z σ⁻¹ hσ)
    have e : (σ⁻¹ : z.G.De).1 (σ.1 x) = x := σ.1.symm_apply_apply x
    rwa [e] at h

theorem et_P_atEveryPrime {x : z.G.CC} {σ : z.G.De} (h : σ ∈ et_St_atEveryPrime z x) : z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩

theorem et_P_mul_atEveryPrime (hi : Function.Injective z.β) {x : z.G.CC} {σ τ : z.G.De} (h : σ ∈ et_St_atEveryPrime z x)
    (h' : τ ∈ et_St_atEveryPrime z x) : z.P x (σ * τ) = z.P x σ + z.P x τ := by
  apply hi
  rw [et_add_atEveryPrime, et_P_atEveryPrime z (mul_mem h h'), et_P_atEveryPrime z h, ← et_β_fix_atEveryPrime z σ (z.P x τ), et_P_atEveryPrime z h', map_sub]
  show σ.1 (τ.1 x) - x = _
  ring

theorem et_inj_atEveryPrime {c : ℝ} (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖z.β a‖) : Function.Injective z.β := by
  intro a b hab
  have := h (a - b)
  rw [et_sub_atEveryPrime, hab, sub_self, norm_zero] at this
  have h2 : ‖a - b‖ ≤ 0 := by
    by_contra hh
    exact absurd this (not_le.mpr (mul_pos hc (not_le.mp hh)))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)

theorem et_orbit_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {x : z.G.CC} (hx : z.Cl x) :
    ∃ f : z.G.De → Fin M.R, ∀ a b, f a = f b → a⁻¹ * b ∈ et_St_atEveryPrime z x := by
  obtain ⟨-, -, -, ⟨XX, hX⟩, hs, -, hK, -⟩ := hC X M z
  have hcard : Fintype.card XX ≤ Fintype.card (Fin M.R) := by
    rw [Fintype.card_coe, Fintype.card_fin, ← hs XX hX, Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum fun y hy => hX.1 y hy).trans (Nat.le_succ _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have h1 : ∀ σ : z.G.De, ∃ x0 ∈ XX, Eqv z.β x0 (σ.1 x) := fun σ =>
    hX.2.2 _ (by unfold PtAtEveryPrime.Cl; rw [(hK x).2.2.2.2 σ]; exact hx)
  choose f hf hf' using h1
  refine ⟨fun σ => e ⟨f σ, hf σ⟩, fun a b hab => ?_⟩
  have h2 : f a = f b := congrArg Subtype.val (e.injective hab)
  have h3 := et_map_atEveryPrime z a⁻¹ (et_trans_atEveryPrime z (et_symm_atEveryPrime z (hf' a)) (h2 ▸ hf' b))
  have e1 : (a⁻¹ : z.G.De).1 (a.1 x) = x := a.1.symm_apply_apply x
  rw [e1] at h3
  exact h3

end

end

end AbsoluteGrothendieck.W72.Eta
