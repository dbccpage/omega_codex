import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocyclePairs.IndependentForms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
variable {p : ℕ} [Fact p.Prime] {h : ℕ} (o : Fin h)
theorem surfacePowerSeriesRing_X_ne_zero (i : Fin h ⊕ Fin h) : (X i : SurfacePowerSeriesRing p h) ≠ 0 := fun e => one_ne_zero ((coeff_index_single_self_X _).symm.trans (congrArg _ e))
include o in
theorem y1_ring {e₁ e₃ : SurfacePowerSeriesRing p h →+* MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p]} {σ : _ →+* SurfacePowerSeriesRing p h} (c1 : Continuous e₁) (c3 : Continuous e₃) (cs : Continuous σ) (v1 : ∀ i, e₁ (X i) = X (i, true))
    (v3 : ∀ i, e₃ (X i) = (1 + X (i, false)) * (1 + X (i, true)) - 1) (vs : ∀ i, σ (X (i, true)) = X i ∧ σ (X (i, false)) = 0) : ∃ (F : Type) (_ : Field F) (φ : _ →+* PowerSeries F) (ι : SurfacePowerSeriesRing p h →+* F) (z : _ → F),
    Function.Injective φ ∧ (∀ f, φ (e₁ f) = PowerSeries.C (ι f)) ∧ (∀ i, φ (X (i, false)) = PowerSeries.X * PowerSeries.C (z i)) ∧ (∀ f, PowerSeries.coeff 0 (φ f) = ι (σ f)) ∧
      (∀ f, σ (e₃ f) = f ∧ PowerSeries.coeff 1 (φ (e₃ f)) = (firstOrderFlowHom ι ((1 + ι ∘ X) * z) f).snd) ∧ ∀ a, ι ∘ a ⬝ᵥ z = 0 → a = 0 := by
  classical
  let R := MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p]
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let F := FractionRing R
  let Φ : R →+* PowerSeries R := weightGradingHom₂ fun s => if s.2 then 0 else 1
  have cΦ : Continuous Φ := y1_Gt _
  have x1 : ∀ i, Φ (X (i, true)) = PowerSeries.C (X (i, true)) := fun i => by simp [Φ, R, weightGradingHom_X]
  have x2 : ∀ i, Φ (X (i, false)) = PowerSeries.X * PowerSeries.C (X (i, false)) := fun i => by simp [Φ, R, weightGradingHom_X]
  have a1 : ∀ f, Φ (e₁ f) = PowerSeries.C (e₁ f) := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := Φ.comp e₁) (e' := PowerSeries.C.comp e₁) (cΦ.comp c1) (continuous_C.comp c1) fun i => by simp [v1, x1])
  have a2 : ∀ f, PowerSeries.constantCoeff (Φ f) = e₁ (σ f) := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := PowerSeries.constantCoeff.comp Φ) (e' := e₁.comp σ) ((continuous_constantCoeff _).comp cΦ) (c1.comp cs) (by
    rintro ⟨i, _ | _⟩ <;> simp [v1, vs, x1, x2]))
  have a3 : ∀ f, σ (e₃ f) = f := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := σ.comp e₃) (e' := .id _) (cs.comp c3) continuous_id fun i => by simp [v3, vs])
  have a4 : ∀ f, PowerSeries.coeff 1 (Φ (e₃ f)) = (firstOrderFlowHom e₁ (fun i => (1 + X (i, true)) * X (i, false)) f).snd := tt_ind (isClosed_eq ((continuous_coeff _ _).comp (cΦ.comp c3))
    (TrivSqZeroExt.continuous_snd.comp (continuous_firstOrderFlowHom _ _ c1))) (fun a => by rw [tt_C c3, ← tt_C c1, a1]; simp [firstOrderFlowHom_snd, pderiv_C]) (fun f g a b => by simp [a, b]) fun f i a => by
      rw [map_mul, map_mul, map_mul (firstOrderFlowHom _ _), PowerSeries.coeff_one_mul, DualNumber.snd_mul, a, a2, a2, a3, a3, firstOrderFlowHom_X_snd, firstOrderFlowHom_fst, firstOrderFlowHom_fst, v3]
      simp [x1, x2, PowerSeries.coeff_one_mul, PowerSeries.coeff_one, mul_comm, add_comm]
  have j := IsFractionRing.injective R F
  refine ⟨F, _, (PowerSeries.map (algebraMap R F)).comp Φ, (algebraMap R F).comp e₁, fun i => algebraMap R F (X (i, false)), (PowerSeries.map_injective _ j).comp (y1_Gi _), fun f => by simp [a1], fun i => by simp [x2],
    fun f => by simp [← a2], fun f => ⟨a3 f, by simp [a4, firstOrderFlowHom_snd, v1, -Fintype.sum_sum_type]⟩, fun a e => funext fun k => ?_⟩
  obtain ⟨τ, ct, vt⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun s : (Fin h ⊕ Fin h) × Bool => if s.2 then X s.1 else if s.1 = k then X (.inl o) else 0) fun s => by split_ifs <;> simp
  have b : ∀ f, τ (e₁ f) = f := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := τ.comp e₁) (e' := .id _) (ct.comp c1) continuous_id fun i => by simp [v1, vt])
  have : ∑ i, e₁ (a i) * X (i, false) = 0 := j (by simpa [dotProduct, -Fintype.sum_sum_type] using e)
  simpa [b, vt, surfacePowerSeriesRing_X_ne_zero, -Fintype.sum_sum_type] using congrArg τ this
include o in
open TrivSqZeroExt in
theorem y1_beta {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x χ) (c0 : ∀ y, constantCoeff (χ y) = 1)
    (f2 : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ev : SurfacePowerSeriesRing p h →+* R), Continuous ev → ∀ w, mu (ev ∘ X) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c ∘ x = w)
    {σ : _ →+* SurfacePowerSeriesRing p h} (cs : Continuous σ) (vs : ∀ i, σ (X (i, true)) = X i ∧ σ (X (i, false)) = 0) {y : O} {α J : _ → SurfacePowerSeriesRing p h} {β : Matrix _ _ (MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p])}
    (H : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
      (e : _ →+* R) (e₁ e₂ e₃ : SurfacePowerSeriesRing p h →+* R) (v c b : O → R), Continuous e → Continuous e₁ → Continuous e₂ → Continuous e₃ → (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i) ∧ e₃ (1 + X i) = e₁ (1 + X i) * e₂ (1 + X i)) →
      c ∈ ContinuousTwistedCocycles (e₁.toMonoidHom.comp χ) → v ∈ ContinuousTwistedCocycles (e₂.toMonoidHom.comp χ) → Continuous b → (∀ s t, b (s * t) = b s + e₃ (χ s) * b t + v s * e₁ (χ s) * c t) → b y = ∑ i, e₃ (α i) * b (x i) + ∑ i, ∑ j, e (β i j) * v (x i) * c (x j))
    (j : IsSurfaceFoxVector x χ y J) : (∃ ρ : SurfacePowerSeriesRing p h, α - J = ρ • symplecticRow X) ∧ ∀ i, ∃ ρ : SurfacePowerSeriesRing p h, (fun l => σ (β i l) - (1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv (R := ℤ_[p]) i (α l)) = ρ • symplecticRow X := by
  classical
  let τ : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h := C.comp constantCoeff
  have ct : Continuous τ := continuous_C.comp (continuous_constantCoeff _)
  have fa : IsSurfaceFoxVector x χ y α := fun R _ _ _ _ ev k c m => by
    simpa using H R (ev.comp σ) ev (ev.comp τ) ev 0 0 c (k.comp cs) k (k.comp ct) k (fun i => by simp [vs, τ]) (zero_mem _) (zero_mem _) (mem_Zc_iff_continuous_cocycle.1 m).1 fun s t => by simpa using (mem_Zc_iff_continuous_cocycle.1 m).2 s t
  refine ⟨exists_eq_smul_symplecticRow o _ fun w r => ?_, fun i => exists_eq_smul_symplecticRow o _ fun w r => mul_left_cancel₀ (surfacePowerSeriesRing_X_ne_zero (.inl o)) ?_⟩
  · obtain ⟨c, m, rfl⟩ := (f2 _ (.id _) continuous_id w).1 r
    have F : ∀ {α}, IsSurfaceFoxVector x χ y α → c y = α ⬝ᵥ (c ∘ x) := fun H => H _ (.id _) continuous_id c m
    rw [sub_dotProduct, ← F fa, ← F j, sub_self]
  let g : _ → SurfacePowerSeriesRing p h := Pi.single i (1 + X i)
  have k := continuous_firstOrderFlowHom (.id _) g continuous_id
  obtain ⟨c, m, e⟩ := (f2 _ _ k fun l => inl (X (.inl o) * w l) + inr (Pi.single (M := fun _ => SurfacePowerSeriesRing p h) (.inr o) (-mu g w) l)).1 (TrivSqZeroExt.ext
    (by simpa [mu, fst_sum, firstOrderFlowHom_fst, Finset.mul_sum, mul_sub, mul_left_comm, -mul_eq_zero] using (mul_eq_zero_of_right (X (.inl o)) r :)) (by
      have := mu_single_inr₂ X o (-mu g w)
      generalize Pi.single (M := fun _ => SurfacePowerSeriesRing p h) (Sum.inr o : Fin h ⊕ Fin h) (-mu g w) = s at *
      simp only [mu, snd_sum, snd_sub, DualNumber.snd_mul, Function.comp, firstOrderFlowHom_fst, firstOrderFlowHom_X_snd, fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add, RingHom.id_apply, snd_zero] at this ⊢
      rw [mul_neg, Finset.mul_sum, eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib] at this
      exact (Finset.sum_congr rfl fun _ _ => by ring).trans this))
  obtain ⟨m1, m2⟩ := mem_Zc_iff_continuous_cocycle.1 m
  have iv : ∀ s, χ s⁻¹ * χ s = 1 := fun s => by rw [← map_mul, inv_mul_cancel, map_one]
  have b1 := H _ σ (.id _) τ (.id _) (fun s => (firstOrderFlowHom (.id _) g (χ s)).snd * χ s⁻¹) (fun s => (c s).fst) (fun s => (c s).snd) cs continuous_id ct continuous_id (fun i => by simp [vs, τ])
    (mem_Zc_iff_continuous_cocycle.2 ⟨TrivSqZeroExt.continuous_fst.comp m1, fun s t => congrArg fst (m2 s t)⟩) (mem_Zc_iff_continuous_cocycle.2 ⟨(TrivSqZeroExt.continuous_snd.comp (k.comp u.2.2.1)).mul (u.2.2.1.comp continuous_inv), fun s t => by
      simp only [map_mul, DualNumber.snd_mul, firstOrderFlowHom_fst, _root_.mul_inv_rev, RingHom.id_apply, show τ.toMonoidHom.comp χ s = 1 from (congrArg C (c0 s)).trans (map_one _)]
      linear_combination (firstOrderFlowHom (.id _) g (χ t)).snd * χ t⁻¹ * iv s + (firstOrderFlowHom (.id _) g (χ s)).snd * χ s⁻¹ * iv t⟩) (TrivSqZeroExt.continuous_snd.comp m1) fun s t => by
      rw [m2, snd_add, DualNumber.snd_mul, mul_assoc _ (χ s⁻¹), RingHom.id_apply, iv, mul_one, add_assoc]
      rfl
  have b2 := congrArg snd (fa _ _ k c m)
  have b3 : ∀ l, (firstOrderFlowHom (.id _) g (χ (x l))).snd * χ (x l)⁻¹ = if l = i then 1 else 0 := fun l => by
    rw [u.2.2.2, map_add, map_one, snd_add, firstOrderFlowHom_X_snd, snd_one, zero_add]
    split_ifs with q
    · rw [q, ← iv (x i), u.2.2.2, mul_comm]; simp [g]
    · simp [g, q]
  have b4 : ∀ l, (c (x l)).fst = X (.inl o) * w l := fun l => by simpa using congrArg fst (congrFun e l)
  have b5 : ∀ f, (firstOrderFlowHom (.id _) g f).snd = (1 + X i) * CompatibilityTheory.MvPowerSeries.pderiv _ i f := fun f => by simp [firstOrderFlowHom_snd, g, Pi.single_apply, -Fintype.sum_sum_type]
  simp only [b3, b4, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at b1
  simp only [snd_sum, DualNumber.snd_mul, b4, b5, firstOrderFlowHom_fst, Finset.sum_add_distrib] at b2
  rw [mul_zero, dotProduct, Finset.mul_sum, ← sub_eq_zero.2 (add_left_cancel (b1.symm.trans b2)), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
end ProPGrothendieck.IR
